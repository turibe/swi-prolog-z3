#!/usr/bin/env -S swipl -q
%%% -*- Mode: Prolog; Module: web_examples; -*-

%% Web pages for four of the examples, configurator.pl, access_policy.pl, einstein.pl and sudoku.pl, that ask Z3 again
%% after each change. Run
%%     ./examples/web.pl
%% and open http://127.0.0.1:8080/ in a browser. For another port, give its number: ./examples/web.pl 8081
%% Ctrl-C stops the server.
%%
%% The server only accepts connections from this computer. The pages are in web/, with web/worker.pl, which has the
%% questions to Z3. That runs in a process of its own, so that if Z3 gets stuck, the server can kill it and start another.
%%
%% The tests start a server, on a free port:
%%     swipl -g "use_module(examples/web), run_tests(web_examples)" -t halt

:- module(web_examples, [
              serve/1             % serve(?Port): starts the server, and returns
          ]).

:- use_module(library(http/thread_httpd)).
:- use_module(library(http/http_dispatch)).
:- use_module(library(http/http_client)).
:- use_module(library(http/http_open)).
:- use_module(library(process)).
:- use_module(library(readutil)).

:- prolog_load_context(source, This),
   (   current_prolog_flag(associated_file, This)
   ->  initialization(main, main)
   ;   true
   ).

:- prolog_load_context(directory, Dir),
   asserta(user:file_search_path(web_examples, Dir)).

main :-
    current_prolog_flag(argv, Argv),
    (   Argv = [Arg|_]
    ->  (   catch(atom_number(Arg, Port), _, fail), integer(Port), between(1, 65535, Port)
        ->  true
        ;   format(user_error, "Usage: web.pl [port]~n", []),
            halt(2)
        )
    ;   Port = 8080
    ),
    catch(serve(Port), error(socket_error(eaddrinuse, _), _),
          ( format(user_error, "Port ~d is in use. Give another one, such as: web.pl ~d~n", [Port, 8765]), halt(1) )),
    on_signal(int, _, quit),
    on_signal(term, _, quit),
    % Not localhost: that can also be ::1, where another program can have the same port.
    format("Open http://127.0.0.1:~d/ in a browser. Ctrl-C stops the server.~n", [Port]),
    thread_get_message(stop).                             % wait for a signal

% If Z3 is stuck, the worker does not notice that the server is gone, so stop it first.
quit(_Signal) :-
    asserta(quitting),
    stop_worker,
    halt.

serve(Port) :-
    http_server(http_dispatch, [port(localhost:Port), workers(4), silent(true)]).

:- http_handler(root(.), page('index.html'), []).
:- http_handler(root('laptop'), page('laptop.html'), []).
:- http_handler(root('policy'), page('policy.html'), []).
:- http_handler(root('puzzle'), page('puzzle.html'), []).
:- http_handler(root('sudoku'), page('sudoku.html'), []).
:- http_handler(root('style.css'), page('style.css'), []).
:- http_handler(root('common.js'), page('common.js'), []).
:- http_handler(root('laptop.js'), page('laptop.js'), []).
:- http_handler(root('policy.js'), page('policy.js'), []).
:- http_handler(root('puzzle.js'), page('puzzle.js'), []).
:- http_handler(root('sudoku.js'), page('sudoku.js'), []).
:- http_handler(root(ask), ask, [method(post)]).

page(File, Request) :-
    atom_concat('web/', File, Path),
    http_reply_file(web_examples(Path), [cache(false)], Request).

% The question is JSON, which goes to the worker on one line, and so does the answer.
ask(Request) :-
    (   memberchk(content_length(Length), Request), Length =< 100000,
        memberchk(content_type(Type), Request), sub_atom(Type, 0, _, _, 'application/json')
    ->  http_read_data(Request, Text, [to(string), input_encoding(utf8)]),
        split_string(Text, "\n\r", "", Lines),
        atomic_list_concat(Lines, ' ', Question),
        ask_worker(Question, Answer)
    ;   Answer = "{\"error\": \"The question has to be JSON, and not too long.\"}"
    ),
    format("Content-type: application/json; charset=UTF-8~n~n~s", [Answer]).

%% ---------------------------------------- The worker process -----------------------------------------

:- dynamic
    worker/3,                     % worker(Pid, In, Out)
    quitting/0.                   % no new workers

% The most that a question can take, in seconds. The worker has a shorter limit of its own, question_time/1, and then
% answers with what it has. So if there is no answer after this time, Z3 is stuck.
time_limit(10).

ask_worker(Question, Answer) :- with_mutex(web_worker, ask_worker_(Question, Answer)).

ask_worker_(Question, Answer) :-
    (   get_worker(In, Out),
        catch(( format(In, "~s~n", [Question]), flush_output(In), time_limit(Seconds), get_time(Now),
                Deadline is Now + Seconds, read_answer(Out, Deadline, Answer0) ),
              _, fail)
    ->  Answer = Answer0
    ;   stop_worker,
        Answer = "{\"error\": \"Z3 got stuck on this question, so it was stopped. The next change starts it again.\", \"stuck\": true}"
    ).

read_answer(Out, Deadline, Answer) :-
    get_time(Now),
    Left is max(0.01, Deadline - Now),
    set_stream(Out, timeout(Left)),
    read_line_to_string(Out, Line),
    string(Line),                                         % not the end of the file
    (   string_concat("RESULT ", Answer0, Line)
    ->  Answer = Answer0
    ;   read_answer(Out, Deadline, Answer)
    ).

get_worker(In, Out) :- worker(_, In, Out), !.
get_worker(In, Out) :-
    \+ quitting,
    current_prolog_flag(executable, Swipl),
    absolute_file_name(web_examples('web/worker.pl'), File, [access(read)]),
    process_create(Swipl, ['-q', '-g', worker, '-t', halt, File],
                   [stdin(pipe(In, [encoding(utf8)])), stdout(pipe(Out, [encoding(utf8)])), stderr(std), process(Pid)]),
    asserta(worker(Pid, In, Out)).

stop_worker :-
    forall(retract(worker(Pid, In, Out)),
           ( catch(process_kill(Pid, kill), _, true),
             catch(process_wait(Pid, _), _, true),
             catch(close(In, [force(true)]), _, true),
             catch(close(Out, [force(true)]), _, true) )).

:- at_halt(stop_worker).

%% ---------------------------------------- Tests ------------------------------------------------------

:- begin_tests(web_examples, [setup(start), cleanup(stop)]).

:- dynamic port/1.

start :- serve(Port), asserta(port(Port)).
stop :- retract(port(Port)), http_stop_server(Port, []), stop_worker.

get(Path, Text) :-
    port(Port),
    format(atom(URL), "http://127.0.0.1:~w~w", [Port, Path]),
    http_get(URL, Text, [to(string)]).

post(Question, Answer) :-
    port(Port),
    format(atom(URL), "http://127.0.0.1:~w/ask", [Port]),
    http_post(URL, string('application/json', Question), Answer, [to(string)]).

test(pages, [forall(member(Path-Part, ['/'-"/laptop", '/laptop'-"laptop.js", '/policy'-"policy.js", '/puzzle'-"puzzle.js", '/sudoku'-"sudoku.js",
                                       '/style.css'-"body", '/common.js'-"/ask"]))]) :-
    get(Path, Text),
    assertion(once(sub_string(Text, _, _, _, Part))).

test(ask) :-
    post("{\"op\": \"laptop\",\n \"goal\": \"cheapest\", \"choices\": []}", Answer),
    assertion(once(sub_string(Answer, _, _, _, "630"))).

test(not_json) :-
    post("{", Answer),
    assertion(once(sub_string(Answer, _, _, _, "not JSON"))).

test(worker_starts_again) :-
    post("{\"op\": \"policies\"}", Answer),
    worker(Pid, _, _),
    process_kill(Pid, kill),
    post("{\"op\": \"policies\"}", Stuck),
    assertion(once(sub_string(Stuck, _, _, _, "stuck"))),
    post("{\"op\": \"policies\"}", Again),
    assertion(once(sub_string(Answer, _, _, _, "payroll"))),
    assertion(once(sub_string(Again, _, _, _, "payroll"))).

% As when Z3 is stuck: a process that is stopped does not notice that its input ends.
test(stop_stuck_worker) :-
    post("{\"op\": \"policies\"}", _),
    worker(Pid, _, _),
    process_kill(Pid, stop),
    stop_worker,
    assertion(\+ worker(_, _, _)),
    assertion(catch(( process_kill(Pid, 0), fail ), _, true)).

:- end_tests(web_examples).
