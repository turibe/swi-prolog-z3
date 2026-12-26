#!/usr/bin/env -S swipl -q
%%% -*- Mode: Prolog; Module: regex_examples; -*-

%% Examples of regular expressions. str_in_re(S, R) says that the whole of the string S matches R, a term
%% made of str_to_re("text"), re_range("a", "z"), re_concat, re_union, re_star, re_plus and so on (see the
%% README). Unlike a regular expression library, Z3 does not need to know S: it can find strings that match,
%% and prove that there are none, so it can also compare regular expressions.
%%
%% Run it as a script, to print each question and answer:
%%     ./examples/regular_expressions.pl
%% or load it and run one example, or the tests:
%%     ?- use_module(examples/regular_expressions).
%%     ?- example(impossible_date).
%%     ?- run_tests(regex_examples).

:- module(regex_examples, [
              example/1,          % example(?Name): runs the example called Name, printing it
              example/2           % example(?Name, -Answer): Answer is the example's result
          ]).

:- use_module('../z3').

:- prolog_load_context(source, This),
   (   current_prolog_flag(associated_file, This)
   ->  initialization(main, main)
   ;   true
   ).

example(Name, Answer) :- question(Name, _), z3_reset, answer(Name, Answer).

example(Name) :-
    question(Name, Question),
    example(Name, Answer),
    format("~w~n  ~W~n~n", [Question, Answer, [module(regex_examples), quoted(true)]]).

main :- forall(question(Name, _), example(Name)).

value(Name, Value) :- z3_model(M), memberchk(Name = Value, M.constants).

question(serial_number,
         "Find a serial number: two capital letters, a dash and three digits, the last one a 7.").
question(impossible_date,
         "Is there a string that a regular expression for dates accepts, but is after February 29?").
question(password,
         "Find a 6-character password of letters and digits, with a capital, a digit, and no digit first.").
question(same_language,
         "Do (a|b)* and (a*b*)* match the same strings?").
question(stricter,
         "Does [a-z][a-z0-9]* match only strings that [a-z0-9]+ matches? And the other way around?").
question(routes,
         "A web server has the routes /users/[a-z]+ and /[a-z]+/new. Which path matches both?").

digit(re_range("0", "9")).
lower(re_range("a", "z")).
upper(re_range("A", "Z")).

answer(serial_number, S) :-
    digit(D), upper(U),
    z3_push(str_in_re(s:string, re_concat(re_loop(U, 2, 2), str_to_re("-"), re_loop(D, 3, 3)))),
    z3_push(str_suffixof("7", s)),
    value(s, S).

% The regular expression for dates checks that the month is 01 to 12 and the day 01 to 31, but not that
% the month has that day.
answer(impossible_date, S) :-
    date(Date),
    z3_push(str_in_re(s:string, Date)),
    z3_push(str_substr(s, 5, 2) = "02"),
    z3_push(str_to_int(str_substr(s, 8, 2)) > 29),
    value(s, S).

% Several conditions on one string: re_inter would do as well as several formulas.
answer(password, P) :-
    digit(D), lower(L), upper(U),
    z3_push(str_in_re(p:string, re_loop(re_union(D, L, U), 6, 6))),
    z3_push(str_in_re(p, re_concat(re_all, U, re_all))),
    z3_push(str_in_re(p, re_concat(re_all, D, re_all))),
    z3_push(not(str_in_re(p, re_concat(D, re_all)))),
    value(p, P).

answer(same_language, Answer) :-
    A = str_to_re("a"), B = str_to_re("b"),
    z3_is_implied(str_in_re(s:string, re_star(re_union(A, B)))
                  <=> str_in_re(s, re_star(re_concat(re_star(A), re_star(B)))), Answer).

answer(stricter, [first_in_second-Answer1, second_in_first-counterexample(S)]) :-
    digit(D), lower(L),
    First = re_concat(L, re_star(re_union(L, D))),
    Second = re_plus(re_union(L, D)),
    z3_is_implied(implies(str_in_re(s:string, First), str_in_re(s, Second)), Answer1),
    z3_push(str_in_re(s:string, Second) and not(str_in_re(s, First))),
    value(s, S).

answer(routes, S) :-
    lower(L),
    z3_push(str_in_re(s:string, re_concat(str_to_re("/users/"), re_plus(L)))),
    z3_push(str_in_re(s, re_concat(str_to_re("/"), re_plus(L), str_to_re("/new")))),
    value(s, S).

% YYYY-MM-DD
date(re_concat(re_loop(D, 4, 4), Dash, Month, Dash, Day)) :-
    digit(D),
    Dash = str_to_re("-"),
    Month = re_union(re_concat(str_to_re("0"), re_range("1", "9")),
                     re_concat(str_to_re("1"), re_range("0", "2"))),
    Day = re_union(re_concat(str_to_re("0"), re_range("1", "9")),
                   re_concat(re_range("1", "2"), D),
                   re_concat(str_to_re("3"), re_range("0", "1"))).

:- begin_tests(regex_examples).

test(serial_number) :-
    example(serial_number, S),
    string_chars(S, [A, B, -, D1, D2, '7']),
    assertion(forall(member(C, [A, B]), char_type(C, upper))),
    assertion(forall(member(C, [D1, D2]), char_type(C, digit))).

test(impossible_date) :-
    example(impossible_date, S),
    split_string(S, "-", "", [Year, "02", Day]),
    assertion(string_length(Year, 4)),
    assertion(memberchk(Day, ["30", "31"])).

test(password) :-
    example(password, P),
    string_chars(P, Cs),
    Cs = [First|_],
    assertion(length(Cs, 6)),
    assertion(forall(member(C, Cs), char_type(C, alnum))),
    assertion(\+ char_type(First, digit)),
    assertion((member(C, Cs), char_type(C, upper))),
    assertion((member(C, Cs), char_type(C, digit))).

test(same_language) :-
    example(same_language, Answer),
    assertion(Answer == yes).

test(stricter) :-
    example(stricter, [first_in_second-Yes, second_in_first-counterexample(S)]),
    assertion(Yes == yes),
    sub_string(S, 0, 1, _, First),
    assertion(between_strings("0", First, "9")).

test(routes) :-
    example(routes, S),
    assertion(S == "/users/new").

between_strings(Low, S, High) :- Low @=< S, S @=< High.

:- end_tests(regex_examples).
