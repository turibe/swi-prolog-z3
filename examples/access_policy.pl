#!/usr/bin/env -S swipl -q
%%% -*- Mode: Prolog; Module: access_policy; -*-

%% Checking access policies, as for files in cloud storage. A policy is a list of rules, each allowing or
%% denying some requests; the questions are about all possible requests, so testing a few is not enough:
%% can a request get through that should not? Does a change to the policy only take permissions away? Is a rule
%% useless? Tools such as Zelkova, at AWS, answer such questions in the same way, with an SMT solver.
%%
%% This example combines several features. A request is made of constants of different sorts:
%%
%%     who:principal       a datatype: anonymous, employee(Department) or service(Name)
%%     action:action       an enumeration: read, write or delete
%%     resource:string     a path, which rules match with regular expressions
%%     ip:bv(32)           an address, which rules match with a block such as 10.0.0.0/8
%%
%% and Prolog turns a policy into a formula that says that it allows the request (allowed/2). The questions
%% then use models, z3_is_implied/2, z3_explain/2, z3_relax/2, z3_label/1, z3_optimize/2 and SMT-LIB2.
%%
%% Run it as a script, to print each question and answer:
%%     ./examples/access_policy.pl
%% or load it and run one example, or the tests:
%%     ?- use_module(examples/access_policy).
%%     ?- example(leak).
%%     ?- run_tests(access_policy).

:- module(access_policy, [
              example/1,          % example(?Name): runs the example called Name, printing it
              example/2           % example(?Name, -Answer): Answer is the example's result
          ]).

:- use_module('../z3').
:- use_module('../z3_swi_foreign', [z3_eval_smtlib2/2]).

:- prolog_load_context(source, This),
   (   current_prolog_flag(associated_file, This)
   ->  initialization(main, main)
   ;   true
   ).

% Each example starts from a fresh solver, with the sorts of a request declared.
example(Name, Answer) :-
    question(Name, _),
    z3_reset,
    declare_sorts,
    answer(Name, Answer).

declare_sorts :-
    z3_declare_enum(department, [engineering, finance, contractor]),
    z3_declare_enum(action, [read, write, delete]),
    z3_declare_datatype(principal, [anonymous, employee(dept:department), service(service_name:string)]).

example(Name) :-
    question(Name, Question),
    example(Name, Answer),
    format("~w~n  ~W~n~n", [Question, Answer, [module(access_policy), quoted(true)]]).

main :- forall(question(Name, _), example(Name)).

%% ---------------------------------------- The policies -----------------------------------------------

% policy(?Version, -Rules): each rule is rule(Name, Effect, Who, Actions, Path, From), where Effect is allow or
% deny, Path is a regular expression, and From is anywhere, or a block of addresses. A request is allowed if some
% rule allows it, and none denies it.
%
% The first version means to keep payroll files for finance, but its last rule forgets the contractors.
policy(first, Rules) :- rules([engineering], Rules).
policy(fixed, Rules) :- rules([engineering, contractor], Rules).

rules(NoPayroll,
      [ rule(public,      allow, anyone,                           [read],                "/public/.*",                    anywhere),
        rule(projects,    allow, employees([engineering, finance]), [read, write],         "/projects/.*",                  "10.0.0.0"/8),
        rule(lab,         allow, employees([engineering]),          [read],                "/projects/lab/.*",              "10.2.0.0"/16),
        rule(contractors, allow, employees([contractor]),           [read],                "/projects/[a-z0-9]+/docs/.*",   anywhere),
        rule(finance,     allow, employees([finance]),              [read, write, delete], "/projects/payroll/.*",          "10.0.0.0"/8),
        rule(backup,      allow, services("backup-[0-9]+"),         [read],                ".*",                            "10.1.0.0"/16),
        rule(payroll,     deny,  employees(NoPayroll),              [read, write, delete], "/projects/payroll/.*",          anywhere)
      ]).

%% ---------------------------------------- From rules to formulas -------------------------------------

% allowed(+Rules, -Formula): Formula says that Rules allow the request.
allowed(Rules, Allowed and not(Denied)) :-
    some_rule(allow, Rules, Allowed),
    some_rule(deny, Rules, Denied).

% Some rule with this Effect applies to the request.
some_rule(Effect, Rules, Formula) :-
    findall(F, ( member(Rule, Rules), Rule = rule(_, Effect, _, _, _, _), applies(Rule, F) ), Fs),
    any(Fs, Formula).

applies(rule(_, _, Who, Actions, Pattern, From), WhoF and ActionF and PathF and FromF) :-
    who(Who, WhoF),
    findall(action:action = A, member(A, Actions), As),
    any(As, ActionF),
    matches(resource, Pattern, PathF),
    from(From, FromF).

who(anyone, true).
who(employees(Departments), is_employee(who:principal) and F) :-
    findall(dept(who:principal) = D, member(D, Departments), Ds),
    any(Ds, F).
who(services(Pattern), is_service(who:principal) and str_in_re(service_name(who:principal), R)) :-
    z3_regex(Pattern, R).

matches(Constant, Pattern, str_in_re(Constant:string, R)) :- z3_regex(Pattern, R).

% An address is in the block Net/Bits if its first Bits bits are those of Net.
from(anywhere, true).
from(Net/Bits, extract(31, Low, ip:bv(32)) = Prefix) :-
    ip_number(Net, N),
    Low is 32 - Bits,
    Prefix is N >> Low.

any([], false).
any([F|Fs], Formula) :- foldl([G, F0, F0 or G]>>true, Fs, F, Formula).

% "10.1.0.0" as a 32-bit number, and back.
ip_number(IP, N) :-
    string(IP), !,
    split_string(IP, ".", "", Parts),
    foldl([Part, N0, N1]>>(number_string(B, Part), N1 is N0 << 8 + B), Parts, 0, N).
ip_number(IP, N) :-
    findall(B, ( member(Shift, [24, 16, 8, 0]), B is (N >> Shift) /\ 255 ), Bytes),
    atomic_list_concat(Bytes, '.', Atom),
    atom_string(Atom, IP).

% A request that satisfies the formulas pushed so far.
request(request(Who, Action, Resource, IP)) :-
    z3_eval([who:principal, action:action, resource:string, ip:bv(32)], true, [Who, Action, Resource, N]),
    ip_number(IP, N).

%% ---------------------------------------- Questions --------------------------------------------------

question(leak,
         "Can an employee who is not in finance read a payroll file? Which request gets through?").
question(fixed,
         "And with the fixed policy?").
question(only_stricter,
         "Does the fix only take permissions away? Which request did it stop?").
question(useless_rules,
         "Which rules of the fixed policy could be removed without changing what it allows?").
question(who_can,
         "Which departments can do what to payroll files?").
question(why_not,
         "A contractor cannot write /projects/apollo/docs/plan.txt from home. Which facts are enough to refuse it?").
question(what_to_change,
         "What could change in that request for it to be allowed, keeping as much as possible of the rest?").
question(addresses,
         "What are the first and last addresses from which the service backup-7 can read a payroll file?").
question(second_opinion,
         "Written in SMT-LIB2, for any solver: is the leak possible with each policy?").

% Without this, Z3 could choose a path with any characters. It is only for the examples where Z3 chooses the path: Z3
% 5.3.3 to 5.4.2 can get stuck, ignoring a timeout, if a path that has to match a regular expression is then set to a
% known one, and another formula is pushed. (5.5.0 does not have this problem.)
push_well_formed_path :-
    well_formed_path(Path),
    z3_push(Path).

well_formed_path(Path) :- matches(resource, "(/[a-z][a-z0-9]*(\\.[a-z]+)?)+", Path).

% The request that should not be possible.
payroll_leak(Version) :-
    push_well_formed_path,
    policy(Version, Rules),
    allowed(Rules, Allowed),
    matches(resource, "/projects/payroll/.*", Payroll),
    z3_push(Payroll and action:action = read and is_employee(who:principal) and dept(who:principal) <> finance),
    z3_push(Allowed).

answer(leak, Request) :- payroll_leak(first), request(Request).

% z3_push/1 fails if no request satisfies the formulas: a proof, not just the lack of an example.
answer(fixed, Answer) :- ( payroll_leak(fixed) -> request(Answer) ; Answer = impossible ).

answer(only_stricter, [stricter-Answer, stopped-Request]) :-
    push_well_formed_path,
    policy(first, First), allowed(First, Before),
    policy(fixed, Fixed), allowed(Fixed, After),
    z3_is_implied(implies(After, Before), Answer),
    z3_push(Before and not(After)),
    request(Request).

answer(useless_rules, Names) :-
    policy(fixed, Rules),
    allowed(Rules, Allowed),
    findall(Name,
            ( select(rule(Name, _, _, _, _, _), Rules, Rest),
              allowed(Rest, AllowedByRest),
              z3_is_implied(Allowed <=> AllowedByRest, yes) ),
            Names).

% Prolog variables in the formula: z3_label/1 binds them to each solution in turn.
answer(who_can, Answers) :-
    policy(fixed, Rules),
    allowed(Rules, Allowed),
    matches(resource, "/projects/payroll/.*", Payroll),
    findall(Department-Action,
            ( z3_push(Allowed and Payroll and who:principal = employee(Department) and action:action = Action),
              z3_label([Department, Action]) ),
            Answers0),
    sort(Answers0, Answers).

% With the facts of a request in a list, z3_explain/2 finds a few that are enough for it to be refused, whatever the
% others are, and all needed for that. (There can be other such sets: nobody can write from that address.)
answer(why_not, Facts) :-
    refused_request(Request),
    z3_explain(Request, Facts0),
    maplist(plain_fact, Facts0, Facts).

% z3_relax/2 keeps as many facts as it can, preferring the first ones; the others have to change. The model then
% has values that would do.
answer(what_to_change, [change(Fact)-to(New)]) :-
    refused_request(Request),
    z3_relax(Request, Kept),
    subtract(Request, Kept, [Changed]),
    maplist(z3_push, Kept),
    Changed = (Constant = _),
    z3_eval(Constant, New),
    plain_fact(Changed, Fact).

answer(addresses, First-Last) :-
    policy(fixed, Rules),
    allowed(Rules, Allowed),
    z3_push(who:principal = service("backup-7") and action:action = read and resource:string = "/projects/payroll/may"),
    z3_push(Allowed),
    best_address(minimize(ip), First),
    best_address(maximize(ip), Last).

% z3_smtlib2/1 writes the formulas pushed so far, which have to be consistent. So the push only gives the leak a name,
% and the script then asks if it can happen. Here Z3 runs the script, but another solver could.
answer(second_opinion, Answers) :-
    findall(Version-Answer, ( policy(Version, Rules), leak_script(Rules, Script), run_script(Script, Answer) ), Answers).

leak_script(Rules, Script) :-
    allowed(Rules, Allowed),
    matches(resource, "/projects/payroll/.*", Payroll),
    z3_push(Payroll and action:action = read and is_employee(who:principal) and dept(who:principal) <> finance),
    z3_push(leak:bool <=> Allowed),
    z3_smtlib2(Formulas),
    string_concat(Formulas, "\n(assert leak)\n(check-sat)\n", Script).

run_script(Script, Answer) :-
    z3_eval_smtlib2(Script, Output),
    normalize_space(atom(Answer), Output).

best_address(Objective, IP) :-
    z3_optimize([Objective], Model),
    memberchk(ip = N, Model.constants),
    ip_number(IP, N).

% Pushes that the fixed policy allows the request, and gives the facts of one that it refuses.
refused_request([ who:principal = employee(contractor),
                  resource:string = "/projects/apollo/docs/plan.txt",
                  ip:bv(32) = Home,
                  action:action = write ]) :-
    ip_number("203.0.113.9", Home),
    policy(fixed, Rules),
    allowed(Rules, Allowed),
    z3_push(Allowed).

plain_fact(ip:_ = N, ip = IP) :- !, ip_number(IP, N).
plain_fact(Constant:_ = Value, Constant = Value).

%% ---------------------------------------- Tests ------------------------------------------------------

:- begin_tests(access_policy).

test(leak) :-
    example(leak, request(Who, Action, Resource, _)),
    assertion(Who == employee(contractor)),
    assertion(Action == read),
    assertion(string_concat("/projects/payroll/docs/", _, Resource)).

test(fixed) :-
    example(fixed, Answer),
    assertion(Answer == impossible).

test(only_stricter) :-
    example(only_stricter, [stricter-Answer, stopped-request(Who, _, Resource, _)]),
    assertion(Answer == yes),
    assertion(Who == employee(contractor)),
    assertion(string_concat("/projects/payroll/", _, Resource)).

test(useless_rules) :-
    example(useless_rules, Names),
    assertion(Names == [lab]).

test(who_can) :-
    example(who_can, Answers),
    assertion(Answers == [finance-delete, finance-read, finance-write]).

test(why_not) :-
    example(why_not, Facts),
    assertion(Facts == [who = employee(contractor), action = write]).

test(what_to_change) :-
    example(what_to_change, Answer),
    assertion(Answer == [change(action = write)-to(read)]).

test(addresses) :-
    example(addresses, Range),
    assertion(Range == "10.1.0.0"-"10.1.255.255").

test(second_opinion) :-
    example(second_opinion, Answer),
    assertion(Answer == [first-sat, fixed-unsat]).

test(ip_number) :-
    ip_number("10.1.0.255", N),
    assertion(N =:= 0x0a0100ff),
    ip_number(IP, N),
    assertion(IP == "10.1.0.255").

:- end_tests(access_policy).
