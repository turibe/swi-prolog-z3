#!/usr/bin/env -S swipl -q
%%% -*- Mode: Prolog; Module: uninterpreted_function_examples; -*-

%% Examples of uninterpreted functions and sorts, with the high-level z3.pl API.
%%
%% Run it as a script, to print each question and Z3's answer:
%%     ./examples/uninterpreted_functions.pl
%% or load it and run one example, or the tests:
%%     ?- use_module(examples/uninterpreted_functions).
%%     ?- example(cycle).
%%     ?- run_tests(uninterpreted_function_examples).
%%
%% Any name that is not built in, such as f in f(x), is an uninterpreted function. All Z3 knows about
%% it is that equal arguments give equal results. That is enough for many proofs, and a proof
%% that uses nothing else holds for every function. A sort can be uninterpreted too, such as s in a:s:
%% nothing is known about its values, except which are equal.

:- module(uninterpreted_function_examples, [
              example/1,          % example(?Name): runs the example called Name, printing it
              example/2           % example(?Name, -Answer): Answer is the example's result
          ]).

:- use_module('../z3').

% Run main only when this file is the script swipl was started with, not when it is loaded.
:- prolog_load_context(source, This),
   (   current_prolog_flag(associated_file, This)
   ->  initialization(main, main)
   ;   true
   ).

% Each check gets at most this many milliseconds. Only hoisting_multiplication reaches it.
timeout_ms(1000).

%! example(?Name, -Answer) is nondet.
%  Answer is the result of the example Name, computed from a fresh solver.
example(Name, Answer) :-
    question(Name, _),
    timeout_ms(Ms),
    z3_set_timeout(Ms),
    z3_reset,
    answer(Name, Answer).

%! example(?Name) is nondet.
%  Runs the example Name, printing its question and answer.
example(Name) :-
    question(Name, Question),
    example(Name, Answer),
    format("~w~n  ~w~n~n", [Question, Answer]).

main :-
    forall(question(Name, _), example(Name)),
    z3_set_timeout(0).

% ------------------------------------------------------------------------------------------------
% The examples: a question, in words, and the code that answers it.

question(cycle,
         "If applying f to a 3 times gives a, and so does applying it 5 times, is f(a) = a?").
question(cycle_even,
         "And if it is 2 times and 4 times?").
question(hoisting_multiplication,
         "Can a compiler move a 32-bit multiplication out of the branches of an if? (With real multiplication.)").
question(hoisting_any_function,
         "The same, with an unknown function mul in place of multiplication.").
question(commutativity,
         "Is x * y = y * x, for 32-bit multiplication, and for an unknown function mul?").
question(pairing,
         "Can 4 people be paired off, so that everyone's partner's partner is themselves? And 5 people?").
question(functional_dependency,
         "Each employee has one department, and each department one boss. Do colleagues have the same boss?").
question(encryption,
         "If decrypting undoes encrypting, can two messages have the same encryption under the same key?").

% f(f(f(a))) = a and f(f(f(f(f(a))))) = a: then f(f(a)) = a, and so f(a) = a. The equalities make
% f(a) = a exactly when the numbers of applications have no common divisor.
answer(cycle, Answer) :-
    same_after(3, 5, Answer).
answer(cycle_even, Answer) :-
    same_after(2, 4, Answer).

% The original code multiplies in each branch, and then squares the result:
%     if (c) r = a * b; else r = d * b;             r * r
% The optimized code chooses the operand first, and multiplies after the if:
%     s = c ? a : d;                                (s * b) * (s * b)
% Z3 translates bvmul into a circuit of single bits, and does not finish. With an unknown function it
% needs only equal arguments and equal results, and takes milliseconds. The second proof covers the
% first case too, since what holds for every function holds for bvmul.
answer(hoisting_multiplication, Answer) :-
    hoisting(bvmul, Answer).
answer(hoisting_any_function, Answer) :-
    hoisting(mul, Answer).

% The limit of replacing a function with an unknown one: "yes" carries over to the real function, but
% "no" may not, since the counterexample can be some other function. Here, a mul that does not commute.
answer(commutativity, [multiplication-Real, unknown_function-Unknown]) :-
    z3_is_implied(bvmul(x:bv(32), y:bv(32)) = bvmul(y, x), Real),
    z3_is_implied(mul(x:bv(32), y:bv(32)):bv(32) = mul(y, x), Unknown).

% Z3 can also find a function: a model gives its values. Prolog writes the conditions out for each
% person, so no quantifier is needed, and Z3 can also tell that 5 people cannot be paired off.
answer(pairing, [4-Four, 5-Five]) :-
    pairing(4, Four),
    z3_reset,
    pairing(5, Five).

% A functional dependency in a database is a function. The sorts emp and dept are uninterpreted.
answer(functional_dependency, Answer) :-
    z3_is_implied(implies(dept(e1:emp):dept = dept(e2:emp), boss(dept(e1)):emp = boss(dept(e2))), Answer).

% Nothing is said about how encryption works, except that dec undoes enc. The answer is "no" to the
% question when Z3 proves that equal encryptions come from equal messages.
answer(encryption, Answer) :-
    z3_push(forall([k:key, m:msg], dec(k, enc(k, m):cipher):msg = m)),
    z3_is_consistent(enc(k1:key, m1:msg) = enc(k1, m2:msg) and m1 <> m2, Answer).

% same_after(+M, +N, -Answer): does f^M(a) = a and f^N(a) = a imply f(a) = a?
same_after(M, N, Answer) :-
    apply_f(M, FM),
    apply_f(N, FN),
    z3_is_implied(implies(FM = a:s and FN = a, f(a) = a), Answer).

% apply_f(+N, -Term): Term is f applied N times to a.
apply_f(0, a:s) :- !.
apply_f(N, f(Term)) :-
    N1 is N - 1,
    apply_f(N1, Term).

% hoisting(+Mul, -Answer): is the optimization right, with the function called Mul as multiplication?
hoisting(Mul, Answer) :-
    A = a:bv(32), B = b:bv(32), D = d:bv(32), R = r:bv(32), S = s:bv(32),
    product(Mul, A, B, AB),
    product(Mul, D, B, DB),
    product(Mul, S, B, SB),
    product(Mul, R, R, Original),
    product(Mul, SB, SB, Optimized),
    z3_is_implied(implies((c and S = A and R = AB)
                          or (not(c) and S = D and R = DB),
                          Original = Optimized),
                  Answer).

% product(+Mul, +X, +Y, -Term): Term is Mul(X, Y), a 32-bit vector. X and Y have their sorts already.
product(Mul, X, Y, Term:bv(32)) :-
    Term =.. [Mul, X, Y].

% pairing(+N, -Pairs): Pairs is a list of Person-Partner for persons 1 to N, or the atom impossible.
pairing(N, Pairs) :-
    numlist(1, N, People),
    foldl([P, F0, F0 and partner(P) >= 1 and partner(P) =< N
                     and partner(P) <> P and partner(partner(P)) = P]>>true,
          People, true, Formula),
    z3_push(Formula, Status),
    (   Status == l_true
    ->  findall(P-Q, (member(P, People), z3_eval(partner(P), Q)), Pairs)
    ;   Status == l_false
    ->  Pairs = impossible
    ).

% ------------------------------------------------------------------------------------------------

:- begin_tests(uninterpreted_function_examples, [cleanup(z3_set_timeout(0))]).

expected(cycle, yes).
expected(cycle_even, no).
expected(hoisting_any_function, yes).
expected(commutativity, [multiplication-yes, unknown_function-no]).
expected(functional_dependency, yes).
expected(encryption, no).

test(answers, [forall(expected(Name, Expected))]) :-
    example(Name, Answer),
    assertion(Answer == Expected).

% This one depends on Z3 not finishing in time; if a later Z3 does, the answer becomes yes.
test(hoisting_undecided) :-
    example(hoisting_multiplication, Answer),
    assertion(memberchk(Answer, [unknown, yes])).

% There are several ways to pair off 4 people, so check the pairs rather than expect particular ones.
test(pairing) :-
    example(pairing, [4-Pairs, 5-Five]),
    assertion(Five == impossible),
    assertion(length(Pairs, 4)),
    assertion(forall(member(P-Q, Pairs), ( P =\= Q, memberchk(Q-P, Pairs) ))).

:- end_tests(uninterpreted_function_examples).
