%%% -*- Mode: Prolog; Module: web_program; -*-

%% What the web pages (see ../web.pl) show below the answers: a Prolog program that asks Z3 the same question, and the
%% formula that is checked, in SMT-LIB2. Both are made from the same formulas as those that worker.pl checks.

:- module(web_program, [
              push_unchecked/1,        % push_unchecked(+Formulas): for z3_smtlib2/1
              policy_formulas/4,       % policy_formulas(+NamedRules, +Never, -Definitions, -Question)
              policy_source/5,         % policy_source(+NamedRules, +Never, +Found, +Tidy, -Source)
              laptop_source/4,         % laptop_source(+Wishes, +Kept, +Goal-Objectives, -Source)
              puzzle_source/2,         % puzzle_source(+Numbers, -Source): of the clues, from 0
              sudoku_program/3         % sudoku_program(+Rows, +Clues, -Source)
          ]).

:- use_module('../../z3').
:- use_module('../../z3_regex').
:- use_module('../configurator', []).
:- use_module('../access_policy', []).
:- use_module('../einstein', []).

% Only for z3_smtlib2/1, so do not wait for Z3 to solve the Formulas. This leaves the timeout at 1 ms.
push_unchecked(Formulas) :-
    z3_set_timeout(1),
    maplist([F]>>z3_push(F, _), Formulas).

%% ---------------------------------------- The policy -------------------------------------------------

% definition(+Name, +Rule, -Definition): Definition is define(Name, Patterns, Parts): the constant Name:bool is true if all
% of Parts are. Patterns is a list of R-Pattern; each R is a variable in Parts, for the regular expression.
definition(Name, rule(_, _, Who, Actions, Pattern, From), define(Name, Patterns, Parts)) :-
    who_parts(Who, WhoPatterns, WhoParts),
    findall(action:action = A, member(A, Actions), As),
    access_policy:any(As, Action),
    access_policy:from(From, FromF),
    append(WhoPatterns, [R-Pattern], Patterns),
    append(WhoParts, [Action, str_in_re(resource:string, R), FromF], Parts0),
    exclude(==(true), Parts0, Parts).

who_parts(anyone, [], []).
who_parts(employees(Departments), [], [is_employee(who:principal), F]) :-
    findall(dept(who:principal) = D, member(D, Departments), Ds),
    access_policy:any(Ds, F).
who_parts(services(Pattern), [R-Pattern], [is_service(who:principal), str_in_re(service_name(who:principal), R)]).

definition_formula(define(Name, Patterns, Parts), Name:bool <=> All) :-
    maplist([R-Pattern]>>z3_regex(Pattern, R), Patterns),
    conjunction(Parts, All).

conjunction([F|Fs], All) :- foldl([G, F0, F0 and G]>>true, Fs, F, All).

% Question is what should not be possible, given the Definitions.
policy_formulas(NamedRules, Never, Formulas, Question) :-
    policy_definitions(NamedRules, Never, Definitions),
    maplist(definition_formula, Definitions, Formulas),
    policy_question(NamedRules, Question).

policy_definitions(NamedRules, Never, Definitions) :-
    findall(D, ( member(Name-Rule, NamedRules), definition(Name, Rule, D) ), RuleDefinitions),
    definition(never, Never, NeverDefinition),
    append(RuleDefinitions, [NeverDefinition], Definitions).

policy_question(NamedRules, never:bool and Allowed and not(Denied)) :-
    names(allow, NamedRules, Allow),
    names(deny, NamedRules, Deny),
    access_policy:any(Allow, Allowed),
    access_policy:any(Deny, Denied).

names(Effect, NamedRules, Names) :-
    findall(Name:bool, member(Name-rule(_, Effect, _, _, _, _), NamedRules), Names).

% Found is true if there is such a request, and Tidy if its path has to be a well-formed one.
policy_source(NamedRules, Never, Found, Tidy, _{prolog: Prolog, smtlib: SMTLIB}) :-
    policy_definitions(NamedRules, Never, Definitions),
    policy_question(NamedRules, Question),
    with_output_to(string(Prolog), write_policy(Definitions, Question, Tidy)),
    findall(S, policy_smtlib(NamedRules, Never, Found, Tidy, S), [SMTLIB]).

tidy_pattern("(/[a-z][a-z0-9]*(\\.[a-z]+)?)+").

write_policy(Definitions, Question, Tidy) :-
    write_start,
    write_sorts(access_policy),
    format("~n    % Each rule applies to a request if all of these hold.~n"),
    foldl(write_definition, Definitions, 1, N),
    (   Tidy == true
    ->  tidy_pattern(Pattern),
        format("~n    % Only to get an example that is easy to read: a path with small letters and digits.~n"),
        format("    z3_regex(~q, R~d),~n    z3_push(str_in_re(resource:string, R~d)),~n", [Pattern, N, N])
    ;   true
    ),
    format("~n    % Is there a request that should never happen, and that some rule allows and none denies?~n"),
    without_sorts(Question, Q),                            % which Z3 knows by now
    write_call("    ", z3_push(Q, '$VAR'('Status')), ",\n"),
    write("    (   Status == l_true
    ->  z3_eval([who:principal, action:action, resource:string, ip:bv(32)], true, [Who, Action, Path, IP]),
        findall(Byte, ( member(Shift, [24, 16, 8, 0]), Byte is (IP >> Shift) /\\ 255 ), Bytes),
        atomic_list_concat(Bytes, '.', Address),
        format(\"It can happen: ~q can ~w ~q from ~w~n\", [Who, Action, Path, Address])
    ;   Status == l_false
    ->  writeln(\"It cannot happen\")
    ;   writeln(\"Z3 could not decide\")
    ).
").

write_definition(define(Name, Patterns, Parts), N0, N) :-
    write_patterns(Patterns, N0, N),
    format("    z3_push(~q:bool <=> (~n", [Name]),             % <=> binds more tightly than and
    forall(nth1(I, Parts, Part),
           ( ( I =:= 1 -> write("            ") ; write("        and ") ), write_formula(Part, 749), nl )),
    format("    )),~n").

write_patterns([], N, N).
write_patterns([R-Pattern|Rest], N0, N) :-
    atom_concat('R', N0, V),
    R = '$VAR'(V),
    format("    z3_regex(~q, ~w),~n", [Pattern, V]),
    N1 is N0 + 1,
    write_patterns(Rest, N1, N).

policy_smtlib(NamedRules, Never, Found, Tidy, Text) :-
    policy_formulas(NamedRules, Never, Formulas, _),
    push_unchecked(Formulas),
    (   Tidy == true
    ->  access_policy:well_formed_path(Path),
        push_unchecked([Path])
    ;   true
    ),
    z3_smtlib2(Definitions),
    % As text, since z3_smtlib2/1 is for formulas that are consistent, and this may not be.
    findall(Name, member(Name-rule(_, allow, _, _, _, _), NamedRules), Allow),
    findall(Name, member(Name-rule(_, deny, _, _, _, _), NamedRules), Deny),
    smtlib_any(Allow, Allowed),
    smtlib_any(Deny, Denied),
    ( Found == true -> GetModel = "(get-model)\n" ; GetModel = "" ),
    format(string(Text), "~s~n(assert never)~n(assert ~w)~n(assert (not ~w))~n(check-sat)~n~s",
           [Definitions, Allowed, Denied, GetModel]).

smtlib_any([], false) :- !.
smtlib_any([Name], Name) :- !.
smtlib_any(Names, Any) :-
    atomic_list_concat(Names, ' ', Text),
    format(string(Any), "(or ~w)", [Text]).

%% ---------------------------------------- The laptop -------------------------------------------------

% Wishes are the formulas of the choices, with the most important first, and Kept those that can be granted.
laptop_source(Wishes, Kept, Goal-Objectives, _{prolog: Prolog, smtlib: SMTLIB}) :-
    with_output_to(string(Prolog), write_laptop(Wishes, Kept, Objectives)),
    findall(S, laptop_smtlib(Kept, Goal, S), [SMTLIB]).

write_laptop(Wishes, Kept, Objectives) :-
    findall(F, configurator:catalogue(F), Catalogue),
    findall(F, configurator:rule(F), Rules),
    write_start,
    write_sorts(configurator),
    format("~n    % The price, weight and power of each part.~n"),
    maplist(write_push, Catalogue),
    format("~n    % The rules that every laptop follows.~n"),
    maplist(write_push, Rules),
    (   Wishes == []
    ->  true
    ;   Wishes == Kept
    ->  format("~n    % Your choices.~n"),
        maplist(write_push, Wishes)
    ;   format("~n    % Your choices, the last one first. They conflict, so keep as many as possible.~n"),
        write("    Wishes = [\n"),
        write_items(Wishes),
        write("    ],
    z3_explain(Wishes, Conflict),
    format(\"No laptop can have all of these: ~q~n\", [Conflict]),
    z3_relax(Wishes, Kept),
    maplist(z3_push, Kept),
")
    ),
    format("~n    % The best laptop.~n"),
    write_call("    ", z3_optimize(Objectives, '$VAR'('Model')), ",\n"),
    write("    forall(member(Constant = Value, Model.constants), format(\"~w = ~w~n\", [Constant, Value])).\n").

write_push(Formula) :- write_call("    ", z3_push(Formula), ",\n").

write_items([F]) :- !, write_call("        ", F, "\n").
write_items([F|Fs]) :- write_call("        ", F, ",\n"), write_items(Fs).

% This starts from a new solver, as the names of some constants change. Z3 can have a constant memory and a field memory, but
% in SMT-LIB2 text, memory alone would be ambiguous.
laptop_smtlib(Kept, Goal, Text) :-
    z3_reset,
    configurator:declare_sorts,
    findall(F, ( configurator:catalogue(F) ; configurator:rule(F) ; member(F, Kept) ), Fs0),
    maplist(rename_constants, Fs0, Fs),
    push_unchecked(Fs),
    z3_smtlib2(Formulas),
    smtlib_goal(Goal, Objectives),
    format(string(Text), "~s~n~s(check-sat)~n(get-model)~n", [Formulas, Objectives]).

rename_constants(laptop, the_laptop) :- !.
rename_constants(memory, the_memory) :- !.
rename_constants(Term0:Sort, Term:Sort) :- !, rename_constants(Term0, Term).
rename_constants(Term0, Term) :- compound(Term0), !, mapargs(rename_constants, Term0, Term).
rename_constants(Term, Term).

% The objectives of goal/2 in worker.pl. z3_smtlib2/1 has only the formulas.
smtlib_goal("cheapest", "(minimize price)\n(minimize weight)\n").
smtlib_goal("lightest", "(minimize weight)\n(minimize price)\n").
smtlib_goal("battery",  "(minimize watts)\n(minimize price)\n").
smtlib_goal("equipped", "(assert-soft (= (screen the_laptop) oled) :weight 3)
(assert-soft (= the_memory 64) :weight 2)
(assert-soft ((_ is discrete) (graphics the_laptop)) :weight 2)
(assert-soft modem :weight 1)
(minimize price)\n").

%% ---------------------------------------- The puzzle -------------------------------------------------

% The solver has the formulas of the puzzle.
puzzle_source(Numbers, _{prolog: Prolog, smtlib: SMTLIB}) :-
    with_output_to(string(Prolog), write_puzzle(Numbers)),
    z3_smtlib2(Formulas),
    format(string(SMTLIB), "~s~n(check-sat)~n(get-model)~n", [Formulas]).

write_puzzle(Numbers) :-
    einstein:people(People),
    einstein:rules(Rules),
    einstein:clues(Clues),
    write_start,
    write_call("    ", z3_declare_enum(person, People), ",\n"),
    forall(einstein:attribute(Sort, _, Values), write_call("    ", z3_declare_enum(Sort, Values), ",\n")),
    format("~n    % Everything has a different owner, and everyone has a different house, from 1 to 5.~n"),
    maplist(write_expanded, Rules),
    (   Numbers == []
    ->  true
    ;   format("~n    % The clues.~n"),
        forall(( member(I, Numbers), nth0(I, Clues, Clue) ), write_expanded(Clue))
    ),
    findall(Term, ( member(P, People), Term = house(P) ), Houses),
    findall(Term, ( einstein:attribute(_, F, Values), member(V, Values), Owner =.. [F, V], Term = house(Owner) ), Others),
    append(Houses, Others, Terms),
    format("~n    % A solution: the house of each person and thing.~n"),
    write_call("    ", '$VAR'('Terms') = Terms, ",\n"),
    write("    z3_eval(Terms, true, Houses),
    forall(between(1, 5, H),
           ( findall(Name, ( nth1(I, Houses, H), nth1(I, Terms, house(T)), ( T =.. [_, Name] -> true ; Name = T ) ), Names),
             format(\"house ~w: ~w~n\", [H, Names]) )),
    findall(Term = House, ( nth1(I, Terms, Term), nth1(I, Houses, House) ), [Equation|Equations]),
    foldl([E, All0, All0 and E]>>true, Equations, Equation, Solution),
    (   z3_is_implied(Solution)
    ->  writeln(\"This is the only solution\")
    ;   writeln(\"There are other solutions\")
    ).
").

write_expanded(Abbreviation) :- einstein:expand(Abbreviation, Formula), write_push(Formula).

%% ---------------------------------------- The sudoku -------------------------------------------------

% The solver has the rules. The clues are added as text, since they may have no solution.
sudoku_program(Rows, Clues, _{prolog: Prolog, smtlib: SMTLIB}) :-
    with_output_to(string(Prolog), write_sudoku(Rows)),
    z3_smtlib2(Rules),
    with_output_to(string(Asserts), forall(member(Cell = Value, Clues), format("(assert (= ~w ~w))~n", [Cell, Value]))),
    format(string(SMTLIB), "~s~n~s(check-sat)~n", [Rules, Asserts]).

write_sudoku(Rows) :-
    write_start,
    atomic_list_concat(Rows, '",\n              "', Text),
    format("    Puzzle = [\"~w\"],~n", [Text]),
    write("    z3_declare_enum(digit, [d1, d2, d3, d4, d5, d6, d7, d8, d9]),

    % Each clue is an equation, such as c19 = d2 for a 2 in row 1, column 9.
    findall(Cell:digit = Value,
            ( nth1(R, Puzzle, Row), sub_atom(Row, C0, 1, _, Digit), Digit \\== '.',
              C is C0 + 1, cell(R, C, Cell), atom_concat(d, Digit, Value) ),
            Clues),

    % The nine cells of each row, column and box are different.
    findall(Rule, ( group(Cells), Rule =.. [distinct|Cells] ), Rules),
    AllRules =.. [and|Rules],

    (   maplist(z3_push, Clues),
        z3_push(AllRules)
    ->  findall(Cell, ( between(1, 9, R), between(1, 9, C), cell(R, C, Cell) ), Cells),
        z3_eval(Cells, true, Solution),
        print_rows(Solution),
        maplist([Cell, Value, Cell <> Value]>>true, Cells, Solution, Differences),
        Another =.. [or|Differences],
        (   z3_is_consistent(Another)
        ->  writeln(\"There are other solutions\")
        ;   writeln(\"This is the only solution\")
        )
    ;   z3_push(AllRules),
        z3_explain(Clues, Conflict),
        format(\"No solution can have all of these: ~w~n\", [Conflict])
    ).

cell(R, C, Cell) :- atomic_list_concat([c, R, C], Cell).

group(Cells) :-
    between(1, 9, R),
    findall(Cell:digit, ( between(1, 9, C), cell(R, C, Cell) ), Cells).
group(Cells) :-
    between(1, 9, C),
    findall(Cell:digit, ( between(1, 9, R), cell(R, C, Cell) ), Cells).
group(Cells) :-
    member(R0, [0, 3, 6]), member(C0, [0, 3, 6]),
    findall(Cell:digit, ( between(1, 3, I), between(1, 3, J), R is R0 + I, C is C0 + J, cell(R, C, Cell) ), Cells).

print_rows([]).
print_rows(Values) :-
    length(Row, 9),
    append(Row, Rest, Values),
    forall(member(Value, Row), ( atom_concat(d, Digit, Value), format(\"~w \", [Digit]) )),
    nl,
    print_rows(Rest).
").

%% ---------------------------------------- Writing Prolog ---------------------------------------------

write_start :-
    write("% Save this in the directory of the library as question.pl,
% and run: swipl question.pl
:- use_module(z3).
:- use_module(z3_regex).
:- initialization(main, main).

main :-
").

% The goals of declare_sorts/0 in an example.
write_sorts(Module) :-
    clause(Module:declare_sorts, Body),
    forall(body_goal(Body, Goal), write_call("    ", Goal, ",\n")).

body_goal((A, B), Goal) :- !, ( body_goal(A, Goal) ; body_goal(B, Goal) ).
body_goal(_:Goal0, Goal) :- !, body_goal(Goal0, Goal).
body_goal(Goal, Goal).

% On several lines if it is long, which can break at any space, as there are no strings in these terms.
write_call(Indent, Term, End) :-
    with_output_to(string(Text), write_formula(Term, 999)),
    split_string(Text, " ", "", [Word|Words]),
    string_length(Indent, Column0),
    string_length(Word, Length),
    Column is Column0 + Length,
    format("~s~s", [Indent, Word]),
    foldl(write_word(Indent), Words, Column, _),
    write(End).

write_word(Indent, Word, Column0, Column) :-
    string_length(Word, Length),
    Column1 is Column0 + 1 + Length,
    (   Column1 =< 96
    ->  format(" ~s", [Word]),
        Column = Column1
    ;   format("~n~s    ~s", [Indent, Word]),
        string_length(Indent, L),
        Column is L + 4 + Length
    ).

write_formula(Term0, Priority) :-
    to_the_right(Term0, Term),
    write_spaced(Term, Priority).

% As write_term/2, with spaces around the operators, other than the colon before a sort.
write_spaced(Term, Priority) :-
    compound(Term),
    Term =.. [Op, A, B],
    Op \== (:),
    current_op(P, Type, web_program:Op),
    memberchk(Type-Left-Right, [xfx-1-1, xfy-1-0, yfx-0-1]), !,
    PA is P - Left,
    PB is P - Right,
    (   P > Priority -> write("(") ; true ),
    write_spaced(A, PA),
    format(" ~w ", [Op]),
    write_spaced(B, PB),
    (   P > Priority -> write(")") ; true ).
write_spaced(Term, _) :-
    is_list(Term), Term \== [], !,
    write("["),
    write_arguments(Term),
    write("]").
write_spaced(Term, _) :-
    compound(Term),
    Term =.. [Name|Arguments],
    \+ memberchk(Name, [:, '$VAR']), !,
    format("~q(", [Name]),
    write_arguments(Arguments),
    write(")").
write_spaced(Term, Priority) :-
    write_term(Term, [module(web_program), quoted(true), numbervars(true), spacing(next_argument), priority(Priority)]).

write_arguments([A]) :- !, write_spaced(A, 999).
write_arguments([A|As]) :- write_spaced(A, 999), write(", "), write_arguments(As).

% (a or b) or c as a or (b or c), which needs no parentheses, and the same for and.
to_the_right(Term, Term) :- \+ compound(Term), !.
to_the_right((A or B) or C, Term) :- !, to_the_right(A or (B or C), Term).
to_the_right((A and B) and C, Term) :- !, to_the_right(A and (B and C), Term).
to_the_right(Term0, Term) :- mapargs(to_the_right, Term0, Term).

without_sorts(Name:bool, Name) :- !.
without_sorts(Term, Term) :- \+ compound(Term), !.
without_sorts(Term0, Term) :- mapargs(without_sorts, Term0, Term).
