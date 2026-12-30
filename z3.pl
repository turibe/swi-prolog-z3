%%% -*- Mode: Prolog; Module: z3; -*-.

% The user-visible functions rely on an implicit solver, pushed and popped automatically, and a backtrackable type map:

:- module(z3, [
              solver_scopes/1,         % -Scopes  Number of solver scopes at the current depth, from 0
              z3_check/1,              % ?Status  Status of the global solver: l_true, l_false or l_undef
              z3_check_and_print/1,    % ?Status  The same, printing a model if possible
              z3_set_timeout/1,        % +Milliseconds  Limit each check of the global solver (0: no limit)
              z3_reason_unknown/1,     % -Reason  Why the last check returned l_undef
              z3_unsat_core/2,         % +Formulas, -Core  A subset of Formulas inconsistent with the solver
              z3_minimal_core/2,       % +Formulas, -Core  The same, minimal (using QuickXplain)
              z3_explain/2,            % +Formulas, -Core  A minimal subset of Formulas that is inconsistent
              z3_explain/3,            % +Formulas, -Core, ?Minimal  The same; Minimal is yes, or unknown
              z3_relax/2,              % +Formulas, -Kept  A maximal subset of Formulas that is consistent
              z3_optimize/2,           % +Objectives, -Model  An optimal model of the formulas pushed so far
              z3_declarations/1,       % -Declarations  Declarations so far, or those of the previous query (reset on a new push)
              z3_declare_enum/2,       % +EnumName, +EnumValues  Declares an enumeration sort. Not backtrackable.
              z3_declare_datatype/2,   % +Name, +Constructors  Declares an algebraic datatype. Not backtrackable.
              z3_declare_datatypes/1,  % +[Name-Constructors, ...]  The same, for mutually recursive datatypes
              z3_datatypes/1,          % -Datatypes  The datatypes declared, enumerations included
              z3_enum_declarations/1,  % -Declarations  The enumeration sorts declared so far
              z3_eval/2,               % +Expression, -Result  Evaluates Expression in a model, if the solver is sat
              z3_eval/3,               % +Expression, +Completion, -Result  The same, with a completion flag
              z3_formula_status/2,     % +Formula, ?Status  Status Formula would have if pushed. Pushes nothing.
              z3_is_consistent/1,      % +Formula  Formula is consistent with the formulas pushed. Fails if l_undef.
              z3_is_consistent/2,      % +Formula, ?Answer  The same, with Answer yes, no or unknown
              z3_is_implied/1,         % +Formula  Formula follows from the formulas pushed. Fails if l_undef.
              z3_is_implied/2,         % +Formula, ?Answer  The same, with Answer yes, no or unknown
              z3_label/1,              % +Vars  Binds Vars to values from models, a new solution on backtracking
              z3_model/1,              % -Model  A model of the formulas pushed. Fails if status is l_false.
              z3_model_assocs/1,       % -Model  The same, with assoc maps (less readable)
              z3_push/1,               % +Formula  Pushes Formula; fails if l_false or ill-typed
              z3_push/2,               % +Formula, ?Status  Pushes Formula, giving the status (also l_type_error)
              z3_push_and_print/1,     % +Formula  Pushes and prints a model; fails unless l_true
              z3_push_and_print/2,     % +Formula, ?Status  Pushes and prints a model
              z3_reset/0,              % Resets everything: a new handle, no declarations or enums
              z3_smtlib2/1,            % -String  The formulas pushed so far, as SMT-LIB2
              z3_smtlib2_formulas/2,   % +String, -Formulas  An SMT-LIB2 script's assertions, typed for z3_push
              z3_push_smtlib2/1,       % +String  Pushes an SMT-LIB2 script's assertions
              free_globals/0,          % Frees the global handle

              op(750, xfy, and), % =, >, etc. are 700
              op(751, xfy, or),
              op(740, xfy, <>),  % different-than
              op(739, xfy, <=>), % iff
              op(299, xfy, :)
              % {}/1, % clashes with other CLP libraries
              ]).

/** <module> Z3 high-level integration (backtrackable version)

This module builds on the basic functionality of z3_swi_foreign.pl to provide:

- Typechecking and declaring Z3 variables and functions.
- Attributed variables.
- Pushing and popping assertions on the solver as we assert and backtrack.
- Models, consistency and implication checks, and evaluation.
- Unsat cores, minimal explanations and relaxations of conflicting formulas.
- Optimization, and timeouts.

For incrementality, this module maintains a global_handle, where the push and pops happen.
So even though it is a single Z3 C object, kept in a non-backtrackable Prolog variable, it is meant to work as a backtrackable one.

type_inference_global_backtrackable does keep a --- backtrackable --- type map.

@author Tomas Uribe
@license MIT
*/

:- use_module(type_inference_global_backtrackable, [
                  initialize_map/0 as initialize_type_inference_map,
                  assert_type/3,
                  assert_formula_list_types/1,
                  get_map/1 as get_type_inference_map,
                  set_map/1 as set_type_inference_map,
                  get_map_list/1 as get_type_inference_map_list
              ]).

:- use_module(type_inference, [
                  algebraic_value/1,
                  mappable_symbol/1,
                  parameters/2,
                  reserved_function/1,
                  quantifier/3,
                  typecheck_term/5
              ]).

:- use_module(z3_utils, [
                  ground_version/3,
                  remove_type_annotations/2,
                  remove_compound_annotations/2,
                  reset_var_counts/0,
                  reserve_var_names/1,
                  valid_status_list/1,
                  z3_declare/3,            % +Handle, +Formula,+Type    Declares Formula to have Type.
                  z3_declare_types_for_symbols/3,
                  has_type/2,
                  z3_enum_declarations_assoc/2,
                  z3_datatype_declarations_assoc/2,
                  add_datatype_declarations/3,
                  check_constant_names/1,
                  uses_sort/2,
                  z3_expand_term/2
                  ]
             ).
:- use_module(quickexplain, [qexplain/3, qrelax/3]).  % for z3_explain/2 and z3_relax/2

:- use_module(utils, [repeat_string/3,
                      pair_list_to_assoc/2
                     ]).

:- use_module(library(assoc)).
:- use_module(library(occurs), [sub_term/2]).
:- use_module(library(ordsets)).
:- use_module(library(pairs)).
:- use_module(library(ugraphs), [vertices_edges_to_ugraph/3, reachable/3]).
:- use_module(library(debug)).   % debug/3, for the z3(handle) topic

:- reexport(z3_regex).           % z3_regex/2, which writes regular expressions in the usual notation

:- use_module(z3_swi_foreign, [
                  z3_assert/2,
                  z3_declarations/2,
                  z3_declarations_string/2,
                  z3_declare_enum/3,
                  z3_declare_datatypes/2,
                  z3_datatypes/2,
                  z3_declare_function/3,
                  z3_enum_declarations/2,
                  z3_enums_string/2,
                  z3_free_handle/1,
                  z3_free_model/2,
                  z3_get_model/2,
                  z3_model_eval/5,
                  z3_model_lists/2,
                  z3_model_assocs/2,
                  z3_new_handle/1,
                  z3_reset_declarations/1,
                  z3_check/2,
                  z3_check_and_print/2,
                  z3_set_timeout/2,
                  z3_reason_unknown/2,
                  z3_check_assumptions/3,
                  z3_get_unsat_core/2,
                  z3_optimize/5,
                  z3_solver_pop/3,
                  z3_solver_push/2,
                  z3_solver_scopes/2,
                  z3_solver_smtlib2/2,
                  z3_parse_smtlib2/4
              ]).

:- initialization(new_global_handle(_)).

free_handle :-
    (nb_current(global_handle, H) ->
         (
             debug(z3(handle), "Freeing old z3.pl handle", []),
             z3_free_handle(H)
         )
    ;
    true),
    nb_delete(global_handle).


%! z3_reset
%  Resets the entire Z3 context. All declarations, including enums, are cleared.
%  Old models and solvers are invalidated.
%  Raises a permission_error inside findall_in_new_solver/4, which has its own handle to free.
z3_reset :-
    (   nb_current(z3_in_new_solver, true)
    ->  permission_error(reset, z3_solver, findall_in_new_solver)
    ;   true
    ),
    %% assertion(b_getval(solver_depth, 0)), %% test cleanup violates this
    free_handle,
    assertion(\+ get_global_handle(_)),
    new_global_handle(_).

%! free_globals
%  Frees all the implicit global variables, including the Z3 context.
free_globals :-
    free_handle,
    true.
    

%% To automatically pop the Z3 server when backtracking:
%% solver_depth is a backtrackable variable, with the depth level.
%% Before an assert, we check that variable, and pop the solver as many times as needed to match it.

%% indent according to solver pushes:
report(K, T) :- indent(T, R),
                print_message(K, z3_message(R)).

report(K, F, Vars) :- swritef(String, F, Vars),
                      report(K, String).

indent(Message, R) :- assert_depth(N),
                      repeat_string("----", N, S),
                      atomics_to_string([S,Message], R).

%  Resets all declarations and solver, including enums:
reset_globals :-
    new_global_handle(_),
    reset_var_counts,
    initialize_type_inference_map.

%! z3_declare_enum(+EnumName,+ValueList)
%  Declares the given enum type, as ranging over the given list of values. This is not undone by
%  backtracking; z3_reset/0 clears it. Declaring it again with the same values, in any order, does
%  nothing, so code that declares its enums can run more than once; with other values, it raises a
%  `permission_error`. So does a value that is a built-in constant such as `true`, a value of another
%  enumeration, a constant in the formulas pushed so far, or given twice, and an EnumName that those formulas
%  use as an uninterpreted sort.
z3_declare_enum(N,V) :- check_constant_names(V),
                        get_global_handle(H),
                        clear_undone_declarations(H),
                        check_sort_unused(H, N),
                        z3_declare_enum(H,N,V),
                        add_datatype_functions_to_type_map(H).

%! z3_declare_datatype(+Name, +Constructors) is det.
%  Declares the algebraic datatype Name, with Constructors: each an atom, or a term C(Field:Sort, ...),
%  where a Sort can be Name itself, for a recursive datatype. For each constructor C, this declares C,
%  the recognizer is_C/1, and an accessor Field/1 for each field. For example:
%
%      z3_declare_datatype(list, [nil, cons(head:int, tail:list)])
%
%  makes `cons(1, nil)` a list, `head(L)` and `tail(L)` its parts, and `is_cons(L)` true for a non-empty
%  list. Like z3_declare_enum/2, this is not undone by backtracking, and z3_reset/0 clears it. See
%  z3_declare_datatypes/1 for datatypes that refer to each other.
z3_declare_datatype(Name, Constructors) :-
    z3_declare_datatypes([Name-Constructors]).

%! z3_declare_datatypes(+Datatypes) is det.
%  Declares the datatypes in Datatypes, a list of Name-Constructors, together, so that they can refer
%  to each other (see z3_declare_datatype/2 and z3_declare_datatypes/2 in z3_swi_foreign). Raises
%  `permission_error(declare, ...)` for a constructor, recognizer or field name that is a built-in
%  name, such as `select` or `algebraic`, or already declared, and for a datatype whose name is used as an
%  uninterpreted sort, by the formulas pushed so far or by another datatype.
z3_declare_datatypes(Datatypes) :-
    must_be(list, Datatypes),
    check_datatype_names(Datatypes),
    (get_global_handle(H) -> true ; new_global_handle(H)),
    clear_undone_declarations(H),
    forall(member(Name-_, Datatypes), check_sort_unused(H, Name)),
    z3_declare_datatypes(H, Datatypes),
    add_datatype_functions_to_type_map(H).

% Raises an error if a symbol declared so far has the uninterpreted sort Name: if Name became a datatype, that sort
% would still be another one, although it is written the same.
check_sort_unused(H, Name) :-
    (   atom(Name),
        z3_datatypes(H, Datatypes),
        \+ memberchk(datatype(Name, _), Datatypes),
        get_type_inference_map(Map),
        assoc_to_values(Map, Types),
        sub_term(S, Types),
        S == Name
    ->  permission_error(declare, datatype, Name)
    ;   true
    ).

% With no formulas pushed, any constants and functions still declared are from formulas undone by backtracking.
% This clears them, and their types, so that their names can be used for something else.
clear_undone_declarations(H) :-
    (   b_getval(solver_depth, 0)
    ->  z3_reset_declarations(H),                     % does not clear datatypes
        z3_datatype_declarations_assoc(H, Map),       % enumeration values and datatype functions
        set_type_inference_map(Map)
    ;   true
    ).

% Raises an error if one of the constructors, recognizers or fields of Datatypes (a list of Name-Constructors)
% has a built-in name. A constructor without fields is a constant: like an enumeration's value, it can have the
% name of a built-in function.
check_datatype_names(Datatypes) :-
    forall(( member(_-Cs, Datatypes), is_list(Cs), member(C, Cs) ),
           (   check_constant_names([C]),
               forall(datatype_function_name(C, Name), check_function_name(Name))
           )).

check_function_name(Name) :-
    (   reserved_function(Name)
    ->  permission_error(declare, function, Name)
    ;   true
    ).

% The names of the functions a constructor declares: its own, if it has fields, its recognizer's, and its fields'.
datatype_function_name(C, Name) :-
    callable(C),
    functor(C, CName, _),
    (   compound(C), Name = CName
    ;   atom_concat(is_, CName, Name)
    ;   compound(C), arg(_, C, Field), nonvar(Field), Field = Name:_, atom(Name)
    ).

% Adds the functions of the datatypes (and enumerations) of H to the current type map, which
% otherwise only gets them at the first push of a query.
add_datatype_functions_to_type_map(H) :-
    get_type_inference_map(Map0),
    add_datatype_declarations(H, Map0, Map),
    set_type_inference_map(Map).

%! z3_datatypes(-Datatypes) is det.
%  Datatypes is the datatypes declared so far, enumeration sorts included, as
%  `datatype(Name, Constructors)`.
z3_datatypes(Datatypes) :-
    get_global_handle(H),
    z3_datatypes(H, Datatypes).

%! z3_enum_declarations(-DeclList) is det.
%  DeclList is the current enumeration sorts, with their values.
z3_enum_declarations(D) :- get_global_handle(H),
                           z3_enum_declarations(H, D).

%! z3_declarations(-DeclList) is det.
%  DeclList is the current declarations of constants and functions, as `(Name/Arity):Sort` terms, with each
%  Sort written as in formulas, such as `int`; for a function, it is the sort of its result.
z3_declarations(D) :- get_global_handle(H),
                      z3_declarations(H, D).

%%%%%%%%%%%%%%%%%%%%% Attribute variables %%%%%%%%%%%%%%%%%%%%%%%

attribute_goals(V) :- get_attr(V, z3, Attr),
                      z3_push(==(V, Attr), R),
                      \+ R = l_false.

%% Worth keeping an inverse map of "fake Z3 constants" to Prolog vars? Might need it for eval...
% z3_push/1 fails if the equality is inconsistent, and also if it is ill-typed: it is then not pushed, so
% succeeding would lose the variable's constraints.
attr_unify_hook(Attr, Var) :- get_attr(Var, z3, Other), !,
                              debug(z3(unify), "Unifying two Z3 variables, ~w and ~w", [Attr, Other]),
                              z3_push(==(Attr, Other)).
attr_unify_hook(Attr, Var) :- var(Var), !,
                              put_attr(Var, z3, Attr).    % Var has attributes, but of other modules
attr_unify_hook(Attr, Formula) :-
    %% report(informational, status("Hook got", Attr, Formula)),
    z3_push(==(Attr, Formula)).

%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%

%% should only be called at the top-most level.
%% Making and freeing handles is traced under the debug topic z3(handle), off by default:
%% ?- debug(z3(handle)).  shows it.

new_global_handle(Handle) :-
    debug(z3(handle), "Making new z3.pl handle", []),
    free_handle,
    z3_new_handle(Handle),
    (nb_current(z3_timeout, Ms) -> z3_set_timeout(Handle, Ms) ; true), % kept across z3_reset
    nb_setval(global_handle, Handle),
    nb_setval(solver_depth, 0),
    debug(z3(handle), "Made new z3.pl handle", []).

get_global_handle(Handle) :- nb_current(global_handle, Handle).

%% get_or_make_global_handle(H) :-
    

assert_depth(N) :- b_getval(solver_depth, N).

z3_declare(A,B) :-
    get_global_handle(H),
    z3_declare(H,A,B).

z3_declare(A) :-
    get_global_handle(H),
    z3_declare(H,A).

%% we should only use push_solver to get the solver.
%% and it should always be called before an assert, if we want it to be retractable.
%% So, hide push_solver, expose asserts.

push_solver(S) :- get_global_handle(S),
                  resolve_solver_depth(X),
                  New is X + 1,
                  b_setval(solver_depth, New), %% backtrackable assignment
                  z3_solver_push(S, _D).


raw_solver_scopes(N) :- get_global_handle(S), z3_solver_scopes(S, N).

%% Pops the Z3 solver to match the PL solver_depth:
resolve_solver_depth(X) :- b_getval(solver_depth, X),
                           raw_solver_scopes(N),
                           resolve_solver_depth(X, N).


resolve_solver_depth(X, Scopes) :- X >= Scopes,
                                   % report(informational, status("scopes OK", Scopes, X)),
                                   !.
resolve_solver_depth(X, Scopes) :- X < Scopes,
                                   % report(informational, status("need to pop", Scopes, X)),
                                   Numpops is Scopes - X,
                                   popn(Numpops).

popn(Numpops) :- get_global_handle(S),
                 (  z3_solver_pop(S, Numpops, _)
                 -> true
                 ; report(error, "error popping Z3 solver\n")
                 ).

% findall/3, which undoes the pushes of Goal, and their types. Pops Z3's solver to match at once, not at
% the next push, also if Goal raises an error.
findall_undone(Template, Goal, Results) :-
    call_cleanup(findall(Template, Goal, Found), resolve_solver_depth(_)),
    Results = Found.

% findall_in_new_solver(+Milliseconds, ?Template, :Goal, -Results): findall/3, with a new handle as the global
% one while Goal runs, limited to Milliseconds for each check. What Goal pushes and declares, enumerations
% included, is gone afterwards, and does not mix with what was there before. Goal cannot call z3_reset/0.
% For stateful_repl.pl.
:- meta_predicate findall_in_new_solver(+, ?, 0, -).

findall_in_new_solver(Ms, Template, Goal, Results) :-
    empty_assoc(Empty),
    ( get_global_handle(H) -> Old = handle(H) ; Old = none ),
    setup_call_cleanup(( z3_new_handle(New), nb_setval(global_handle, New) ),
                       findall(Template,
                               ( z3_set_timeout(New, Ms),
                                 b_setval(z3_in_new_solver, true),  % these three are undone by findall/3
                                 b_setval(solver_depth, 0),
                                 set_type_inference_map(Empty),
                                 Goal ),
                               Found),
                       ( restore_global_handle(Old), z3_free_handle(New) )),
    Results = Found.

restore_global_handle(handle(H)) :- nb_setval(global_handle, H).
restore_global_handle(none) :- nb_delete(global_handle).

%% user-visible:

%! solver_scopes(-N)
%  Number of scopes for the solver at current backtracking point
solver_scopes(N) :- resolve_solver_depth(_), raw_solver_scopes(N).

% should not be used directly. Types in Formula could clash with previously defined types,
% so should use z3_push. Also the matter of push and pop.
internal_assert_and_check(Solver, Formula, Status) :-
    z3_assert(Solver, Formula),
    z3_check(Solver, Status).

%! z3_set_timeout(+Milliseconds) is det.
%  Limits each check of the global solver to Milliseconds; a check that runs out has status `l_undef`,
%  with reason `timeout` or `canceled` (see z3_reason_unknown/1). 0 removes the limit. The limit is kept when
%  z3_reset/0 makes a new handle. To limit one call instead, call_with_time_limit/2 also works.
z3_set_timeout(Ms) :-
    (get_global_handle(H) -> true ; new_global_handle(H)),
    z3_set_timeout(H, Ms),
    nb_setval(z3_timeout, Ms).

%! z3_reason_unknown(-Reason) is det.
%  Reason is why the last check of the global solver had status `l_undef`, such as `timeout`.
z3_reason_unknown(Reason) :-
    get_global_handle(H),
    z3_reason_unknown(H, Reason).

%! z3_optimize(+Objectives, -Model) is semidet.
%  Model is an optimal model of the formulas pushed so far, for Objectives: a list, in priority
%  order, of `minimize(T)`, `maximize(T)`, `soft(F)` and `soft(F, Weight)` (see z3_optimize/5 in
%  z3_swi_foreign). Model is like z3_model/1's, with an extra key, `objectives`, pairing each
%  objective with its value: `[maximize(2*x+y) = 20]`. Values can contain `oo` (infinity) and
%  `epsilon` (an infinitesimal) for optima that are infinite or not attained. Fails if the formulas
%  are inconsistent, or Z3 cannot decide (status `l_undef`, for example after a timeout). The
%  solver is left as it was.
z3_optimize(Objectives, Model) :-
    must_be(list, Objectives),
    % This undoes the push that typechecks and declares the objectives. Only ground results come out,
    % and they are paired with the Objectives themselves, which may contain variables.
    findall_undone(M-Values, optimal_model(Objectives, M, Values), Found),
    Found = [Model0-Values],
    maplist([O, V, O = V]>>true, Objectives, Values, Pairs),
    Model = Model0.put(objectives, Pairs).

optimal_model(Objectives0, Model, Values) :-
    z3_expand_term(Objectives0, Objectives),
    maplist(objective_formula, Objectives, Formulas),
    Conjunction =.. [and, true | Formulas],
    push_formula(Conjunction, types_only, l_true),  % types and declares the objectives' symbols
    ground_version(Objectives, Grounded, _),
    maplist(typed_objective, Grounded, Typed),
    remove_type_annotations(Typed, Plain),
    get_global_handle(H),
    z3_optimize(H, Plain, l_true, Values, M),
    z3_swi_foreign:z3_model_lists(H, M, Model),
    z3_free_model(H, M).

% Writes the bit-vector numerals of an objective, whose symbols have been typed, with int2bv/2.
typed_objective(O, Typed) :-
    O =.. [F, T | Weight],
    typed_numerals(T, T1),
    Typed =.. [F, T1 | Weight].

% Term1 is Term with its bit-vector numerals written with int2bv/2, given the types of the formulas pushed
% so far, or Term itself if it is ill-typed: Z3 may still accept it.
typed_numerals(Term, Term1) :-
    get_type_inference_map(Map),
    (   typecheck_term(Term, _, Map, Term0, _)
    ->  Term1 = Term0
    ;   Term1 = Term
    ).

% A tautology that mentions an objective's expression, so typechecking gives its symbols types.
objective_formula(minimize(T), T = T) :- !.
objective_formula(maximize(T), T = T) :- !.
objective_formula(soft(F), or(F, not(F))) :- !.
objective_formula(soft(F, _Weight), or(F, not(F))) :- !.
objective_formula(O, _) :- domain_error(z3_objective, O).

%! z3_unsat_core(+Formulas, -Core) is semidet.
%  Core is a subset of Formulas, in their order, that is inconsistent with the formulas pushed so far.
%  Fails if Formulas are consistent with them, or if Z3 cannot decide (status `l_undef`). The solver
%  is left as it was. Z3 keeps cores small, but they need not be minimal; see z3_minimal_core/2.
%  If the pushed formulas are inconsistent by themselves, Core is `[]`.
%  Each formula F is asserted as `implies(Label, F)`, for a fresh Boolean Label, and the check is
%  made under the Labels as assumptions (z3_check_assumptions/3).
z3_unsat_core(Formulas, Core) :-
    must_be(list, Formulas),
    length(Formulas, N),
    numlist_labels(N, Labels),
    % Only the ground labels come out, so Formulas are not copied.
    findall_undone(CoreLabels, core_labels(Formulas, Labels, CoreLabels), Found),
    Found = [CoreLabels],
    labelled_subset(Labels, Formulas, CoreLabels, Core).

%! z3_minimal_core(+Formulas, -Core) is semidet.
%  Like z3_unsat_core/2, but Core is minimal: removing any formula from it makes it consistent with
%  the formulas pushed so far. The unsat core is a fast first cut, which z3_explain/2 then minimizes.
%  With quantifiers, z3_explain/2's consistency checks of subsets may each take until the timeout, and
%  Core may then not be minimal: see z3_explain/3.
z3_minimal_core(Formulas, Core) :-
    z3_unsat_core(Formulas, Core0),
    (   Core0 == []
    ->  Core = []                                % the pushed formulas are inconsistent by themselves
    ;   typed_quickxplain(explain, Formulas, Core0, Core, _)
    ).

%! z3_explain(+Formulas, -Core) is semidet.
%  Core is a minimal subset of Formulas, in their order, that is inconsistent with the formulas pushed
%  so far: removing any formula from Core makes it consistent. Fails if Formulas are consistent with
%  them (or Z3 cannot decide). Uses QuickXplain (quickexplain.pl) with z3_push, but first types all of
%  Formulas together: pushed one at a time, a formula can get other types than with the rest (in
%  f(a) = f(b), a and f have no numeric type yet, so a = 1 alone is then a type error), and
%  qexplain(z3_push, ...) would take that type error for a conflict. If the formulas pushed so far are
%  inconsistent by themselves, Core is []. Raises a type_error if Formulas are not well typed together.
%  The solver is left as it was.
%
%  If Z3 cannot decide whether some subset is consistent, as after a timeout or with quantifiers, the
%  subset is taken to be consistent. Core is still inconsistent, but it may then have formulas that are
%  not needed. z3_explain/3 tells whether that can be so.
z3_explain(Formulas, Core) :-
    typed_quickxplain(explain, Formulas, Formulas, Core, _).

%! z3_explain(+Formulas, -Core, ?Minimal) is semidet.
%  Like z3_explain/2, but Minimal is `yes` if Core is known to be minimal, and `unknown` if not, because
%  Z3 could not decide some check. In that case, this first checks Core again, without each formula in
%  turn. If Minimal is given, fails unless it is that one: z3_explain(Formulas, Core, yes) gives only
%  cores known to be minimal.
z3_explain(Formulas, Core, Minimal) :-
    must_be((var; oneof([yes, unknown])), Minimal),
    typed_quickxplain(explain_minimal, Formulas, Formulas, Core, Known),
    Minimal = Known.

%! z3_relax(+Formulas, -Kept) is det.
%  Kept is a maximal subset of Formulas, in their order, that is consistent with the formulas pushed so
%  far: adding any other formula of Formulas makes it inconsistent. When formulas conflict, earlier
%  ones are preferred, so list the most important first. Kept is Formulas if they are consistent.
%  Like z3_explain/2, it types all of Formulas together first, and raises a type_error if they are not
%  well typed together. Kept is [] if the formulas pushed so far are inconsistent by themselves. The
%  solver is left as it was.
%
%  If Z3 cannot decide whether some subset is consistent, the subset is taken to be consistent, so Kept is
%  then only not known to be inconsistent.
z3_relax(Formulas, Kept) :-
    typed_quickxplain(relax, Formulas, Formulas, Kept, _).

% Runs QuickXplain on Formulas, with all of AllFormulas typed together first. AllFormulas has Formulas, and can
% have others that give their symbols types. Mode is explain, relax, or explain_minimal, which
% also gives Minimal: yes, or unknown if undecided checks may have left formulas that are not needed. QuickXplain runs on
% numbered formulas inside findall_undone/3, which undoes the pushes; only the numbers come out, so
% Formulas, which may contain Prolog variables, are not copied.
typed_quickxplain(Mode, AllFormulas, Formulas, Result, Minimal) :-
    must_be(list, Formulas),
    length(Formulas, N),
    numlist(0, N, [0|Is]),                           % numlist(1, 0, _) fails, so start from 0
    pairs_keys_values(Numbered, Is, Formulas),
    findall_undone(Numbers-Known, quickxplain_numbers(Mode, AllFormulas, Numbered, Numbers, Known), Found),
    Found = [Numbers-Minimal],
    % Not findall/3, which would copy: the result must be the caller's own terms, in their order.
    include([I-_]>>memberchk(I, Numbers), Numbered, Chosen),
    pairs_values(Chosen, Result).

quickxplain_numbers(Mode, AllFormulas, Numbered, Numbers, Minimal) :-
    All =.. [and, true | AllFormulas],
    (   push_formula(All, types_only, l_true)            % types and declares all the symbols together
    ->  true
    ;   type_error(well_typed_formulas, AllFormulas)
    ),
    pairs_values(Numbered, Formulas),
    Conjunction =.. [and, true | Formulas],
    Seen = undecided(no),                                % becomes undecided(yes) if a check is undecided
    (   \+ push_consistent(Seen, 0-true)
    ->  Chosen = []                                      % the pushed formulas are inconsistent by themselves
    ;   conjunction_status(Conjunction, Formulas, Status),
        quickxplain_mode(Mode, Status, Seen, Numbered, Chosen)
    ),
    (   Mode == explain_minimal
    ->  known_minimal(Seen, Chosen, Minimal)
    ;   true
    ),
    pairs_keys(Chosen, Numbers).

% If every check was decided, QuickXplain's result is minimal. If not, it may still be: it is if the rest
% is consistent without each formula.
known_minimal(undecided(no), _, yes) :- !.
known_minimal(_, Chosen, Minimal) :-
    pairs_values(Chosen, Core),
    (   forall(select(_, Core, Rest),
               ( Conjunction =.. [and, true | Rest], undone_push_status(Conjunction, l_true) ))
    ->  Minimal = yes
    ;   Minimal = unknown
    ).

% Status is the status of pushing Conjunction. Pushing it also makes Z3 check what type inference
% cannot, such as sorts it only infers itself; a formula Z3 cannot build is a type error, which
% QuickXplain would otherwise take for a conflict.
conjunction_status(Conjunction, Formulas, Status) :-
    (   undone_push_status(Conjunction, Status)
    ->  true
    ;   type_error(well_typed_formulas, Formulas)
    ).

quickxplain_mode(Mode, l_false, Seen, Numbered, Core) :-   % fails unless Formulas are inconsistent
    memberchk(Mode, [explain, explain_minimal]),
    qexplain(push_consistent(Seen), Numbered, Core).
quickxplain_mode(relax, Status, Seen, Numbered, Kept) :-
    (   Status == l_true
    ->  Kept = Numbered                                % consistent: keep them all
    ;   reverse(Numbered, Reversed),                   % qrelax keeps later formulas over earlier ones
        qrelax(push_consistent(Seen), Reversed, Kept)
    ).

% The push QuickXplain uses: fails only if the solver becomes inconsistent. Every formula was
% checked as part of the conjunction, so a type error should not happen, but would raise an error
% rather than look like a conflict. An undecided check counts as consistent, and is noted in Seen, with
% nb_setarg/3, as QuickXplain backtracks over its checks.
push_consistent(Seen, _-F) :-
    (   z3_push(F, Status), Status \== l_type_error
    ->  (   Status == l_undef -> nb_setarg(1, Seen, yes) ; true ),
        Status \== l_false
    ;   type_error(well_typed_formula, F)
    ).

numlist_labels(0, []) :- !.
numlist_labels(N, Labels) :-
    numlist(1, N, Is),
    maplist([I, L]>>format(atom(L), "$core_~w", [I]), Is, Labels).

core_labels(Formulas, Labels, CoreLabels) :-
    maplist([F, L, implies(L:bool, F)]>>true, Formulas, Labels, Implications),
    Conjunction =.. [and, true | Implications],
    z3_push(Conjunction, Status),
    (   Status == l_false
    ->  CoreLabels = []                % inconsistent without any of Formulas
    ;   memberchk(Status, [l_true, l_undef]),
        get_global_handle(H),
        z3_check_assumptions(H, Labels, l_false),
        z3_get_unsat_core(H, CoreLabels)
    ).

labelled_subset([], [], _, []).
labelled_subset([L|Ls], [F|Fs], CoreLabels, Core) :-
    (   memberchk(L, CoreLabels) -> Core = [F|Core1] ; Core = Core1 ),
    labelled_subset(Ls, Fs, CoreLabels, Core1).

%! z3_check(-Status)
%  Do a solver check and return the status, one of `{l_true, l_false, l_undef}`
z3_check(Status) :-
    check_status_arg(Status),
    resolve_solver_depth(_),          % drop formulas undone by backtracking
    get_global_handle(S),
    z3_check(S, Status).

%! z3_check_and_print(-Status)
%  Prints a model if status is not `l_false` (that is, known to be unsat).
z3_check_and_print(Status) :-
    check_status_arg(Status),
    resolve_solver_depth(_),
    get_global_handle(Solver),
    z3_check_and_print(Solver, Status).

% Flag toggles between getting the model as lists or as assoc maps:
z3_model_internal(Flag, Model) :-
    must_be(oneof([lists, assocs]), Flag),
    resolve_solver_depth(_),
    z3_check(Status),
    member(Status, [l_true, l_undef]), !,
    get_global_handle(H),
    (Flag == lists -> z3_model_lists(H, Model) ; z3_model_assocs(H, Model)).

%! z3_model(-Model) is semidet.
%  Model is a model of the formulas pushed so far, as described for z3_model_lists/2 in
%  z3_swi_foreign: `model{constants:[x=1, ...], functions:[...]}`. Fails if the formulas are
%  inconsistent. If Z3 cannot decide (status `l_undef`), the model may not satisfy them.
z3_model(Model) :- z3_model_internal(lists, Model).


%! z3_model_assocs(-Model) is semidet.
%  Like z3_model/1, with assoc maps instead of lists.
z3_model_assocs(Model) :- z3_model_internal(assocs, Model).

check_status_arg(Status) :- valid_status_list(L),
                            must_be((var; oneof(L)), Status).

%% We now use backtrackable types in Prolog, resetting declarations at the first push.
%% Note that type declarations in Z3 can't be pushed and popped.
%% We could allow different types on different branches if new declarations overwrite old ones without error.

%% Note that z3_push(false, R) will still push "false" onto the solver.

%! z3_push(+Formula, ?Status) is det.
%  Typechecks Formula against the formulas pushed so far, declares its new symbols, pushes it onto the
%  global solver, and checks. Status is `l_true`, `l_false`, `l_undef` (Z3 could not decide, as after a
%  timeout) or `l_type_error` (Formula is not pushed): it is ill-typed, Z3 cannot build it, or it gives a
%  symbol another sort than it had earlier in the query, even if that was undone. Does not fail on `l_false`: the inconsistent
%  formula stays pushed; see z3_push/1. The push is undone on backtracking. If Status is given, fails
%  unless the status is that one.
z3_push(Foriginal, Status) :-
    check_status_arg(Status),
    push_formula(Foriginal, assert, Status).

% push_formula(+Formula, +Mode, -Status): z3_push/2 for Mode = assert; for Mode = types_only, only types
% and declares Formula's symbols and pushes a solver scope, without asserting or checking (Status is
% l_true unless there is a type error).
push_formula(Foriginal, Mode, Status) :-
    (get_global_handle(H) -> true; new_global_handle(H)),
    z3_expand_term(Foriginal, F),
    clear_undone_declarations(H),
    get_type_inference_map(OldAssoc),
    %% report(status("asserting", F)),
    ground_version(F, FG, Symbols),
    %% updates the type inference map:
    %% The status is not passed in, since failing for a given Status is not a type error. If either part
    %% fails, the changes to the type map are undone.
    (   assert_type(FG, bool, FGtyped),
        %% Only need to declare new symbols:
        exclude(has_type(OldAssoc), Symbols, NewSymbols),
        declare_and_push(H, NewSymbols, FGtyped, Mode, S)
    ->  Status = S
    ;   Status = l_type_error,
        get_type_inference_map_list(L),
        report(error, "Type error in term: %w. Type map was %w", [FG, L])
    ).

% Declares NewSymbols in Z3, with their types in the type map, and pushes FG. Fails, after a message, for
% what type inference does not catch: a symbol that Z3 already has with another sort (it does not undo
% declarations on backtracking), or a term that Z3 cannot build.
declare_and_push(H, NewSymbols, FG, Mode, Status) :-
    get_type_inference_map(Assoc),
    z3_declare_types_for_symbols(H, NewSymbols, Assoc),
    push_solver(Solver),
    %% We now remove ":" terms from FG. Unfortunately, this can't be done by "ground_version", because
    %% we use the ":" annotations in the type checking after variables are grounded (assert_type);
    %% so we do two passes through the term.
    remove_type_annotations(FG, FG_notypes),
    (   Mode == assert
    ->  internal_assert_and_check(Solver, FG_notypes, Status)
    ;   Status = l_true
    ).

%! z3_push(+Formula) is semidet.
%  Like z3_push/2, but fails, pushing nothing, if Formula is inconsistent with the formulas pushed so far
%  (`l_false`) or ill-typed. Succeeds with `l_true`, and with `l_undef` (Z3 could not decide).
z3_push(F) :- z3_push(F, R), (R == l_true ; R == l_undef), !.

solve(L, M) :- maplist(z3_push, L), z3_model(M).

%! z3_eval(+Expression, +CompletionFlag, -Result)
%  Evaluates the expression in a current model. CompletionFlag is one of `true, false`.
z3_eval(Expression, Completion, Result) :-
    (   is_list(Expression)
    ->  z3_eval_list(Expression, Completion, Result)
    ;   z3_eval_list([Expression], Completion, [Result])
    ).

%! z3_eval(+Expression, -Result)
%  Evaluates the expression in a current model, with `false` as the completion flag.
z3_eval(Expression, Result) :- z3_eval(Expression, false, Result).

%% Map eval on a list:
z3_eval_list(L, Completion, Result) :- must_be(list, L),
                                       resolve_solver_depth(_),
                                       get_global_handle(S),
                                       z3_check(S, l_true),
                                       replace_var_attributes(L, L0),
                                       maplist(z3_expand_term, L0, Expanded),
                                       maplist(typed_numerals, Expanded, Typed),
                                       maplist(remove_compound_annotations, Typed, L1),
                                       setup_call_cleanup(
                                           z3_get_model(S, Model),
                                           maplist({Model, Completion}/[X]>>z3_model_eval(S, Model, X, Completion), L1, Result),
                                           z3_free_model(S, Model)
                                       ).


%% A little inefficient for big terms, might be better to do in the C code eval:
replace_var_attributes(X, A) :- var(X), get_attr(X, z3, A), !, true.
replace_var_attributes(X, X) :- \+ compound(X), !, true.
replace_var_attributes(X, R) :- compound(X),
                                mapargs(replace_var_attributes, X, R).


%% NOTES: If we declare uninterpreted types, say, for a=b, later on assert a=1, then the type for a would change.
%% But Z3 does not let us change types, so this case is not handled. (Ideally, we would equate them, adding "uninterpreted = int").

get_term_for_var(X, T) :- var(X),
                          add_z3_attribute(X, T).


/*
internal_assert_and_check_list(Solver, List, Status) :-
    Conj =.. [and | List],
    internal_assert_and_check(Solver, Conj, Status).
*/

%! z3_label(+Vars) is nondet.
%  Binds each Prolog variable in Vars to its value in a model of the formulas pushed so far, so that the
%  variables satisfy them; on backtracking, gives another solution, with a different value for at least
%  one of the variables, until there are no more. Elements of Vars that are already bound are left
%  alone. Each unbound one must occur in a formula pushed so far (that gives it its Z3 constant);
%  otherwise raises instantiation_error. Fails if the formulas are inconsistent, or Z3 cannot decide.
%  With infinitely many solutions (x > 0 over the integers), it never runs out. Values of uninterpreted
%  sorts, such as 'foo!val!0', do not work: given back to Z3, they are read as new constants.
z3_label(Vars) :-
    must_be(list, Vars),
    include(var, Vars, Free),
    maplist(variable_constant, Free, Constants),
    label_constants(Free, Constants).

variable_constant(V, C) :-
    (   get_attr(V, z3, C)
    ->  true
    ;   instantiation_error(V)
    ).

label_constants([], []) :- !.
label_constants(Vars, Constants) :-
    z3_eval(Constants, true, Values),     % true: values even for constants no formula constrains
    (   Vars = Values                     % binding pushes each Constant == Value (attr_unify_hook/2)
    ;   maplist([C, V, not(C = V)]>>true, Constants, Values, Different),
        Another =.. [or, false | Different],
        z3_push(Another),                 % undone on backtracking, like any push
        label_constants(Vars, Constants)
    ).

%! z3_smtlib2(-String) is det.
%  String is the formulas pushed so far, as an SMT-LIB2 benchmark: the declarations they need, then
%  the `assert`s (see z3_solver_smtlib2/2 in z3_swi_foreign). Other SMT solvers can read it.
%  Raises `domain_error(unambiguous_smtlib2_name, Name)` if a constant, or a datatype's value or test, called
%  Name is used together with something else of that name, such as a function or a field, or if any of these is
%  used where a quantifier binds its name: Z3 keeps them apart, but could not read the text back.
z3_smtlib2(String) :-
    resolve_solver_depth(_),            % drop formulas undone by backtracking
    get_global_handle(H),
    z3_solver_smtlib2(H, String).

%! z3_smtlib2_formulas(+String, -Formulas) is semidet.
%  Formulas is the assertions of String, an SMT-LIB2 script, as formulas for z3_push/1, in order: each
%  use of a function or constant the script declares is annotated with its sort (x:int,
%  f(A:int):real), so that type inference gives every symbol the script's sort. String must declare
%  everything it uses, except built-ins; it is parsed on its own, without the formulas pushed so far.
%  Its datatypes (`declare-datatypes`, enumerations included) are declared, as by
%  z3_declare_datatypes/1, unless they already are, with the same constructors; like
%  z3_declare_datatypes/1, this is not undone by backtracking. Fails, printing Z3's message, if
%  String does not parse. Raises `domain_error(supported_smtlib2_operation, Name/Arity)` if String uses
%  a Z3 operation that formulas do not have, such as `abs`, `domain_error(supported_smtlib2_sort, Sort)` if it uses
%  such a sort, as `(Seq Int)` or an array with several indexes, and a `permission_error` if String declares a
%  function with a reserved name, such as `minus`, a constant such as `rne`, or a sort such as `regex` or with the
%  name of a datatype declared before.
z3_smtlib2_formulas(String, Formulas) :-
    smtlib2_script(String, Formulas, Datatypes),
    (get_global_handle(H) -> true ; new_global_handle(H)),
    missing_datatypes(H, Formulas, Datatypes, Groups),
    maplist(z3_declare_datatypes, Groups).

% smtlib2_script(+String, -Formulas, -Datatypes): Formulas is the assertions of String, annotated, and Datatypes
% (a list of Name-Constructors) the datatypes they use. Declares nothing.
smtlib2_script(String, Formulas, Datatypes) :-
    setup_call_cleanup(z3_new_handle(H),
                       z3_parse_smtlib2(H, String, Formulas0, Declarations),
                       z3_free_handle(H)),
    maplist(check_not_reserved, Declarations),
    maplist(annotate_formula(Declarations), Formulas0, Formulas),
    findall(Name, (member(Name:_, Declarations), atom(Name)), Constants),
    reserve_var_names(Constants),
    findall(Name-Cs, member(datatype(Name, Cs), Declarations), Datatypes).

% Raises an error if a declaration of a script has a name that means something else in formulas.
check_not_reserved(Name:_) :- atom(Name), !, check_constant_names([Name]).
check_not_reserved(Function:_) :- !,
    functor(Function, Name, _),
    check_function_name(Name).
check_not_reserved(datatype(_, _)).      % missing_datatypes/4 checks these

% missing_datatypes(+Handle, +Formulas, +Datatypes, -Groups): Groups is the Datatypes of a script (from
% smtlib2_script/3) that Handle does not have, as lists to declare in order, each with z3_declare_datatypes. One that
% Handle has must have the same constructors; those of an enumeration can be in any order. If the script uses the name of one of Handle's datatypes for a sort of
% its own, that sort would become the datatype: raises a `permission_error`.
missing_datatypes(H, Formulas, Datatypes, Groups) :-
    z3_datatypes(H, Existing),
    forall(( member(datatype(Name, _), Existing), \+ memberchk(Name-_, Datatypes) ),
           (   uses_sort(Formulas-Datatypes, Name)
           ->  permission_error(declare, sort, Name)
           ;   true
           )),
    exclude(has_datatype(Existing), Datatypes, New),
    check_datatype_names(New),
    datatype_groups(New, Groups).

has_datatype(Existing, Name-Cs) :-
    memberchk(datatype(Name, Old), Existing),
    (   Old == Cs
    ->  true
    ;   maplist(atom, Cs), msort(Cs, Values), msort(Old, Values)
    ->  true
    ;   domain_error(datatype(Name, Old), Cs)
    ).

% datatype_groups(+Datatypes, -Groups): Groups is Datatypes, with those that refer to each other in one group, and
% each group after the ones it refers to. (A field can have a sort such as array(int, D) only if D is declared before.)
datatype_groups(Datatypes, Groups) :-
    pairs_keys(Datatypes, Names),
    findall(N-M, ( member(N-Cs, Datatypes), member(M, Names), uses_sort(Cs, M) ), Edges),
    vertices_edges_to_ugraph(Names, Edges, Graph),
    findall((Size-Reached)-(N-Cs),
            ( member(N-Cs, Datatypes), reachable(N, Graph, Reached), length(Reached, Size) ),
            Keyed),
    keysort(Keyed, Sorted),              % what a datatype refers to reaches fewer, or the same ones
    group_pairs_by_key(Sorted, Pairs),
    pairs_values(Pairs, Groups).

%! z3_push_smtlib2(+String) is semidet.
%  Pushes the assertions of String, an SMT-LIB2 script (see z3_smtlib2_formulas/2), one at a time.
%  Fails if one of them is inconsistent with the formulas pushed so far, or ill-typed with them.
z3_push_smtlib2(String) :-
    z3_smtlib2_formulas(String, Formulas),
    maplist(z3_push, Formulas).

% Annotates each use of a declared constant or function in F with its sort. Declarations are
% Name:Sort and Name(ArgSort, ...):Sort, as from z3_parse_smtlib2/4. A quantifier's bound variables
% shadow constants of the same name. Any other name must be built in, or a function of one of the
% datatypes in Declarations: otherwise it is a Z3 operation without a counterpart here, which z3_push/1
% would take for an uninterpreted function.
annotate_formula(Declarations, F, Annotated) :-
    annotate(F, Declarations, Annotated).

annotate(X, Ds, A) :-
    atom(X), !,
    (   memberchk(X:Sort, Ds), atom(X)
    ->  A = (X:Sort)
    ;   check_known(X, 0, Ds),
        A = X
    ).
annotate(X, _, X) :- \+ compound(X), !.
annotate(Q, Ds, A) :-
    quantifier(Q, Vars, Body), !,
    findall(Name, (member(V, Vars), (V = Name:_ -> true ; V = Name)), Bound),
    check_constant_names(Bound),
    exclude([N:_]>>memberchk(N, Bound), Ds, Inner),
    annotate(Body, [bound(Bound)|Inner], Body1),
    Q =.. [Quantifier, _, _],
    A =.. [Quantifier, Vars, Body1].
annotate(fp_value(V, S), _, fp_value(V, S)) :- !.            % a constant whose arguments are not terms
annotate(X, _, X) :- algebraic_value(X), !.                  % likewise
annotate(X, Ds, A) :-
    compound_name_arguments(X, Name, Args),
    (parameters(X, Parameters) -> true ; Parameters = []),   % arguments that are not terms, such as sorts
    annotate_arguments(Args, 1, Parameters, Ds, Args1),
    length(Args, N),
    length(ArgSorts, N),
    Template =.. [Name|ArgSorts],
    (   N > 0, memberchk(Template:Range, Ds)
    ->  maplist([Arg, S, (Arg:S)]>>true, Args1, ArgSorts, Typed),
        X1 =.. [Name|Typed],
        A = (X1:Range)
    ;   check_known(Name, N, Ds),
        A =.. [Name|Args1]
    ).

annotate_arguments([], _, _, _, []).
annotate_arguments([Arg|Args], I, Parameters, Ds, [Arg1|Args1]) :-
    (   memberchk(I, Parameters)
    ->  Arg1 = Arg
    ;   annotate(Arg, Ds, Arg1)
    ),
    I1 is I + 1,
    annotate_arguments(Args, I1, Parameters, Ds, Args1).

% Raises an error unless Name, which has no declaration in Ds, has a meaning in formulas.
check_known(Name, _, _) :- \+ mappable_symbol(Name), !.
check_known(Name, 0, Ds) :- member(bound(Names), Ds), memberchk(Name, Names), !.
check_known(Name, _, Ds) :-
    member(datatype(_, Constructors), Ds),
    member(C, Constructors),
    ( C == Name ; datatype_function_name(C, Name) ), !.
check_known(Name, Arity, _) :- domain_error(supported_smtlib2_operation, Name/Arity).

%! z3_push_and_print(+Formula, ?Status)
%  Pushes the formula, as z3_push/2 does, and prints a model if there is one. Prints nothing if Status is
%  `l_type_error`, since Formula is then not pushed.
z3_push_and_print(F,R) :- z3_push(F,R),
                          (   R == l_type_error
                          ->  true
                          ;   z3_check_and_print(_)   % a second check, which can differ if Z3 cannot decide
                          ).

%! z3_push_and_print(+Formula)
%  Pushes the formula, and prints a model. Fails if status is not `l_true` (sat).
z3_push_and_print(F) :- z3_push_and_print(F, l_true).

%! z3_formula_status(+Formula, ?Status) is det.
%  Status is the status Formula would have if it were pushed: `l_true` if it is consistent with the
%  formulas pushed so far, `l_false` if it is not, and `l_undef` if Z3 cannot decide. Pushes nothing,
%  and binds no variable of Formula. Raises a type_error if Formula is ill-typed. If Status is given,
%  fails unless the status is that one. Z3 does not undo declarations within a query, so a symbol that is
%  new in Formula must keep the sort it has there: another one later is a type error.
%
%  Unlike z3_is_consistent/1 and z3_is_implied/1, which fail in both cases, this tells a no from an
%  undecided check. So do z3_is_consistent/2 and z3_is_implied/2, which answer yes, no or unknown.
z3_formula_status(Formula, Status) :-
    check_status_arg(Status),
    (   undone_push_status(Formula, S)
    ->  Status = S
    ;   type_error(well_typed_formula, Formula)
    ).

% Status is the status of pushing Formula, which is then undone. Fails if Formula is ill-typed.
undone_push_status(Formula, Status) :-
    findall_undone(S, z3_push(Formula, S), [Status]),
    Status \== l_type_error.

%! z3_is_consistent(+Formula, ?Answer) is det.
%  Answer is `yes` if Formula is consistent with the formulas pushed so far, `no` if it is not, and
%  `unknown` if Z3 cannot decide. Otherwise like z3_formula_status/2: it pushes nothing, raises a
%  type_error if Formula is ill-typed, and fails if Answer is given and is not the one.
z3_is_consistent(Formula, Answer) :-
    status_answer(Formula, Formula, [l_true-yes, l_false-no, l_undef-unknown], Answer).

%! z3_is_implied(+Formula, ?Answer) is det.
%  Answer is `yes` if Formula is implied by the formulas pushed so far, `no` if it is not, and `unknown`
%  if Z3 cannot decide. Otherwise like z3_is_consistent/2.
z3_is_implied(Formula, Answer) :-
    status_answer(not(Formula), Formula, [l_false-yes, l_true-no, l_undef-unknown], Answer).

% Answer is the one that Answers, a list of Status-Answer pairs, gives for the status of pushing Pushed.
% Formula is what the caller asked about, for the error.
status_answer(Pushed, Formula, Answers, Answer) :-
    must_be((var; oneof([yes, no, unknown])), Answer),
    (   undone_push_status(Pushed, Status)
    ->  memberchk(Status-A, Answers),
        Answer = A
    ;   type_error(well_typed_formula, Formula)
    ).

%! z3_is_consistent(+Formula) is semidet.
%  Succeeds if Formula is known to be consistent with the formulas pushed so far (status `l_true`). Fails
%  if it is not, or if Z3 cannot decide. Pushes nothing.
z3_is_consistent(F) :-
    check_and_pop(F, l_true).

% Pushes F, succeeding if the status is Status, then pops it again, restoring solver_depth: popping
% alone left solver_depth one too high, so that a later backtrack could leave a formula asserted.
% F's types stay in the type map, as its symbols stay declared in Z3, which does not undo
% declarations within a query.
check_and_pop(F, Status) :-
    b_getval(solver_depth, Depth),
    z3_push(F, Status),
    popn(1),
    b_setval(solver_depth, Depth).

%% to handle type errors correctly, need to distiguish failure-by-type-error from failure-by-inconsistency:

%! z3_is_implied(+Formula) is semidet.
%  Succeeds if Formula is known to be implied by the formulas pushed so far (its negation is
%  inconsistent with them). Fails if it is not, if Z3 cannot decide, or if Formula is ill-typed. Pushes
%  nothing.
z3_is_implied(F) :-
    check_and_pop(not(F), l_false).

%% does not work if there are type errors:
%% z3_is_implied(F) :- \+ z3_is_consistent(not(F)).


{}(X) :- z3_push(X).


%%%%%%%%%%%%%%%%%%%%%%%%%% unit tests %%%%%%%%%%%%%%%%%


:- begin_tests(push_assert, [setup(reset_globals), cleanup(free_globals)]).

test_formulas(Formulas) :-
    Formulas = [foo(a) = b+c,
                foo(b) = 2,
                a = (b:int), %% int should remove choicepoint
                b = a,
                d:int = f(e:foobarsort),
                foo(b) = (c:int) % this implies b = 0
               ]
               .

check_test_formulas(Formulas, R) :-
    test_formulas(Formulas),
    Conjunction =.. [and | Formulas],
    z3_push(Conjunction, R).

test(sat, [true(R == l_true)] ) :-
    check_test_formulas(_F, R).

%% only tests type inference:
test(typetest, [true(A-F == int-lambda([foobarsort], int)) , nondet ] ) :-
    test_formulas(Formulas),
    assert_formula_list_types(Formulas),
    get_type_inference_map(Map),
    get_assoc(a/0, Map, A),
    get_assoc(f/1, Map, F).

test(nonsat, [true(R1 == l_true), true(R2 == l_false)] ) :-
    check_test_formulas(_Formulas, R1),
    assertion(z3_is_implied(b = 0)),
    z3_push(b=2, R2).

test(reals, [true(R == l_true)] ) :-
    z3_push(y:real > 2),
    z3_push(a:real=div(x, y)),
    z3_push(a = div(b:real, 4.0)),
    z3_push(a > 0.0, R).

% interesting scenario: z3_push(a:real = div(x, y), R), z3_push(a = div(b:real, 4.0), R1), z3_model(M).
% reports on division-by-zero value.
% also interesting:
% z3_push_and_print(a:real=div(x, y), R), z3_push_and_print(a = div(b, 4.0), R1).

test(atmost0, [true(R == l_true), true(R1 == l_false)] ) :-
    z3_push(atmost(a:bool, b:bool, c:bool, 0), R),
    z3_push(a, R1).

test(atmost1) :-
    z3_push(atmost(a:bool, b:bool, c:bool, 1), R), z3_push(a, R1), z3_push(b, R2),
    R = l_true,
    R1 = l_true,
    R2 = l_false.

test(atleast) :-
    z3_push(atleast(a:bool, b:bool, c:bool, 2), R),
    z3_push(a, R1),
    z3_push(not(b), R2),
    z3_push(not(c), R3),
    R = l_true,
    R1 = l_true,
    R2 = l_true,
    R3 = l_false.

test(consistent) :-
    z3_push(and(a:int>b, b>c, c>d)), \+ z3_is_consistent(d>a),
    z3_is_consistent(a > d),
    z3_push(a > d).

test(implied) :-
    z3_is_implied(true),
    \+ z3_is_implied(false),
    z3_push(and(a:int>b, b>c, c>d)), z3_is_implied(a>d).

test(implied_with_error) :-
    \+ z3_is_implied(x:foo = y:bar).

test(consistent_with_error) :-
    \+ z3_is_consistent(x:foo = y:bar).

test(boolean) :-
    z3_push(or(and(a:bool, b:bool), not(c:bool))),
    z3_push(c:bool),
    z3_is_implied(a).

test(eval, [true(R == 6)]) :-
    z3_push(a = 2),
    z3_push(b = 3),
    z3_eval(a * b, R).

test(eval_list, true(R == [3,4]) ) :-
    z3_push(a = 1),
    z3_push(b= 3),
    z3_eval([1+2, a + b], true, R).

% Z3 cannot decide c = 2.0 in the next three tests. It gives up in under a second on a new handle, but on
% one used for the same formula before, it can run for minutes, or find a model. Hence the reset, so that
% earlier tests make no difference, and the timeout, in case another version of Z3 runs on.
test(undefs, [setup((z3_reset, z3_set_timeout(2000))), cleanup(z3_set_timeout(0)), true(R2 == l_true)]) :-
    z3_push(power(a:real,b:int) = c, l_true), z3_push(c=2.0, R1), z3_push(a=2.0, R2),
    assertion(R1 == l_undef).

test(undef_implied, [setup((z3_reset, z3_set_timeout(2000))), cleanup(z3_set_timeout(0))]) :-
    z3_push(power(a:real,b:int) = c, l_true), \+ z3_is_implied(c=2.0).

% consistency check fails if l_undef
test(undef_consistent, [setup((z3_reset, z3_set_timeout(2000))), cleanup(z3_set_timeout(0))]) :-
    z3_push(power(a:real,b:int) = c, l_true), \+ z3_is_consistent(c=2.0).

test(formula_status, [forall(member(F-Expected, [(x > 5)-l_true, (x < 3)-l_false, (y:int = x)-l_true])),
                      true(Status == Expected)]) :-
    z3_push(x:int > 3),
    z3_formula_status(F, Status).

test(is_implied_answer, [forall(member(F-Expected, [(x > 2)-yes, (x > 5)-no, (x < 3)-no])), true(Answer == Expected)]) :-
    z3_push(x:int > 3),
    z3_is_implied(F, Answer).

test(is_consistent_answer, [forall(member(F-Expected, [(x > 2)-yes, (x > 5)-yes, (x < 3)-no])), true(Answer == Expected)]) :-
    z3_push(x:int > 3),
    z3_is_consistent(F, Answer).

test(answer_given) :-
    z3_push(x:int > 3),
    z3_is_implied(x > 2, yes),
    \+ z3_is_implied(x > 5, yes),
    \+ z3_is_consistent(x > 5, unknown).

test(answer_bad, error(type_error(_, maybe))) :-
    z3_is_implied(x:int > 3, maybe).

% The error has the formula as given, not its negation.
test(answer_ill_typed, [forall(member(P, [z3_is_implied, z3_is_consistent])),
                        error(type_error(well_typed_formula, x = true))]) :-
    z3_push(x:int > 3),
    call(P, x = true, _).

test(formula_status_given) :-
    z3_push(x:int > 3),
    z3_formula_status(x < 3, l_false),
    \+ z3_formula_status(x < 3, l_true).

test(formula_status_bad_status, error(type_error(_, maybe))) :-
    z3_formula_status(x:int > 3, maybe).

test(formula_status_ill_typed, error(type_error(well_typed_formula, x = true))) :-
    z3_push(x:int > 3),
    z3_formula_status(x = true, _).

% Nothing stays pushed, typed or bound, whatever the status, or after an error.
test(formula_status_pushes_nothing, [forall(member(F, [x > 5, x < 3, x = true, y:T = x]))]) :-
    z3_push(x:int > 3),
    raw_solver_scopes(Scopes),
    get_type_inference_map_list(Types),
    catch(z3_formula_status(F, _), error(type_error(_, _), _), true),
    raw_solver_scopes(ScopesAfter),
    get_type_inference_map_list(TypesAfter),
    assertion(ScopesAfter == Scopes),
    assertion(TypesAfter == Types),
    assertion(var(T)),
    z3_push(x = 4, l_true).

% What type inference does not catch is l_type_error too, and leaves nothing pushed or typed: a sort that
% clashes with a declaration in Z3 from a push that was undone, and a term Z3 cannot build.
test(rejected_by_z3, [forall(member(F, [y:real > 0.5, x = 1 and y:real > 0.5,
                                        w:real = algebraic(0.0, root([-2, 0, 1], 3))]))]) :-
    z3_push(x:int > 0),
    \+ \+ z3_push(y:int > 0),
    raw_solver_scopes(Scopes0),
    get_type_inference_map_list(Types),
    z3_push(F, Status),
    assertion(Status == l_type_error),
    solver_scopes(Scopes),
    get_type_inference_map_list(TypesAfter),
    assertion(Scopes < Scopes0),              % y:int > 0 is popped too
    assertion(TypesAfter == Types),
    \+ z3_push(F),
    z3_push(x = 4, l_true).

test(status_given_no_type_error) :-
    z3_push(x:int > 0),
    \+ z3_push(x < 0, l_true),
    \+ z3_push(x < 0, l_type_error).

%% to see how the model changes:
%% z3:z3_push(b:int>c,R), z3:z3_push(and(a>d:int,b>e:int),R1), z3_push(f > b), z3_model(M), z3_is_consistent(f < a), z3_model(M1), z3_push(f > a), z3_model(M2).
%% or z3_push_and_print(a > 1), z3_push_and_print(b > 2), z3_push_and_print(a > b), solver_scopes(N).

test(scopes, [true(((N1 == 1), (N2==2))) ] ) :-
    solver_scopes(0),
    z3_push(a:int=14), solver_scopes(N1), z3_push(b:int=a-5), solver_scopes(N2).


test(between) :-
    z3_push(between(x:int, 1, 4)), z3_push(between(x, 2, 3)), z3_is_implied(x = 3 or x = 2).

test(instantiate_types, [true(X == 32)]) :-
    z3_push(a:bv(32) = b:bv(X), R),
    assertion(R == l_true),
    z3_push(c:T = d:int),
    assertion(T == int).

:- end_tests(push_assert).


:- begin_tests(attribute, [setup(reset_globals), cleanup(free_globals)]).

test(avar_succeeds) :-
    z3_push(X>10, R), X = 12, R = l_true.

test(aver_fails, [fail]) :-
    z3_push(X>10, _), X = 9.

test(avars_fail, [fail] ) :-
    z3_push(X:int>Y, _R),
    X = 10,
    Y = 14.

test(attributes1, [true(R==126)] ) :-
    z3_push(X=14), z3_push(Y=X-5), z3_eval(X * Y, R).

test(attributes2, [true(R==15) ] ) :-
    z3_push(X=14), z3_push(Y=X-5), Y=9, get_attr(X,z3,A), z3_eval(A+1,R).

test(attributes3, [true(R = 14)] ) :-
    z3_push(X=14), z3_push(Y > X), z3_push(_Z > Y), X = a, z3_eval(a,R).

test(attributes4, [fail] ) :-
    z3_push(X=14), z3_push(Y > X), z3_push(Z > Y), X = a, Z = a.

test(attribute_eval, [true(R == 126)]) :-
    z3_push(X=14), z3_push(Y=X-5), z3_eval(X*Y,R).

test(attribute_model) :-
    z3_push(X=14), z3_push(Y=X-5), z3_push(a = X-1), z3_push(b = Y*Y),
    z3_model(M),
    assertion(member(a=13, M.constants)),
    assertion(member(b=81, M.constants)).


test(isoneof) :-
    z3_push(isoneof(x:int, a, b, c)),
    z3_push(x <> a), z3_push(x <> c),
    z3_is_implied(x = b).

% The constants made for variables used to be v_0, v_1, ..., which the user's names could clash with.
test(attribute_names_no_clash) :-
    z3_reset,
    z3_push(v_0:int = 1 and v_1:int = 1 and X:int = 2),
    z3_eval(X, V),
    assertion(V == 2),
    assertion(\+ z3_is_implied(X = v_0)).

% Unifying with something of another sort used to succeed, losing the variable's constraints.
test(unify_wrong_sort, [forall(member(V, ["abc", [1, 2], true, 2.5])), fail]) :-
    z3_reset,
    z3_push(X:int > 3),
    X = V.

test(unify_variables_of_different_sorts, [fail]) :-
    z3_reset,
    z3_push(X:int > 3),
    z3_push(Y:string = "a"),
    X = Y.

% Failing leaves the variable and its constraints as they were.
test(unify_after_wrong_sort) :-
    z3_reset,
    z3_push(X:int > 3),
    assertion(\+ X = "abc"),
    assertion(\+ X = 2),
    X = 7.

% A variable with attributes of other modules only takes on the Z3 constant, and keeps them.
test(unify_with_other_attributes) :-
    z3_reset,
    dif(Y, 7),
    z3_push(X:int > 3),
    X = Y,
    assertion(\+ X = 2),
    assertion(\+ X = 7),
    Y = 5.

test(unify_with_frozen, [true(Woken == yes)]) :-
    z3_reset,
    freeze(Y, Woken = yes),
    z3_push(X:int > 3),
    X = Y,
    X = 5.

% The README's other names for int and bool.
test(sort_aliases) :-
    z3_reset,
    z3_push(x:integer > 3 and p:boolean),
    z3_push(x:int < 5 and (p:bool)),
    z3_push(a:array(integer, boolean) = const_array(int, true)),
    z3_push(forall([n:integer], n * n >= 0)),
    assertion(z3_is_implied(x = 4)).

% (Only this case is tested: the others print to C's standard output, in the middle of the test results.)
test(push_and_print_type_error, [true(R == l_type_error)]) :-
    z3_reset,
    z3_push_and_print(x:int = true, R).

% Macros and quantifiers are expanded inside each other too.
test(nested_expansion, [forall(member(F, [forall([x:int], exists([y], y > x)),
                                          forall([x:int], implies(isoneof(x, 1, 2), x < 3)),
                                          forall([x:int], exists([y], alldifferent(x, y))),
                                          isoneof(ite(isoneof(b:int, 1, 2), 1, 2), 2, 3)]))]) :-
    z3_reset,
    z3_push(F).

% z3_eval/2 takes the same expressions as z3_push/1.
test(eval_annotated_function, [true(V == 5)]) :-
    z3_reset,
    z3_push(f(a:int):int = 5),
    z3_eval(f(a:int):int, V).

test(eval_macros, [true(Vs == [true, false, 2, 3])]) :-
    z3_reset,
    z3_push(a:int = 1 and X:int = 2),
    z3_eval([alldifferent(a, X), isoneof(X, a, 3), X:int, a + (X:int)], Vs).

% The annotation of a constant that is not in the formulas gives its sort.
test(eval_new_constant, [forall(member(Sort-Value, [string-"", int-0, bool-false])), true(V == Value)]) :-
    z3_reset,
    z3_push(a:int = 1),
    z3_eval(new:Sort, true, V).

test(optimize_macros) :-
    z3_reset,
    z3_push(x:int >= 0 and x < 9),
    z3_optimize([soft(isoneof(x, 3, 4)), soft(alldifferent(x, 3), 2)], M),
    assertion(memberchk(x = 4, M.constants)),
    assertion(M.objectives = [soft(isoneof(x, 3, 4)) = _, soft(alldifferent(x, 3), 2) = _]).

% Z3 would cut a name short at a null character, so that these two functions would be the same.
test(null_character_in_function) :-
    z3_reset,
    z3_push('f\0\b'(1) = 1 and 'f\0\c'(1) = 2, Status),
    assertion(Status == l_type_error).

% Z3 gives an empty name back as <null>.
test(empty_name, [forall(member(F, [(''):int = 3, x:('') = y]))]) :-
    z3_reset,
    z3_push(F, Status),
    assertion(Status == l_type_error).

test(empty_name_in_datatype, [forall(member(Name-Constructor, [''-c, p-'', p-c('':int)])), error(type_error(_, _))]) :-
    z3_reset,
    z3_declare_datatype(Name, [Constructor]).

test(null_character_in_datatype, [forall(member(Name-Constructor, ['p\0\q'-c, p-'c\0\d'(x:int), p-c('x\0\d':int)])),
                                  error(type_error(_, _))]) :-
    z3_reset,
    z3_declare_datatype(Name, [Constructor]).

:- end_tests(attribute).

:- begin_tests(boolean, [setup(reset_globals), cleanup(free_globals)]).

test(bool_plus) :-
    z3_push((a:real) + (b:bool) = 3.0), z3_push(b), z3_model(M),
    M.constants == [a=2, b=true].

test(bool_times) :-
    z3_push((a:real) * (b:bool) = 0.0), z3_push(a = 3.2), z3_model(M),
    assertion(M.constants == [a=16r5, b=false]).

test(more_arith) :-
    z3_push(a:bool + b:real = 1.0), z3_model(M1), z3_push(b < 1), z3_model(M2),
    assertion(M1.constants == [a=false, b=1]),
    assertion(M2.constants == [a=true, b=0]).

test(bool_or) :-
    z3_push(((a;b))), z3_push(not(b)), z3_model(M),
    assertion(M.constants == [a=true, b=false]).

test(bool_and) :-
    z3_push((a,b)), z3_model(M),
    assertion(M.constants == [a=true, b=true]).

test(bool_andor, [fail]) :-
    z3_push((a,b)), z3_push(((not(a), not(b)))).

test(bool_implies) :-
    z3_push(a->b), z3_model(M),
    assertion(M.constants = [a=false]).

test(bool_iff) :-
    z3_push(a<=>b), z3_push(a), z3_model(M),
    assertion(M.constants = [a=true, b=true]).

test(type_error_scopes) :-
    z3_push(x:foo = y:bar, R), solver_scopes(S),
    assertion(R == l_type_error),
    assertion(S == 0).

%% makes sure that not(false) is popped after checking z3_is_implied(true):
test(is_implied_pop) :-
    z3_is_implied(true),
    \+ z3_is_implied(false).

test(int2real) :-
    z3_push(x = int2real(3)),
    z3_model(M),
    assertion(M.constants = [x=3]).

test(real2int) :-
    z3_push(x = real2int(3.3)),
    z3_model(M),
    assertion(M.constants = [x=3]).

test(isint) :-
    z3_push(is_int(3.0)),
    \+ z3_push(is_int(2)), %% should give type error
    z3_push(is_int(2), l_type_error).

% Plain integers are bit vectors where one is expected, and have to fit.
test(bv_numerals) :-
    z3_push(x:bv(8) = 200 and 100 = y:bv(8)),
    z3_is_implied(bvadd(x, y) = 44),
    z3_is_implied(bvadd(x, 56) = 0),
    z3_is_implied(x = -56),
    z3_is_implied(bvslt(x, 0)),
    z3_push(x <> 256, l_type_error),
    z3_push(x = -129, l_type_error),
    z3_eval(bvadd(x, 57), R1), assertion(R1 == 1),
    z3_eval([bvand(x, 15), 3 + 4], true, R2), assertion(R2 == [8, 7]).

test(bv_numerals_variables, [true(X-Y == 7-8)]) :-
    z3_push(bvadd(X:bv(8), 1) = Y and X = 7),
    z3_label([X, Y]).

test(bv_numerals_optimize) :-
    z3_push(bvugt(x:bv(8), 10)),
    z3_optimize([minimize(bvadd(x, 1)), soft(x = 255)], M),
    assertion(M.objectives == [minimize(bvadd(x, 1)) = 0, soft(x = 255) = true]).

test(bv_widths) :-
    z3_push(x:bv(8) = int2bv(8, 200) and y:bv(8) = int2bv(8, 100)),
    z3_is_implied(bvadd(x, y) = int2bv(8, 44)),                                        % wraps around
    z3_is_implied(bvadd(zero_extend(1, x), zero_extend(1, y)) = int2bv(9, 300)),       % does not
    z3_is_implied(bv2int(sign_extend(8, x), true) = -56),
    z3_is_implied(concat(extract(7, 4, x), extract(3, 0, x)) = x),
    z3_is_implied(rotate_right(3, rotate_left(3, x)) = x),
    z3_push(z:bv(16) = concat(x, y), l_true),
    z3_push(zero_extend(8, x) = x, l_type_error).

test(ite_implies) :-
    z3_push(ite(x,y=1,y=2)),
    z3_push(not(x)),
    z3_is_implied(y = 2).

test(distinct) :-
    z3_push(distinct(a,b,c,d:int)),
    z3_is_implied(not(a=b)).

test(divides) :-
    z3_push(divides(3,x)),
    z3_push(x = 9, l_true),
    z3_push(divides(2,y)),
    z3_push(x = 5, l_false).

test(rem) :-
    z3_push(x = rem(14, 6)),
    z3_is_implied(x = 2).

test(nary_minus) :-
    z3_push(x:int = -(0,1,2,3,4)),
    z3_is_implied( x = -10 ).


test(nested_uninterpreted) :-
    z3_push(f(g(a,b)) = c),
    z3_model(_M).

:- end_tests(boolean).

:- begin_tests(z3pl_bitvectors, [setup(reset_globals), cleanup(free_globals)]).

test(basicor, [true((Ror == 9, Rand == 0))]) :-
    z3_push(a = int2bv(32, 1)),
    z3_push(b = int2bv(32, 8)),
    z3_eval(bvor(a,b), Ror),
    z3_eval(bvand(a,b), Rand).

test(neg_no_overflow, [true(C == [b=127])] )  :-
    z3_push(false = bvneg_no_overflow(bvnot(b:bv(8))), R),
    assertion(R = l_true),
    z3_model(M),
    M.constants = C.

test(mul_roundtrip) :-
    z3_push(bvmul(a:bv(32),b:bv(32)) = int2bv(32, 1)),
    z3_model(M),
    %% z3_eval(bvmul(int2bv(32,M.constants...)))
    M.constants = [a=A, b=B],
    z3_eval(bvmul(int2bv(32, A), int2bv(32, B)), R),
    assertion(R = 1).

%% fails for A=4, B=2
test(random_bv_xor) :-
    random_between(1, 63, Width), % z3_ast_to_term fails for 64
    High is (1<<Width) - 1,
    random_between(0, High, A), % inclusive
    random_between(0, High, B),
    C is A xor B,
    z3_eval(bvxor(int2bv(Width, A), int2bv(Width, B)), R),
    assertion(R == C).

test(push_numeral) :-
    Width = 63, %% TODO: fix Z3_ast_to_term for larger widths.
    findall(1, between(1,Width,_), L),
    z3_push(a = bv_numeral(L)),
    z3_push(signed = bv2int(a, true)),
    z3_push(unsigned = bv2int(a, false)),
    z3_model(_M).

test(combined_bvnumeral) :-
    z3_push(bvmul(a:bv(32),b:bv(32)) = int2bv(32, 1)),
    z3_push(bvuge(b, mk_numeral("1321", bv(32)))),
    z3_model(_M).

:- end_tests(z3pl_bitvectors).

:- begin_tests(large_numbers, [setup(reset_globals), cleanup(free_globals)] ).

test(large_mult) :-
    z3_push(x = 123434349499392931234343214**10),
    z3_model(_M).

test(rationals_test) :-
    z3_push(x = 3r5),
    z3_model_assocs(M),
    get_assoc(x, M.constants, 3r5).

% An irrational model value, algebraic(Approx, root(Coefficients, Index)), can be pushed back.
test(algebraic_round_trip) :-
    z3_push(x:real * x:real = 2.0 and x > 0.0),
    z3_model(M),
    memberchk(x = V, M.constants),
    assertion(V = algebraic(_, root([-2, 0, 1], 2))),
    z3_reset,
    z3_push(y:real = V),
    assertion(z3_is_implied(y * y = 2.0)),
    assertion(\+ z3_is_consistent(y > 1.5)).

:- end_tests(large_numbers).

% Built-in names that the type inference and the C code used to disagree about.

:- begin_tests(builtin_names, [setup(reset_globals), cleanup(free_globals)]).

% equal/2 was accepted by type inference but unknown to the C code.
test(equal) :-
    z3_push(equal(a:int, 3)),
    assertion(z3_is_implied(a = 3)).

% equals, minus and mod were unknown to type inference, so they were declared as
% uninterpreted functions as well as being handled as built-ins.
builtin_formula(equals(b:int, 4), b = 4).
builtin_formula(minus(c:int, 1) = 2, c = 3).
builtin_formula(mod(d:int, 3) = 1 and d > 0 and d < 3, d = 1).

test(no_function_declared, [forall(builtin_formula(F, Implied))]) :-
    z3_reset,
    z3_push(F),
    assertion(z3_is_implied(Implied)),
    z3_declarations(Ds),
    forall(member(D, Ds), assertion(D = ((_/0):_))).     % constants only

test(mod_is_integer_only, [fail]) :-
    z3_push(mod(e:real, 2.0) = 1.0).

% Type inference had these as bv2sub_..., both with three arguments.
test(bvsub_no_overflow) :-
    z3_push(bvsub_no_overflow(x:bv(8), y:bv(8))),
    z3_declarations(Ds),
    assertion(Ds == [(x/0):bv(8), (y/0):bv(8)]).

test(bvsub_no_underflow) :-
    z3_push(bvsub_no_underflow(x:bv(8), y:bv(8), true)).

:- end_tests(builtin_names).

% Strings through z3.pl's type inference.

:- begin_tests(z3pl_strings, [setup(reset_globals), cleanup(free_globals)]).

% matches(Pattern, Yes, No): strings that match Pattern, and strings that do not.
matches("[a-c]+\\d?", ["a", "cab7"], ["", "7", "a77", "d"]).
matches("(a|bc){2}|-", ["aa", "abc", "bcbc", "-"], ["a", "a-", "bc"]).
matches("[^\\s,]*", ["", "a-b"], ["a b", "a,b", "\t"]).
matches("a.c", ["abc", "a✓c"], ["ac", "a\nc"]).

test(patterns, [forall(matches(Pattern, Yes, No))]) :-
    z3_regex(Pattern, R),
    forall(member(S, Yes), assertion(z3_is_implied(str_in_re(S, R), yes))),
    forall(member(S, No), assertion(z3_is_implied(str_in_re(S, R), no))).

test(regular_expressions) :-
    z3_push(str_in_re(s, re_concat(str_to_re("a"), re_loop(re_range("0", "9"), 2)))),   % s is a string
    z3_push(str_len(s) < 4 and str_to_int(str_substr(s, 1, 2)) = 42),
    assertion(z3_is_implied(s = "a42")),
    assertion(\+ z3_is_consistent(str_in_re(s, re_comp(re_all)))),
    z3_is_consistent(str_in_re(s, re_star(re_allchar)), Answer), assertion(Answer == yes).

test(string_constraints) :-
    z3_push(s:string = str_concat("ab", t)),
    z3_push(str_len(s) = 5),
    z3_push(str_contains(s, "bc")),
    z3_model(M),
    memberchk(s = S, M.constants),
    assertion(string_length(S, 5)).

test(string_type_error) :-
    z3_push(str_len(x:int) = 3, R),
    assertion(R == l_type_error).

:- end_tests(z3pl_strings).

% A term can have several sort annotations, if they agree.

:- begin_tests(z3pl_nested_annotations, [setup(reset_globals), cleanup(free_globals)]).

test(agree, [forall(member(F, [(f(a:int):int):int = 1, ((f(a:int):int):int):int = 1, (a:int):int = 1,
                               ((a:int + 1):int):int = 2, ((x:int > 1):bool):bool, (g(q):foo):foo = g(r),
                               (bvadd(b:bv(8), 1):bv(8)):bv(8) = 2, (1:bv(8)):bv(8) = b,
                               (y:float32):fp(8, 24) = y]))]) :-
    z3_formula_status(F, Status),
    assertion(Status == l_true).

test(disagree, [forall(member(F, [(f(a:int):int):real = 1.0, (a:int):real = 1.0, ((a:int + 1):real):int = 2,
                                  ((x:int > 1):bool):int = 1, (b:bv(8)):bv(16) = b]))]) :-
    z3_push(F, Status),
    assertion(Status == l_type_error).

% An unbound sort is inferred, also where the context already determines it.
test(unbound_sort, [forall(member(F-T, [((a:T1) = 1)-T1, (1 = (a:T2))-T2, (f(a:int):T3 = 1)-T3,
                                        ((a:T4) + 1 = 2)-T4, ((f(a:int):T5):int = 1)-T5]))]) :-
    z3_push(F, Status),
    assertion(Status == l_true),
    assertion(T == int).

test(unbound_sort_other, [forall(member(F-T-Sort, [(a:T1)-T1-bool, ((a:T2) = "x")-T2-string, ((a:T3) = 1.5)-T3-real,
                                                   (bvadd(a:T4, b:bv(8)) = b)-T4-bv(8)]))]) :-
    z3_push(F, Status),
    assertion(Status == l_true),
    assertion(T == Sort).

% Type inference does not look inside an algebraic number, so a variable there gets further than others.
test(unbound_in_algebraic, [forall(member(A, [algebraic(_, root([-2, 0, 1], 2)), algebraic(1.4, root([-2, 0, _], 2))])),
                            error(instantiation_error)]) :-
    z3_push(A = x, _).

test(quantifiers, [forall(member(F, [forall([x:int], x * x >= 0):bool, (forall([x], x * x >= 0):bool):bool,
                                     forall([x:int], ((x + 0):int):int = x)]))]) :-
    z3_is_implied(F, Answer),
    assertion(Answer == yes).

:- end_tests(z3pl_nested_annotations).

:- begin_tests(z3pl_new_solver, [setup(reset_globals), cleanup(free_globals)]).

test(reset_inside_is_refused) :-
    z3_push(a > 0),
    catch(findall_in_new_solver(0, x, z3_reset, _), error(E, _), true),
    assertion(E = permission_error(reset, z3_solver, _)),
    z3_push(a < 0, Status),
    assertion(Status == l_false).

test(reset_allowed_afterwards) :-
    findall_in_new_solver(0, x, true, Xs),
    assertion(Xs == [x]),
    z3_reset.

:- end_tests(z3pl_new_solver).

% The timeout for z3.pl's global solver, which survives z3_reset.

:- begin_tests(z3pl_timeout, [setup(reset_globals), cleanup((z3_set_timeout(0), free_globals))]).

% The pigeonhole problem with 8 pigeons and 7 holes, as one conjunction of clauses; it takes
% about 0.05 s to prove unsatisfiable, far longer than a 1 ms timeout.
pigeonhole_formula(F) :-
    findall(C, pigeonhole_clause(C), Cs),
    F =.. [and|Cs].
pigeonhole_clause(C) :- between(1, 8, I), findall(P, (between(1, 7, J), pigeonhole:pigeon(I, J, P)), Ps), C =.. [or|Ps].
pigeonhole_clause(not(and(A, B))) :- between(1, 7, J), between(1, 8, I), between(1, 8, K), I < K,
                                     pigeonhole:pigeon(I, J, A), pigeonhole:pigeon(K, J, B).

:- use_module(examples/pigeonhole, []).

test(timeout_survives_reset) :-
    z3_set_timeout(1),
    z3_reset,
    pigeonhole_formula(F),
    z3_push(F, Status),
    assertion(Status == l_undef),
    z3_reason_unknown(Reason),
    assertion(memberchk(Reason, [timeout, canceled])).   % depends on which part of Z3 stops

% z3_is_consistent/1 and z3_is_implied/1 just fail here.
test(formula_status_undef) :-
    z3_reset,
    pigeonhole_formula(F),
    z3_set_timeout(1),
    z3_formula_status(F, Undecided),
    z3_is_consistent(F, Consistent),
    z3_is_implied(not(F), Implied),
    z3_set_timeout(0),
    z3_formula_status(F, Decided),
    assertion(Undecided == l_undef),
    assertion(Consistent == unknown),
    assertion(Implied == unknown),
    assertion(Decided == l_false).

:- end_tests(z3pl_timeout).

% z3_unsat_core/2 and z3_minimal_core/2.

:- begin_tests(z3pl_cores, [setup(reset_globals), cleanup(free_globals)]).

test(core) :-
    z3_reset,
    z3_unsat_core([a:int > b, b > a, c:int = 1], Core),
    assertion(Core == [a:int > b, b > a]).

test(relative_to_pushed) :-
    z3_reset,
    z3_push(x:int > 5),
    z3_unsat_core([x < 3, y:int = 1, x < 0], Core),
    assertion(memberchk(Core, [[x < 3], [x < 0], [x < 3, x < 0]])).

test(consistent, [fail]) :-
    z3_reset,
    z3_push(x:int > 5),
    z3_unsat_core([x > 7, y:int = 1], _).

test(solver_unchanged) :-
    z3_reset,
    z3_push(x:int > 5),
    raw_solver_scopes(S0),
    z3_unsat_core([x < 3], _),
    raw_solver_scopes(S1),
    assertion(S1 == S0),
    get_global_handle(H),
    z3_swi_foreign:z3_solver_assertions(H, As),
    assertion(As == [x > 5]).                               % no labelled formulas left

test(already_inconsistent) :-
    z3_reset,
    z3_push(x:int > 5, _),
    z3_push(x < 3, l_false),
    z3_unsat_core([y:int = 1], Core),
    assertion(Core == []).

test(prolog_variables) :-
    z3_reset,
    z3_push(X > 10),
    z3_unsat_core([X < 5, Y > X, Y < 0], Core),
    Core = [Lt],
    assertion(Lt == (X < 5)).                               % the formula itself, not a copy

% QuickXplain pushes formulas one at a time; pushed alone, f(a) = f(b) left a, b and f without a
% numeric type, so a = 1 was a type error, which looked like a conflict.
test(minimal_core_types_formulas_together) :-
    z3_reset,
    Formulas = [f(a) = f(b), a = 1, b = 2, f(1) <> f(2)],
    z3_minimal_core(Formulas, Core),
    assertion(Core == Formulas).                            % all four are needed

test(minimal_core_like_qexplain) :-
    Formulas = [a:int = b, b:int = c, c:int = d, d:int = f(a), e:int = f(b), f(a:int) > f(d:int)],
    z3_reset,
    z3_minimal_core(Formulas, Core),
    z3_reset,
    qexplain(z3_push, Formulas, Expected),
    assertion(Core == Expected).

test(explain) :-
    z3_reset,
    z3_explain([x:int > 5, y:int = 1, x < 3], Core),
    assertion(Core == [x:int > 5, x < 3]).

% The timeout is for the forall, which Z3 can work on without end.
test(explain_minimal, [cleanup(z3_set_timeout(0)),
                       forall(member(Fs-Core-Minimal,
                                     [ [x:int > 5, y:int = 1, x < 3]-[x:int > 5, x < 3]-yes,
                                       % Z3 cannot decide whether the forall is consistent by itself.
                                       [forall([k:int], g(k) > k), x:int > 5, x < 3]-[x:int > 5, x < 3]-yes,
                                       [forall([k:int], g(k) > k), g(0) < 0]-_-unknown ])),
                       true(C-M =@= Core-Minimal)]) :-
    z3_reset,
    z3_set_timeout(50),
    z3_explain(Fs, C, M),
    ( var(Core) -> Core = C ; true ).

test(explain_minimal_given, [cleanup(z3_set_timeout(0))]) :-
    z3_reset,
    z3_set_timeout(50),
    z3_explain([x:int > 5, x < 3], _, yes),
    \+ z3_explain([forall([k:int], g(k) > k), g(0) < 0], _, yes),
    z3_explain([forall([k:int], g(k) > k), g(0) < 0], _, unknown).

test(explain_minimal_pushed_inconsistent, true(Core-Minimal == []-yes)) :-
    z3_reset,
    z3_push(x:int > 5),
    z3_push(x < 3, _),
    z3_explain([y:int = 1], Core, Minimal).

test(explain_consistent, [fail]) :-
    z3_reset,
    z3_explain([x:int > 1, x < 3], _).

test(explain_relative_to_pushed) :-
    z3_reset,
    z3_push(x:int > 5),
    z3_explain([y:int = 1, x < 3], Core),
    assertion(Core == [x < 3]).

% Earlier formulas are preferred: of two that conflict, the earlier one is kept.
test(relax_prefers_earlier, [forall(member(Fs-Kept, [[x:int > 5, x < 3, y:int = 1]-[x:int > 5, y:int = 1],
                                                       [x:int < 3, x > 5, y:int = 1]-[x:int < 3, y:int = 1]]))]) :-
    z3_reset,
    z3_relax(Fs, K),
    assertion(K == Kept).

test(relax_consistent) :-
    z3_reset,
    z3_relax([x:int > 1, x < 3], Kept),
    assertion(Kept == [x:int > 1, x < 3]).

% Like z3_explain, z3_relax types the formulas together (qrelax(z3_push, ...) drops f(a) = f(b) here).
test(relax_types_formulas_together) :-
    z3_reset,
    z3_relax([f(a) = f(b), a = 1, b = 2, f(1) <> f(2)], Kept),
    assertion(Kept == [f(a) = f(b), a = 1, b = 2]).

test(explain_and_relax_leave_solver_unchanged) :-
    z3_reset,
    z3_push(x:int > 5),
    raw_solver_scopes(S0),
    z3_explain([x < 3], _),
    z3_relax([x < 3, x < 9], _),
    raw_solver_scopes(S1),
    assertion(S1 == S0),
    get_global_handle(H),
    z3_swi_foreign:z3_solver_assertions(H, As),
    assertion(As == [x > 5]).

test(explain_prolog_variables) :-
    z3_reset,
    z3_explain([X > 10, X < 5, Y > 0], Core),
    assertion(Core == [X > 10, X < 5]),                     % the caller's terms, not copies
    assertion(var(Y)).

test(explain_empty, [fail]) :-
    z3_reset,
    z3_explain([], _).

test(relax_empty) :-
    z3_reset,
    z3_relax([], Kept),
    assertion(Kept == []).

% If the formulas pushed so far conflict by themselves, none of the new ones is to blame.
test(explain_pushed_inconsistent) :-
    z3_reset,
    z3_push(x:int > 1),
    z3_push(x < 0, _),
    z3_explain([y:int > 0], Core),
    assertion(Core == []).

test(relax_pushed_inconsistent) :-
    z3_reset,
    z3_push(x:int > 1),
    z3_push(x < 0, _),
    z3_relax([y:int > 0], Kept),
    assertion(Kept == []).

test(explain_two_conflicts) :-
    z3_reset,
    z3_explain([x:int > 5, y:int > 5, x < 3, y < 3], Core),
    assertion(Core == [x:int > 5, x < 3]).

test(relax_two_conflicts) :-
    z3_reset,
    z3_relax([x:int > 5, y:int > 5, x < 3, y < 3], Kept),
    assertion(Kept == [x:int > 5, y:int > 5]).

% Formulas that are not well typed together are an error, not a conflict.
test(explain_type_error, [error(type_error(well_typed_formulas, _))]) :-
    z3_reset,
    z3_explain([x:int > 1, x = true], _).

test(relax_type_error, [error(type_error(well_typed_formulas, _))]) :-
    z3_reset,
    z3_relax([x:int > 1, x = true], _).

test(type_error_leaves_solver_unchanged) :-
    z3_reset,
    z3_push(y:int > 5),
    raw_solver_scopes(S0),
    catch(z3_relax([x:int > 1, x = true], _), error(type_error(_, _), _), true),
    raw_solver_scopes(S1),
    assertion(S1 == S0),
    z3_push(y < 9).

% Randomized checks against the definitions, over small sets of integer bounds:
%   z3_explain: the core is inconsistent, and removing any formula makes it consistent;
%   z3_relax: the kept formulas are consistent, and adding any other one makes them inconsistent;
%   both return a sublist of the input, in its order.

random_bound(F) :-
    random_member(V, [x, y]),
    random_between(0, 5, K),
    random_member(Op, [>, <, >=, =<, =, <>]),
    F0 =.. [Op, V:int, K],
    F = F0.

random_bounds(Fs) :-
    random_between(1, 6, N),
    length(Fs, N),
    maplist(random_bound, Fs).

consistent_formulas(Fs) :-
    Conjunction =.. [and, true | Fs],
    \+ \+ z3_push(Conjunction).

sublist_of([], _).
sublist_of([X|Xs], [Y|Ys]) :- ( X == Y -> sublist_of(Xs, Ys) ; sublist_of([X|Xs], Ys) ).

test(random_explain_minimal, [setup(set_random(seed(3)))]) :-
    forall(between(1, 60, _),
           (   random_bounds(Fs),
               z3_reset,
               (   z3_explain(Fs, Core)
               ->  assertion(sublist_of(Core, Fs)),
                   assertion(\+ consistent_formulas(Core)),
                   assertion(forall(select(_, Core, Rest), consistent_formulas(Rest)))
               ;   assertion(consistent_formulas(Fs))
               )
           )).

test(random_relax_maximal, [setup(set_random(seed(4)))]) :-
    forall(between(1, 60, _),
           (   random_bounds(Fs),
               z3_reset,
               z3_relax(Fs, Kept),
               assertion(sublist_of(Kept, Fs)),
               assertion(consistent_formulas(Kept)),
               assertion(forall(( member(F, Fs), \+ (member(K, Kept), K == F) ),
                                \+ consistent_formulas([F|Kept])))
           )).

:- end_tests(z3pl_cores).

% A sort annotation in a formula outside the core gives the core's symbols their sorts.
:- begin_tests(z3pl_minimal_core_types, [setup(reset_globals), cleanup(free_globals)]).

test(annotation_outside_core) :-
    z3_reset,
    z3_minimal_core([x:bv(8) = z, bvugt(x, 5), bvult(x, 3)], Core),
    assertion(Core == [bvugt(x, 5), bvult(x, 3)]).

:- end_tests(z3pl_minimal_core_types).

% z3_optimize/2.

:- begin_tests(z3pl_optimize, [setup(reset_globals), cleanup(free_globals)]).

test(maximize) :-
    z3_reset,
    z3_push(x:int >= 0 and y:int >= 0 and x + y =< 10),
    z3_optimize([maximize(2*x + y)], M),
    assertion(M.constants == [x = 10, y = 0]),
    assertion(M.objectives == [maximize(2*x + y) = 20]).

test(soft) :-
    z3_reset,
    z3_push(not(p:bool and q:bool)),
    z3_optimize([soft(p, 2), soft(q)], M),
    assertion(M.objectives == [soft(p, 2) = true, soft(q) = false]).

% Symbols that only appear in objectives are typed and declared.
test(new_symbols) :-
    z3_reset,
    z3_push(x:int >= 0 and x =< 3),
    z3_optimize([soft(z:int =< 1), maximize(x + z)], M),
    assertion(M.objectives == [soft(z:int =< 1) = true, maximize(x + z) = 4]).

test(inconsistent, [fail]) :-
    z3_reset,
    z3_push(x:int > 0, _),
    z3_push(x < 0, _),
    z3_optimize([maximize(x)], _).

test(solver_unchanged) :-
    z3_reset,
    z3_push(x:int > 0),
    raw_solver_scopes(S0),
    z3_optimize([maximize(x), soft(y:int = 1)], _),
    raw_solver_scopes(S1),
    assertion(S1 == S0),
    get_global_handle(H),
    z3_swi_foreign:z3_solver_assertions(H, As),
    assertion(As == [x > 0]).

test(prolog_variables) :-
    z3_reset,
    z3_push(X >= 0),
    z3_push(X =< 5),
    z3_optimize([maximize(X)], M),
    M.objectives = [Objective = Value],
    assertion(Objective == maximize(X)),                    % the caller's variable, not a copy
    assertion(Value == 5).

:- end_tests(z3pl_optimize).

% Arrays through z3.pl's type inference.

:- begin_tests(z3pl_arrays, [setup(reset_globals), cleanup(free_globals)]).

test(model_and_round_trip) :-
    z3_reset,
    z3_push(select(a:array(int, int), 1) = 5),
    z3_push(select(a, 2) = 7),
    z3_model(M),
    memberchk(a = V, M.constants),
    z3_reset,
    z3_push(b:array(int, int) = V),
    assertion(z3_is_implied(select(b, 1) = 5 and select(b, 2) = 7)).

test(inferred_types) :-
    z3_reset,
    z3_push(select(store(c, 1, 2.5), i) > 2.0),
    z3_declarations(Ds),
    assertion(memberchk((c/0):array(int, real), Ds)),
    assertion(memberchk((i/0):int, Ds)).

% An array whose element type is never determined gets an uninterpreted element sort.
test(unknown_element_sort) :-
    z3_reset,
    z3_push(a:array(int, _) = b),
    z3_declarations(Ds),
    assertion(memberchk((a/0):array(int, uninterpreted), Ds)).

test(type_error) :-
    z3_reset,
    z3_push(select(e:array(int, int), "x") = 1, R),
    assertion(R == l_type_error).

:- end_tests(z3pl_arrays).

% Quantifiers through z3.pl: bound variables are typed in scope, and not declared.

:- begin_tests(z3pl_solver_depth, [setup(reset_globals), cleanup(free_globals)]).

% After resolving, Z3's scopes match the pushes on the current branch.
depth_matches :-
    resolve_solver_depth(D),
    raw_solver_scopes(N),
    assertion(D == N).

% Backtracking to a point between two pushes, after a consistency check, undoes the later push.
% (z3_is_consistent/1 and z3_is_implied/1 popped Z3 without lowering solver_depth, so x = 7
% stayed asserted.)
test(check_then_backtrack, [forall(member(Check, [z3_is_consistent(x > 5), z3_is_implied(x > -1)]))]) :-
    z3_reset,
    z3_push(x:int > 0),
    call(Check),
    depth_matches,
    z3_push(x < 10),
    member(K, [1, 2]),
    (   K == 1
    ->  z3_push(x = 7), fail
    ;   true
    ),
    assertion(z3_is_consistent(x = 3)),
    depth_matches.

% The checks push nothing; their formulas' types stay, as Z3 keeps the declarations.
test(checks_leave_nothing) :-
    z3_reset,
    z3_push(x:int > 0),
    z3_is_consistent(y:int > 0),               % not in assertion/1, which would undo the types
    z3_is_implied(x > -1),
    \+ z3_is_consistent(x < 0),
    \+ z3_is_implied(x > 3),
    depth_matches,
    get_global_handle(H),
    z3_swi_foreign:z3_solver_assertions(H, As),
    assertion(As == [x > 0]),
    z3_push(y:real > 0.5, Status),               % y is an int, from the check above
    assertion(Status == l_type_error).

% After backtracking, z3_check/1, z3_eval/2 and z3_model/1 see only the current branch.
test(no_stale_assertions) :-
    z3_reset,
    z3_push(x:int > 0),
    (   z3_push(x < 0, _), fail
    ;   true
    ),
    z3_check(S), assertion(S == l_true),
    z3_eval(x, V), assertion(V > 0),
    z3_model(M), assertion(memberchk(x = _, M.constants)).

:- end_tests(z3pl_solver_depth).

:- begin_tests(z3pl_division, [setup(reset_globals), cleanup(free_globals)]).

test(mixed_is_real_division) :-
    z3_reset,
    z3_push(x:int = 3),
    assertion(z3_is_implied(x / 2.0 = 1.5)),
    assertion(z3_is_implied(1.5 / x = 0.5)).

test(integers_divide_as_integers) :-
    z3_reset,
    z3_push(x:int = 7),
    assertion(z3_is_implied(x / 2 = 3)).

:- end_tests(z3pl_division).

:- begin_tests(z3pl_smtlib2, [setup(reset_globals), cleanup(free_globals)]).

test(export_after_backtracking) :-
    z3_reset,
    z3_push(x:int > 2),
    (   z3_push(y:int > x), fail
    ;   true
    ),
    z3_smtlib2(S),
    assertion(sub_string(S, _, _, _, "(assert (> x 2))")),
    assertion(\+ sub_string(S, _, _, _, "y")).

% Each use of a declared symbol is annotated with its sort, so that z3_push types it as the script did.
test(formulas_annotated) :-
    z3_smtlib2_formulas("(declare-const r Real) (declare-fun f (Int) Real) (assert (> r 2.0)) (assert (= r (f 3)))", Fs),
    assertion(Fs == [r:real > 2.0, r:real = f(3:int):real]).

% A bound variable shadows a constant of the same name.
test(quantifier_shadowing) :-
    z3_smtlib2_formulas("(declare-const x Int) (declare-fun h (Int) Int) (assert (forall ((x Int)) (> (h x) x))) (assert (= x 5))", Fs),
    assertion(Fs == [forall([x:int], h(x:int):int > x), x:int = 5]).

test(round_trip) :-
    z3_reset,
    z3_push(x:int > 2 and x < 4),
    z3_push(r:real = int2real(x) / 2.0),
    z3_push(s:string = str_concat("a", "b")),
    z3_push(q:float16 = fp_add(rne, fp_value(1, float16), fp_value(1, float16))),
    z3_smtlib2(S),
    z3_reset,
    z3_push_smtlib2(S),
    z3_model(M),
    assertion(memberchk(x = 3, M.constants)),
    assertion(memberchk(r = 3r2, M.constants)),
    assertion(memberchk(s = "ab", M.constants)),
    assertion(memberchk(q = fp_value(2.0, float16), M.constants)).

test(uninterpreted_sorts) :-
    z3_reset,
    z3_push_smtlib2("(declare-sort U 0) (declare-const a U) (declare-const b U) (declare-fun g (U) Int) (assert (distinct a b)) (assert (> (g a) (g b)))"),
    assertion(z3_is_implied(a <> b)).

test(inconsistent_fails, [fail]) :-
    z3_reset,
    z3_push(x:int > 5),
    z3_push_smtlib2("(declare-const x Int) (assert (< x 2))").

% Enumeration sorts are declared, and keep their values distinct, even after earlier pushes.
test(enumerations) :-
    z3_reset,
    z3_push(y:int > 0),
    z3_push_smtlib2("(declare-datatypes ((shade 0)) (((light) (dark)))) (declare-const s shade) (assert (not (= s light)))"),
    assertion(z3_is_implied(s = dark)),
    z3_enum_declarations(Ds),
    assertion(memberchk((dark/0):shade, Ds)).

test(enumeration_round_trip) :-
    z3_reset,
    z3_declare_enum(tone, [high, low]),
    z3_push(t:tone = high),
    z3_smtlib2(S),
    z3_reset,
    z3_push_smtlib2(S),
    assertion(z3_is_implied(t <> low)).

% => used to become an uninterpreted function.
test(implication, [fail]) :-
    z3_reset,
    z3_push_smtlib2("(declare-const p Bool) (declare-const q Bool) (assert p) (assert (=> p q)) (assert (not q))").

test(implication_chain) :-
    z3_smtlib2_formulas("(declare-const p Bool) (declare-const q Bool) (assert (=> p q p))", Fs),
    assertion(Fs == [implies(p:bool, implies(q:bool, p:bool))]).

test(implication_round_trip) :-
    z3_reset,
    z3_push(a -> b),
    z3_smtlib2(S),
    z3_reset,
    z3_push_smtlib2(S),
    z3_push(a),
    assertion(z3_is_implied(b)).

% So did Z3 operations that formulas do not have. Now they are errors.
test(unsupported_operation, [forall(member(F-Op, ["(= (abs x) 7)"-abs/1,
                                                  "(= (bvcomp b b) #b1)"-bvcomp/2,
                                                  "(forall ((y Int)) (>= (abs y) x))"-abs/1])),
                             error(domain_error(supported_smtlib2_operation, Op))]) :-
    format(string(S), "(declare-const x Int) (declare-const b (_ BitVec 8)) (assert ~s)", [F]),
    z3_smtlib2_formulas(S, _).

% A function that a script declares under a reserved name used to get the built-in meaning.
test(reserved_function, [forall(member(Name, [minus, power, isoneof, algebraic])),
                         error(permission_error(declare, function, Name))]) :-
    format(string(S), "(declare-fun ~w (Int Int) Int) (assert (= (~w 5 3) 7))", [Name, Name]),
    z3_push_smtlib2(S).

test(reserved_constant, [forall(member(F, ["(= rne 7)", "(forall ((rne Int)) (= (f rne) rne))"])),
                         error(permission_error(declare, constant, rne))]) :-
    format(string(S), "(declare-const rne Int) (declare-fun f (Int) Int) (assert ~s)", [F]),
    z3_push_smtlib2(S).

% A sort that a script declares under a built-in sort's name used to become the built-in sort.
test(reserved_sort, [forall(member(Name-S, [
          regex-"(declare-sort regex 0) (declare-const a regex) (assert (= a a))",
          real-"(declare-sort real 0) (declare-const a (Array Int real)) (assert (= a a))",
          float32-"(declare-sort float32 0) (assert (forall ((x float32) (y float32)) (= x y)))",
          string-"(declare-datatypes ((string 0)) (((k1) (k2)))) (declare-const a string) (assert (= a k1))",
          integer-"(declare-sort integer 0) (declare-datatypes ((w 0)) (((k (fld integer))))) (declare-const a w) (assert (= a a))"])),
                     error(permission_error(declare, sort, Name))]) :-
    z3_push_smtlib2(S).

% A datatype used only in a field of another, or in an array, used to become an uninterpreted sort, so these
% inconsistent scripts were accepted.
test(nested_datatypes, [forall(member(S, [
          "(declare-datatypes ((b 0)) (((b1)))) (declare-datatypes ((a 0)) (((mka (fb b)))))
           (declare-const x a) (declare-const y a) (assert (not (= x y)))",
          "(declare-datatypes ((b 0)) (((b1)))) (declare-const x (Array Int b)) (declare-const y (Array Int b))
           (assert (not (= x y)))",
          "(declare-datatypes ((b 0)) (((b1)))) (declare-datatypes ((a 0)) (((mka (fb (Array Int b))))))
           (declare-const x a) (declare-const y a) (assert (not (= x y)))"]))]) :-
    z3_reset,
    assertion(\+ z3_push_smtlib2(S)),
    z3_datatypes(Ds),
    assertion(memberchk(datatype(b, [b1]), Ds)).

% Datatypes that refer to each other are declared together, after the ones they use inside arrays.
test(datatype_order) :-
    z3_reset,
    z3_push_smtlib2("(declare-datatypes ((e 0)) (((e1) (e2))))
                     (declare-datatypes ((t 0) (f 0)) (((node (m (Array Int e)) (kids f))) ((nil) (cons (hd t) (tl f)))))
                     (declare-const x t) (assert (= (select (m x) 3) e2)) (assert (not (= (kids x) nil)))"),
    assertion(z3_is_implied(select(m(x:t), 3) = e2)),
    assertion(z3_is_implied(is_cons(kids(x:t)))),
    z3_datatypes(Ds),
    assertion(length(Ds, 3)).

% A script's own sort with the name of a datatype declared before used to become that datatype.
test(sort_named_as_datatype, [forall(member(S, [
          "(declare-sort color 0) (declare-const a color) (declare-const b color) (declare-const c color)
           (assert (distinct a b c))",
          "(declare-sort color 0) (assert (exists ((a color) (b color) (c color)) (distinct a b c)))",
          "(declare-sort color 0) (declare-datatypes ((w 0)) (((mkw (fc color))))) (declare-const a w) (assert (= a a))"])),
                              error(permission_error(declare, sort, color))]) :-
    z3_reset,
    z3_declare_enum(color, [red, green]),
    z3_push_smtlib2(S).

% Such sorts used to lose their parameters, so different ones became the same.
test(unsupported_sort, [forall(member(Sort-S, [
          '(Array Int Real Int)'-"(declare-const a (Array Int Real Int)) (assert (= (select a 1 2.0) 3))",
          '(Seq Int)'-"(declare-const a (Seq Int)) (assert (= a a))",
          '(Seq Int)'-"(declare-fun f ((Array Int (Seq Int))) Int) (declare-const a (Array Int (Seq Int))) (assert (= (f a) 1))",
          'P'-"(declare-sort P 1) (declare-const a (P Int)) (declare-const b (P Bool)) (assert (= a a)) (assert (= b b))"])),
                        error(domain_error(supported_smtlib2_sort, Sort))]) :-
    z3_reset,
    z3_push_smtlib2(S).

test(enumeration_values_in_another_order) :-
    z3_reset,
    z3_declare_enum(shade, [light, dark]),
    z3_push_smtlib2("(declare-datatypes ((shade 0)) (((dark) (light)))) (declare-const s shade) (assert (not (= s light)))"),
    assertion(z3_is_implied(s = dark)).

% An exported script could not declare these.
test(smtlib2_sort_names, [forall(member(Name, ['Int', 'BitVec', 'Float32'])), error(domain_error(sort, Name))]) :-
    z3_reset,
    z3_push(not(a:array(int, Name) = b)).

test(smtlib2_sort_names_datatype, [forall(member(Name, ['Int', 'BitVec', 'Float32'])),
                                   error(permission_error(declare, datatype, Name))]) :-
    z3_reset,
    z3_declare_enum(Name, [yes, no]).

test(smtlib2_sort_names_field, [error(domain_error(sort, 'Int'))]) :-
    z3_reset,
    z3_declare_datatype(d, [c(a:'Int')]).

% (Z3's parser refuses bool itself.)
test(reserved_sort_names, [forall(member(Name, [boolean, int, integer, real, string, regex, float16, float32,
                                                 float64, float128, roundingmode, float, double])),
                           error(permission_error(declare, sort, Name))]) :-
    format(string(S), "(declare-sort ~w 0) (declare-const a ~w) (assert (= a a))", [Name, Name]),
    z3_push_smtlib2(S).

% Names that only make sorts with arguments, as in array(int, real), can be sorts of their own.
test(sort_round_trip, [forall(member(Sort, [mine, fp, array]))]) :-
    z3_reset,
    z3_push(not(a:Sort = b)),
    z3_smtlib2(S),
    z3_reset,
    z3_push_smtlib2(S),
    assertion(\+ z3_push(a = b)).

% The names of built-in functions can still be constants.
test(constant_named_as_function) :-
    z3_reset,
    z3_push_smtlib2("(declare-const power Int) (assert (= power 7))"),
    assertion(z3_is_implied(power = 7)).

% Sorts inside formulas are not operations, and neither are bound variables.
test(sorts_and_bound_variables) :-
    z3_reset,
    z3_push_smtlib2("(declare-sort U 0) (declare-const u U) (declare-const a (Array U Int)) (declare-const r Real)
                     (declare-const f (_ FloatingPoint 8 24))
                     (assert (= a ((as const (Array U Int)) 3)))
                     (assert (forall ((y Int)) (exists ((z Int)) (> z y))))
                     (assert (= f ((_ to_fp 8 24) RNE r)))"),
    assertion(z3_is_implied(select(a, u) = 3)).

% The constants of a script can come from the variables of an earlier session: new variables differ.
test(variables_of_earlier_session) :-
    z3_reset,
    z3_push(X:int > 3 and X < 5),
    z3_smtlib2(S),
    z3_reset,
    z3_push_smtlib2(S),
    z3_push(Y:int = 1),
    z3_eval(Y, V),
    assertion(V == 1).

:- end_tests(z3pl_smtlib2).

% Names go to Z3, and come back, as UTF-8. Those with characters outside Latin-1 used to crash, or to be cut
% short, so that different names were taken for the same one.
:- begin_tests(z3pl_unicode_names, [setup(reset_globals), cleanup(free_globals)]).

test(different_names) :-
    z3_reset,
    z3_push('λx':int = 1 and 'λy':int = 2 and 'é':int = 3 and '😀':int = 4),
    z3_model(M),
    msort(M.constants, Cs),
    msort(['λx' = 1, 'λy' = 2, 'é' = 3, '😀' = 4], Expected),
    assertion(Cs == Expected).

test(many_names) :-
    z3_reset,
    findall(X:int = I, (between(1, 200, I), atom_concat('λ', I, X)), Equalities),
    F =.. [and|Equalities],
    z3_push(F),
    assertion(z3_is_implied('λ1' + 'λ200' = 201)).

test(functions) :-
    z3_reset,
    z3_push('λ'(1) = 2 and 'μ'(1) = 3),
    z3_eval('λ'(1) + 'μ'(1), V),
    assertion(V == 5),
    z3_model(M),
    assertion(memberchk(('λ'/1 = else) = _, M.functions)).

test(enum) :-
    z3_reset,
    z3_declare_enum('χρώμα', ['κόκκινο', 'μπλε']),
    z3_push(x:'χρώμα' <> 'μπλε'),
    z3_eval(x, V),
    assertion(V == 'κόκκινο').

test(datatype) :-
    z3_reset,
    z3_declare_datatype('木', ['葉', '枝'('左':int, '右':'木')]),
    z3_push(t:'木' = '枝'(1, '葉')),
    assertion(z3_is_implied('左'(t) = 1 and 'is_枝'(t))),
    z3_eval(t, V),
    assertion(V == '枝'(1, '葉')),
    z3_datatypes(Ds),
    assertion(Ds == [datatype('木', ['葉', '枝'('左':int, '右':'木')])]).

test(uninterpreted_sort) :-
    z3_reset,
    z3_push(a:'Ω' <> b:'Ω'),
    z3_declarations(Ds),
    assertion(memberchk((a/0):'Ω', Ds)).

test(smtlib2_round_trip) :-
    z3_reset,
    z3_push('ξ':int = 1 and forall(['ξ':int], 'ф'('ξ') = 'ξ')),
    z3_smtlib2(S),
    z3_reset,
    z3_push_smtlib2(S),
    assertion(z3_is_implied('ф'(3) = 3 and 'ξ' = 1)).

:- end_tests(z3pl_unicode_names).

:- begin_tests(z3pl_datatypes, [setup(reset_globals), cleanup(free_globals)]).

test(list) :-
    z3_reset,
    z3_declare_datatype(list, [nil, cons(head:int, tail:list)]),
    z3_push(l:list = cons(1, cons(2, nil))),
    assertion(z3_is_implied(head(tail(l)) = 2)),
    assertion(z3_is_implied(is_cons(l))).

test(model) :-
    z3_reset,
    z3_declare_datatype(list, [nil, cons(head:int, tail:list)]),
    z3_push(is_cons(t:list) and head(t) > 5 and is_nil(tail(t))),
    z3_model(M),
    M.constants = [t = cons(N, nil)],           % not in assertion/1, which would undo the binding
    assertion(N > 5).

% Constructors are distinct and injective, with no axioms to write.
test(free_constructors) :-
    z3_reset,
    z3_declare_datatype(list, [nil, cons(head:int, tail:list)]),
    assertion(z3_is_implied(cons(1, nil) <> nil)),
    assertion(z3_is_implied(implies(cons(a:int, nil) = cons(b:int, nil), a = b))).

% Type inference knows the datatype's functions: a field of the wrong sort is a type error.
test(typed) :-
    z3_reset,
    z3_declare_datatype(list, [nil, cons(head:int, tail:list)]),
    z3_push(cons("s", nil) = l:list, Status),
    assertion(Status == l_type_error).

% Declared in the middle of a query, after a push, the datatype's functions are typed at once.
test(declared_mid_query) :-
    z3_reset,
    z3_push(n:int > 0),
    z3_declare_datatype(tree, [leaf, node(left:tree, value:int, right:tree)]),
    z3_push(t:tree = node(leaf, n, leaf)),
    assertion(z3_is_implied(value(t) > 0)).

test(mutual_recursion) :-
    z3_reset,
    z3_declare_datatypes([expr-[num(val:int), block(body:stmt)], stmt-[skip, eval(e:expr)]]),
    z3_push(x:expr = block(eval(num(3)))),
    assertion(z3_is_implied(val(e(body(x))) = 3)).

test(reserved_name, [error(permission_error(declare, function, select))]) :-
    z3_reset,
    z3_declare_datatype(bad, [select(a:int)]).

test(improper_constructor_list, [error(type_error(_, _))]) :-
    z3_reset,
    z3_declare_datatype(bad, [select(a:int)|other]).

test(partial_constructor_list, [error(instantiation_error)]) :-
    z3_reset,
    z3_declare_datatype(bad, [select(a:int), other|_]).

% The constants of such a sort could not be used with the datatype's values.
test(sort_in_use, [forall(member(Declare, [z3_declare_enum, z3_declare_datatype])),
                   error(permission_error(declare, datatype, tint))]) :-
    z3_reset,
    z3_push(x:tint = y),
    call(Declare, tint, [red, green]).

test(sort_in_use_by_field, [error(permission_error(declare, datatype, b))]) :-
    z3_reset,
    z3_declare_datatype(a, [mka(fb:b)]),
    z3_declare_datatype(b, [b1, b2]).

test(sort_use_undone) :-
    z3_reset,
    \+ \+ z3_push(x:tint = y),
    z3_declare_enum(tint, [red, green]),
    z3_push(not(x:tint = red)),
    assertion(z3_is_implied(x = green)).

% These were accepted, but algebraic(1, 2), for example, was then an error in a formula.
test(reserved_special_form, [forall(member(Name, [algebraic, bv_numeral, mk_numeral, mk_unsigned_int64])),
                             error(permission_error(declare, function, Name))]) :-
    z3_reset,
    z3_declare_datatype(bad, [c(Name:int), other]).

% A constructor without fields can have the name of a built-in function, and be read back from SMT-LIB2.
test(constant_constructor_named_as_function,
     [forall(( member(Name, [algebraic, bv_numeral, mk_numeral, mk_unsigned_int64, select, power]),
               member(Declare, [z3_declare_enum, z3_declare_datatype]) ))]) :-
    z3_reset,
    call(Declare, kind, [Name, other]),
    z3_push(x:kind = Name),
    z3_smtlib2(S),
    z3_reset,
    z3_push_smtlib2(S),
    assertion(z3_is_implied(x = Name)),
    assertion(\+ z3_is_consistent(x = other)).

test(reserved_constant_constructor, [error(permission_error(declare, constant, true))]) :-
    z3_reset,
    z3_declare_datatype(bad, [true, other(a:int)]).

test(reserved_constructor_with_fields, [error(permission_error(declare, function, algebraic))]) :-
    z3_reset,
    z3_declare_datatype(bad, [algebraic(a:int, b:int)]).

test(reserved_constructor_in_script, [error(permission_error(declare, function, algebraic))]) :-
    z3_reset,
    z3_push_smtlib2("(declare-datatypes ((num 0)) (((algebraic (a Int)) (other)))) (declare-const x num) (assert (= x other))").

test(listed) :-
    z3_reset,
    z3_declare_datatype(point, [point(x:real, y:real)]),
    z3_declare_enum(color, [red, green]),
    z3_datatypes(Ds),
    msort(Ds, Sorted),
    assertion(Sorted == [datatype(color, [red, green]), datatype(point, [point(x:real, y:real)])]).

test(smtlib2_import) :-
    z3_reset,
    z3_push_smtlib2("(declare-datatypes ((L 0)) (((lnil) (lcons (lhd Int) (ltl L))))) (declare-const z L) (assert ((_ is lcons) z)) (assert (= (lhd z) 4))"),
    z3_model(M),
    assertion(M.constants == [z = lcons(4, lnil)]).

test(smtlib2_round_trip) :-
    z3_reset,
    z3_declare_datatype(list, [nil, cons(head:int, tail:list)]),
    z3_push(l:list = cons(5, nil)),
    z3_smtlib2(S),
    z3_reset,
    z3_push_smtlib2(S),
    assertion(z3_is_implied(head(l) = 5)).

% Z3 could not tell the constant head from the field head in the text. The formulas are fine, and stay.
test(smtlib2_ambiguous_name) :-
    z3_reset,
    z3_declare_datatype(list, [nil, cons(head:int, tail:list)]),
    z3_push(head:int = head(l:list) and head > 3),
    catch(z3_smtlib2(_), error(Error, _), true),
    assertion(Error == domain_error(unambiguous_smtlib2_name, head)),
    assertion(z3_is_implied(head(l) > 3)).

% With z3_label/1, Z3 finds lists of a given shape.
test(label) :-
    z3_reset,
    z3_declare_datatype(list, [nil, cons(head:int, tail:list)]),
    z3_push(L = cons(X, cons(Y, nil))),
    z3_push(X:int > 0 and Y:int > 0 and X + Y = 3),
    findall(L, z3_label([L]), Ls),
    msort(Ls, Sorted),
    assertion(Sorted == [cons(1, cons(2, nil)), cons(2, cons(1, nil))]).

:- end_tests(z3pl_datatypes).

:- begin_tests(z3pl_label, [setup(reset_globals), cleanup(free_globals)]).

test(all_solutions) :-
    z3_reset,
    findall(X-Y, (z3_push(X:int > 0 and Y:int > 0 and X + Y = 5), z3_label([X, Y])), L),
    msort(L, Sorted),
    assertion(Sorted == [1-4, 2-3, 3-2, 4-1]).

test(bound_elements_left_alone) :-
    z3_reset,
    findall(X, (z3_push(X:int > 2 and X < 5), Y = 1, z3_label([X, Y])), L),
    msort(L, Sorted),
    assertion(Sorted == [3, 4]).

test(only_the_given_variables) :-
    z3_reset,
    findall(X-U, (z3_push(X:int >= 0 and X < 2 and U:int > 7), z3_label([X])), L),
    assertion(length(L, 2)),
    forall(member(_-U, L), assertion(var(U))).

test(irrational) :-
    z3_reset,
    z3_push(Q:real * Q = 2.0 and Q > 0.0),
    z3_label([Q]),
    assertion(Q = algebraic(_, root([-2, 0, 1], 2))).

% Fractions used to be given as N/D, which means integer division in a formula: no value ever satisfied
% the formulas, and z3_label/1 went on forever.
test(fractions, [forall(member(N-Value, [1-1r3, -1-(-1r3), 7-7r3]))]) :-
    z3_reset,
    z3_push(3 * X:real = N),
    findall(X, call_with_time_limit(10, z3_label([X])), Xs),
    assertion(Xs == [Value]).

test(big_fraction) :-
    z3_reset,
    z3_push(X:real * 3000000000000000000000000000001 = 1),
    findall(X, call_with_time_limit(10, z3_label([X])), Xs),
    assertion(Xs == [1r3000000000000000000000000000001]).

test(fraction_in_datatype) :-
    z3_reset,
    z3_declare_datatype(box, [box(content:real)]),
    z3_push(B:box = box(1r3)),
    findall(B, z3_label([B]), Bs),
    assertion(Bs == [box(1r3)]).

% A whole-number real inside a value used to be given as an integer, which type inference rejects there.
test(reals_in_values, [forall(member(Sort-Value, [point-point(1.0, 2.0),
                                                  point-point(int2real(100000000000000000000), 1r3),
                                                  array(int, real)-const_array(int, 2.0),
                                                  array(real, int)-store(const_array(real, 1), 2.0, 7),
                                                  array(int, point)-const_array(int, point(3.0, -4.0))]))]) :-
    z3_reset,
    z3_declare_datatype(point, [point(x:real, y:real)]),
    z3_push(V:Sort = Value),
    findall(V, z3_label([V]), Vs),
    assertion(Vs == [Value]).

test(real_function_arguments) :-
    z3_reset,
    z3_push(f(2.0:real):int = 3 and f(5.0) = 7),
    z3_model(M),
    forall(( member(F = V, M.functions), F = f(_) ),
           assertion(z3_is_implied(F = V))),
    assertion(( member(F1 = _, M.functions), F1 = f(A), float(A) )).

% The value of a constant can be used in formulas again.
test(fraction_from_model) :-
    z3_reset,
    z3_push(3 * x:real = 1),
    z3_eval(x, V),
    assertion(z3_is_implied(x = V)).

test(strings) :-
    z3_reset,
    findall(T, (z3_push(str_len(T:string) = 1 and str_lt(T, "b") and str_lt("_", T)), z3_label([T])), L),
    msort(L, Sorted),
    assertion(Sorted == ["`", "a"]).

test(inconsistent, [fail]) :-
    z3_reset,
    z3_push(X:int > 1, _),
    z3_push(X < 0, _),
    z3_label([X]).

test(unconstrained_variable, [error(instantiation_error)]) :-
    z3_reset,
    z3_label([_]).

test(nothing_to_label, [true(N == 1)]) :-
    z3_reset,
    aggregate_all(count, z3_label([]), N).

% Labeling pushes formulas, which are undone on backtracking: afterwards, the solver is as it was.
test(solver_unchanged) :-
    z3_reset,
    z3_push(x:int > 0 and x < 3),
    raw_solver_scopes(S0),
    \+ \+ (z3_push(X:int = x), findall(X, z3_label([X]), _)),
    z3_push(true),
    raw_solver_scopes(S1),
    assertion(S1 =:= S0 + 1).

:- end_tests(z3pl_label).

:- begin_tests(z3pl_quantifiers, [setup((reset_globals, z3_set_timeout(2000))),
                                  cleanup((z3_set_timeout(0), free_globals))]).

global_assertions(As) :- get_global_handle(H), z3_swi_foreign:z3_solver_assertions(H, As).

test(inferred_sort) :-
    z3_reset,
    z3_push(forall([x], f(x) * 0 = x * 0), _),             % x is an int; valid, so decided at once
    global_assertions(As),
    assertion(As == [forall([x:int], f(x) * 0 = x * 0)]),
    z3_declarations(Ds),
    assertion(\+ memberchk((x/0):_, Ds)),                   % the bound x is not a constant
    assertion(memberchk((f/1):int, Ds)).

test(implied) :-
    z3_reset,
    z3_push(forall([x], f(x) = 2 * x), _),
    assertion(z3_is_implied(f(5) = 10)).

% A sort that the body does not determine is uninterpreted.
test(unknown_sort) :-
    z3_reset,
    z3_push(forall([x], x = x), _),
    global_assertions(As),
    assertion(As == [forall([x:uninterpreted], x = x)]).

test(shadowing) :-
    z3_reset,
    z3_push(x:bool),
    z3_push(forall([x:int], x * 0 = 0), _),
    z3_declarations(Ds),
    assertion(memberchk((x/0):bool, Ds)),
    assertion(z3_is_implied(x)).

test(type_error_in_body) :-
    z3_reset,
    z3_push(forall([x:int], x and p), R),
    assertion(R == l_type_error).

% A function defined by a quantifier has an else value that depends on its arguments: it comes back
% as a lambda. (z3_model/1 used to fail here.)
test(model_of_defined_function) :-
    z3_reset,
    z3_push(forall([a:int, b:int], g(a, b) = a - b)),
    z3_model(M),
    assertion(M.functions = [(g/2 = else) = lambda(['x!0':int, 'x!1':int], _)]).

:- end_tests(z3pl_quantifiers).

% IEEE floating point through z3.pl's type inference.

:- begin_tests(z3pl_floating_point, [setup(reset_globals), cleanup(free_globals)]).

test(solve) :-
    z3_push(fp_add(rne, x:float32, fp_value(0.1, float32)) = fp_value(0.3, float32)),
    z3_model(M),
    memberchk(x = fp_value(V, float32), M.constants),
    assertion(abs(V - 0.2) < 1.0e-7).

test(sorts_inferred) :-
    z3_push(fp_lt(fp_add(m, x:float64, y), fp_value(1, float64))),
    z3_declarations(Ds0),
    msort(Ds0, Ds),
    assertion(Ds == [(m/0):roundingmode, (x/0):float64, (y/0):float64]).

% An unbound value is an error, rather than being taken as nan or -inf, and stays unbound.
test(unbound_value, [forall(member(Value, [V, -(V)]))]) :-
    catch(z3_push(x:float32 = fp_value(Value, float32), _), error(E, _), true),
    assertion(E == instantiation_error),
    assertion(var(V)).

% float32 and fp(8, 24) are the same sort.
test(alias) :-
    z3_push(x:float32 = y),
    z3_push(y:fp(8, 24) = fp_value(1.5, float32), Status),
    assertion(Status == l_true).

test(not_associative) :-
    assertion(\+ z3_is_implied(fp_add(rne, fp_add(rne, a:float16, b:float16), c:float16)
                               = fp_add(rne, a, fp_add(rne, b, c)))).

test(model_value_round_trip) :-
    z3_push(fp_is_subnormal(x:float64)),
    z3_model(M),
    memberchk(x = V, M.constants),
    z3_reset,
    z3_push(y:float64 = V),
    assertion(z3_is_implied(fp_is_subnormal(y))).

test(arithmetic_is_type_error) :-
    z3_push((x:float32) + 1 > 2, Status),
    assertion(Status == l_type_error).

test(float_sort_removed, [throws(error(domain_error(sort, float), _))]) :-
    z3_push(x:float > 1.0).

test(quantified) :-
    assertion(z3_is_implied(forall([z:float32], implies(not(fp_is_nan(z)), fp_leq(z, fp_abs(z)))))).

test(unsat_core) :-
    z3_unsat_core([fp_is_nan(x:float32), y:int > 0, fp_eq(x, x)], Core),
    assertion(Core == [fp_is_nan(x:float32), fp_eq(x, x)]).

test(arrays_of_floats) :-
    z3_push(select(a:array(int, float32), 0) = fp_value(2.5, float32)),
    z3_model(M),
    memberchk(a = A, M.constants),
    z3_reset,
    z3_push(b:array(int, float32) = A),
    assertion(z3_is_implied(fp_eq(select(b, 0), fp_value(2.5, float32)))).

% Models with conversions include Z3's function for their unspecified results (such as fp_to_sbv
% of NaN), whose else value depends on its arguments.
test(model_with_conversion) :-
    z3_push(b = fp_to_sbv(rtz, x:float32, 8)),
    z3_model(M),
    memberchk(b = _, M.constants),
    assertion(is_list(M.functions)).

:- end_tests(z3pl_floating_point).


:- begin_tests(enums).

% The names a datatype or enumeration declares used to replace others.
test(datatype_name_clash, [forall(member(Ds-Name, [[shape-[circle(size:real), square(size:real)]]-size/1,
                                                   [s1-[c1(f:int)], s2-[c2(f:int)]]-f/1,
                                                   [s-[c, c]]-c/0,
                                                   [s-[c, d(is_c:int)]]-is_c/1])),
                           error(permission_error(declare, function, Name))]) :-
    z3_reset,
    z3_declare_datatypes(Ds).

test(enum_values_of_another, [error(permission_error(declare, constant, orange))]) :-
    z3_reset,
    z3_declare_enum(color, [red, orange]),
    z3_declare_enum(fruit, [orange, apple]).

test(enum_value_twice, [error(permission_error(declare, constant, red))]) :-
    z3_reset,
    z3_declare_enum(color, [red, red]).

test(enum_value_in_use, [error(permission_error(declare, constant, red))]) :-
    z3_reset,
    z3_push(red:int = 1),
    z3_declare_enum(color, [red]).

% The refused enumeration leaves nothing behind.
test(enum_after_clash) :-
    z3_reset,
    z3_declare_enum(color, [red, orange]),
    catch(z3_declare_enum(fruit, [apple, orange]), error(permission_error(_, _, _), _), true),
    z3_declare_enum(fruit, [apple, pear]),
    z3_push(x:color = orange and y:fruit <> pear),
    assertion(z3_is_implied(y = apple)).

% The names of formulas undone by backtracking are free.
test(names_of_undone_formulas) :-
    z3_reset,
    \+ (z3_push(red:int = 1 and nil:int = 2), fail),
    z3_declare_enum(color, [red, green]),
    z3_declare_datatype(list, [nil, cons(head:int, tail:list)]),
    z3_push(x:color <> green),
    assertion(z3_is_implied(x = red)).

test(enums_basic, [setup(reset_globals), cleanup(free_globals),
                   true(Z == [x=banana])
                  ]) :-
    z3_declare_enum(fruit, [apple, banana, pear]),
    z3_push(x:fruit <> pear),
    z3_is_implied(or(x = banana, x = apple)),
    z3_push(x <> apple),
    z3_model(M),
    Z = M.constants.

test(enum_redeclare, [setup(reset_globals), cleanup(free_globals),
                      error(permission_error(declare, datatype, fruit))]) :-
    z3_declare_enum(fruit, [apple, banana, pear]),
    z3_push(x:fruit <> pear),
    z3_declare_enum(fruit, [pear, apple, banana]),
    z3_push(x <> apple),
    z3_is_implied(x = banana),
    z3_declare_enum(fruit, [apple, banana]).

test(enum_declarations, [setup(reset_globals), cleanup(free_globals),
                          true(DeclSorted == [(black/0):color, (white/0):color])
                        ]) :-
    z3_declare_enum(color, [black, white]),
    z3_enum_declarations(Declarations),
    sort(Declarations, DeclSorted),
    get_global_handle(H),
    z3_enum_declarations_assoc(H, Map),
    assertion(get_assoc(black/0, Map, color)),
    true.

:- end_tests(enums).

:- include(z3_unit_tests).
