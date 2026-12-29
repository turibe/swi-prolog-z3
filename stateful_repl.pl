%%% -*- Mode: Prolog; Module: stateful_repl; -*-.


:- module(stateful_repl, [
              add/1,
              declare_enum/2,
              asserted/1, formulas/1,
              reset/0,
              declarations/1,
              model/1,
              scopes/1,
              decl/1,
              implies/1,
              implied/1,
              consistent/1,
              status/1,
              show_status/0,

              timeout/1,
              reason_unknown/1,
              unsat_core/2,
              explain/2,
              relax/2,
              optimize/2,

              save_formulas/1,
              add_formulas/1,
              smtlib2/1,
              add_smtlib2/1,

              z3_help/0,

              % can this repetition be avoided?
              op(750, xfy, and), % =, >, etc. are 700
              op(751, xfy, or),
              op(740, xfy, <>),  % different-than
              op(739, xfy, <=>), % iff
              op(299, xfy, :)
          ]).

/** <module> Stateful REPL for Z3

Remembers added Z3 formulas and declarations from one query to the next, like the Z3 prompt or the
Python API. (z3.pl, in contrast, shares no state between queries, except for enumeration sorts.)

```prolog
?- add(x:int > 3).
?- add(y = x + 1).
?- implied(y > 4).
true.
?- model(M).
M = model{constants:[x=4, y=5], functions:[]}.
```

Each add/1 type-checks the formula against the types so far, declares its new symbols, and keeps it
only if it is consistent with the formulas added before; otherwise it fails and nothing changes.

*/

:- reexport(z3_regex).           % z3_regex/2

:- use_module(z3_swi_foreign, [
                  z3_assert/2,
                  z3_declarations/2,
                  z3_free_handle/1,
                  z3_model_lists/2,
                  z3_new_handle/1,
                  z3_remove_declaration/3,
                  z3_check/2,
                  z3_declare_datatypes/2,
                  z3_declare_enum/3,
                  z3_datatypes/2,
                  z3_reason_unknown/2,
                  z3_set_timeout/2,
                  z3_solver_pop/3,
                  z3_solver_push/2,
                  z3_solver_scopes/2,
                  z3_solver_smtlib2/2,
                  z3_model_assocs/2
              ]).

:- use_module(z3_utils, [
                  z3_declare_types_for_symbols/3,
                  has_type/2,
                  ground_version/3,
                  remove_type_annotations/2,
                  z3_expand_term/2,
                  add_datatype_declarations/3,
                  check_constant_names/1,
                  uses_sort/2
              ]).

:- use_module(type_inference, [
                  typecheck_term/5
              ]).

% Unsat cores, explanations, relaxations and optimization are delegated to z3.pl (see via_z3pl/3).
:- use_module(z3, [
                  z3_push/1,
                  z3_unsat_core/2,
                  z3_explain/2,
                  z3_relax/2,
                  z3_optimize/2
              ]).

:- use_module(library(assoc)).
:- use_module(library(occurs), [sub_term/2]).

%! z3_help
%  Print help.
z3_help :- format(
          "Z3 repl help:
           add(F)              Add formula F; fails, changing nothing, if F is inconsistent or ill-typed
           declare_enum(N, Vs) Declare the enumeration sort N, with the values Vs
           z3_regex(P, R)      R is the pattern P, such as \"[0-9]+\", as a term for str_in_re/2
           implied(F)          Check if F is implied by the formulas added so far (also implies/1)
           consistent(F)       Check if F is consistent with the formulas added so far
           model(M)            Get a model of the formulas added so far
           formulas(L)         Get the list of formulas added so far, in order (also asserted/1)
           declarations(L)     Get the types of the symbols so far (decl/1 also shows Z3's)
           status(S)           Get the solver status (l_true, l_false, l_undef)
           show_status         Print the number of formulas, the status, and the number of declarations
           scopes(N)           Get the number of solver scopes, one per formula added
           timeout(Ms)         Limit each check to Ms milliseconds (0: no limit)
           reason_unknown(R)   Get why the last check had status l_undef, such as timeout
           unsat_core(Fs, C)   C: a subset of Fs that conflicts with the formulas added so far
           explain(Fs, C)      C: a minimal such subset
           relax(Fs, K)        K: a maximal subset of Fs consistent with them, preferring earlier ones
           optimize(Os, M)     M: a model that is best for the objectives Os (minimize(T), maximize(T),
                               soft(F), soft(F, Weight))
           save_formulas(File) Save the formulas added so far to File
           add_formulas(File)  Add the formulas saved in File
           smtlib2(S)          S: the formulas added so far, as SMT-LIB2
           add_smtlib2(S)      Add the assertions of S, an SMT-LIB2 script, one at a time
           reset               Remove all formulas and declarations (the timeout is kept)~n").

:- initialization(reset_globals).

% fails if the variable does not exist:
get_repl_handle(H) :- nb_current(repl_handle, H).
get_type_map(M) :- nb_current(typecheck_map, M).
set_type_map(M) :- nb_setval(typecheck_map, M).

% The formulas added so far, in the order added.
get_recorded_formulas(L) :- nb_current(recorded_formulas, L).
set_recorded_formulas(L) :- nb_setval(recorded_formulas, L).

record_formula(F) :- get_recorded_formulas(L),
                     append(L, [F], New),
                     set_recorded_formulas(New).

repl_timeout(Ms) :- ( nb_current(repl_timeout, Ms) -> true ; Ms = 0 ).

% we should call reset_globals if there is a chance for the context to be invalidated
% before we do a reset. Otherwise, we'll have an old invalid pointer as the solver.

clear_globals :- (nb_current(repl_handle, H) -> (
                                                    z3_free_handle(H),
                                                    nb_delete(repl_handle)
                                                )
                 ; true),
                 empty_assoc(Empty),
                 set_type_map(Empty),
                 set_recorded_formulas([]).


reset_globals :- clear_globals,
                 z3_new_handle(H),
                 repl_timeout(Ms),
                 z3_set_timeout(H, Ms),
                 nb_setval(repl_handle, H).

% push_formula(+Formula, -NewMap, -NewSymbols, -Status): type-checks Formula, declares its new
% symbols, pushes a solver scope, asserts Formula and checks. Fails, undoing everything, if Formula is
% ill-typed or cannot be asserted; if the check is interrupted (call_with_time_limit/2, Ctrl-C), undoes
% everything and passes the exception on.
push_formula(Formula, NewMap, NewSymbols, Status) :-
    get_type_map(OldAssoc),
    z3_expand_term(Formula, FormulaTransformed),
    ground_version(FormulaTransformed, FG, Symbols),
    (typecheck_term(FG, bool, OldAssoc, FGtyped, NewMap) -> true ;
     print_message(error, z3_message("Type error for %w", [FG])),
     fail
     ),
    !, %% commit to first solution
    exclude(has_type(OldAssoc), Symbols, NewSymbols0),
    include(has_type(NewMap), NewSymbols0, NewSymbols),   % only these are declared
    get_repl_handle(Handle),
    declare_symbols(NewSymbols, Handle, NewMap),
    z3_solver_push(Handle, _),
    catch(( remove_type_annotations(FGtyped, FG_notypes), z3_assert(Handle, FG_notypes)
          ->  z3_check(Handle, Status)
          ;   Status = not_asserted
          ),
          Error,
          ( undo_push(NewSymbols), throw(Error) )),
    (   Status == not_asserted
    ->  undo_push(NewSymbols),
        fail
    ;   true
    ).

% Declares Symbols with their types in Map. If one cannot be declared (it raises an error if, for example, the
% width of a bit vector is still unknown), removes the declarations already made.
declare_symbols([], _, _).
declare_symbols([X|Xs], Handle, Map) :-
    z3_declare_types_for_symbols(Handle, [X], Map),
    (   catch(declare_symbols(Xs, Handle, Map), Error, ( remove_one(Handle, X), throw(Error) ))
    ->  true
    ;   remove_one(Handle, X),
        fail
    ).

% Pops the scope push_formula/4 pushed, and removes the declarations it added.
undo_push(NewSymbols) :-
    get_repl_handle(Handle),
    z3_solver_pop(Handle, 1, _),
    remove_declarations(NewSymbols).

remove_one(H, F/N) :- z3_remove_declaration(H, F, N).
remove_declarations(L) :-
    get_repl_handle(H),
    maplist(remove_one(H), L). % all declarations should have the form F/N

%! add_formula(+F)
%  Adds Z3 formula F. Typechecks and adds resulting declarations as well.
%  If the formula is inconsistent with other formulas so far, fails,
%  and the context is unchanged. If Z3 cannot decide (status `l_undef`, for example after a
%  timeout), F is added, with a warning.
add_formula(F) :- push_formula(F, NewMap, NewSymbols, Status),
                  (member(Status, [l_false, l_type_error])  -> (
                                           undo_push(NewSymbols),
                                           fail
                                        )
                  ; (
                      set_type_map(NewMap),
                      record_formula(F),
                      (   Status == l_undef
                      ->  reason_unknown(Reason),
                          print_message(warning, z3_message("Added %w, but Z3 could not check it (%w): the formulas may be inconsistent", [F, Reason]))
                      ;   true
                      )
                  )).

%! decl(-M)
%  Get all declarations, in both prolog and Z3 versions. Z3 has the result sorts only: f/1:int. Sorts are
%  written as in formulas.
decl(M) :-
    get_repl_handle(H),
    z3_declarations(H, Z),
    declarations(D),
    M = {z3:Z, pl:D}.

%% user-visible:

%! add(+F) is semidet.
%  Adds formula F, if it is well typed and consistent with the formulas added so far; otherwise
%  fails, and nothing changes. Shortcut for add_formula/1.
add(F) :- add_formula(F).

%! declare_enum(+Name, +Values) is det.
%  Declares the enumeration sort Name, with the given list of Values, for the formulas added from now on.
%  It is kept until reset/0; save_formulas/1 does not save it. Declaring it again with the same values
%  does nothing. Raises a `permission_error` if it has others, if one of Values is already the name of a
%  constant, or if the formulas so far use Name as an uninterpreted sort.
declare_enum(Name, Values) :-
    get_repl_handle(H),
    get_type_map(Map0),
    z3_datatypes(H, Datatypes),
    (   memberchk(datatype(Name, _), Datatypes)
    ->  true                                        % z3_declare_enum/3 checks that the values are the same
    ;   must_be(list(atom), Values),
        check_constant_names(Values),
        (   member(V, Values), get_assoc(V/0, Map0, _)
        ->  permission_error(declare, constant, V)
        ;   sort_in_use(Name)
        ->  permission_error(declare, datatype, Name)
        ;   true
        )
    ),
    z3_declare_enum(H, Name, Values),
    add_datatype_declarations(H, Map0, Map),
    set_type_map(Map).

% The formulas added so far use the sort Name: for a symbol, or only inside a formula, as for a bound
% variable.
sort_in_use(Name) :-
    get_type_map(Map),
    assoc_to_values(Map, Types),
    (   sub_term(S, Types), S == Name
    ->  true
    ;   get_recorded_formulas(Formulas),
        uses_sort(Formulas, Name)
    ).

%! asserted(-List) is det.
%  List is the formulas added so far, in the order added.
asserted(L) :- get_recorded_formulas(L).

%! formulas(-List) is det.
%  List is the formulas added so far, in the order added (alias for asserted/1).
formulas(L) :- get_recorded_formulas(L).

%! reset is det.
%  Removes all formulas and declarations. The timeout (timeout/1) is kept.
reset :- reset_globals.

%! declarations(-List) is det.
%  Get all Prolog declarations, constructed by the type checker, as a list of `term-type` pairs.
declarations(L) :- get_type_map(M),
                   assoc_to_list(M, L).

%! model(-Model) is semidet.
%  Get a Z3 model for the formulas asserted so far.
% Note that Z3 can return "uncertain" models if the status is `l_undef`.
model(Model) :- get_repl_handle(H),
                status(_),
                z3_model_lists(H, Model).

model_assoc(Model) :- get_repl_handle(H),
                      z3_model_assocs(H, Model).

%! scopes(-N) is det.
%  N is the number of solver scopes: one for each formula added so far.
scopes(N) :- get_repl_handle(H),
             z3_solver_scopes(H, N).

push_check_and_pop(F, Status) :-
    push_formula(F, _NewMap, NewSymbols, Status),
    undo_push(NewSymbols).

%! implied(+Formula) is semidet.
%  Succeeds iff `Formula` is known to be implied by the current asserted formulas. Fails if this can't
%  be proved, including when Z3 cannot decide (see reason_unknown/1).
implied(F) :- push_check_and_pop(not(F), Status),
              Status == l_false.

%! consistent(+Formula) is semidet.
%  Succeeds iff `Formula` is known to be consistent with the current asserted formulas, that is, check
%  status is `l_true`. Fails if this can't be proved, including when Z3 cannot decide.
consistent(F) :- push_check_and_pop(F, Status),
                 Status == l_true.

%! implies(+Formula) is semidet.
%  Alias for implied.
implies(X) :- implied(X).

%! status(-Status) is det.
%  Does a z3_check for the formulas asserted so far, returning the
%  status, one of (`l_true`, `l_false`, `l_undef`).
status(Status) :- get_repl_handle(H),
                  z3_check(H, Status).

%! timeout(+Milliseconds) is det.
%  Limits each check to Milliseconds: a check that runs out has status `l_undef`, with reason
%  `timeout` or `canceled` (see reason_unknown/1). 0 removes the limit. Kept by reset/0. It also
%  applies to unsat_core/2, explain/2, relax/2 and optimize/2.
timeout(Ms) :-
    must_be(nonneg, Ms),
    get_repl_handle(H),
    z3_set_timeout(H, Ms),
    nb_setval(repl_timeout, Ms).

%! reason_unknown(-Reason) is det.
%  Reason is why the last check had status `l_undef`, such as `timeout`.
reason_unknown(Reason) :-
    get_repl_handle(H),
    z3_reason_unknown(H, Reason).

%! unsat_core(+Formulas, -Core) is semidet.
%  Core is a subset of Formulas, in their order, that conflicts with the formulas added so far (see
%  z3_unsat_core/2). Fails if Formulas are consistent with them. Nothing is added.
unsat_core(Formulas, Core) :-
    must_be(list, Formulas),
    via_z3pl(Formulas, z3_unsat_core, Core).

%! explain(+Formulas, -Core) is semidet.
%  Core is a minimal subset of Formulas, in their order, that conflicts with the formulas added so
%  far: removing any formula from Core makes it consistent (see z3_explain/2). Fails if Formulas are
%  consistent with them. Nothing is added.
explain(Formulas, Core) :-
    must_be(list, Formulas),
    via_z3pl(Formulas, z3_explain, Core).

%! relax(+Formulas, -Kept) is det.
%  Kept is a maximal subset of Formulas, in their order, that is consistent with the formulas added
%  so far, preferring earlier formulas when they conflict (see z3_relax/2). Nothing is added: to keep
%  them, add each of Kept.
relax(Formulas, Kept) :-
    must_be(list, Formulas),
    via_z3pl(Formulas, z3_relax, Kept).

%! optimize(+Objectives, -Model) is semidet.
%  Model is a model of the formulas added so far that is best for Objectives, a list in priority
%  order of `minimize(T)`, `maximize(T)`, `soft(F)` and `soft(F, Weight)` (see z3_optimize/2). Model
%  has an extra key, `objectives`, with each objective's value. Nothing is added.
optimize(Objectives, Model) :-
    must_be(list, Objectives),
    via_z3pl_goal(z3_optimize(Objectives, M), M, Model).

% via_z3pl(+Formulas, +Predicate, -Subset): calls Predicate(Formulas, Subset0) with z3.pl, with the
% formulas added so far pushed first, and gives the corresponding subset of the caller's Formulas
% (not copies, as the result comes out of findall/3).
via_z3pl(Formulas, Predicate, Subset) :-
    Goal =.. [Predicate, Formulas, Subset0],
    via_z3pl_goal(( Goal, positions(Subset0, Formulas, Positions) ), Positions, Found),
    include_positions(Formulas, 1, Found, Subset).

% via_z3pl_goal(+Goal, +Template, -Result): runs Goal with z3.pl, in a solver of its own with the REPL's
% timeout, its enumeration sorts, and the formulas added so far, in order; Result is Template's copy.
% z3.pl's own formulas and declarations are unaffected. Fails if Goal fails.
via_z3pl_goal(Goal, Template, Result) :-
    get_recorded_formulas(Recorded),
    get_repl_handle(H),
    z3_datatypes(H, Enums),                         % declare_enum/2 is the only way to declare one here
    repl_timeout(Ms),
    z3:findall_in_new_solver(Ms, Template,
                             stateful_repl:( forall(member(datatype(Name, Values), Enums), z3:z3_declare_enum(Name, Values)),
                                             maplist(z3_push, Recorded),
                                             Goal ),
                             Found),
    Found = [Result].

% The positions in Formulas of the elements of Subset, a sublist of Formulas.
% Each takes one position only, as Formulas can have the same formula twice.
positions(Subset, Formulas, Positions) :- positions(Formulas, 1, Subset, Positions).

positions([], _, _, []).
positions([F|Fs], I, Subset, Positions) :-
    I1 is I + 1,
    (   Subset = [S|Rest], S == F
    ->  Positions = [I|Is],
        positions(Fs, I1, Rest, Is)
    ;   positions(Fs, I1, Subset, Positions)
    ).

include_positions([], _, _, []).
include_positions([F|Fs], I, Positions, Subset) :-
    I1 is I + 1,
    (   memberchk(I, Positions)
    ->  Subset = [F|Rest]
    ;   Subset = Rest
    ),
    include_positions(Fs, I1, Positions, Rest).

%! save_formulas(+Filename)
%  Saves the formulas added so far, in order, to the given Filename (an atom or a string).
%  Fails if the file exists.
save_formulas(Filename) :-
    (exists_file(Filename) -> (write("File exists"), fail) ; true),
    open(Filename, write, Output, [create([all])] ),
    formulas(L0),
    share_variables(L0, L),
    write_canonical(Output, L), %% fast_write fails?
    writeln(Output, "."),
    close(Output).

% share_variables(+Formulas0, -Formulas): Formulas is a copy without attributes, where the variables that
% stand for the same Z3 constant are one variable. (Each add/1 records a copy of its formula, so the attribute is
% all that such variables have in common, and it would not be saved.)
share_variables(Formulas0, Formulas) :-
    term_attvars(Formulas0, Vars),
    convlist([V, C-V]>>get_attr(V, z3, C), Vars, Pairs0),
    copy_term_nat(Formulas0-Pairs0, Formulas-Pairs),
    keysort(Pairs, Sorted),
    group_pairs_by_key(Sorted, Groups),
    maplist([_-[V|Vs]]>>maplist(=(V), Vs), Groups).

%! add_formulas(+Filename)
%  Reads formulas from the given filename, adds them to the current set.
add_formulas(Filename) :-
    open(Filename, read, Input),
    read(Input, L),
    close(Input),
    maplist(add, L),
    show_status.

%! smtlib2(-String) is det.
%  String is the formulas added so far as an SMT-LIB2 benchmark, for other SMT solvers
%  (see z3_solver_smtlib2/2).
smtlib2(String) :-
    get_repl_handle(H),
    z3_solver_smtlib2(H, String).

%! add_smtlib2(+String) is semidet.
%  Adds the assertions of String, an SMT-LIB2 script that declares what it uses, one at a time, as
%  add/1 does (see z3_smtlib2_formulas/2). Fails at the first one that is inconsistent with the
%  formulas added so far, or ill-typed; those before it stay added. The script's datatypes are declared
%  first, unless they already are, and like those of declare_enum/2 are kept until reset/0. Raises a
%  `permission_error` if the formulas so far use the name of one as an uninterpreted sort.
add_smtlib2(String) :-
    z3:smtlib2_script(String, Formulas, Datatypes),
    get_repl_handle(H),
    z3:missing_datatypes(H, Formulas, Datatypes, Groups),
    forall(( member(Group, Groups), member(Name-_, Group) ),
           (   sort_in_use(Name)
           ->  permission_error(declare, datatype, Name)
           ;   true
           )),
    maplist(z3_declare_datatypes(H), Groups),
    get_type_map(Map0),
    add_datatype_declarations(H, Map0, Map),
    set_type_map(Map),
    maplist(add, Formulas).

%! show_status
%  Prints summary of current status.
show_status :-
    formulas(L),
    length(L, Len),
    print_message(informational, z3_message("There are %w added formulas", [Len])),
    status(Status),
    print_message(informational, z3_message("Status is %w", [Status])),
    get_type_map(M),
    assoc_to_list(M, ML),
    length(ML, NumDecl),
    print_message(informational, z3_message("Type map has %w declarations", [NumDecl])),
    true.

:- begin_tests(repl_tests,
               [setup(reset), cleanup(clear_globals)]
              ).

test(instantiate_type) :-
    reset,
    add(a:bv(32) = b:bv(X)),
    assertion(X == 32).

test(clear_types) :-
     reset,
     add(x:int = y:int),
     (add((b:real = c:real) and (1 = 2)) -> true ;
      add(b:int = c:int)).

test(bit_vector_numerals) :-
     reset,
     add(x:bv(8) = 200),
     implied(bvadd(x, 56) = 0),
     \+ add(x <> 256).

test(declare_enum) :-
     reset,
     add(n:int > 0),
     declare_enum(tint, [cyan, magenta, yellow]),
     declare_enum(tint, [yellow, cyan, magenta]),
     add(t:tint <> cyan),
     add(t <> yellow),
     implied(t = magenta),
     \+ add(t = n),
     model(M), assertion(memberchk(t=magenta, M.constants)),
     explain([t = cyan, n = 1], Core), assertion(Core == [t = cyan]),
     reset,
     add(cyan:int = 1).                         % reset removes it

test(declare_enum_other_values, [error(permission_error(declare, datatype, tint))]) :-
     reset,
     declare_enum(tint, [cyan, magenta, yellow]),
     declare_enum(tint, [cyan]).

test(declare_enum_value_in_use, [error(permission_error(declare, constant, cyan))]) :-
     reset,
     add(cyan:int > 0),
     declare_enum(tint2, [cyan]).

test(declare_enum_reserved_value, [forall(member(V, [true, rne, re_all])), error(permission_error(declare, constant, V))]) :-
     reset,
     declare_enum(tint, [cyan, V]).

test(declare_enum_reserved_sort, [error(permission_error(declare, datatype, int))]) :-
     reset,
     declare_enum(int, [cyan]).

sort_use(v:tint = w).
sort_use(f(v:tint) = 1).
sort_use((v:array(int, tint)) = w).
sort_use(forall([v:tint], g(v))).

test(declare_enum_sort_in_use, [forall(sort_use(F)), error(permission_error(declare, datatype, tint))]) :-
     reset,
     add(F),
     declare_enum(tint, [cyan, magenta]).

% The predicates that use z3.pl leave no declarations there, so names can be used again after reset/0; and
% they leave z3.pl's own formulas as they were.
test(enums_not_left_in_z3pl) :-
     z3:z3_reset,
     z3_push(k:int > 5),
     reset, declare_enum(tint, [cyan, magenta]), add(x:tint = cyan), explain([x = magenta], C1),
     assertion(C1 == [x = magenta]),
     reset, declare_enum(tint, [red, green]), add(x:tint = red), explain([x = green, x = red], C2),
     assertion(C2 == [x = green]),
     reset, add(cyan:int > 1), optimize([minimize(cyan)], M),
     assertion(memberchk(cyan = 2, M.constants)),
     assertion(z3:z3_enum_declarations([])),
     assertion(z3:z3_is_implied(k > 4)),
     assertion(\+ z3:z3_is_implied(k > 6)),
     assertion(z3:solver_scopes(1)).

test(smtlib2_enums_not_left_in_z3pl) :-
     z3:z3_reset,
     forall(member(Values, ["(light) (dark)", "(red) (dark)"]),
            ( reset,
              format(string(S), "(declare-datatypes ((shade 0)) ((~w))) (declare-const s shade) (assert (= s dark))", [Values]),
              add_smtlib2(S) )),
     assertion(z3:z3_enum_declarations([])).

test(z3pl_restored_after_error) :-
     z3:z3_reset,
     z3_push(k:int > 5),
     reset,
     catch(explain([n:int = 1, n = true], _), E, true),
     assertion(nonvar(E)),
     assertion(z3:z3_is_implied(k > 4)).

test(decl_sorts) :-
     reset,
     add(x:int > 1 and f(y:real) = b:bv(8) and a:array(int, bool) = a and s = "a"),
     decl({z3:Z, pl:_}),
     msort(Z, Sorted),
     assertion(Sorted == [(a/0):array(int, bool), (b/0):bv(8), (f/1):bv(8), (s/0):string, (x/0):int, (y/0):real]).

test(implied_and_consistent) :-
     reset,
     add(a > 10),
     implied(a > 1),
     \+ consistent(a < 5),
     \+ implied(a > 20).

test(model) :-
    reset,
    add(x:int > 3),
    add(y = x + 1),
    model(M),
    memberchk(x = X, M.constants),
    memberchk(y = Y, M.constants),
    assertion(Y =:= X + 1).

% The formulas are kept in the order added, duplicates included: one per scope.
test(formulas_in_order) :-
    reset,
    add(z:int > 1),
    add(a:int > 0),
    add(z:int > 1),
    formulas(L),
    assertion(L == [z:int > 1, a:int > 0, z:int > 1]),
    scopes(N),
    assertion(N == 3).

% A failed add changes nothing: formulas, scopes and declarations are as before.
test(failed_add_changes_nothing, [forall(member(F, [x < 2, y:int = true, f(x) = "s" and f(x) = 1]))]) :-
    reset,
    add(x:int > 3),
    assertion(\+ add(F)),
    formulas(L), assertion(L == [x:int > 3]),
    scopes(N), assertion(N == 1),
    declarations(D), assertion(D == [x/0-int]),
    status(S), assertion(S == l_true).

% An add stopped while Z3 checks (here by call_with_time_limit/2) changes nothing either, and the
% REPL still works afterwards.
test(interrupted_add_changes_nothing) :-
    reset,
    add(x:int > 3),
    catch(call_with_time_limit(0.5, add(forall([k:int], g(k) > k))), time_limit_exceeded, true),
    formulas(L), assertion(L == [x:int > 3]),
    scopes(N), assertion(N == 1),
    declarations(D), assertion(D == [x/0-int]),
    status(S), assertion(S == l_true).

% With a timeout, Z3 gives up (or stops by itself, as incomplete for quantifiers): an undecided add is
% kept, with a warning, and the reason is available.
test(timeout, [setup(timeout(300)), cleanup((timeout(0), reset))]) :-
    reset,
    add(forall([k:int], g(k) > k)),
    formulas(L), assertion(L == [forall([k:int], g(k) > k)]),
    reason_unknown(R),
    assertion(atom(R)).

test(timeout_kept_by_reset, [cleanup((timeout(0), reset))]) :-
    timeout(300),
    reset,
    assertion(nb_current(repl_timeout, 300)).

test(unsat_core) :-
    reset,
    add(x:int > 3),
    unsat_core([y:int = 1, x < 2, y > 0], Core),
    assertion(Core == [x < 2]),
    formulas(L), assertion(L == [x:int > 3]).

test(unsat_core_consistent, [fail]) :-
    reset,
    add(x:int > 3),
    unsat_core([x < 9], _).

test(explain) :-
    reset,
    add(x:int > 3),
    explain([x < 9, x < 2, y:int = 1], Core),
    assertion(Core == [x < 2]).

% The result is made of the caller's own terms, in their order.
test(explain_caller_terms) :-
    reset,
    add(x:int > 3),
    Fs = [x < 9, x < 2, x < 1],
    explain(Fs, [C]),
    assertion(memberchk(C, [x < 2, x < 1])).

test(explain_duplicates) :-
    reset,
    add(x:int > 3),
    explain([x < 2, y:int > 1, x < 2], Core),
    assertion(Core == [x < 2]).

% Sorts inside a formula were taken for symbols, and removing their declarations failed.
test(sort_arguments) :-
    reset,
    assertion(implied(select(const_array(int, 0), 3) = 0)),
    assertion(consistent(to_fp(rne, x:real, float32) = y)),
    assertion(implied(fp_from_ieee_bv(int2bv(32, 0), float32) = fp_value(0.0, float32))),
    declarations(Ds),
    assertion(Ds == []).

% A failed add/1 changes nothing, also if it raises an error while declaring the formula's symbols.
test(add_error_changes_nothing) :-
    reset,
    catch(add(a:int = 1 and x = bvadd(y, z)), Error, true),
    assertion(subsumes_term(error(instantiation_error, _), Error)),
    decl(D),
    assertion(D = {z3:[], pl:[]}),
    add(a:real = 1.5).

% Formulas that share a variable still do after they are saved and read back, and it is not taken for a
% variable of the formulas added before.
test(cores_with_variables) :-
    reset,
    add(x:int > 3),
    Fs = [Y:int > 1, z:int > 2, Y < 0],
    explain(Fs, Core),
    assertion(Core == [Y:int > 1, Y < 0]),
    relax(Fs, Kept),
    assertion(Kept == [Y:int > 1, z:int > 2]).

test(save_shared_variables, [setup(tmp_file_stream(text, File, S)), cleanup(delete_file(File))]) :-
    close(S), delete_file(File),
    reset,
    add(X:int > 3),
    add(X < p:int),
    add(_:int < 0),
    save_formulas(File),
    reset,
    add(_:int = 100),
    add_formulas(File),
    assertion(implied(p > 4)),
    assertion(consistent(p = 5)).

test(relax_duplicates) :-
    reset,
    add(x:int > 3),
    relax([x > 5, x < 2, x > 5], Kept),
    assertion(Kept == [x > 5, x > 5]).

% The bound variables used to have to be in alphabetical order.
test(quantifier_variable_order) :-
    reset,
    assertion(implied(forall([y:int, x:int], x + y = y + x))),
    assertion(consistent(forall([y:int, x:int], x + y = y + x))).

test(relax) :-
    reset,
    add(x:int > 3),
    relax([x < 9, x < 2, y:int = 1, x > 5], Kept),
    assertion(Kept == [x < 9, y:int = 1, x > 5]),
    formulas(L), assertion(L == [x:int > 3]).

test(optimize) :-
    reset,
    add(x:int >= 0 and y:int >= 0 and x + y =< 10),
    optimize([maximize(2 * x + y)], M),
    assertion(M.objectives == [maximize(2 * x + y) = 20]),
    formulas(L), assertion(length(L, 1)).

test(save_and_restore, [setup(tmp_file_stream(text, File, S)), cleanup(delete_file(File))]) :-
    close(S), delete_file(File),
    reset,
    add(s:string = "héllo"),
    add(b:int = 2),
    add(c:int > b),
    save_formulas(File),
    reset,
    add_formulas(File),
    formulas(L),
    assertion(L == [s:string = "héllo", b:int = 2, c:int > b]).

test(smtlib2_round_trip) :-
    reset,
    add(x:int > 3),
    add(r:real = x / 2.0),
    add(b:bv(8) = int2bv(8, 7)),
    smtlib2(S),
    assertion(sub_string(S, _, _, _, "(declare-fun x () Int)")),
    reset,
    add_smtlib2(S),
    formulas(L),
    assertion(length(L, 3)),
    assertion(implied(r > 1.5)).

% The script's datatypes used to be lost, so their constructors became uninterpreted constants.
test(add_smtlib2_datatypes) :-
    reset,
    Declarations = "(declare-datatypes ((shade 0)) (((light) (dark)))) (declare-datatypes ((p 0)) (((mkp (sh shade) (n Int)))))
                    (declare-const s shade) (declare-const q p) ",
    string_concat(Declarations, "(assert (= light dark))", Bad),
    assertion(\+ add_smtlib2(Bad)),
    string_concat(Declarations, "(assert (= q (mkp s 3))) (assert (not (= s light)))", Good),
    assertion(add_smtlib2(Good)),
    assertion(implied(s = dark)),
    assertion(implied(q = mkp(dark, 3))),
    assertion(implied(n(q) = 3)),
    smtlib2(S),
    reset,
    add_smtlib2(S),
    assertion(implied(sh(q) = dark)).

test(add_smtlib2_datatype_sort_in_use, [error(permission_error(declare, datatype, shade))]) :-
    reset,
    add(a:shade = b),
    add_smtlib2("(declare-datatypes ((shade 0)) (((light) (dark)))) (declare-const s shade) (assert (= s dark))").

test(add_smtlib2_sort_named_as_datatype, [error(permission_error(declare, sort, shade))]) :-
    reset,
    declare_enum(shade, [light, dark]),
    add_smtlib2("(declare-sort shade 0) (declare-const s shade) (assert (= s s))").

test(add_smtlib2_inconsistent, [fail]) :-
    reset,
    add(x:int > 3),
    add_smtlib2("(declare-const x Int) (assert (< x 2))").

:- end_tests(repl_tests).
