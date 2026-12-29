%%% -*- mode: Prolog; Module: z3_utils; -*-.

:- module(z3_utils, [
              add_z3_attribute/2,
              ground_version/3,
              print_declarations/1,
              remove_type_annotations/2,
              remove_compound_annotations/2,   % the same, but keeps those of constants
              reset_var_counts/0,  % internal attribute variables count
              reserve_var_names/1, % +Names: do not give these names to new variables
              valid_status/1,
              valid_status_list/1,
              z3_declare/3,
              z3_declare_types_for_symbols/3,
              has_type/2,   % has_type(+Map, ?Symbol): Symbol, F/N, is in the typechecking map Map
              z3_enum_declarations_assoc/2,
              z3_datatype_declarations_assoc/2,
              add_datatype_declarations/3,
              check_constant_names/1,
              uses_sort/2,
              z3_expand_term/2                 % +formula, -formula   Transforms terms before giving them to the C API
          ]).

/** <module> z3_utils

Utilities shared by z3.pl and stateful_repl.pl

*/

:- use_module(library(assoc)).
:- use_module(library(occurs), [sub_term/2]).

:- use_module(z3_swi_foreign).

:- use_module(type_inference, [
                  typecheck/4,
                  mappable_symbol/1,
                  builtin_constant/1,
                  algebraic_value/1,
                  parameters/2,
                  quantifier/3
                  ]).

:- initialization(reset_var_counts).

mk_uninterpreted(X) :- (var(X) -> X = uninterpreted ; true ).
ground_arglist(L) :- maplist(mk_uninterpreted, L).

% Binds the unknown parts of a sort term, such as V in array(int, V), to uninterpreted.
ground_sort(T) :- var(T), !, T = uninterpreted.
ground_sort(T) :- compound(T), !, T =.. [_|Args], maplist(ground_sort, Args).
ground_sort(_).

%%%%% Attribute (Prolog) variables %%%%%%%%%%

%! reset_var_counts is det.
%  Resets the counter used for Z3 attributes for PL variables (internal).
reset_var_counts :- nb_setval(varcount, 0).

inc_var_count(X) :- nb_getval(varcount, X),
                    New is X + 1,
                    nb_setval(varcount, New).

% The constant names for Prolog variables: $v_0, $v_1, ... The $ keeps them apart from the user's names.
var_name(Count, Name) :- atom_concat('$v_', Count, Name).

%! reserve_var_names(+Names) is det.
%  Makes sure that add_z3_attribute/2 will not use any of the atoms in Names for a new variable. Needed
%  for the constants of an SMT-LIB2 script, which can come from variables of an earlier session.
reserve_var_names(Names) :- forall(member(Name, Names), reserve_var_name(Name)).

reserve_var_name(Name) :- var_name(Suffix, Name),
                          atom_number(Suffix, Count),
                          integer(Count),
                          nb_getval(varcount, Next),
                          Count >= Next, !,
                          New is Count + 1,
                          nb_setval(varcount, New).
reserve_var_name(_).

%! add_z3_attribute(+Var, -Attribute) is det.
%  Attribute is Var's `z3` attribute, a fresh constant name, added if Var has none yet.
add_z3_attribute(V, Attr) :- must_be(var, V),
                          get_attr(V, z3, Attr), !, %  equality should already be asserted
                          true.
add_z3_attribute(V, Attr) :- must_be(var, V),
                          inc_var_count(Count),
                          var_name(Count, Attr),
                          put_attr(V, z3, Attr).


%! z3_declare_types_for_symbols(+Handle, +List, +Map)
%  goes through the List of symbols, looks them up in Map, and declares them in Z3, using z3_declare/3:
z3_declare_types_for_symbols(H, L, M) :-
    maplist(z3_declare_type_for_symbol(H, M), L).

% These are predicates, not lambdas, since a lambda would copy the whole map for each symbol.
z3_declare_type_for_symbol(H, M, X) :- (get_assoc(X, M, Def) -> z3_declare(H, X, Def) ; true).

has_type(Map, Symbol) :- get_assoc(Symbol, Map, _).

%! z3_declare(+Handle, +G)
%  If G is F:T, calls z3_declare(Handle, F, T). "F:T" is used to require the type of F to be T.
z3_declare(H, F:T) :- z3_declare(H, F, T). %% take care of explicit types

%! z3_declare(+Handle, +F, +T)
%  updates the internal (C code) Z3 declaration map.
%  Unknown types are considered to be uninterpreted.
z3_declare(H, F/0, T) :- !, z3_declare(H, F, T).
z3_declare(H, F, T) :- var(F), !,
                       add_z3_attribute(F, Attr),
                       z3_declare(H, Attr, T).
z3_declare(_, F, int) :- integer(F), !, true.
z3_declare(_, F, real) :- float(F), !, true.
z3_declare(H, F, T) :- atom(T), !,
                       z3_declare_function(H, F, T).
z3_declare(H, F, T) :- compound(T),
                    functor(T, fp, 2), !,                 % IEEE floating point, fp(Ebits, Sbits)
                    must_be(ground, T),
                    z3_declare_function(H, F, T).
z3_declare(H, F, T) :- compound(T),
                    functor(T, bv, 1), !,
                    must_be(ground, T),
                    z3_declare_function(H, F, T).
% array(IndexSort, ValueSort); a still unknown part, as for an array only compared for equality,
% becomes uninterpreted, as for function types.
z3_declare(H, F, T) :- compound(T),
                    functor(T, array, 2), !,
                    ground_sort(T),
                    z3_declare_function(H, F, T).
z3_declare(H, F, T) :- var(T), !,
                    T = uninterpreted,
                    z3_declare_function(H, F, T).
z3_declare(H, F, lambda(Arglist, Range)) :- (var(F) -> type_error(nonvar, F) ; true), !,
                                            F = F1/N,
                                            length(Arglist, Len),
                                            assertion(N == Len),
                                            ground_arglist(Arglist),
                                            Fapp =.. [F1|Arglist],
                                            (var(Range) -> Range = uninterpreted ; true), !,
                                            z3_declare_function(H, Fapp, Range).


%! ground_version(+Term, -GroundTerm, -SymbolList)
%  Grounds any variables in Term by making them into attribute variables,
%  and also returns the non-built-in symbols that it finds, using f/N for all arities, including 0.
%  Using F/N allows overloading by arity.

ground_version(X, Attr, [Attr/0]) :- var(X), !, add_z3_attribute(X, Attr).
ground_version(X, X, S) :- number(X), !, ord_empty(S).
ground_version(X, X, [X/0]) :- atom(X), mappable_symbol(X), !, true.
ground_version(X, X, S) :- atomic(X), !, ord_empty(S).
ground_version(X, X, S) :- algebraic_value(X), !, ord_empty(S).   % a number, not a function application
ground_version(X, X, S) :- compound(X), X = fp_value(_, _), !, ord_empty(S).   % likewise
% A quantifier's bound variables are not symbols to declare; its body's other symbols are.
ground_version(Q, G, Result) :- quantifier(Q, Vars, Body), !,
                                ground_version(Body, GBody, BodySymbols),
                                findall(Name/0, (member(V, Vars), (V = Name:_ -> true ; V = Name)), Bound0),
                                sort(Bound0, Bound),    % the variables can be in any order
                                ord_subtract(BodySymbols, Bound, Result),
                                Q =.. [F, _, _],
                                G =.. [F, Vars, GBody].
ground_version(C, XG:T, Result) :- compound(C), C = X:T, !,
                                   %% type checking can instantiate the types, so we don't require them to be ground at this point.
                                   %% (ground(T) -> true ; type_error(ground, T)),
                                   ground_version(X, XG, Result).
ground_version(X, G, Result) :- compound(X),
                                functor(X, F, Arity),
                                X =.. [F|Rest],
                                (parameters(X, Parameters) -> true ; Parameters = []),
                                ground_arguments(Rest, 1, Parameters, Grest, R),
                                G =.. [F|Grest],
                                (mappable_symbol(F) ->
                                    ord_add_element(R, F/Arity, Result)
                                ;
                                Result = R).
ground_version([], [], []).


%! remove_type_annotations(+Term, -TermOut)
%  Removes all F:T type annotations from Term.

remove_type_annotations(X, _) :- var(X), !, instantiation_error(X).   % it would match X:_T below, forever
remove_type_annotations(X, X) :- atomic(X), !.
remove_type_annotations(Q, Q1) :- quantifier(Q, _, _), !, map_quantifier_body(remove_type_annotations, Q, Q1).
remove_type_annotations(X:_T, X1) :- !, remove_type_annotations(X, X1).   % X can be annotated too: (a:int):int
remove_type_annotations(F, F1) :- compound(F), !, mapargs(remove_type_annotations, F, F1).

% Applies Goal to the body of the quantifier Q. A quantifier keeps its bound variables' sorts, which the C code needs;
% a sort still unknown after type inference is uninterpreted.
map_quantifier_body(Goal, Q, Q1) :-
    quantifier(Q, Vars, Body),
    maplist([N:S, N:S]>>ground_sort(S), Vars, Vars1),
    call(Goal, Body, Body1),
    Q =.. [F, _, _],
    Q1 =.. [F, Vars1, Body1].

%! remove_compound_annotations(+Term, -TermOut)
%  Like remove_type_annotations/2, but keeps the annotations of atoms, as in x:int, which the C code accepts: they
%  matter for a constant that has not been declared.
remove_compound_annotations(X, X) :- \+ compound(X), !.          % an unbound variable is an error in the C code
remove_compound_annotations(X:T, Y) :- !,
                                  remove_compound_annotations(X, X1),
                                  (   atom(X1), nonvar(T)
                                  ->  Y = X1:T
                                  ;   Y = X1
                                  ).
remove_compound_annotations(Q, Q1) :- quantifier(Q, _, _), !, map_quantifier_body(remove_compound_annotations, Q, Q1).
remove_compound_annotations(X, Y) :- mapargs(remove_compound_annotations, X, Y).

% ground_version/3 for a list of arguments, the first at position I. Those at the positions in Parameters, such as
% sorts, are not terms: the names in them are not symbols to declare.
ground_arguments([], _, _, [], S) :- ord_empty(S).
ground_arguments([A|As], I, Parameters, [G|Gs], Result) :-
    (   memberchk(I, Parameters), ground(A)
    ->  G = A, ord_empty(S)
    ;   ground_version(A, G, S)
    ),
    I1 is I + 1,
    ground_arguments(As, I1, Parameters, Gs, Rest),
    ord_union(S, Rest, Result).

%! valid_status_list(-List)
%  List of valid handle/solver check status (`[l_true, l_false, l_undef, l_type_error]`).
valid_status_list([l_true, l_false, l_undef, l_type_error]).

%! valid_status(+Status)
%  Checks that Status is a valid handle/solver check status.
valid_status(X) :- valid_status_list(L), member(X, L).


%! print_declarations(+Handle)
%  Prints declarations for formulas asserted so far, as Z3 ast maps.
%  Can be used to see the declarations used in the previous z3.pl query (reset on a new z3.pl push).
print_declarations(H) :-
    current_output(Out),
    z3_declarations_string(H, S),
    writeln(Out, S),
    z3_enums_string(H, S2),
    writeln(Out, S2).


add_enums([], M, M).
add_enums([Pair | Rest], Min, Mout) :-
    Pair =.. [_, (F/0) , Type], !, % allow any functor as long as it's arity 2
    typecheck(F, Type, Min, Mnew),
    add_enums(Rest, Mnew, Mout).
add_enums([_ | Rest], Min, Mout) :-          % a datatype's other functions (see z3_datatype_declarations_assoc/2)
    add_enums(Rest, Min, Mout).

%! z3_datatype_declarations_assoc(+Handle, -Map) is det.
%  Map is a typechecking (assoc) map with the functions of Handle's datatypes (enumeration values,
%  constructors, recognizers and accessors), as z3_datatype_declarations/2 gives them.
z3_datatype_declarations_assoc(H, Map) :-
    empty_assoc(Empty),
    add_datatype_declarations(H, Empty, Map).

%! add_datatype_declarations(+Handle, +Map0, -Map) is det.
%  Map is the typechecking map Map0 with the functions of Handle's datatypes added.
add_datatype_declarations(H, Map0, Map) :-
    z3_datatype_declarations(H, Ds),
    foldl([Key:Type, M0, M]>>put_assoc(Key, M0, Type, M), Ds, Map0, Map).

%! uses_sort(+Term, +Name) is semidet.
%  True if the sort Name occurs in one of the annotations (`_:Sort`) in Term, formulas or datatype constructors, or in
%  a `const_array(Sort, _)`.
uses_sort(Term, Name) :-
    sub_term(T, Term),
    nonvar(T),
    ( T = _:Sorts ; T = const_array(Sorts, _) ),
    sub_term(S, Sorts),
    S == Name,
    !.

%! check_constant_names(+Names) is det.
%  Raises a `permission_error` if one of Names, for new constants or enumeration values, is a built-in constant
%  such as `true`.
check_constant_names(Names) :-
    (   is_list(Names), member(V, Names), atom(V), builtin_constant(V)
    ->  permission_error(declare, constant, V)
    ;   true
    ).

%! z3_enum_declarations_assoc(+Handle, -Map)
%  Creates a typechecking (assoc) map with Handle's current enum declarations.
%  Used to initialize the typechecking map in the presence of enums.
z3_enum_declarations_assoc(H, M) :-
    z3_enum_declarations(H, L),
    add_enums(L, t, M).                                   

% mapsubterms/3 does not look inside the terms that this rewrites, so this does.
expand_macros(T, R) :- expand_macro(T, T1),
                       mapargs(z3_expand_term, T1, R).

% expand_macro(+Term, -Term1): expands Term itself, but not its subterms. Fails if there is nothing to expand.
% Gives each unannotated bound variable of a quantifier an unknown sort, x:_, for type inference to fill in.
expand_macro(Q, R) :- quantifier(Q, Vars, Body), !,
                       maplist([V, V1]>>(V = _:_ -> V1 = V ; V1 = V:_), Vars, Vars1),
                       Q =.. [F, _, _],
                       R =.. [F, Vars1, Body].
expand_macro(F, R) :- functor(F, isoneof, _N), !,
                       F =.. [isoneof, X | Rest],
                       maplist({X}/[V,X=V]>>true, Rest, L),
                       R =.. [or | L].
expand_macro(F, R) :- functor(F, alldifferent, _N), !,
                       F =.. [alldifferent | Rest],
                       R =.. [distinct | Rest].
%% The Prolog C interface does not have a way to deconstruct rationals.
%% One solution is to do it here. Another is to call Prolog from the C code, see z3_swi_foreign.c
% expand_macro(F, R) :- \+ integer(F),
%                       rational(F, A, B), !,
%                       R = mk_rational(A,B).

%! z3_expand_term(+TermIn, -TermOut)
%  Hook for rewriting Prolog TermIn before giving it to Z3.
z3_expand_term(A,B) :- mapsubterms(expand_macros,A,B).

:- begin_tests(z3_utils_tests).

test(ground_version, true(Symbols == [a/0, b/0, c/0, f/1, g/0]) ) :-
    F = and(a:int, b = c, or(f(a) = g)),
    ground_version(F, FG, Symbols),
    assertion(F == FG),
    true.

test(remove_type_annotations, true(FN=and(a, b = c))) :-
    F = and(a:int, b = c:real),
    remove_type_annotations(F, FN).

% An annotated term can be annotated again, or be a quantifier, which keeps the sorts of its variables.
test(remove_nested_annotations) :-
    remove_type_annotations(((f(a:int):int):int):int = (b:int):int, F1),
    assertion(F1 == (f(a) = b)),
    remove_type_annotations((forall([x:int], (x:int):int > 0):bool):bool, F2),
    assertion(F2 == forall([x:int], x > 0)).

% A variable would match X:T, and be taken apart forever.
test(remove_annotations_of_variable, [error(instantiation_error)]) :-
    remove_type_annotations(f(_):int, _).

test(declare_lambda, [true(X==uninterpreted)]) :-
    z3_new_handle(H),
    z3_declare(H, f/1, lambda([X], real)),
    z3_free_handle(H).

% With an enumeration sort that comes from a script.
test(enum_declarations_assoc, [setup(z3_new_handle(H)), cleanup(z3_free_handle(H))]) :-
    z3_parse_smtlib2(H, "(declare-datatypes ((shade 0)) (((light) (dark)))) (declare-const s shade) (assert (= s dark))", _, _),
    z3_enum_declarations_assoc(H, Map),
    assertion(get_assoc(dark/0, Map, shade)).

test(expand) :-
    z3_expand_term(isoneof(x,a,b), or(x=a,x=b)).

:- end_tests(z3_utils_tests).
