%%% -*- Mode: Prolog; Module: type_inference; -*-

:- module(type_inference, [
              typecheck/3,
              typecheck/4,
              typecheck_term/5,  % the same, also giving the term with its bit-vector numerals
              typecheck_formula_list/3, % convenience
              typecheck_to_list/3, % convenience
              mappable_symbol/1, % true if arg is not a pre-declared atom or function symbol
              reserved_function/1,  % ?Name: a function name with a built-in meaning, macros and special forms included
              parameters/2,      % +Term, -Positions: the arguments that are not terms, such as sorts
              builtin_constant/1, % builtin_constant(?Name): true, false, the rounding modes, re_all and so on
              algebraic_value/1, % true for an algebraic(Approx, root(Coefficients, Index)) number
              quantifier/3,      % quantifier(+Q, -BoundVariables, -Body) for forall/2 and exists/2
              canonical_sort/2   % canonical_sort(+Sort, -Canonical): float32 is fp(8, 24), and so on
          ]).

/** <module> Type inference for Z3 expressions.

This is a module for typechecking formulas that will be then asserted in Z3,
without having to declare all of the atom and function types separately.
For example, typecheck( and(a:int = f(b) , b:int = c), bool, R) will infer int type for b, and lambda([int], int) for f.
typechecking "atmost(a,b,c,d, ... ,n)" infers bool types for a,b,c,d... and integer type for n.

Like Z3, we allow comparisons between boolean, ints and reals, so 
typecheck(and(a>b, b>c, c>d, d > 1.0, f(a) = c), bool, Y) will have many solutions. These can be narrowed down
by using "a:int" annotations.

Notes:
       - The mapping is returned as an association map (library(assoc)). which requires keys to be ground.
       - Formulas should therefore be ground.
       - Variables can be supported via attributes, and typechecking the ground formula where the variables are replaced by their attributes.
       - We allow overloading by arity.

@author Tomas Uribe
@license MIT

***/


:- license(mit).
:- expects_dialect(swi).


:- use_module(library(assoc)).

%% Note that assoc lists require ground keys.
%% When typing a var, we can add an attribute to it, and then type the attribute.

%% F has been defined:
declared(F) :- signature(F, _, _).
declared(F) :- comparison_operator(F).
declared(F) :- arithmetic_operator(F).
declared(between).
declared(const_array).
declared(forall).
declared(exists).
declared(F) :- fp_special(F).
declared(F) :- bv_special(F).
declared(F) :- rounding_mode(F).
declared(F) :- regex_constant(F).
declared(re_loop).

%! signature(?Functor, ?ArgTypes, ?Result) is nondet.
%  Types of the built-in functions and predicates that are not typed by a rule in typecheck/4.
%  ArgTypes is a list of argument types, all(T) for any number of arguments of type T, or
%  allthen(T, U) for any number of arguments of type T followed by one of type U.
%  Several facts for one Functor give alternative typings, tried in order.

%% aliases:
signature(/, A, B) :- signature(div, A, B).
signature(==, A, B) :- signature(=, A, B).
signature(equal, A, B) :- signature(=, A, B).
signature(equals, A, B) :- signature(=, A, B).
signature(alldifferent, A, B) :- signature(distinct, A, B).
signature(',', A, B) :- signature(and, A, B).
signature(; , A, B) :- signature(or, A, B).
signature(-> , A, B) :- signature(implies, A, B).
signature(<=> , A, B) :- signature(iff, A, B).
signature(**, A, B) :- signature(power, A, B).
signature(^, A, B) :- signature(power, A, B).

% Notation: "all(T)" means there can be an arbitrary number of arguments, all of type T.

signature(=, [T, T], bool).
% for more flexible arithmetic:
% signature(=, [bool, real], bool). % not allowed by Z3
% signature(=, [bool, int], bool). % not allowed by Z3
signature(=, [real, int], bool). % works in Z3
signature(=, [int, real], bool).
signature(<>, [T, T], bool).
signature(<>, [int, real], bool).
signature(<>, [int, bool], bool).
signature(<>, [real, int], bool).
signature(<>, [real, bool], bool).
signature(<>, [bool, real], bool).
signature(<>, [bool, int], bool).

% between/3 is typed by a rule in typecheck/4: its three arguments are numeric, in any combination.

signature(distinct, all(_T), bool).


% +, *, - and minus are typed by a rule in typecheck/4 (see arithmetic_operator/1), not by signatures.

signature(power, [int, int], int).
signature(power, [real, int], real).
signature(power, [int, real], real).
signature(power, [real, real], real).

signature(real2int, [real], int).
signature(int2real, [int], real).
signature(is_int, [real], bool).

% From the Z3 docs:
% "The arguments must either both have int type or both have real type. If the arguments have int type, then the result type is an int type, otherwise the the result type is real."
signature(div, [real, real], real).
signature(div, [int, int], int).
signature(div, [real, int], real).
signature(div, [int, real], real).

signature(divides, [int, int], bool).
signature(rem, [int, int], int).
signature(mod, [int, int], int).

% Comparisons (<, >, =<, >=, leq, geq) are typed by a rule in typecheck/4 (see comparison_operator/1).
signature(and, all(bool), bool).
signature(or, all(bool), bool).
signature(xor, all(bool), bool).
signature(implies, [bool, bool], bool).
signature(iff, [bool, bool], bool).
signature(not, [bool], bool).
signature(true, [], bool).
signature(false, [], bool).
signature(ite, [bool, T, T], T).

%%%% Bit-vector declarations
signature(bv2int, [bv(_N),bool], int).
%% Note that bv2int and int2bv are not supported by the decision procedures.

%%%% use "bool_const" instead of bool in the no_overflow defs that have a bool arg?

signature(bvadd, [bv(N), bv(N)], bv(N)).
signature(bvadd_no_overflow, [bv(N), bv(N), bool], bool).
signature(bvadd_no_underflow, [bv(N), bv(N)], bool).
signature(bvand, [bv(N), bv(N)], bv(N)).
signature(bvashr, [bv(N), bv(N)], bv(N)).
signature(bvlshr, [bv(N), bv(N)], bv(N)).
signature(bvmul, [bv(N), bv(N)], bv(N)).
signature(bvmul_no_overflow, [bv(N), bv(N), bool], bool).
signature(bvmul_no_underflow, [bv(N), bv(N)], bool).
signature(bvnand, [bv(N), bv(N)], bv(N)).
signature(bvneg, [bv(N)], bv(N)).
signature(bvneg_no_overflow, [bv(_N)], bool).
signature(bvnor, [bv(N), bv(N)], bv(N)).
signature(bvnot, [bv(N)], bv(N)).
signature(bvor, [bv(N), bv(N)], bv(N)).
signature(bvredand, [bv(_N)], bv(1)).  % reductions give a single bit
signature(bvredor, [bv(_N)], bv(1)).
signature(bvsdiv, [bv(N), bv(N)], bv(N)).
signature(bvsdiv_no_overflow, [bv(N), bv(N)], bool).
signature(bvsge, [bv(N), bv(N)], bool).
signature(bvsgt, [bv(N), bv(N)], bool).
signature(bvshl, [bv(N), bv(N)], bv(N)).
signature(bvsle, [bv(N), bv(N)], bool).
signature(bvslt, [bv(N), bv(N)], bool).
signature(bvsmod, [bv(N), bv(N)], bv(N)).
signature(bvsrem, [bv(N), bv(N)], bv(N)).
signature(bvsub, [bv(N), bv(N)], bv(N)).
signature(bvsub_no_overflow, [bv(N), bv(N)], bool).        % as Z3_mk_bvsub_no_overflow
signature(bvsub_no_underflow, [bv(N), bv(N), bool], bool). % as Z3_mk_bvsub_no_underflow; bool: signed
signature(bvudiv, [bv(N), bv(N)], bv(N)).
signature(bvuge, [bv(N), bv(N)], bool).
signature(bvugt, [bv(N), bv(N)], bool).
signature(bvule, [bv(N), bv(N)], bool).
signature(bvult, [bv(N), bv(N)], bool).
signature(bvurem, [bv(N), bv(N)], bv(N)).
signature(bvxnor, [bv(N), bv(N)], bv(N)).
signature(bvxor, [bv(N), bv(N)], bv(N)).

%% the result type depends on the value of an arg, so can't quite do this:
%% signature(int2bv, [int, int], bv(_N)).

% atleast and atmost take any number of bools followed by an int:

signature(atleast, allthen(bool, int), bool).
signature(atmost, allthen(bool, int), bool).

% isoneof(x, v1, v2, ...) is expanded to (x = v1 or x = v2 or ...) before typechecking, but typing it
% directly gives the same result:
signature(isoneof, all(_T), bool).

signature(mk_rational, [int, int], real).

%%%% Strings (argument orders as in SMT-LIB)
signature(str_concat, all(string), string).
signature(str_len, [string], int).
signature(str_substr, [string, int, int], string).        % (s, offset, length)
signature(str_at, [string, int], string).                 % the one-character string at an index
signature(str_contains, [string, string], bool).          % (container, containee)
signature(str_prefixof, [string, string], bool).          % (prefix, s)
signature(str_suffixof, [string, string], bool).          % (suffix, s)
signature(str_indexof, [string, string, int], int).       % (s, substring, start); -1 if absent
signature(str_replace, [string, string, string], string). % (s, from, to), first occurrence
signature(str_lt, [string, string], bool).                % lexicographic
signature(str_le, [string, string], bool).
signature(str_to_int, [string], int).                     % -1 unless all digits
signature(int_to_str, [int], string).                     % "" for negative numbers

%%%% Regular expressions, of sort regex (re_loop/2,3 is typed by a rule in typecheck/4, since its bounds are
%%%% not terms; for the constants, see regex_constant/1)
signature(str_in_re, [string, regex], bool).              % the whole string matches
signature(str_to_re, [string], regex).                    % exactly that string
signature(re_range, [string, string], regex).             % one character between two others
signature(re_star, [regex], regex).
signature(re_plus, [regex], regex).
signature(re_opt, [regex], regex).
signature(re_comp, [regex], regex).                       % the strings that do not match
signature(re_diff, [regex, regex], regex).                % those that match the first only
signature(re_concat, all(regex), regex).
signature(re_union, all(regex), regex).
signature(re_inter, all(regex), regex).

%%%% Arrays (const_array/2 is typed by a rule in typecheck/4, since its first argument is a sort)
signature(select, [array(I, V), I], V).                   % (array, index)
signature(store, [array(I, V), I, V], array(I, V)).       % (array, index, value)

%%%% IEEE floating point. Sorts are fp(Ebits, Sbits), float16, float32, float64 or float128 (see
%%%% canonical_sort/2); the rounding mode, roundingmode, comes first, as in SMT-LIB. Constants
%%%% (fp_value/2) and the conversions with a sort or width argument are typed by rules in
%%%% typecheck/4 (see fp_special/1). +, <, and so on are for int and real only.
signature(fp_abs, [fp(E, S)], fp(E, S)).
signature(fp_neg, [fp(E, S)], fp(E, S)).
signature(fp_add, [roundingmode, fp(E, S), fp(E, S)], fp(E, S)).
signature(fp_sub, [roundingmode, fp(E, S), fp(E, S)], fp(E, S)).
signature(fp_mul, [roundingmode, fp(E, S), fp(E, S)], fp(E, S)).
signature(fp_div, [roundingmode, fp(E, S), fp(E, S)], fp(E, S)).
signature(fp_fma, [roundingmode, fp(E, S), fp(E, S), fp(E, S)], fp(E, S)).   % x * y + z, rounded once
signature(fp_sqrt, [roundingmode, fp(E, S)], fp(E, S)).
signature(fp_rem, [fp(E, S), fp(E, S)], fp(E, S)).
signature(fp_round_to_integral, [roundingmode, fp(E, S)], fp(E, S)).
signature(fp_min, [fp(E, S), fp(E, S)], fp(E, S)).
signature(fp_max, [fp(E, S), fp(E, S)], fp(E, S)).
signature(fp_leq, [fp(E, S), fp(E, S)], bool).
signature(fp_lt, [fp(E, S), fp(E, S)], bool).
signature(fp_geq, [fp(E, S), fp(E, S)], bool).
signature(fp_gt, [fp(E, S), fp(E, S)], bool).
signature(fp_eq, [fp(E, S), fp(E, S)], bool).          % IEEE equality: NaN is not fp_eq to itself
signature(fp_is_normal, [fp(_, _)], bool).
signature(fp_is_subnormal, [fp(_, _)], bool).
signature(fp_is_zero, [fp(_, _)], bool).
signature(fp_is_infinite, [fp(_, _)], bool).
signature(fp_is_nan, [fp(_, _)], bool).
signature(fp_is_negative, [fp(_, _)], bool).
signature(fp_is_positive, [fp(_, _)], bool).
signature(fp_to_real, [fp(_, _)], real).

%! rounding_mode(?Name) is nondet.
%  The IEEE rounding modes: to nearest, ties to even or away from zero; toward positive or negative
%  infinity; toward zero.
rounding_mode(rne).
rounding_mode(rna).
rounding_mode(rtp).
rounding_mode(rtn).
rounding_mode(rtz).

%! regex_constant(?Name) is nondet.
%  The regular expressions that match any one character, any string, and no string.
regex_constant(re_allchar).
regex_constant(re_all).
regex_constant(re_none).

%! builtin_constant(?Name) is nondet.
%  The atoms with a built-in meaning as constants, which cannot name anything else.
builtin_constant(true).
builtin_constant(false).
builtin_constant(Name) :- rounding_mode(Name).
builtin_constant(Name) :- regex_constant(Name).

% Floating-point terms typed by rules in typecheck/4, rather than by signature/3.
fp_special(fp_value).
fp_special(to_fp).
fp_special(to_fp_unsigned).
fp_special(fp_from_ieee_bv).
fp_special(fp_to_sbv).
fp_special(fp_to_ubv).
fp_special(fp_to_ieee_bv).

% Bit-vector terms typed by rules in typecheck/4, since their widths depend on their arguments' widths or
% values.
bv_special(int2bv).
bv_special(zero_extend).
bv_special(sign_extend).
bv_special(rotate_left).
bv_special(rotate_right).
bv_special(extract).
bv_special(concat).

%! canonical_sort(+Sort, -Canonical) is det.
%  Canonical is Sort with each IEEE format name replaced by its fp(Ebits, Sbits) form, so that
%  float32 and fp(8, 24) are the same sort, and integer and boolean by int and bool. float and double are errors: they once meant real.
%  So are SMT-LIB2's names, such as 'Int'.
canonical_sort(S, C) :- var(S), !, C = S.   % after the cut, since C can be bound: the sort expected here
canonical_sort(integer, int) :- !.
canonical_sort(boolean, bool) :- !.
canonical_sort(float16, fp(5, 11)) :- !.
canonical_sort(float32, fp(8, 24)) :- !.
canonical_sort(float64, fp(11, 53)) :- !.
canonical_sort(float128, fp(15, 113)) :- !.
canonical_sort(S, _) :- memberchk(S, [float, double]), !,
    domain_error(sort, S, "use real, or IEEE floating point float16, float32, float64, float128 or fp(Ebits, Sbits)").
canonical_sort(S, _) :- smtlib2_sort_name(S), !,
    domain_error(sort, S, "SMT-LIB2's name of a sort: use int, bool, real, string, regex, bv(N), array(I, V) and so on").
canonical_sort(array(I, V), array(CI, CV)) :- !, canonical_sort(I, CI), canonical_sort(V, CV).
canonical_sort(S, S).

% SMT-LIB2's names of built-in sorts. (predefined_sorts in z3_swi_foreign.c has them too.) As names of sorts here, they
% would probably be mistakes, and z3_smtlib2/1 could not write them.
smtlib2_sort_name(S) :-
    atom(S),
    memberchk(S, ['Int', 'Bool', 'Real', 'String', 'RegLan', 'RegEx', 'Seq', 'Array', 'BitVec', 'RoundingMode',
                  'FloatingPoint', 'Float16', 'Float32', 'Float64', 'Float128']).

% domain_error/2 with a hint about what to use instead.
domain_error(Type, Value, Hint) :- throw(error(domain_error(Type, Value), context(_, Hint))).

% An fp_value/2 value: a number, nan, inf or -inf. Raises an instantiation_error for a variable, or -(_), which
% would match the names below.
fp_constant(V) :- number(V), !.
fp_constant(V) :- \+ ground(V), !, instantiation_error(V).
fp_constant(nan).
fp_constant(inf).
fp_constant(-(inf)).

% "mappable" are non-declared atoms or functions whose type signature needs to be inferred; that is, not pre-defined.
atomic_mappable(X) :- atom(X).

compound_mappable(X, N) :- compound(X),
                           functor(X, F, N),
                           \+ declared(F).

%! mappable_symbol(+Atom)
%  True iff the type for Atom should be inferred, that is, it is not a pre-declared constant or function.
mappable_symbol(X) :- must_be(atom,X), \+ declared(X). %% note that declared applies to true and false

%! reserved_function(+Name) is semidet.
%  True if a term with the functor Name, and arguments, has a built-in meaning in formulas, so that Name cannot
%  be the name of a function. (Unlike the names in builtin_constant/1, it can still name a constant.)
reserved_function(Name) :- declared(Name), !.
reserved_function(Name) :- memberchk(Name, [:, algebraic, bv_numeral, mk_numeral, mk_unsigned_int64]).

check_length(all(_), _) :- !, true.
check_length(allthen(_,_), _) :- !, true.
check_length(L, Arity) :- length(L, Arity).


%! quantifier(@Term, -Vars, -Body) is semidet.
%  True if Term is forall(Vars, Body) or exists(Vars, Body), with Vars a list of bound variables:
%  names, each optionally annotated with a sort (x, or x:int).
quantifier(T, Vars, Body) :- compound(T), compound_name_arity(T, Q, 2), memberchk(Q, [forall, exists]),
                             arg(1, T, Vars), is_list(Vars), arg(2, T, Body).

%! algebraic_value(@Term) is semidet.
%  True if Term has the form of an algebraic number, algebraic(Approx, root(Coefficients, Index)),
%  as Z3 models return for irrational values. It denotes the Index-th smallest real root of the
%  polynomial with integer Coefficients, lowest degree first; Approx is ignored when the term is
%  given to Z3. Such terms are real constants, not function applications, so their arguments are
%  neither typechecked nor declared. Their contents are checked when they are converted for Z3.
algebraic_value(T) :- compound(T), T = algebraic(_Approx, Root), compound(Root), Root = root(_, _).

%%%%%%%% main predicate: typecheck/4 : +Expression, ~Type, +Environment, -NewEnvironment:

%! typecheck(+Expression, ?Type, +InputMap, -OutputMap) is nondet.
%  Given the types in InputMap, checks or infers Type for Expression, and OutputMap is the resulting type
%  map. Raises `instantiation_error` for an unbound subterm. Several typings can succeed, when nothing
%  fixes a type (a numeric constant could be int or real); callers usually take the first.
typecheck(F, _, _, _) :- var(F), !, instantiation_error(F).
typecheck(Term:Type, T, Envin, Envout) :- !, canonical_sort(Type, T),
                                          typecheck(Term, T, Envin, Envout).
typecheck(X, Type, E, E) :- integer(X), !, literal_type(X, Type).
typecheck('$literal'(_, Type0), Type, E, E) :- !, Type = Type0.   % see typecheck_term/5
%% Type is unified after the cut: with typecheck(true, bool, ...) in the head, true expected as an int
%% fell through to the clause for symbols, and became an int constant named true.
typecheck(true, Type, E, E) :- !, Type = bool.
typecheck(false, Type, E, E) :- !, Type = bool.
typecheck(RM, Type, E, E) :- atom(RM), rounding_mode(RM), !, Type = roundingmode.
typecheck(R, Type, E, E) :- atom(R), regex_constant(R), !, Type = regex.
% fp_value(Value, Sort): the value of the floating-point Sort nearest to Value. Its arguments are
% neither typechecked nor declared.
typecheck(fp_value(V, Sort), Type, E, E) :- !,
                                     fp_constant(V),
                                     ground(Sort),
                                     canonical_sort(Sort, Type),
                                     Type = fp(_, _).
% to_fp(RM, X, Sort): X, a real, integer, floating-point number or signed bit vector, as Sort.
typecheck(to_fp(RM, X, Sort), Type, Envin, Envout) :- !,
                                     ground(Sort),
                                     canonical_sort(Sort, Type),
                                     Type = fp(_, _),
                                     typecheck(RM, roundingmode, Envin, E1),
                                     member(XType, [real, int, fp(_, _), bv(_)]),
                                     typecheck(X, XType, E1, Envout).
typecheck(to_fp_unsigned(RM, X, Sort), Type, Envin, Envout) :- !,
                                     ground(Sort),
                                     canonical_sort(Sort, Type),
                                     Type = fp(_, _),
                                     typecheck(RM, roundingmode, Envin, E1),
                                     typecheck(X, bv(_), E1, Envout).
% fp_from_ieee_bv(BV, Sort): the number whose IEEE bits are BV, of Ebits + Sbits bits.
typecheck(fp_from_ieee_bv(BV, Sort), Type, Envin, Envout) :- !,
                                     ground(Sort),
                                     canonical_sort(Sort, Type),
                                     Type = fp(E, S),
                                     N is E + S,
                                     typecheck(BV, bv(N), Envin, Envout).
typecheck(fp_to_ieee_bv(X), Type, Envin, Envout) :- !,
                                     typecheck(X, fp(E, S), Envin, Envout),
                                     integer(E), integer(S),      % the format must be known by now
                                     N is E + S,
                                     Type = bv(N).
% fp_to_sbv(RM, X, Width), fp_to_ubv(RM, X, Width): X rounded to an integer, as a bit vector.
typecheck(T, Type, Envin, Envout) :- compound(T), compound_name_arguments(T, F, [RM, X, W]),
                                     memberchk(F, [fp_to_sbv, fp_to_ubv]), !,
                                     integer(W), W > 0,
                                     Type = bv(W),
                                     typecheck(RM, roundingmode, Envin, E1),
                                     typecheck(X, fp(_, _), E1, Envout).
%% We could allow integer constants  to be real, but this leads to duplicate answers.
%% Without this, we must use, e.g., 2.0 instead of 2 when warranted.
%% typecheck(X, real, E, E) :- integer(X).
typecheck(X, real, E, E) :- float(X), !.
%% introduce a rational type?
typecheck(X, real, E, E) :- rational(X), \+ integer(X), !.
typecheck(X, string, E, E) :- string(X), !.
typecheck(X, real, E, E) :- algebraic_value(X), !.
typecheck(T, bv(N), Envin, Envout) :- functor(T, int2bv, _), !,
                             T = int2bv(N, I),
                             integer(N), N > 0,
                             typecheck(I, int, Envin, Envout).   % any integer expression, not just a literal
% zero_extend(N, X), sign_extend(N, X): X with N more bits. The width of X must be known by now, here or
% from the width of the result; so must all but one of the widths in concat, and that of X in extract.
typecheck(T, Type, Envin, Envout) :- compound(T), compound_name_arguments(T, F, [N, X]),
                                     memberchk(F, [zero_extend, sign_extend]), !,
                                     integer(N), N >= 0,
                                     Type = bv(Width),
                                     typecheck(X, bv(XWidth), Envin, Envout),
                                     widths_sum([N, XWidth], Width).
% rotate_left(N, X), rotate_right(N, X), by a fixed number of bits.
typecheck(T, Type, Envin, Envout) :- compound(T), compound_name_arguments(T, F, [N, X]),
                                     memberchk(F, [rotate_left, rotate_right]), !,
                                     integer(N), N >= 0,
                                     Type = bv(_),
                                     typecheck(X, Type, Envin, Envout).
% extract(High, Low, X): bits High down to Low of X, both included; bit 0 is the least significant.
typecheck(extract(High, Low, X), Type, Envin, Envout) :- !,
                                     integer(High), integer(Low), High >= Low, Low >= 0,
                                     Width is High - Low + 1,
                                     Type = bv(Width),
                                     typecheck(X, bv(XWidth), Envin, Envout),
                                     integer(XWidth), High < XWidth.
% concat(X, Y, ...): the bits of all the arguments, those of the first one highest.
typecheck(T, Type, Envin, Envout) :- compound(T), compound_name_arguments(T, concat, Args), !,
                                     Args = [_, _|_],
                                     Type = bv(Width),
                                     concat_args(Args, Widths, Envin, Envout),
                                     widths_sum(Widths, Width).
typecheck(T, Type, Envin, Envout) :- compound(T), functor(T, mk_numeral, N), !,
                                     N = 2,
                                     T = mk_numeral(String, Type),
                                     typecheck(String, string, Envin, Envout).
typecheck(T, Type, Envin, Envout) :- compound(T), functor(T, mk_unsigned_int64, N), !,
                                     N = 2,
                                     T = mk_unsigned_int64(Integer, Type),
                                     typecheck(Integer, int, Envin, Envout).
%% bv_numeral(Bits): a bit vector from a list of bits, least significant first, each one of
%% true, false, 1 or 0 (what the C code accepts).
%% Q: how to refer to or constrain a single bit in a BV?
typecheck(T, Type, E, E) :- functor(T, bv_numeral, 1), !,
                            T = bv_numeral(L),
                            is_list(L),
                            L \== [],
                            forall(member(B, L), ( nonvar(B), memberchk(B, [true, false, 1, 0]) )),
                            length(L, N),
                            Type = bv(N).
%% Arithmetic, with any number of arguments: each argument is numeric (bool, int or real), and the
%% result is int, or real if some argument is real. Booleans count as 0 or 1, as in Z3.
%% This is one rule rather than overlapping signatures, so that each typing is found once: with the
%% overlapping signatures, a type error near a long sum of reals took exponential time to report.
typecheck(T, Type, Envin, Envout) :- compound(T), functor(T, F, Arity), Arity >= 1,
                                     arithmetic_operator(F), !,
                                     T =.. [F|Args],
                                     member(Type, [int, real]),
                                     arithmetic_args(Args, Type, Envin, Envout, false, SawReal),
                                     ( Type == real -> SawReal == true ; true ).
% re_loop(R, Low, High) and re_loop(R, Low): R from Low to High times, or at least Low times.
typecheck(re_loop(R, Low, High), Type, Envin, Envout) :- !,
                                     integer(Low), integer(High), 0 =< Low, Low =< High,
                                     Type = regex,
                                     typecheck(R, regex, Envin, Envout).
typecheck(re_loop(R, Low), Type, Envin, Envout) :- !,
                                     integer(Low), 0 =< Low,
                                     Type = regex,
                                     typecheck(R, regex, Envin, Envout).
% const_array(IndexSort, Value): the array with Value at every index.
typecheck(const_array(IndexSort, Value), Type, Envin, Envout) :- !,
                                     ground(IndexSort),
                                     canonical_sort(IndexSort, Index),
                                     Type = array(Index, ValueType),
                                     typecheck(Value, ValueType, Envin, Envout).
% forall(Vars, Body) and exists(Vars, Body): Body is typed with each bound variable in scope, shadowing
% any constant of the same name; afterwards, each name means again what it meant before (or nothing).
% An annotated variable (x:int) has that sort; for an unannotated one, the sort is inferred.
typecheck(Q, bool, Envin, Envout) :- quantifier(Q, Vars, Body), !,
                                     bind_variables(Vars, Envin, Inner, Saved),
                                     typecheck(Body, bool, Inner, Inner1),
                                     restore_variables(Saved, Inner1, Envout).
typecheck(between(X, Low, High), bool, Envin, Envout) :- !,
                                     numeric_args([X, Low, High], Envin, Envout).
typecheck(X, T, Envin, Envout) :- atomic_mappable(X), !,
                                  (get_assoc(X/0, Envin, T1) ->
                                       T = T1,
                                       Envin = Envout
                                  ;
                                  (
                                      put_assoc(X/0, Envin, T, Envout)
                                  )
                                  ).
typecheck(X, Type, Envin, Envout) :- compound_mappable(X,Arity), !,
                                     X =.. [F|Subterms],
                                     (get_assoc(F/Arity, Envin, Funtype) ->
                                          Funtype = lambda(Argtypes, Type),
                                          check_signature(Subterms, Argtypes, Envin, Envout)
                                     ;
                                     length(Argtypes, Arity),
                                     Newtype = lambda(Argtypes, Type),
                                     put_assoc(F/Arity, Envin, Newtype, EnvIntermediate),
                                     check_signature(Subterms, Argtypes, EnvIntermediate, Envout)
                                     ).
% check all the comparators:
typecheck(T, bool, E, ER) :- compound(T),
                             functor(T,F,2),
                             comparison_operator(F),
                             T =.. [F, S1, S2],
                             numeric_type(N1),
                             typecheck(S1, N1, E, E1),
                             numeric_type(N2),
                             typecheck(S2, N2, E1, ER).
% Built-ins with a signature (T is not a variable here: the first clause handles those, and the
% comparison operators have no signature).
typecheck(T, Type, Envin, Envout) :-
    functor(T, F, Arity),
    T =.. [F|Subterms],
    signature(F, ArgTypes, Result),
    check_length(ArgTypes, Arity),
    Type = Result,
    check_signature(Subterms, ArgTypes, Envin, Envout).

% An integer literal is an int, or a bit vector where one is already expected; typecheck_term/5 also finds
% this out from what comes later.
literal_type(X, Type) :-
    (   nonvar(Type), Type = bv(W)
    ->  ( integer(W) -> fits_width(X, W) ; true )
    ;   Type = int
    ).

% X is an unsigned or a two's complement signed number of W bits.
fits_width(X, W) :- X < 1 << W, X >= -(1 << (W - 1)).

%! typecheck_term(+Term, ?Type, +MapIn, -TermOut, -MapOut) is semidet.
%  The first solution of typecheck/4 for Term. TermOut is Term, with each integer that is used as a bit
%  vector, such as the 1 in bvadd(x:bv(8), 1), written int2bv(Width, N), as Z3 needs. Fails if Term is
%  ill-typed, or such an integer has an unknown width or does not fit it: for 8 bits, N must be from -128
%  to 255.
%  An integer that could be either is an int.
typecheck_term(Term, Type, MapIn, TermOut, MapOut) :-
    mark_literals(Term, Marked, Types, []),
    once(typecheck(Marked, Type, MapIn, MapOut)),
    maplist(default_int, Types),
    (   memberchk(bv(_), Types)
    ->  literal_values(Marked, TermOut)
    ;   TermOut = Term
    ).

default_int(Type) :- ( var(Type) -> Type = int ; true ).

% The type of a literal in typecheck_term/5 can only be an int or a bit vector; so the literal in 0 = x and
% x = y:bv(8) does not make x an int. Called by freeze/2 once the type is known.
int_or_bv(int).
int_or_bv(bv(_)).

% mark_literals(+Term, -Marked, -Types, ?Rest): Marked is Term with each integer N that is a value, and
% not a parameter such as a number of bits, as '$literal'(N, Type). The difference list has the Types, for
% typecheck/4 to bind.
mark_literals(X, '$literal'(X, Type), [Type|Ts], Ts) :- integer(X), !, freeze(Type, int_or_bv(Type)).
mark_literals(X, X, Ts, Ts) :- \+ compound(X), !.
mark_literals(X, X, Ts, Ts) :- constant_term(X), !.
mark_literals(X, Y, Ts0, Ts) :-
    compound_name_arguments(X, F, Args),
    (   parameters(X, Parameters)
    ->  mark_arguments(Args, 1, Parameters, Args1, Ts0, Ts)
    ;   foldl(mark_literals, Args, Args1, Ts0, Ts)
    ),
    compound_name_arguments(Y, F, Args1).

mark_arguments([], _, _, [], Ts, Ts).
mark_arguments([A|As], I, Parameters, [B|Bs], Ts0, Ts) :-
    (   memberchk(I, Parameters)
    ->  B = A, Ts1 = Ts0
    ;   mark_literals(A, B, Ts0, Ts1)
    ),
    I1 is I + 1,
    mark_arguments(As, I1, Parameters, Bs, Ts1, Ts).

% Constants whose arguments are not terms. (Facts for each functor here and in parameters/2, so that clause
% indexing finds them: they are tried on every subterm.)
constant_term(algebraic(Approx, Root)) :- algebraic_value(algebraic(Approx, Root)).
constant_term(fp_value(_, _)).
constant_term(bv_numeral(_)).
constant_term(mk_numeral(_, _)).
constant_term(mk_unsigned_int64(_, _)).

% parameters(+Term, -Positions): the arguments of Term that are not terms, but numbers of bits, sorts, or
% bound variables.
parameters(_:_, [2]).
parameters(forall(_, _), [1]).
parameters(exists(_, _), [1]).
parameters(int2bv(_, _), [1]).
parameters(zero_extend(_, _), [1]).
parameters(sign_extend(_, _), [1]).
parameters(rotate_left(_, _), [1]).
parameters(rotate_right(_, _), [1]).
parameters(extract(_, _, _), [1, 2]).
parameters(const_array(_, _), [1]).
parameters(re_loop(_, _, _), [2, 3]).
parameters(re_loop(_, _), [2]).
parameters(fp_from_ieee_bv(_, _), [2]).
parameters(to_fp(_, _, _), [3]).
parameters(to_fp_unsigned(_, _, _), [3]).
parameters(fp_to_sbv(_, _, _), [3]).
parameters(fp_to_ubv(_, _, _), [3]).

literal_values('$literal'(N, Type), Value) :- !,
    (   Type = bv(W)
    ->  integer(W), fits_width(N, W),
        Value = int2bv(W, N)
    ;   Value = N
    ).
literal_values(X, X) :- \+ compound(X), !.
literal_values(X, Y) :- mapargs(literal_values, X, Y).

concat_args([], [], E, E).
concat_args([X|Xs], [W|Ws], Ein, Eout) :-
    typecheck(X, bv(W), Ein, E1),
    concat_args(Xs, Ws, E1, Eout).

% Width is the sum of Widths; at most one of them all can be unknown, and is then computed. Fails if a
% computed width is not positive.
widths_sum(Widths, Width) :-
    partition(integer, Widths, Known, Unknown),
    sum_list(Known, Sum),
    (   Unknown = [W]
    ->  integer(Width), W is Width - Sum, W > 0
    ;   Unknown == [],
        Width = Sum
    ).

comparison_operator(F) :- member(F, [<, >, =<, >=, geq, leq]).

% Puts each bound variable in the map, with its sort (a fresh variable if not annotated). Saved lists
% each name with what it meant before, or none.
bind_variables([], E, E, []).
bind_variables([V|Vs], Ein, Eout, [Name-Old|Saved]) :-
    ( V = Name:Sort -> true ; V = Name ),
    must_be(atom, Name),
    ( get_assoc(Name/0, Ein, OldType) -> Old = type(OldType) ; Old = none ),
    canonical_sort(Sort, Canonical),
    put_assoc(Name/0, Ein, Canonical, E1),
    bind_variables(Vs, E1, Eout, Saved).

restore_variables([], E, E).
restore_variables([Name-Old|Saved], Ein, Eout) :-
    ( Old = type(T) -> put_assoc(Name/0, Ein, T, E1) ; del_assoc(Name/0, Ein, _, E1) ),
    restore_variables(Saved, E1, Eout).
arithmetic_operator(F) :- memberchk(F, [+, *, -, minus]).
numeric_type(T) :- member(T, [int, real, bool]).

% Arguments of an arithmetic operation whose result has type Type: an argument's type is at most Type
% (bool < int < real), tried from Type down. SawReal says whether some argument is real.
arithmetic_args([], _, E, E, SawReal, SawReal).
arithmetic_args([A|As], Type, Ein, Eout, SawReal0, SawReal) :-
    arithmetic_arg_type(Type, ArgType),
    typecheck(A, ArgType, Ein, E1),
    ( ArgType == real -> SawReal1 = true ; SawReal1 = SawReal0 ),
    arithmetic_args(As, Type, E1, Eout, SawReal1, SawReal).

arithmetic_arg_type(int, T) :- member(T, [int, bool]).
arithmetic_arg_type(real, T) :- member(T, [real, int, bool]).

numeric_args([], E, E).
numeric_args([A|As], Ein, Eout) :- numeric_type(N), typecheck(A, N, Ein, E1), numeric_args(As, E1, Eout).

check_signature([], allthen(_,_), E, E).
check_signature([Arg], allthen(_,T), Ein, Eout) :- !, typecheck(Arg, T, Ein, Eout).
check_signature([Arg|Rest], allthen(AT,T), Ein, Eout) :- \+ Rest = [],
                                                         typecheck(Arg, AT, Ein, E2),
                                                         check_signature(Rest, allthen(AT,T), E2, Eout).

check_signature([], all(_), E, E).
check_signature([Arg|Rest], all(T), Ein, Eout) :- typecheck(Arg, T, Ein, E2),
                                                  check_signature(Rest, all(T), E2, Eout).
check_signature([], [], E, E).
check_signature([Arg|Rest], [T|TRest], Ein, Eout) :- typecheck(Arg, T, Ein, E2),
                                                     check_signature(Rest, TRest, E2, Eout).

%! typecheck(+Term, ?Type, -OutputMap) is nondet.
%  Checks or infers that Term has Type, starting from an empty map.
typecheck(Term, Type, Eout) :- empty_assoc(Empty), typecheck(Term, Type, Empty, Eout).


% Convenience:

%! typecheck_formula_list(+FormulaList, +MapIn, -MapOut)
%  Convenience, assumes that FormulaList represents a conjunction (all boolean formulas).
typecheck_formula_list([F|R], Ein, Eout) :- typecheck(F, bool, Ein, Enext),
                                            typecheck_formula_list(R, Enext, Eout).
typecheck_formula_list([], E, E) :- true.

%! typecheck_to_list(+Term, -Type, -List)
%  Like typecheck/3 but returns a list instead of an assoc map:
typecheck_to_list(Term, Type, Result) :- empty_assoc(Empty), typecheck(Term, Type, Empty, Eout), assoc_to_list(Eout, Result).


%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%% Unit tests %%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%%

:- begin_tests(type_inference_tests).

test(basic, [true(Atype == int), nondet]) :-
    typecheck(and(a:int > b, c), bool, Map),
    get_assoc(a/0, Map, Atype),
    get_assoc(b/0, Map, int),
    get_assoc(c/0, Map, bool).

test(conflict1, [fail]) :-
    typecheck(a:int, _, Map),
    typecheck(a/0, bool, Map, _Mapout).

test(conflict2, [fail]) :-
    typecheck(f(a:int), int, Map),
    typecheck(f(b:bool), int, Map, _Mapout).

test(conflict3, [fail]) :-
    typecheck(f(f(a:int)),bool, _M).

test(nested) :-
    typecheck(f(f(a:int)), int, M),
    get_assoc(f/1, M, lambda([int], int)).

test(nested1, [fail]) :-
    typecheck(f(g(a):int, g(b):bool):int, _X, _M).

test(nested2, [fail]) :-
    typecheck(f(g(a:int):int, g(b:bool)), _X, _M).

test(divtest, [nondet]) :-
    type_inference:typecheck(a = div(x, y), _T, t, M), % choicepoint between int and real
    type_inference:typecheck(a = div(b:real, 2), _T1, M, _M1). % don't need 2.0

test(ftest) :-
    typecheck(f(a):int, int, M),
    get_assoc(f/1, M, lambda([_A], int)).

test(nodottest) :-
    typecheck(f(a):int, int, M),
    \+ get_assoc(:, M, _).

test(badarity) :-
    \+ typecheck(not(_X,_Y), bool, _R).

%    catch(typecheck(not(X,Y), bool, _Map), error(E, _), true),
%    E =@= syntax_error(arity_error(not(X,Y), 2)) .

test(atleast) :-
    typecheck(atleast(a,b,c,d), bool, Map),
    get_assoc(a/0, Map, bool),
    get_assoc(d/0, Map, int).

test(intreal, set(T == [bool, int, real]) ) :-
    typecheck(a>1, bool, t, R),
    get_assoc(a/0,R,T).

test(bool_plus, set(T == [bool, int]) ) :-
    typecheck((a:int) + b, int, R),
    get_assoc(b/0, R, T).

test(bool_times, set(T == [bool, int]) ) :-
    typecheck((a:int) * b, int, R),
    get_assoc(b/0, R, T).

test(nested_decl, [true((FT == lambda([int], int), GT=FT)), nondet ]) :-
    typecheck(f(g(a:int):int):int = b:int, bool, t, R),
    get_assoc(f/1, R, FT),
    get_assoc(g/1, R, GT).

test(basic_eq, set(T == [int, real])) :-
    typecheck(a = b:int, bool, t, R),
    get_assoc(a/0, R, T),
    get_assoc(b/0, R, int).

% Number of distinct typings of Term (as Type and map), to check that each is found once.
count_typings(Term, Type, N) :-
    findall(Type-L, (typecheck(Term, Type, M), assoc_to_list(M, L)), Sols),
    length(Sols, N).

% Arithmetic is typed by one rule, so each typing is found once (overlapping signatures used to give
% a:real + b:real three identical typings).
test(arith_typings_once, [forall(member(Term-N, [ (a:real) + (b:real) - 1,
                                                    (a:int) + (b:real) - 1,
                                                    (a:int) * (b:int) - 1,
                                                    -(a:real) - 1,
                                                    +(a:int, b:int, c:real) - 1 ]))]) :-
    count_typings(Term, _, Count),
    assertion(Count == N).

test(arith_result_types, [forall(member(Term-Type, [ (a:int) + (b:real) - real,
                                                       (a:bool) + (b:bool) - int,
                                                       (a:bool) * (b:real) - real,
                                                       minus(a:int, 1) - int,
                                                       +(a:int, b:int, c:real) - real ]))]) :-
    typecheck(Term, T, _),
    !,
    assertion(T == Type).

% An unknown argument can be anything numeric no larger than the result.
test(arith_unknown_arg, set(T == [bool, int, real])) :-
    typecheck((a:real) + b, real, M),
    get_assoc(b/0, M, T).

% Arithmetic needs numbers: it used to accept any sort, and booleans as results.
test(arith_not_numeric, [fail]) :-
    typecheck((a:foo) + b, _, _).

test(arith_no_bool_result, [fail]) :-
    typecheck((a:bool) + (b:bool), bool, _).

% A type error near a long sum used to take exponential time (3 s for 12 terms).
test(arith_type_error_fast) :-
    numlist(1, 20, Is),
    foldl([I, S0, S0 + (V:real)]>>format(atom(V), "x~w", [I]), Is, 0.0, Sum),
    % The time limit makes the old behavior fail the test rather than run for hours.
    catch(call_with_time_limit(2, \+ typecheck(and(Sum > 0.0, p:int = q:bool), bool, _)), E, true),
    assertion(var(E)).

% between/3 takes numeric arguments in any combination; [int, real, real] used to be declared twice,
% and [real, int, int] not at all.
test(between_typings, [forall(member(Term, [ between(a:int, b:real, c:real),
                                             between(a:real, b:int, c:int),
                                             between(a:int, b:int, c:int) ]))]) :-
    count_typings(Term, bool, Count),
    assertion(Count == 1).

test(between_not_numeric, [fail]) :-
    typecheck(between(a:foo, 1, 2), bool, _).

numerals(bvadd(x:bv(8), 1), bvadd(x:bv(8), int2bv(8, 1))).
numerals(ite(p, -1, 255) = x:bv(8), ite(p, int2bv(8, -1), int2bv(8, 255)) = x:bv(8)).
numerals(and(<>(x, 0), bvand(x:bv(8), 1) = 0), and(<>(x, int2bv(8, 0)), bvand(x:bv(8), int2bv(8, 1)) = int2bv(8, 0))).
numerals(distinct(1, x:bv(8), 2), distinct(int2bv(8, 1), x:bv(8), int2bv(8, 2))).
numerals(and(f(3) = y, f(x:bv(8)) = z), and(f(int2bv(8, 3)) = y, f(x:bv(8)) = z)).
numerals(and(x = 5, x = 1.5), and(x = 5, x = 1.5)).
numerals(bvadd(1, 2) = x:bv(8), bvadd(int2bv(8, 1), int2bv(8, 2)) = x:bv(8)).
numerals(and(bvugt(y, 5), y = x:bv(16)), and(bvugt(y, int2bv(16, 5)), y = x:bv(16))).    % width known later
numerals(and(f(x:bv(8)) = 3, f(7) = 4), and(f(x:bv(8)) = 3, f(int2bv(8, 7)) = 4)).
numerals(forall([k:bv(4)], bvuge(k, 0)), forall([k:bv(4)], bvuge(k, int2bv(4, 0)))).
numerals(select(a:array(bv(8), int), 5) = 5, select(a:array(bv(8), int), int2bv(8, 5)) = 5).
% Parameters and integers stay as they are:
numerals(zero_extend(8, extract(3, 0, x:bv(8))) = 1, zero_extend(8, extract(3, 0, x:bv(8))) = int2bv(12, 1)).
numerals(rotate_left(3, int2bv(8, 1)) = 8, rotate_left(3, int2bv(8, 1)) = int2bv(8, 8)).
numerals(bv2int(x:bv(8), false) + 1 = 5, bv2int(x:bv(8), false) + 1 = 5).
numerals(const_array(bv(8), 1) = a:array(bv(8), bv(4)), const_array(bv(8), int2bv(4, 1)) = a:array(bv(8), bv(4))).
numerals(fp_to_ubv(rne, to_fp(rne, 1, fp(8, 24)), 8) = 1, fp_to_ubv(rne, to_fp(rne, 1, fp(8, 24)), 8) = int2bv(8, 1)).

test(bit_vector_numerals, [forall(numerals(T, Expected))]) :-
    empty_assoc(Empty),
    typecheck_term(T, _, Empty, Result, _),
    assertion(Result == Expected).

% With nothing else to go by, a literal is an int, and so is what it is equal to.
test(literals_default_to_int) :-
    empty_assoc(Empty),
    typecheck_term(and(x = 5, y = x), bool, Empty, _, Map),
    assoc_to_list(Map, L),
    assertion(L == [x/0-int, y/0-int]).

test(bit_vector_numerals_bad, [forall(member(T, [ bv2int(5, false) = 5,                   % width unknown
                                                 and(bvugt(y, 300), y = x:bv(8)), and(x = 5, x), and(x = 5, x = "s") ])),      % does not fit
                               fail]) :-
    empty_assoc(Empty),
    typecheck_term(T, bool, Empty, _, _).

% int2bv used to accept only an integer literal.
test(int2bv_expression, [nondet]) :-
    typecheck(int2bv(8, (b:int) + 1), T, M),
    assertion(T == bv(8)),
    assertion(get_assoc(b/0, M, int)).

test(int2bv_bad_width, [fail]) :-
    typecheck(int2bv(0, 5), _, _).

% Bit reductions give one bit, not a vector of the argument's width.
test(bit_reductions, [forall(member(Op, [bvredand, bvredor]))]) :-
    T =.. [Op, x:bv(8)],
    typecheck(T, Type, _),
    assertion(Type == bv(1)).

% isoneof was declared with a meaningless type; alldifferent had no type at all.
test(isoneof_bool, [nondet]) :-
    typecheck(isoneof(x, 1, 2), T, M),
    assertion(T == bool),
    assertion(get_assoc(x/0, M, int)).

test(alldifferent_like_distinct, [nondet]) :-
    typecheck(alldifferent(a:int, b, c), T, M),
    assertion(T == bool),
    assertion(get_assoc(c/0, M, int)).

% Coverage of built-ins and special forms that had no direct tests.

% Each Term has the given Type, with the given symbol types.
typing(ite(c, a:int, 2), int, [c/0-bool, a/0-int]).
typing(distinct(a:int, b, c), bool, [b/0-int, c/0-int]).
typing(power(a:real, 2), real, [a/0-real]).
typing(div(a:int, 2), int, [a/0-int]).
typing(div(a:real, 2), real, [a/0-real]).
typing(mod(a:int, 3), int, [a/0-int]).
typing(rem(a:int, 3), int, [a/0-int]).
typing(divides(3, a), bool, [a/0-int]).
typing(xor(p, q, r), bool, [p/0-bool, q/0-bool, r/0-bool]).
typing(atmost(p, q, 1), bool, [p/0-bool, q/0-bool]).
typing(mk_numeral("123", bv(16)), bv(16), []).
typing(mk_unsigned_int64(123, bv(16)), bv(16), []).
typing(bv_numeral([true, false, 1, 0]), bv(4), []).
typing(algebraic(1.4142135623730951, root([-2, 0, 1], 2)), real, []).
typing("a string", string, []).
typing(bvadd(x:bv(8), y), bv(8), [y/0-bv(8)]).
typing(bvsub_no_underflow(x:bv(8), y, s), bool, [y/0-bv(8), s/0-bool]).
typing(bv2int(x:bv(8), true), int, [x/0-bv(8)]).
typing(bvadd(x:bv(8), 1), bv(8), [x/0-bv(8)]).
typing(zero_extend(8, x:bv(8)), bv(16), [x/0-bv(8)]).
typing(sign_extend(0, x:bv(8)), bv(8), [x/0-bv(8)]).
typing(y:bv(16) = zero_extend(4, x), bool, [x/0-bv(12), y/0-bv(16)]).    % the width of x is computed
typing(rotate_left(3, x:bv(8)), bv(8), [x/0-bv(8)]).
typing(bvadd(x:bv(8), rotate_right(3, y)), bv(8), [x/0-bv(8), y/0-bv(8)]).
typing(extract(7, 4, x:bv(8)), bv(4), [x/0-bv(8)]).
typing(concat(x:bv(8), y:bv(4), z:bv(1)), bv(13), [x/0-bv(8), y/0-bv(4), z/0-bv(1)]).
typing(y:bv(16) = concat(x, z:bv(4)), bool, [x/0-bv(12), y/0-bv(16), z/0-bv(4)]).
typing(str_concat("a", s, t), string, [s/0-string, t/0-string]).
typing(str_len(s), int, [s/0-string]).
typing(str_substr(s, i, 2), string, [s/0-string, i/0-int]).
typing(str_contains(s, "x"), bool, [s/0-string]).
typing(str_indexof(s, "x", 0), int, [s/0-string]).
typing(str_replace(s, "a", "b"), string, [s/0-string]).
typing(str_lt(s, "b"), bool, [s/0-string]).
typing(str_to_int(s), int, [s/0-string]).
typing(int_to_str(n), string, [n/0-int]).
typing(str_in_re(s, re_plus(re_range("0", "9"))), bool, [s/0-string]).
typing(str_in_re(s, re_concat(str_to_re(t), re_allchar, re_loop(r, 2, 3))), bool, [r/0-regex, s/0-string, t/0-string]).
typing(re_union(re_opt(r), re_loop(re_all, 2), re_diff(re_none, re_comp(r))), regex, [r/0-regex]).
typing(select(a:array(int, real), i), real, [a/0-array(int, real), i/0-int]).
typing(store(a:array(int, bool), 1, p), array(int, bool), [p/0-bool]).
typing(const_array(int, 0), array(int, int), []).
typing(select(const_array(bv(8), "s"), b), string, [b/0-bv(8)]).
typing(forall([x:int], f(x) > x), bool, [f/1-lambda([int], int)]).
typing(and(x:bool, exists([x:real], x > 0.0)), bool, [x/0-bool]).   % the outer x keeps its type
typing(fp_add(rne, x:float32, y), fp(8, 24), [x/0-fp(8, 24), y/0-fp(8, 24)]).
typing(fp_add(m, x:fp(8, 24), y:float32), fp(8, 24), [m/0-roundingmode]).   % the same sort
typing(fp_value(0.1, float64), fp(11, 53), []).
typing(fp_value(-inf, float16), fp(5, 11), []).
typing(fp_value(nan, fp(4, 6)), fp(4, 6), []).
typing(fp_lt(x:float32, fp_value(1, float32)), bool, [x/0-fp(8, 24)]).
typing(fp_is_nan(x:float64), bool, [x/0-fp(11, 53)]).
typing(fp_fma(rtz, x:float32, y, z), fp(8, 24), [z/0-fp(8, 24)]).
typing(to_fp(rne, r, float32), fp(8, 24), [r/0-real]).          % an unknown argument is real
typing(to_fp(rne, x:float64, float32), fp(8, 24), [x/0-fp(11, 53)]).
typing(to_fp(rne, b:bv(8), float32), fp(8, 24), [b/0-bv(8)]).
typing(fp_to_sbv(rtz, x:float32, 16), bv(16), [x/0-fp(8, 24)]).
typing(fp_to_ieee_bv(x:float32), bv(32), [x/0-fp(8, 24)]).
typing(fp_from_ieee_bv(b, float64), fp(11, 53), [b/0-bv(64)]).
typing(fp_to_real(x:float16), real, [x/0-fp(5, 11)]).
typing(select(a:array(int, float32), i), fp(8, 24), [a/0-array(int, fp(8, 24))]).
typing(forall([x:float32], fp_leq(x, x)), bool, []).

test(typings, [forall(typing(Term, Type, Symbols)), nondet]) :-
    typecheck(Term, T, M),
    assertion(T == Type),
    forall(member(S-ST, Symbols), assertion(get_assoc(S, M, ST))).

% These do not type.
ill_typed(ite(c, a:int, b:bool)).          % branches of different types
ill_typed(ite(1, a, b)).                    % condition not boolean
ill_typed(mod(a:real, 2)).                  % mod and rem are integer-only
ill_typed(bvadd(x:bv(8), y:bv(16))).        % different widths
ill_typed(zero_extend(-1, x:bv(8))).
ill_typed(zero_extend(n, x:bv(8))).         % the number of bits is not a formula
ill_typed(zero_extend(8, x)).               % width of x unknown
ill_typed(y:bv(8) = zero_extend(8, x)).     % x would have no bits
ill_typed(y:bv(8) = sign_extend(8, x:bv(8))).
ill_typed(rotate_left(1.0, x:bv(8))).
ill_typed(rotate_left(1, x:int)).
ill_typed(extract(8, 0, x:bv(8))).          % no bit 8
ill_typed(extract(0, 1, x:bv(8))).
ill_typed(extract(1, x:bv(8))).
ill_typed(concat(x:bv(8))).
ill_typed(concat(x:bv(8), y)).
ill_typed(bvadd(x:bv(8), 256)).             % does not fit
ill_typed(x:bv(8) = -129).
ill_typed(bvadd(x:bv(8), 1.0)).
ill_typed(bv_numeral([1, x])).              % a bit that is not a bit
ill_typed(bv_numeral([])).                  % no bits
ill_typed(not(_)).                          % unbound subterms are errors, see below
ill_typed(and(p, 3)).                       % 3 is not a bool
ill_typed(str_len(3)).                      % not a string
ill_typed(str_concat("a", 1)).             % not a string
ill_typed(str_in_re(s, "a")).               % a string is not a regular expression: use str_to_re
ill_typed(re_star("a")).
ill_typed(re_loop(re_all, 3, 2)).           % bounds the wrong way around
ill_typed(re_loop(re_all, n)).              % bounds must be numbers
ill_typed(re_all = 1).
ill_typed(select(a:array(int, int), "x")).  % index of the wrong sort
ill_typed(store(a:array(int, int), 1, 2.0)). % value of the wrong sort
ill_typed(const_array(_, 0)).               % index sort unknown
ill_typed(forall([x:int], and(x, p))).      % x is not a bool
ill_typed(exists([x:int], x + 1)).          % the body is not a formula
ill_typed((x:float32) + 1).                 % arithmetic is for int and real; use fp_add
ill_typed(x:float32 < y).                   % likewise; use fp_lt
ill_typed(fp_add(rne, x:float32, y:float64)). % different formats
ill_typed(fp_add(x:float32, x, x)).         % the rounding mode comes first
ill_typed(fp_value(1.0, real)).             % not a floating-point sort
ill_typed(fp_value(foo, float32)).          % not a number, nan, inf or -inf
ill_typed(fp_from_ieee_bv(b:bv(16), float32)). % float32 has 32 bits
ill_typed(fp_to_ieee_bv(x)).                % the format is unknown

test(ill_typed, [forall(ill_typed(Term))]) :-
    \+ catch(typecheck(Term, _, _), error(instantiation_error, _), fail).

% float and double once meant real; they are now errors, as is fp_add(rne, ...) with them.
test(float_and_double_removed, [forall(member(S, [float, double])),
                                throws(error(domain_error(sort, S), _))]) :-
    typecheck(x:S > 1.0, _, _).

test(canonical_sorts) :-
    canonical_sort(array(float32, float128), S),
    assertion(S == array(fp(8, 24), fp(15, 113))).

test(unbound_term, [throws(error(instantiation_error, _))]) :-
    typecheck(_, _, _).

test(unbound_fp_value, [forall(member(V, [_, -(_)])), throws(error(instantiation_error, _))]) :-
    typecheck(fp_value(V, float32), _, _).

% A function name can be used with different arities, each with its own type.
% A quantifier's bound variable is not in the map afterwards.
test(bound_not_in_map, [nondet]) :-
    typecheck(forall([x], g(x) = 1), bool, M),
    assertion(\+ get_assoc(x/0, M, _)),
    assertion(get_assoc(g/1, M, lambda([_], int))).

test(overloading_by_arity, [nondet]) :-
    typecheck(and(f(a:int) = 1, f(a, b:bool) = 2.0), bool, M),
    assertion(get_assoc(f/1, M, lambda([int], int))),
    assertion(get_assoc(f/2, M, lambda([int, bool], real))).

% A symbol keeps one type within a formula: p cannot be a boolean and equal to an integer.
% (Booleans are allowed in arithmetic, so and(p, p + 1 = 2) does type.)
test(symbol_type_conflict, [fail]) :-
    typecheck(and(p, p = 3), bool, _).

% true and false are Booleans, never constants of another sort.
test(true_false_only_bool, [forall(member(C-T, [true-int, false-real, true-string]))]) :-
    empty_assoc(E),
    assertion(\+ typecheck(C, T, E, _)).

test(true_not_int_in_equality) :-
    empty_assoc(E),
    assertion(\+ typecheck(x:int = true, bool, E, _)).

:- end_tests(type_inference_tests).
