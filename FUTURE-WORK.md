# Future work

Z3 features that could be added to this integration, roughly in the suggested order.
Effort estimates are rough: small is a day or less, moderate a few days, large more.

Current support, for reference: `int`, `real` and `bool` sorts, enumerations, uninterpreted sorts and
functions, bit vectors, arithmetic (nonlinear too, with exact irrational values in models), propositional
logic and equality, pseudo-Boolean `atleast`/`atmost`, strings and regular expressions, arrays, quantifiers and IEEE floating
point; unsat cores, explanations and relaxations, optimization, timeouts and interrupts; SMT-LIB2 import
and export; algebraic datatypes; and Prolog variables in formulas, with `z3_label/1`. Still open:
items 11 and 12, the leftovers listed under the items that are done, and items 13, 17, 24, 28 and 31.

## Gaps in what is already there

### 1. Irrational values in models (done)

Irrational values now appear as `algebraic(Approx, root(Coefficients, Index))`; see the README.
What follows describes the problem as it was.


With nonlinear real arithmetic, a model can contain an irrational number, and it is currently lost:

```prolog
?- z3_push(x:real * x:real = 2.0), z3_push(x > 0.0), z3_model(M).
M = model{constants:[x='RootObject'], functions:[]}.
```

Z3 can give a decimal approximation (`Z3_get_numeral_decimal_string`) or bounds
(`Z3_get_algebraic_number_lower` / `Z3_get_algebraic_number_upper`). Returning one of those, or a term
such as `root(Polynomial, Index)` for the exact value, would replace the silent `'RootObject'`.

### 2. A string sort and string operations (done)

There is now a `string` sort, with the operations listed under Reserved names in the README
(`str_len`, `str_concat`, `str_contains`, ...). Strings are passed by code point, so non-ASCII
characters and backslashes are kept exactly. Regular expressions are there too (`str_in_re`, `re_star`, ...),
except `str.replace_re` and `str.replace_re_all`: Z3 5.4 answers `unknown` even for
`str.replace_re("xaab", a+, "c") = "xcb"`. What follows describes the problem as it was.


String literals are converted to Z3 strings, but there is no `string` sort, so `s:string` creates an
unrelated uninterpreted sort:

```prolog
?- z3_push(s:string = "abc").
ERROR: different types for equals, failing
ERROR: sort1: string
ERROR: sort2: String
```

Add the sort, then the basic operations: length, concatenation, substring, `contains`, `indexof`,
conversion to and from integers, and later regular expressions.

## New solver capabilities

### 3. Timeouts and interrupts (done)

There is now `z3_set_timeout/1,2`, `z3_interrupt/1` and `z3_reason_unknown/1,2`, and a running
`z3_check` responds to `call_with_time_limit/2`, `thread_signal/2` and Ctrl-C; see the README.
What follows describes the problem as it was.


A solver `timeout` parameter, and a `z3_interrupt/1` predicate built on `Z3_interrupt`, which is safe to
call from another thread. This would complete the work on busy handles: a thread waiting for a handle
can already be interrupted (by `call_with_time_limit/2`, `thread_signal/2` or Ctrl-C), but a running
`z3_check` cannot, since it only sees Prolog signals after Z3 returns.

### 4. Unsat cores and checking under assumptions (done)

There is now `z3_unsat_core/2` and `z3_minimal_core/2` in `z3.pl`, and `z3_check_assumptions/3` and
`z3_get_unsat_core/2` at the lower level; see the README. On 203 formulas with a conflict among 3 of
them, `z3_minimal_core/2` gives the same result as QuickXplain alone, about 14 times faster.
What follows describes the plan as it was.


`Z3_solver_assert_and_track`, `Z3_solver_check_assumptions` and `Z3_solver_get_unsat_core`.
`quickexplain.pl` finds minimal conflicting subsets with repeated push, check and pop; a native unsat
core would give it a fast first approximation, or replace it in simple cases, and could be tested
against it.

### 5. Optimization (done)

There is now a one-shot `z3_optimize/2` in `z3.pl`, and `z3_optimize/5` at the lower level, with
`minimize`, `maximize` and weighted soft constraints; see the README. A persistent, incremental
optimizer per handle was not added. What follows describes the plan as it was.


`Z3_optimize`: `minimize` and `maximize` objectives, and weighted soft constraints. Today only
satisfiability can be checked, so this would open up problems such as scheduling and assignment. It needs
a second kind of object beside the solver, probably held by the handle.

## More of Z3's logic

### 6. Algebraic datatypes (done)

There is now `z3_declare_datatype/2` and `z3_declare_datatypes/1` (for mutual recursion), with
constructors, `is_C` recognizers and accessors, constructor terms in models, and datatypes in
SMT-LIB2 import; see the README. Not done: parametric datatypes (`list(T)`), and fields whose sort
contains a datatype being declared (`array(int, tree)`). What follows describes the plan as it was.


`Z3_mk_datatype`: records, lists and trees. They map naturally onto Prolog terms, so `cons(H, T)` could be
a real Z3 datatype rather than an uninterpreted function. Needs a declaration syntax, constructors,
accessors and recognizers, and conversion of datatype values back to Prolog.

### 7. Arrays (done)

There is now an `array(IndexSort, ValueSort)` sort, with `select/2`, `store/3` and `const_array/2`; model
values are `store` chains over `const_array`, as Z3 gives them, and can be used in formulas again; see the
README. Not handled: array values that Z3 gives as references to a function interpretation (`as-array`),
which did not occur without quantifiers. What follows describes the plan as it was.


`select` and `store`, with an `array(Index, Value)` sort. Mostly sort handling and type inference in
`type_inference.pl`, plus converting array values in models back to Prolog.

### 8. Quantifiers (done)

There is now `forall(Vars, Body)` and `exists(Vars, Body)`, with scoped bound variables in type inference
and in the C conversion, and quantified assertions converted back to Prolog; see the README. Not added:
patterns (triggers) for quantifier instantiation, and lambda terms. What follows describes the plan as it was.


`forall` and `exists` over typed variables. The C side is small (`Z3_mk_forall_const`,
`Z3_mk_exists_const`), but type inference needs scoped variables, and converting terms back needs to
handle bound variables.

### 9. Floating point (done)

Z3's IEEE floating-point sorts, with rounding modes, operations, conversions and exact values in models
(see the README). The `float` and `double` sort names, which meant reals, are now errors. Not done: bit
vectors to floating point by `fp(Sign, Exponent, Significand)`, and optimizing floating-point terms,
which Z3 does not support.

## Smaller conveniences

### 10. SMT-LIB2 import and export (done)

There is now `z3_smtlib2/1`, `z3_push_smtlib2/1` and `z3_smtlib2_formulas/2` in `z3.pl`, and
`z3_solver_smtlib2/2`, `z3_parse_smtlib2/4` and `z3_eval_smtlib2/2` at the lower level; see the README.
Enumeration sorts are imported; other datatypes wait for item 6. What follows describes the plan as it
was.


`Z3_solver_to_string` and `Z3_eval_smtlib2_string`, to dump the current assertions for other solvers or
load benchmarks.

### 11. Several solvers per handle (moderate)

Each handle bundles one solver, deliberately, to keep the Prolog side simple. Separate solvers sharing a
handle's declarations would allow independent queries without redeclaring types.

## Big numbers

### 12. GMP for big integers and rationals

See the Future Work section of the README: big numbers could be passed between Prolog and Z3 with GMP
instead of through text, mostly speeding up the way back to Prolog.

## Found while working on the above

### 13. Making the solver state follow backtracking with undo/1 (blocked)

`z3.pl` keeps Z3's scopes in step with Prolog's backtracking with a backtrackable depth counter, which
every predicate that reads the solver must resolve first. SWI-Prolog's `undo/1` could do this directly:
each push would register its pop, and each push's new declarations their removal, so Z3's state would
follow the current branch with nothing to resolve. A version of `z3.pl` that does this is on the local
`undo-solver` branch. It cannot be merged yet: with SWI-Prolog 11.0.0, an undo goal can be lost (under
plunit, a test with a `true(...)` option after exactly two tests runs only one of its two), which leaves
declarations behind; and with 9.1.21, a clause that registers an undo goal and then fails crashes the
VM. The branch has a minimal reproduction (`test/undo_lost.pl`) and an issue description
(`test/undo_lost_issue.md`) for the SWI-Prolog maintainers. Revisit when `undo/1` is reliable.

### 14. Enumeration sorts in the stateful REPL (done)

`declare_enum/2` declares one, and `decl/1` shows sorts as they are written in formulas. Leftovers:
`add_smtlib2/1` does not declare the enumeration sorts and datatypes of a script in the REPL, there is no
command for other datatypes, and `save_formulas/1` saves the formulas only.

### 15. Quieter error output in the tests (done)

The C code prints its messages to Prolog's `user_error`, not C's `stderr`, so `make test` can have the
test framework hide those of tests that pass, and show those of tests that fail.

### 16. Tests that depend on what is loaded (done)

The tests of `z3_swi_foreign.pl` now pass without `z3.pl`. The `finalize_memory` tests relied on `z3.pl`'s
global handle: with no live handle, finalizing succeeds.

### 17. The `:` operator (design)

`z3.pl` and `stateful_repl.pl` export `:` at priority 299, so that `x:int` binds tighter than `+` and
`=`. Where they are loaded, module-qualified predicate indicators need parentheses, as in
`lists:(append/3)`. This is documented in the README; avoiding it would mean another annotation syntax.

## Found while writing the Sudoku, knights-and-knaves and bit tricks examples

### 18. More bit-vector operations (done)

`zero_extend(N, X)`, `sign_extend(N, X)`, `extract(High, Low, X)`, `concat(X, Y, ...)`, `rotate_left(N, X)`
and `rotate_right(N, X)` work in formulas and in what is read back. Leftover: the widths are computed as
the formula is typed, from left to right, so a width that is only given later is a type error, as in
`zero_extend(8, x) = y and x:bv(8) = z`.

### 19. Plain numbers in bit-vector formulas (done)

Type inference gives an integer literal the bit-vector sort that its context requires, so `bvxor(x:bv(32), 0)`
works, and `typecheck_term/5` writes it `int2bv(32, 0)` for Z3. A literal that does not fit the width is a
type error. Formulas read back from Z3 have `int2bv/2`, as before. Leftover: a formula is typed when it
is pushed, so in one push `x = 5` and in the next `x:bv(8) = y` is a type error, since `x` is an integer
by then.

### 20. Mixing integers and bit vectors is slow (known Z3 behavior; documented)

Formulas that convert between the two with `bv2int` (or `int2bv` on non-constant terms) can make Z3
very slow: proving the overflow-free average, as `bv2int(Average, false) = (bv2int(x, false) +
bv2int(y, false)) div 2`, did not finish in a minute, against 0.01 s for the same property in pure
64-bit bit vectors. The README says so, and suggests staying within bit vectors.

### 21. Integer encodings of finite domains are slow (known Z3 behavior; documented)

Integers from 1 to 9 are a poor encoding for Sudoku-like problems: Z3 5.4.1 takes 20 to 25 s to find
any 9x9 Latin square (distinct rows and columns) over them, and the time grows quickly with the size
(1 s for 7x7, 5 s for 8x8). An enumeration sort or 4-bit bit vectors take a few hundredths of a
second. This is not incremental mode: one check of the whole problem is just as slow. It matters more
in `z3.pl` than elsewhere, since every `z3_push` runs a check, so a problem's rules are solved before
its data (such as the clues) are pushed; pushing the data first helps. `examples/smt2/` has the Latin
square in the three encodings, with a script that times them, and `examples/sudoku.pl` explains its
choice of an enumeration sort. The README mentions this next to enumeration sorts.

### 22. Pushing inside forall/2 does nothing (documented)

`z3_push/1` is undone on backtracking, like a Prolog binding, so `forall(member(F, Fs), z3_push(F))`,
or any failure-driven loop, leaves nothing pushed, silently: the Sudoku example first returned grids
that broke every rule because of this. It follows from the design, but it is an easy mistake. The README
warns about it and shows the alternatives, `maplist(z3_push, Fs)` or one pushed conjunction.

### 23. z3_push/1 fails at the end of an enumeration (documented)

Enumerating solutions by blocking each model with `z3_push(not(...))` ends with that push failing, since
the last block makes the formulas inconsistent. A loop written with `z3_push/1` then fails as a whole,
instead of stopping. `z3_push/2`, which gives the status, is the one to use; `count_solutions/3` in
`examples/sudoku.pl` does. `z3_label/1` covers the common case; a predicate that enumerates or counts
models of a list of terms (with a limit) might be worth adding, since blocking clauses are a common
idiom.

### 24. Synthesis with forall over bit vectors can be slow (observation)

Finding a constant with an exists-forall query works well for small widths: the multiplier that divides
8-bit numbers by 3, with 16-bit arithmetic, takes hundredths of a second. The 32-bit version (16-bit
numbers, multiplier 43691, shift 17) takes about 10 s, so `examples/bit_tricks.pl` uses the small one.
Nothing to fix; worth knowing when writing such queries, together with a timeout.

### 25. A formula's status, without leaving it pushed (done)

There is now `z3_formula_status/2`, which gives `l_true`, `l_false` or `l_undef`, and `z3_is_implied/2` and
`z3_is_consistent/2`, which answer `yes`, `no` or `unknown`; see the README. They raise an error if the
formula is ill-typed, where `z3_is_implied/1` and `z3_is_consistent/1` just fail when the answer is no, when
Z3 cannot decide, and for a type error. The examples use them.

### 26. z3_explain/2 may not be minimal when Z3 cannot decide (done)

QuickXplain takes an undecided check for a consistent one, so after a timeout `z3_explain/2` (and
`z3_minimal_core/2`) can keep formulas that are not needed; the core is still inconsistent. The README now
says so, and `z3_explain/3` tells whether the core is known to be minimal. `examples/sudoku.pl` and
`examples/knights_knaves.pl` use it.

### 27. Declaring the same enumeration twice (done)

`z3_declare_enum/2` now succeeds if the sort is already declared with the same values, in any order, and
raises a `permission_error` for other values, as `z3_declare_datatype/2` does. It used to fail for both.

### 28. Formulas with repeated subterms (moderate)

A term that uses the same subterm many times is converted once for each use, in both directions, so a
term such as `f(T) + f(T)`, nested, takes time exponential in its depth, although Prolog and Z3 both store
`T` once. The conversions in `z3_swi_foreign.c` could remember the subterms they have converted. Type
inference and the other passes over a formula in Prolog would need the same.

## Found while writing the uninterpreted functions examples

### 30. Annotating a compound term's sort twice (done)

`(f(a:int):int):int = 1` was a type error, although the two sorts agree; now a term can have any number of
annotations, as long as they agree. This happens easily when Prolog predicates build a formula, each
annotating the terms it is given. The cause was `remove_type_annotations/2`, which removed only one of
them; it also lost the sorts of a quantifier's variables if the quantifier itself was annotated, as in
`forall([x:int], x * x >= 0):bool`.

## Found while fixing SMT-LIB2 import

### 31. Importing more Z3 operations from SMT-LIB2 (small)

`z3_push_smtlib2/1` and `z3_smtlib2_formulas/2` raise a `domain_error` for a Z3 operation that formulas do not
have; before, it silently became an uninterpreted function. Some formulas can therefore be exported with
`z3_smtlib2/1` but not read back, though they have a Prolog form:

- `atmost` and `atleast`: Z3's `at-most` and `at-least`, with the bound as a parameter rather than an argument;
- `bvmul_no_overflow` (signed and unsigned) and `bvmul_no_underflow`: `bvsmul_noovfl`, `bvumul_noovfl` and
  `bvsmul_noudfl`;
- `divides`: exported as `((_ divisible 2) n)`, which Z3's own parser rejects (`unknown constant divisible`, with
  Z3 5.4.2), so the import fails at parsing.

The first two need cases in the conversion from Z3 terms to Prolog in `z3_swi_foreign.c`, as `int2bv` has. Other
operations, such as `abs`, `bvcomp`, `repeat` and `str.replace_all`, would first need to be added to formulas.
The lower-level `z3_parse_smtlib2/4` does not make this check.

## Found while fixing the code review's findings

### 32. One table of built-in sort names in the C code (done)

`mk_sort` in `z3_swi_foreign.c` compared a sort's name with each built-in one, and another function listed the
same names again, to reject a sort that an SMT-LIB2 script declares under one of them (finding 24 of
[REVIEW-FINDINGS.md](REVIEW-FINDINGS.md)). Both now use one table, `predefined_sorts`.

### 33. Reserved names for constructors and fields (done)

An SMT-LIB2 script cannot declare a function named `algebraic`, `bv_numeral`, `mk_numeral` or `mk_unsigned_int64`,
which have a meaning in formulas (`reserved_function/1` in `type_inference.pl`). `z3_declare_datatypes/1` accepted
them as constructors and fields, although a formula could not then use a constructor such as `algebraic/2`. Now it
makes the same check, and raises a `permission_error`, except for constructors without fields, which are constants.

## Found while writing the web pages

### 34. SMT-LIB2 text with a name for two things (done; renaming is left)

A constant can have the same name as a function, or as a field or constructor of a datatype. Z3 keeps them apart, but
cannot read them back in SMT-LIB2 text, and the `z3` command then goes on without that assertion, so its answer can be a
wrong `sat`. The same happens with anything used inside a quantifier that has a variable of the same name, as in
`forall([f:int], f > f(3))`. `z3_smtlib2/1` now raises a `domain_error` with the name instead of writing such text:

```prolog
?- z3_push(f:int = f(3):int), z3_smtlib2(S).
ERROR: Domain error: `unambiguous_smtlib2_name' expected, found `f'
```

Two things are left:

- Exporting these formulas too. Z3 reads the constant if it is written as `(as f Int)`, but the text comes from
  `Z3_solver_to_string`, which does not do that. So `z3_smtlib2/1` would have to rename the constants, with
  `Z3_substitute`, for example, or the quantifiers' variables. `examples/web/program.pl` does so for the laptop.
- A function with the name and arguments of one of SMT-LIB2's own, as in `abs(1):int = 2`. Z3 cannot read that back
  either, and there is no error yet.

## Releases

### 29. Tag and publish release 0.9.0 (done)

Release 0.9.0 is the first one, tagged `v0.9.0`. The steps, for the next one:

1. On an up-to-date `main`, run `make`, `make test`, `make leaks` and the tests of the examples.
2. In `CHANGELOG.md`, put the version and the date on the section of the release, and check that it covers
   everything merged since the last one. `main` only takes pull requests, so make one for this, and merge it.
3. Tag the merge commit and push the tag, as in `git tag -a v0.9.0 -m "Release 0.9.0"`, then
   `git push origin v0.9.0`.
4. Publish a GitHub release for the tag, with its section of `CHANGELOG.md` as the text:
   `gh release create v0.9.0 --verify-tag --title "0.9.0" --notes-file FILE`. Relative links, such as the one to
   `README.md`, may not work there: make them full URLs.

The version is 0.9.0 rather than 1.0.0 because item 17, the priority of `:`, is open, and settling it could break
programs. Settle it before 1.0.0.

## Suggested order

Parametric datatypes (a leftover of 6) when needed; 11 when independent queries on shared declarations are
needed; 28 if formulas that repeat large subterms turn out to be common; and 13 when SWI-Prolog's `undo/1` is
fixed.
