# Release notes

## After 0.9.0

- **Regular expressions**: `str_in_re(S, R)`, with `R` made of `str_to_re`, `re_range`, `re_star`, `re_union` and
  others, or by `z3_regex/2` from a pattern such as `"[a-z]+-[0-9]{3}"`. The terms' names are now reserved, and
  so is the sort name `regex`. The C code has changed: run `make`.
- **New examples** that combine several features: `examples/access_policy.pl` checks access policies, with datatypes,
  regular expressions, bit vectors, explanations and more, and `examples/configurator.pl` configures a product, with
  datatypes, reals, optimization, explanations and more.
- **Web pages** for those two examples, the Einstein puzzle and sudoku: run `./examples/web.pl`, change the choices or
  the rules, or add clues to the puzzles, and Z3 answers again.
- **`z3_smtlib2/1` raises a `domain_error`** if the text would be ambiguous, because a constant has the same name as a
  function, or as a field or constructor of a datatype, or because one of these is used inside a quantifier with a variable
  of the same name. Z3 could not read such text back, and the `z3` command went on without the
  formula, so its answer could be wrong. `z3_solver_smtlib2/2`, and `smtlib2/1` in the stateful REPL, do the same.
- **`z3_reset/0` inside `findall_in_new_solver/4`** (which the stateful REPL uses) now raises a `permission_error`.
  It used to end in another error, and clear the formulas pushed outside.
- **Fixed**: a compound term can have several sort annotations that agree, as in `(f(a:int):int):int`, and a
  quantifier can have one, as in `forall([x:int], x * x >= 0):bool`. Both used to be type errors.
- **Fixed**: an annotation with an unbound sort, as in `a:T = 1`, could raise a `domain_error` about `float`. The
  sort is now inferred.
- **Fixed**: an unbound value in a floating-point constant, as in `fp_value(V, float32)`, raises an
  `instantiation_error`. It used to be taken as `nan`, and `V` bound to it.
- **Fixed**: `=>` in an SMT-LIB2 script is imported as `implies`. It used to become an uninterpreted function, so
  an inconsistent script could be accepted, and `z3_smtlib2/1` and `z3_push_smtlib2/1` lost implications.
- **Z3 operations that formulas do not have**, such as `abs` or `bvcomp`, now raise a `domain_error` when an
  SMT-LIB2 script uses them. They used to become uninterpreted functions too.
- **Fixed**: the Z3 constants made for Prolog variables are now named `$v_0`, `$v_1`, ..., rather than `v_0`,
  `v_1`, ..., so they no longer clash with your own constants of those names. They show in models and in
  `z3_smtlib2/1`.
- **Fixed**: unifying a Prolog variable that stands for a Z3 constant with a value or variable of another sort, as
  in `z3_push(X:int > 3), X = "abc"`, now fails. It used to succeed, and drop the constraints on the variable.
- **Fractions in models are Prolog rationals**, such as `1r3`; they used to be terms such as `1/3`, which mean
  integer division, and so 0, when used in a formula. `z3_label/1` could go on forever because of that. Code
  that matches such a value with `N/D` can use `rational(V, N, D)` instead. The C code has changed: run `make`.
- **Fixed**: names of constants, functions, sorts, constructors and fields can have any characters but the null
  character, as in `'λx':int`. Those outside Latin-1 could crash, or be taken for one another. The C code has
  changed: run `make`.
- **Names that clash are errors.** An SMT-LIB2 script that declares a function with a reserved name, such as
  `minus`, or a constant such as `rne`, raises a `permission_error`; it used to get the built-in meaning. So does
  declaring a datatype whose constructors share a field name, or an enumeration with a value that is already the
  name of a constant or of another enumeration's value: the last one declared used to replace the others.
- **Fixed**: `z3_declare_datatype/2` could refuse a name that only formulas undone by backtracking had used.
- **Fixed**: the sort names `integer` and `boolean` work as `int` and `bool`, as the README says.
- **Fixed**: a variable that stands for a Z3 constant can be unified with one that has only other attributes, as
  from `dif/2` or `freeze/2`.
- **Fixed**: `z3_push_and_print/2` gives `l_type_error` for an ill-typed formula, rather than an assertion error.
- **Fixed**, in the stateful REPL: `implied/1` and `consistent/1` failed for a quantifier whose variables are not
  in alphabetical order, and `explain/2` could give the same formula twice.
- **Fixed**, in the stateful REPL: `implied/1` and `consistent/1` failed for formulas with a sort inside, such as
  `const_array(int, 0)`; an `add/1` that raised an error could leave symbols declared, so that a later one failed;
  and `save_formulas/1` lost the link between formulas that share a Prolog variable (files saved before do not have
  it).
- **Fixed**: `isoneof`, `alldifferent` and quantifiers can be used inside each other, as in
  `forall([x:int], exists([y], y > x))` with no sort for `y`; the inner ones were not expanded.
- **Fixed**: `z3_eval/2` accepts `isoneof`, `alldifferent` and annotated function terms, as in `f(a:int):int`, and
  objectives of `z3_optimize/2` accept the first two.
- **Fixed**: `z3_minimal_core/2` could raise a `type_error` if a formula outside the core had a sort annotation
  that the core needed.
- **Reals inside datatype terms, arrays and function arguments** are written as reals in values from Z3, as in
  `point(1.0, 2.0)` or `f(5.0) = 7`. They used to be integers, `point(1, 2)`, which gave a type error when used in a
  formula, so `z3_label/1` failed. Other values are as before: `x = 2`. The C code has changed: run `make`.
- **Faster** `z3_push/1` and, in the stateful REPL, `add/1` for formulas with many new symbols.
- **Fixed**: a time limit or Ctrl-C that came just as Z3 started a check could be ignored until the check ended.
- **Fixed**: a function, datatype, constructor or field name with a null character is an error, as it was for
  constants. The name used to be cut short there, so that two functions could become one.
- **Sorts that an SMT-LIB2 script declares with the name of a built-in sort here**, such as `regex` or `real`, now
  raise a `permission_error`. They used to become the built-in sort. The C code has changed: run `make`.
- **Fixed**: `z3_declare_enum/2` could crash if a datatype of the same name had been rejected. It now raises a
  `permission_error`. The C code has changed: run `make`.
- **More names are refused for constructors and fields**: `z3_declare_datatype/2` raises a `permission_error` for
  `algebraic`, `bv_numeral`, `mk_numeral` and `mk_unsigned_int64`, as for other built-in names. It used to accept
  them, but a formula could not then use a constructor such as `algebraic(1, 2)`. A constructor without fields can
  have these names, or that of any built-in function, such as `select`, as an enumeration's value can.
- **Fixed**: an SMT-LIB2 script's datatype that is used only in a field of another, or inside an array's sort, became
  an uninterpreted sort, so an inconsistent script could be accepted. The C code has changed: run `make`.
- **Fixed**, in the stateful REPL: `add_smtlib2/1` declares the script's datatypes. Their constructors used to become
  uninterpreted constants, so a script that says that two of them are equal was accepted.
- **Fixed**: an SMT-LIB2 script that declares its own sort with the name of a datatype or enumeration declared before
  raises a `permission_error`. Its sort used to become that datatype.
- **Sorts that formulas do not have**, such as `(Seq Int)`, arrays with several indexes, or a declared sort used
  with different parameters, now raise a `domain_error` when an SMT-LIB2 script uses them. They used to lose their parameters. The
  C code has changed: run `make`.
- **SMT-LIB2's names of sorts**, such as `'Int'` and `'BitVec'`, are errors in formulas and declarations. They used to
  be uninterpreted sorts, which `z3_smtlib2/1` could not write. Use `int`, `bv(N)` and so on.
- **Declaring a datatype or enumeration** raises a `permission_error` if its name is already used as an uninterpreted
  sort. Its values could not be used with the constants of that sort.
- **Fixed**: an SMT-LIB2 script can list the values of an enumeration that is already declared in another order.
- **Fixed**: `z3_declare_datatype/2` accepted a list of constructors with an unbound or improper tail.
- **Fixed**: the empty name `''` is refused; it used to come back from Z3 as `<null>`.

## 0.9.0 (2026-12-27)

The first tagged release. The notes compare it with the code as it was in 2024.

The [README](README.md) describes everything below, and [examples/](examples/README.md) has worked examples
of most of it.

### Before you upgrade

Run `make`: the C code has changed. Some programs also need changes.

**In formulas**

- **Many names are now built in**, and can no longer name your own constants or functions. Most have a
  prefix (`str_`, `fp_`), but some are likely to be in use: `select`, `store`, `concat`, `extract`, `forall`,
  `exists`. "Reserved names" in the README lists them all.
- **`string` is Z3's string sort**; it used to be an uninterpreted sort. `float` and `double` are no longer
  sort names, and raise an error: use `real`, or a floating-point sort such as `float64`.
- **Dividing an integer by a real is real division.** With `x = 3`, `x / 2.0` used to be 1, and is now 3/2.
- **More type errors are caught**, such as `x:int = true`. Arithmetic takes integers, reals and Booleans only.
- **Irrational values in models** are `algebraic(Approx, root(Coefficients, Index))`, not `'RootObject'`.

**In predicates**

- `z3_push/2` gives the status `l_type_error`, instead of failing, for a formula that Z3 rejects.
- `z3_declare_enum/2` succeeds if the sort already has the same values, and raises a `permission_error` if it
  has others. It used to fail in both cases. Built-in names, such as `int` for the sort or `true` for a value,
  now raise a `permission_error` too.
- `z3_declarations/1`, `z3_enum_declarations/1` and their low-level versions write sorts as formulas do: `int`,
  `real`, `bool` and `string`, instead of `'Int'`, `'Real'`, `'Bool'` and `'String'`.
- In the low-level `z3_swi_foreign.pl`, wrong arguments raise ISO errors instead of failing: for example, an
  unbound variable in a formula, or popping more scopes than there are. Handles, ASTs and symbols are opaque
  objects (blobs), not integers. `z3_swi_foreign:z3_finalize_memory/0`, which is not exported, raises an error
  while any handle exists.

### New in formulas

- **Strings**: `str_concat`, `str_len`, `str_contains` and others, with full Unicode.
- **Arrays**: `array(IndexSort, ValueSort)`, with `select`, `store` and `const_array`.
- **Algebraic datatypes**, such as lists, trees and records: `z3_declare_datatype/2` and
  `z3_declare_datatypes/1`.
- **Quantifiers**: `forall(Vars, Body)` and `exists(Vars, Body)`.
- **IEEE floating point**: `float16` to `float128` and `fp(Ebits, Sbits)`, with rounding modes.
- **Bit vectors**: `zero_extend`, `sign_extend`, `extract`, `concat`, `rotate_left` and `rotate_right`. Integers
  can be used where a bit vector is expected: `bvadd(x:bv(8), 1) = 200`. One that does not fit the width is a
  type error.
- **Algebraic numbers**: irrational values are exact, and can be used in formulas again.

### New in `z3.pl`

- **Conflicts**: `z3_unsat_core/2` finds formulas that conflict, `z3_minimal_core/2` and `z3_explain/2` a minimal
  set of them, and `z3_relax/2` a maximal set that can hold together. `z3_explain/3` also tells whether the set
  is known to be minimal.
- **Optimization**: `z3_optimize/2`, with `minimize`, `maximize` and weighted `soft` constraints.
- **Timeouts**: `z3_set_timeout/1` and `z3_reason_unknown/1`. `call_with_time_limit/2` and Ctrl-C now stop a
  running check.
- **Telling "no" from "unknown"**: `z3_is_implied/2` and `z3_is_consistent/2` answer `yes`, `no` or `unknown`, and
  `z3_formula_status/2` gives the status a formula would have if it were pushed.
- **SMT-LIB2**: `z3_smtlib2/1` exports the formulas pushed so far; `z3_push_smtlib2/1` and
  `z3_smtlib2_formulas/2` import a script.

### New in `stateful_repl.pl`

- `declare_enum/2`, `timeout/1`, `reason_unknown/1`, `unsat_core/2`, `explain/2`, `relax/2`, `optimize/2`, `smtlib2/1`
  and `add_smtlib2/1`. `z3_help/0` lists all commands.
- Formulas are kept in the order they were added. An `add/1` that is interrupted is undone.

### Fixed

- `z3_is_implied/1` and `z3_is_consistent/1` could leave a formula from an abandoned branch asserted after
  backtracking, which gave wrong answers.
- Popped formulas are freed. Before, a handle kept every formula until it was freed itself: 500,000 rounds of
  push, assert and pop took 1.7 GB, and now take 74 MB.
- Many bugs in the C code: crashes on invalid or stale references, memory leaks, and unsafe use of a handle
  from several threads.
- A type error next to a long sum of reals could take exponential time to report.

### Building and testing

- `make` builds the library, also with Homebrew's Z3, and it loads from any directory on macOS.
- `make test` runs the tests, and `make leaks` checks the C code for memory leaks (macOS only).
- Tested on macOS (arm64) with SWI-Prolog 11.0.1 from Homebrew, and with Z3 5.4.2, from Homebrew and built from
  source. It has not been tested on Linux or Windows.

### Known limitations

- Regular expressions, parametric datatypes, and patterns and lambda terms in quantifiers are not supported.
- Z3 cannot decide every formula, above all with quantifiers or nonlinear integer arithmetic: set a timeout.
- `z3.pl` and `stateful_repl.pl` export `:` as an operator with a non-standard priority, so where they are
  loaded, `lists:append/3` must be written `lists:(append/3)`.

[FUTURE-WORK.md](FUTURE-WORK.md) has more on these, and on what may come next.
