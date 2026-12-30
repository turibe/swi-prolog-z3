# swi-prolog-z3

Code to use Z3 as a constraint solver inside SWI Prolog, for a CLP(CC) implementation.
Supports much of Z3: propositional logic, equality, integer and real arithmetic (nonlinear too, with
exact irrational values in models), bit vectors, IEEE floating point, strings and regular
expressions, arrays, uninterpreted functions and sorts, enumeration sorts, algebraic datatypes, and
quantifiers; and finding unsat cores, minimal explanations and relaxations of conflicting constraints, optimization, timeouts, and SMT-LIB2
import and export. [FUTURE-WORK.md](FUTURE-WORK.md) lists what could come next, and
[CHANGELOG.md](CHANGELOG.md) has the release notes.

With the high-level API in `z3.pl`, Z3 works like a Prolog constraint solver: each formula is added to
the solver incrementally, and is removed again when Prolog backtracks. This lets you search for
solutions to a query, that is, for values of its Prolog variables, in the usual Prolog way.

Alternatively, `stateful_repl.pl` keeps formulas and declarations from one query to the next, like the
Z3 prompt or Z3's Python API. It is more procedural, and meant for exploring Z3 interactively.

### Contact

Tomas Uribe, t****.u****@gmail.com

Github: [https://github.com/turibe/swi-prolog-z3](https://github.com/turibe/swi-prolog-z3).


## Installation:

Tested on macOS (arm64) with SWI-Prolog 11.0.1 (Homebrew; earlier also 9.1.21), and Z3 5.4.2 (built
from source with CMake, and from Homebrew) and 5.5.0 (the release binary); earlier versions also with Z3 4.12.6.
The two differ with strings: see [Regular expressions](#regular-expressions).

1. Install swi-prolog. This can be done via brew, macports, or download. See [https://www.swi-prolog.org/](https://www.swi-prolog.org/).

   After this, you should have `swipl` and `swipl-ld` executables.

2. Get Z3, either from Homebrew or by building it from source. See [https://github.com/Z3Prover/z3](https://github.com/Z3Prover/z3).

   - Homebrew: `brew install z3`. The headers are then in `/opt/homebrew/include` and the library in `/opt/homebrew/lib`.
   - From source, with CMake (this needs `cmake` and `ninja`, for example from Homebrew):

     ```bash
     git clone https://github.com/Z3Prover/z3.git ~/git/z3
     cd ~/git/z3
     cmake -S . -B build-cmake -G Ninja -DCMAKE_BUILD_TYPE=Release -DZ3_BUILD_TEST_EXECUTABLES=OFF
     ninja -C build-cmake libz3
     ```

     This creates `build-cmake/libz3.dylib`; the headers are in `src/api`.
     If an older build with Z3's Python script left generated `*.hpp` files in the source tree
     (such as `src/sat/sat_params.hpp` or `src/smt/params/smt_params_helper.hpp`), delete them first:
     they shadow newer headers and break the build.

3. Tell the build where Z3 is. Either add a symbolic link to `libz3.dylib` in this directory:

   ```bash
   ln -s ~/git/z3/build-cmake/libz3.dylib libz3.dylib
   ```

   or set `Z3_LIBDIR` to the directory holding `libz3.dylib` in the next step.
   After switching to a different Z3, run `make clean` before `make`, so the library is relinked against it.

4. Compile the C code for the Prolog-Z3 interface with `make`.
By default it looks for the Z3 headers in `~/git/z3/src/api` and for `libz3.dylib` in this directory;
set `Z3_INCLUDE` and `Z3_LIBDIR` to point elsewhere:

```bash
make                                                               # Z3 source in ~/git/z3, symlink here
make Z3_INCLUDE=/opt/homebrew/include Z3_LIBDIR=/opt/homebrew/lib  # Homebrew
```

This runs `swipl-ld` and creates a `z3_swi_foreign.so` binary that is loaded into SWI Prolog when `use_module(z3_swi_foreign)` is executed.
On macOS, `make` also records where `libz3.dylib` is (next to `z3_swi_foreign.so` for the default `Z3_LIBDIR`),
so the library loads from any working directory. This works with Z3 built by its Python script or by CMake,
and with Homebrew's Z3, which already records an absolute path.

5. Start `swipl`, import the `z3.pl` or `stateful_repl.pl` module (e.g. `use_module(z3)`), and you're done!

```bash
swipl
?- use_module(z3).
Using Z3 version 5.4.2.0 ...
true.
```

You can now issue Z3 queries, for example:

```bash
?- z3_push(a:int > b:int), z3_push(b:int > a:int).
false.

?- z3_push(a:int > b:int), z3_push(b:int > c:int), z3_is_implied(a > c).
true.

?- z3_push(a:int=f(b) and b = 1 and f(a) > 3), z3_push(f(f(a)) = 5), z3_model(M).
M = model{constants:[a=2, b=1], functions:[f(2)=4, f(4)=5, (f/1=else)=2]}.
```

A fraction in a model is a Prolog rational, such as `1r3`, which means the same in a formula: `1/3` would be
integer division there, and so 0.

With nonlinear real arithmetic, a model can contain irrational values. These appear as
`algebraic(Approx, root(Coefficients, Index))`: `Approx` is a float, and the exact value is the
`Index`-th smallest real root of the polynomial with integer `Coefficients`, lowest degree first:

```bash
?- z3_push(x:real * x:real = 2.0 and x > 0.0), z3_model(M).
M = model{constants:[x=algebraic(1.4142135623730951, root([-2, 0, 1], 2))], functions:[]}.
```

Here `[-2, 0, 1]` is x^2 - 2, and index 2 picks its larger root, the positive square root of 2.

Such terms can also be used in formulas, where they denote the exact root; `Approx` is ignored,
so a value from one model can be pushed into another query:

```bash
?- z3_push(y:real = algebraic(1.4142135623730951, root([-2, 0, 1], 2))), z3_is_implied(y * y = 2.0).
true.
```

This makes `algebraic/2` a reserved name, like the other built-in operations.
[examples/algebraic_numbers.pl](examples/algebraic_numbers.pl) has worked examples: the golden ratio, cube and square roots, a root that cannot be written with
radicals, and exact values against floats. Run it with
`./examples/algebraic_numbers.pl`.

6. If you prefer, run `use_module(stateful_repl)` and add assertions interactively:
```bash
?- add(a:int > 1).
?- add(a > b).
?- model(M).
M = model{constants:[a=2, b=0], functions:[]}.
```

## Testing

Unit tests can be run from the PL prompt with `?- run_tests.` , or with `make test`, which rebuilds the library if needed and then runs

```bash
swipl -g "set_test_options([output(on_failure)]), run_tests" -t halt z3.pl stateful_repl.pl z3_swi_foreign.pl
```

The option hides the expected error messages of tests that pass.

On macOS, `make leaks` checks the C code for memory leaks. It runs a workload that exercises most of
`z3_swi_foreign.c` (`test/leaks.pl`) under macOS's `leaks` tool, and fails if any leaked block was
allocated from `z3_swi_foreign.so`. Set `LEAK_ITERATIONS` to change the workload size (default 100;
every line and branch of the C code that the workload reaches is already reached in 100 iterations).
It finds memory that is never freed, not objects that are kept alive longer than needed but are freed
with their handle.

## Examples

[examples/](examples/README.md) has worked examples of each feature, as scripts that print
questions and Z3's answers; its README shows how to run them, explore them interactively, and run
their tests.

## Code and Functionality Overview

### High-level, backtrackable: z3.pl

The z3.pl module offers a high-level, user-friendly API, with:
    
- Type inference, to minimize the number of declarations needed.

- Prolog goals that push assertions onto the Z3 solver, that are automatically popped when Prolog backtracks.

The type inference at this level also uses a backtrackable type map, so
both types and assertions start afresh from one query to the next.
(If you don't want this, see stateful_repl.pl.)

The basic operations are:

- `z3_push` : Typechecks and pushes a formula, as in

```prolog
z3_push(f(a:int) = b and b = 3, Status). %% Status = l_true
```

Status will be one of `{l_true, l_false, l_undef, l_type_error}`.
One can also use `z3_push/1`, which fails if status is `l_false` or `l_type_error`.
Z3 does not undo declarations within a query, so a symbol keeps its sort until the end of the query, even if
the formula that introduced it is undone: using it with another sort gives `l_type_error`.

Two things to know when pushing several formulas:

  - A push is undone on backtracking, like a Prolog binding, so `forall(member(F, Fs), z3_push(F))`, or any
    failure-driven loop, leaves nothing pushed, silently. Use `maplist(z3_push, Fs)`, or push one conjunction,
    which Z3 also checks only once.
  - Enumerating solutions by ruling out each one ends with a push that is inconsistent, where `z3_push/1`
    fails, and the loop with it. Use `z3_push/2`, and stop when the status is not `l_true`:

```prolog
% Vs is the values of the integer x, in some order.
values(Vs) :- z3_eval(x, true, V), !, Vs = [V|Rest], z3_push(x <> V, Status),
              ( Status == l_true -> values(Rest) ; Rest = [] ).

?- z3_push(x:int > 0 and x < 4), values(Vs).
Vs = [1, 2, 3].
```

    For Prolog variables in formulas, `z3_label/1` does this, on backtracking. `count_solutions/3` in
    [examples/sudoku.pl](examples/sudoku.pl) is a larger example.

- `z3_is_consistent(+Formula)`: Tests whether `Formula` is consistent with what has been pushed so far.

```prolog
?- z3_push(a > b:int), z3_is_consistent(a = 3 and b = 2). %% succeeds
?- z3_push(a > b:int), z3_is_consistent(a < c and c < b). %% fails
```

- `z3_is_implied(+Formula)`: Tests whether `Formula` is implied by what has been pushed so far.

```prolog
?- z3_push(a > b:int and b > c), z3_is_implied(a > c). %% succeeds
```

- `z3_formula_status(+Formula, ?Status)`: The status `Formula` would have if it were pushed: `l_true`,
  `l_false`, or `l_undef` if Z3 cannot decide. Like the two above, it pushes nothing, but they fail both
  when the answer is no and when Z3 cannot decide (after a timeout, say), or `Formula` is ill-typed. This
  one tells these apart, and raises a `type_error` for an ill-typed formula. A symbol that is new in
  `Formula` stays declared in Z3 for the rest of the query, so give it the same sort later.

```prolog
?- z3_push(a > b:int), z3_formula_status(b > a, Status). %% Status = l_false
```

- `z3_is_consistent(+Formula, ?Answer)` and `z3_is_implied(+Formula, ?Answer)`: The same for the two
  questions above, with `Answer` one of `yes`, `no` or `unknown`.

```prolog
?- z3_push(a > b:int and b > c), z3_is_implied(a > c, Answer). %% Answer = yes
?- z3_push(a > b:int), z3_is_implied(a > 0, Answer).           %% Answer = no
```

- `z3_model(-Model)` : Gets a model, if the assertions pushed so far are found to be satisfiable.

```prolog
?- z3_push(a: int > b and b = f(a) and a > f(b) and f(c:int) > a), z3_model(M).
M = model{constants:[a-0, b- -1, c-5], functions:[f/1-else- -1, f(5)-1]}.
```

- z3_eval(+Formula, -Result) : Evaluates `Formula` over a model for the assertions pushed so far, if there is one.

`z3.pl` makes a new Z3 handle when it starts and on each `z3_reset/0`. To see these as they
happen, turn on the debug topic `z3(handle)`:

```prolog
?- debug(z3(handle)).
```

### Attributed Variables.

Terms with Prolog variables can be asserted as well. Prolog attributes are used to associate each variable with a fresh Z3 constant,
and new equalities will be pushed upon unification. For example:

```prolog
z3_push(X > b), z3_push(b > c), member(X, [a,b,c,d])
```
will only succeed for `X = a` and `X = d`.

So Prolog can generate values, with `member/2`, `between/3` or anything else, and Z3 rejects each one
as soon as it is bound, as a CLP solver does. In the other direction, `z3_label(Vars)` binds the
variables to values from a model, and gives another solution on backtracking:

```prolog
?- z3_push(X:int > 0 and Y:int > 0 and X + Y = 3), z3_label([X, Y]).
X = 2, Y = 1 ;
X = 1, Y = 2 ;
false.
```

Each variable to label must occur in a formula pushed so far. Values of uninterpreted sorts do not
work with `z3_label/1`: given back to Z3, they are read as new constants. Unifying two variables
that both stand for Z3 constants is traced under the debug topic `z3(unify)`.

[examples/attributed_variables.pl](examples/attributed_variables.pl) has worked examples: SEND + MORE =
MONEY and map coloring with Prolog choosing values, words and floating-point candidates filtered by
Z3, labeling, and a schedule where Prolog chooses an order and Z3 the times.

### High-level, stateful: stateful_repl.pl

With `z3.pl`, all assertions and type declarations (except for enums) are reset from one query to the
next. The `stateful_repl` module is an alternative where formulas and declarations accumulate from one
query to the next, as with the Z3 prompt or the Python API:

```prolog
?- use_module(stateful_repl).
?- add(x:int > 3).
?- add(y = x + 1).
?- implied(y > 4).
true.
?- consistent(y < 4).
false.
?- model(M).
M = model{constants:[x=4, y=5], functions:[]}.
```

`add(F)` type-checks `F` against the types so far, declares its new symbols, and keeps `F` only if it is
consistent with the formulas added before; otherwise it fails, and nothing changes. This holds too if
the check is stopped (by `call_with_time_limit/2` or Ctrl-C). If Z3 cannot decide (status `l_undef`,
for example after a timeout), `F` is added, with a warning. `z3_help/0` lists the commands:

- Adding and asking:
  - `add(+F)`: add formula `F`.
  - `declare_enum(+Name, +Values)`: declare an enumeration sort, kept until `reset/0`.
  - `implied(+F)` (or `implies/1`): `F` follows from the formulas added so far.
  - `consistent(+F)`: `F` is consistent with them. Like `implied/1`, it fails if Z3 cannot decide.
  - `model(-M)`: a model of the formulas added so far.
- State:
  - `formulas(-L)` (or `asserted/1`): the formulas added so far, in order.
  - `declarations(-L)`: the types of the symbols so far; `decl/1` also shows Z3's declarations.
  - `status(-S)`: `l_true`, `l_false` or `l_undef`.
  - `show_status/0`: prints the number of formulas, the status and the number of declarations.
  - `scopes(-N)`: the number of solver scopes, one per formula added.
  - `reset/0`: removes all formulas and declarations.
- Timeouts: `timeout(+Ms)` limits each check to `Ms` milliseconds (0 for no limit; `reset/0` keeps it),
  and `reason_unknown(-R)` says why the last check had status `l_undef`.
- Conflicts and optimization, relative to the formulas added so far, without adding anything:
  - `unsat_core(+Fs, -Core)`: a subset of `Fs` that conflicts with them;
  - `explain(+Fs, -Core)`: a minimal such subset;
  - `relax(+Fs, -Kept)`: a maximal subset of `Fs` consistent with them, preferring earlier formulas;
  - `optimize(+Objectives, -M)`: a model that is best for `Objectives` (see Optimization).

  These use `z3.pl` (`z3_unsat_core/2` and so on), in a solver of their own with the formulas added so far, so
  `z3.pl`'s own formulas and declarations are unaffected.
- Sessions: `save_formulas(+File)` saves the formulas added so far, and `add_formulas(+File)` adds
  the formulas saved in `File`.

Like `z3.pl`, `stateful_repl` exports the operators `and`, `or`, `<>`, `<=>`, and `:` at priority 299,
so that `x:int` binds tighter than `+` and `=`. A consequence is that, where it is loaded, a
module-qualified predicate indicator needs parentheses: `lists:(append/3)`.

### Lower-level: z3_swi_foreign.pl

The lower-level `z3_swi_foreign.pl` module has no Prolog globals.
It is used by both `z3.pl` and `stateful_repl.pl`.

### Lowest level: z3_swi_foreign.c

The `z3_swi_foreign.c` file has the C code that glues things together, to be compiled with `swipl-ld` tool.
(See [Installation](#Installation)).

### Type inference

`type_inference.pl` has basic capabilities for inferring types for constants and functions in Prolog Z3 expressions, saving the work of having to declare everything beforehand (functions, in particular).

`type_inference_global_backtrackable.pl` uses this to implement a global backtrackable type inference map.

### Enumerated types

Finite-domain enumerated types are "sticky" in Z3, and are declared with
```
z3_declare_enum(+enum_name, +values_list)
```
For example, `z3_declare_enum(fruit, [apple, banana, pear])`.
Declaring one again with the same values does nothing; with other values, it raises a `permission_error`.
So does a value that is already a constant, or a value of another enumeration.
The associated declarations can be listed with `z3_enum_declarations`.
In the stateful REPL, use `declare_enum(fruit, [apple, banana, pear])` instead.
To clear them, we must reset the entire Z3 context,
with `z3_reset_context` (low-level), `z3_reset` (for `z3.pl`), or `reset` (for `stateful_repl.pl`).

For problems over a small set of values, such as Sudoku, an enumeration (or a small bit vector) can be much
faster than integers with bounds: Z3 takes 20 seconds or more to find a 9x9 Latin square with integers from 1
to 9, and a few hundredths of a second with an enumeration. [examples/smt2](examples/smt2) has both, to time.
Since every push runs a check, it also helps to push a problem's data (the clues) before its general rules.

### Algebraic datatypes

Datatypes are declared by their constructors: each an atom, or a term whose arguments are
`Field:Sort`. A field's sort can be the datatype itself, for a recursive one:

```prolog
?- z3_declare_datatype(list, [nil, cons(head:int, tail:list)]).
?- z3_declare_datatype(point, [point(x:real, y:real)]).          % a record
?- z3_declare_datatype(tree, [leaf, node(left:tree, value:int, right:tree)]).
```

Each constructor `C` gives the constructor itself, a recognizer `is_C/1`, and an accessor `Field/1` for
each field: for `list`, `nil`, `cons/2`, `is_nil/1`, `is_cons/1`, `head/1` and `tail/1`. Z3 knows that
values built by different constructors differ, that constructors are injective, and that values are
finite (no list is its own tail), without axioms. Models give values as constructor terms:

```prolog
?- z3_declare_datatype(list, [nil, cons(head:int, tail:list)]),
   z3_push(is_cons(t:list) and head(t) > 5 and is_nil(tail(t))), z3_model(M).
M = model{constants:[t=cons(6, nil)], functions:[]}.
```

Datatypes that refer to each other are declared together, with `z3_declare_datatypes/1`:

```prolog
?- z3_declare_datatypes([expr-[num(val:int), plus(a:expr, b:expr), block(body:stmt)],
                         stmt-[skip, seq(first:stmt, rest:stmt), print(e:expr)]]).
```

Like enumerations, datatypes are not undone by backtracking, and `z3_reset/0` clears them;
`z3_datatypes/1` lists them, enumerations included. A constructor with fields, a recognizer or a field cannot
have a built-in name, such as `select` or `algebraic` (see Reserved names). Not supported yet:
parametric datatypes, such as `list(T)`, and fields whose sort contains a datatype being declared, such as `array(int, tree)`.
[examples/datatypes.pl](examples/datatypes.pl) has worked examples: a list found by Z3, injectivity,
no cycles, a tree of a given shape, a record, an option type, mutual recursion, and SMT-LIB2.

### Utilities/shortcuts

For convenience, we expand `isoneof(a,v1,...,vn)` to `or(a=v1, ... a=vn)`.

`alldifferent` is an alias for Z3's `distinct`.

### Timeouts and interrupts

A long check can be stopped in several ways:

- `z3_set_timeout(Milliseconds)` (or `z3_set_timeout(Handle, Milliseconds)` with `z3_swi_foreign`)
  limits each check; one that runs out has status `l_undef`. 0 removes the limit.
- `call_with_time_limit/2`, `thread_signal/2` and Ctrl-C stop a running check and raise their
  exception, as for any other Prolog goal.
- `z3_interrupt(Handle)`, from another thread, makes a running check return `l_undef`.

There is an exception: with Z3 5.3.3 to 5.4.2, some formulas with strings make a push hang, and none of these stop it. See
[Regular expressions](#regular-expressions) for how to avoid that.

After an `l_undef` status, `z3_reason_unknown(Reason)` says why: for example `timeout` or `canceled`
for a timeout, or `interrupted` after `z3_interrupt/1`.

```prolog
?- z3_set_timeout(1000), z3_push(HardFormula, Status), z3_reason_unknown(Reason).
Status = l_undef, Reason = timeout.       % or canceled, depending on which part of Z3 stops
```

[examples/timeouts.pl](examples/timeouts.pl) has worked examples: a timeout, `call_with_time_limit/2`, `z3_interrupt/1` from another thread, and
the solver still working afterwards, all on a pigeonhole problem. Run it with
`./examples/timeouts.pl`.

### Optimization

`z3_optimize(Objectives, Model)` finds a model of the formulas pushed so far that is optimal for
`Objectives`, a list in priority order (earlier objectives take precedence) of:

- `minimize(T)` and `maximize(T)`, for an arithmetic or bit-vector term `T`;
- `soft(F)` and `soft(F, Weight)`, for a formula `F` that should hold if possible, with a positive
  integer or float `Weight` (1 by default). All soft constraints together form one objective, at the
  position of the first one, minimizing the total weight of those that are violated.

The model has an extra key, `objectives`, with each objective's value: the optimum, or for a soft
constraint whether it holds.

```prolog
?- z3_push(x:int >= 0 and y:int >= 0 and x + y =< 10), z3_optimize([maximize(2*x + y)], M).
M = model{constants:[x=10, y=0], functions:[], objectives:[maximize(2*x+y)=20]}.
```

Optima can be infinite or not attained, so values can contain `oo` (infinity) and `epsilon` (an
infinitesimal): `maximize(x) = oo` when `x` is unbounded, or `minimize(x) = epsilon` for `x > 0` over the
reals. `z3_optimize/2` fails if the formulas are inconsistent, or if Z3 cannot decide (for example after a
timeout). At the lower level, `z3_optimize(Handle, Objectives, Status, Values, Model)` returns the status,
the values and a model of the handle's solver.

[examples/optimization.pl](examples/optimization.pl) has worked examples: a production plan, a knapsack, lexicographic priorities, weighted
preferences, and unbounded objectives. Run it with
`./examples/optimization.pl`.

### Arrays

Arrays have the sort `array(IndexSort, ValueSort)`, and are used with `select/2`, `store/3` and
`const_array/2` (see Reserved names). In models, an array's value is a chain of `store` terms over a
constant array, which can be used in formulas again:

```prolog
?- z3_push(select(a:array(int, int), 1) = 5), z3_push(select(a, 2) = 7), z3_model(M).
M = model{constants:[a=store(const_array(int, 7), 1, 5)], functions:[]}.
```

Here every element of `a` is 7, except the one at index 1. (Z3 chose 7 for the default, since only
indices 1 and 2 are constrained.)

[examples/arrays.pl](examples/arrays.pl) has worked examples: finding arrays, swapping elements, which stores commute, a lookup table,
and a matrix as an array of arrays. Run it with
`./examples/arrays.pl`.

### Regular expressions

`str_in_re(S, R)` says that the **whole** of the string `S` matches the regular expression `R`. Z3 can find
strings that match, or prove that there are none:

```prolog
?- z3_push(str_in_re(s:string, re_plus(re_range("0", "9")))), z3_push(str_len(s) = 3), z3_model(M).
M = model{constants:[s="000"], functions:[]}.

?- z3_is_implied(implies(str_in_re(s:string, re_plus(str_to_re("ab"))), str_prefixof("a", s))).
true.
```

Regular expressions have the sort `regex`, and are made of these terms, named as in SMT-LIB:

- `str_to_re("text")` matches that text, `re_range("a", "z")` one character in a range, `re_allchar` any one
  character (a newline too), `re_all` any string, and `re_none` nothing.
- `re_concat(R1, R2, ...)` is one after the other, `re_union(R1, R2, ...)` any of them, and
  `re_inter(R1, R2, ...)` all of them at once.
- `re_star(R)` is zero or more times, `re_plus(R)` one or more, `re_opt(R)` at most one,
  `re_loop(R, Low, High)` from `Low` to `High` times, and `re_loop(R, Low)` at least `Low`.
- `re_comp(R)` matches what `R` does not, and `re_diff(R1, R2)` what `R1` matches and `R2` does not.

`z3_regex(Pattern, R)` makes such a term from a pattern in the usual notation:

```prolog
?- z3_regex("[a-z]+-[0-9]{3}", R).
R = re_concat(re_plus(re_range("a", "z")), str_to_re("-"), re_loop(re_range("0", "9"), 3, 3)).
```

It takes `.`, `[...]`, `[^...]`, `(...)`, `(?:...)`, `|`, `*`, `+`, `?`, `{n}`, `{n,}`, `{n,m}`, the classes `\\d`, `\\w`, `\\s`,
`\\D`, `\\W` and `\\S` (ASCII only), and `\\` before a special character (each backslash is doubled in a Prolog
string, as here). Anything else, such as a back reference or lookahead, is a `syntax_error` with its position.
A pattern has to match the whole string: `^` at its start and `$` at its end are allowed, but change nothing. To
look for `R` anywhere, use `re_concat(re_all, R, re_all)`.

A range whose bounds are not single characters, or are the wrong way around, matches nothing. Together with
other constraints on the same strings, a question can take long, or be undecided: set a timeout. That holds
above all for constants of sort `regex`, which Z3 seldom solves for. SMT-LIB's `str.replace_re` and
`str.replace_re_all` are left out, since Z3 5.4 and 5.5 do not work out their results, even for known strings.

Z3 5.3.3 to 5.4.2 can hang when a string that has to match a regular expression is set to a known
value in a later push, and another push follows. To avoid it, push both formulas together, with `and`. Nothing stops it
from Prolog, neither a timeout nor Ctrl-C: the process has to be killed. Z3 5.5.0 does not
do this, but its new string solver is much slower on some formulas, such as a pattern together with `str_to_int`; there,
timeouts do work.

[examples/regular_expressions.pl](examples/regular_expressions.pl) has worked examples: a serial number, a date
that does not exist, a password, comparing regular expressions, and overlapping routes. Run it with
`./examples/regular_expressions.pl`.

### Quantifiers

`forall(Vars, Body)` and `exists(Vars, Body)` quantify over `Vars`, a list of names, each optionally with a
sort (`x:int`); `z3.pl` infers the sorts of the others from the body. Inside the body, a bound name
refers to the bound variable, shadowing any constant of the same name; bound names are not declared as
constants.

```prolog
?- z3_push(forall([x], f(x) = 2 * x)), z3_is_implied(f(5) = 10).
true.
```

Z3 is good at proving that a quantified formula is unsatisfiable, by instantiating its quantifiers, but
it cannot always decide that one is satisfiable: `forall([x:int], f(x) > x)` holds for `f(x) = x + 1`,
yet Z3 searches until stopped. Since `z3_push` checks after each push, set a timeout (`z3_set_timeout/1`)
when using quantifiers; an undecided check then has status `l_undef`. At the lower level
(`z3_swi_foreign`), each bound variable needs its sort.

In a model, a function defined by a quantifier can have an else value that depends on its arguments;
it is then a `lambda(Args, Body)`, with the arguments named as Z3 prints them:

```prolog
?- z3_push(forall([a:int, b:int], g(a, b) = a - b)), z3_model(M).
M = model{constants:[], functions:[(g/2=else)=lambda(['x!0':int, 'x!1':int], 'x!0'+ -1*'x!1')]}.
```

[examples/quantifiers.pl](examples/quantifiers.pl) has worked examples: a syllogism, properties of
functions and arrays, defining a function by an axiom, explaining an inconsistency, and a question Z3
cannot settle. Run it with `./examples/quantifiers.pl`.

### Floating point

IEEE floating point has the sorts `float16`, `float32`, `float64` and `float128`, and `fp(Ebits, Sbits)`
for other formats (`float32` is `fp(8, 24)`). It is not the reals: every operation rounds, and there
are infinities, NaN and two zeros. This is what to use for checking numeric code. The names follow
SMT-LIB, with an `fp_` prefix, and the rounding mode first:

- Rounding modes, of sort `roundingmode`: `rne` (to nearest, ties to even: the usual one), `rna` (to
  nearest, ties away from zero), `rtp` and `rtn` (toward positive or negative infinity), `rtz` (toward
  zero).
- Constants: `fp_value(Value, Sort)`, the value of `Sort` nearest to `Value` (an integer, a float, a
  rational, `nan`, `inf` or `-inf`), so `fp_value(0.1, float32)` is C's `0.1f`.
- Arithmetic: `fp_add(RM, X, Y)`, `fp_sub`, `fp_mul`, `fp_div`, `fp_fma(RM, X, Y, Z)` (`X * Y + Z`,
  rounded once), `fp_sqrt(RM, X)`, `fp_round_to_integral(RM, X)`, `fp_rem(X, Y)` (the IEEE remainder),
  `fp_abs/1`, `fp_neg/1`, `fp_min/2`, `fp_max/2`.
- Comparisons: `fp_eq`, `fp_lt`, `fp_leq`, `fp_gt`, `fp_geq`. `fp_eq` is IEEE equality, as C's `==`: NaN
  is not `fp_eq` to itself, and `0.0` and `-0.0` are. `=` is identity: NaN `=` NaN, and the two zeros
  differ. `+`, `<` and the other arithmetic operators are for `int` and `real` only.
- Tests: `fp_is_nan`, `fp_is_infinite`, `fp_is_zero`, `fp_is_normal`, `fp_is_subnormal`,
  `fp_is_negative`, `fp_is_positive`.
- Conversions: `to_fp(RM, X, Sort)` from a real, an integer, another floating-point number or a signed bit
  vector; `to_fp_unsigned(RM, BV, Sort)`; `fp_to_real(X)`; `fp_to_sbv(RM, X, Width)` and
  `fp_to_ubv(RM, X, Width)`, to signed or unsigned bit vectors (as C's casts to integer types, with
  `rtz`); `fp_to_ieee_bv(X)` and `fp_from_ieee_bv(BV, Sort)`, to and from the IEEE bits.

Models give values as `fp_value(Value, Sort)` too, which can be pushed again with the same meaning. For
formats that fit in a double (`float16`, `float32`, `float64`), `Value` is a Prolog float with exactly
the model's value (`-0.0` included); for larger ones, it is an exact integer or rational.

```prolog
?- z3_push(fp_add(rne, x:float32, fp_value(0.1, float32)) = fp_value(0.3, float32)), z3_model(M).
M = model{constants:[x=fp_value(0.20000001788139343, float32)], functions:[]}.

?- z3_is_implied(fp_add(rne, fp_add(rne, a:float16, b:float16), c:float16)
                 = fp_add(rne, a, fp_add(rne, b, c))).
false.      % not associative
```

The sort names `float` and `double` used to mean `real`. They are now errors, so that neither meaning
is assumed: use `real`, or one of the floating-point sorts above (`float64` is C's `double`, and
`float32` its `float`).

Z3 decides floating-point questions by reasoning about the bits, so larger formats are slower: a
question that takes seconds with `float64` may take a fraction of one with `float16`, which has the same
pitfalls. `z3_optimize/2` does not optimize floating-point terms (minimizing `fp_to_real(X)` runs until
stopped). A model with conversions such as `fp_to_sbv` lists Z3's function for their unspecified
results (for NaN, or out of range), under Z3's own name.

[examples/floating_point.pl](examples/floating_point.pl) has worked examples: `0.1 + 0.2`, a number not
equal to itself, where `x + 1 = x`, rounding modes, associativity and summation order, an overflowing
midpoint and its fixes, and `sqrt(x * x)`. Run it with `./examples/floating_point.pl`.

### SMT-LIB2 import and export

SMT-LIB2 is the standard text format of SMT solvers. `z3_smtlib2(String)` gives the formulas pushed so
far in it: the declarations they need, then the `assert`s, for other solvers or for a bug report.
`z3_push_smtlib2(String)` pushes the assertions of an SMT-LIB2 script, which must declare what it uses;
`z3_smtlib2_formulas(String, Formulas)` gives them as formulas instead, with each declared symbol
annotated with its sort (`r:real`, `f(A:int):real`), so that `z3_push` types it as the script did.

```prolog
?- z3_push(x:int > 2), z3_push(r:real = int2real(x) / 2.0), z3_smtlib2(S), format("~s", [S]).
(declare-fun x () Int)
(declare-fun r () Real)
(assert (> x 2))
(assert (= r (/ (to_real x) 2.0)))

?- z3_push_smtlib2("(declare-const a Int) (assert (> a 5)) (assert (< a 7))"), z3_model(M).
M = model{constants:[a=6], functions:[]}.
```

Only the assertions in scope at the end of a script are taken; other commands, such as `check-sat`,
are ignored. A script that uses a Z3 operation formulas do not have, such as `abs`, raises a `domain_error`;
so does one that uses such a sort, as `(Seq Int)` or an array with several indexes.
Enumeration sorts (`declare-datatypes` whose constructors have no arguments) are
declared as by `z3_declare_enum/2`, and other datatypes as by `z3_declare_datatypes/1`. A script cannot
declare a sort of its own with the name of a datatype declared before. At the lower level,
`z3_solver_smtlib2/2` exports a handle's assertions, `z3_parse_smtlib2/4` parses a script into formulas
and declarations, and `z3_eval_smtlib2(Script, Output)` runs a whole script, `check-sat` and `get-model`
included, in a fresh Z3 context, giving Z3's output. In the stateful REPL, `smtlib2/1` and
`add_smtlib2/1` do the same as `z3_smtlib2/1` and `z3_push_smtlib2/1`.

Converting assertions back to Prolog (here, and in `z3_solver_assertions/2`) keeps numerals' sorts,
so the formulas mean the same when pushed again: a real is a float (`2.0`), `int2real(N)` for an
integer too large for a float to hold exactly, or a Prolog rational (`1r3`); a bit vector is
`int2bv(Width, N)`. Model values are plain numbers,
except that a real inside a datatype term, an array or a function's arguments is written like that, as in
`point(1.0, 1r3)`, since an integer would be a type error there.

### Reserved names

These names have a built-in meaning in formulas, so they cannot be used as names of your own
constants or functions (with the arities shown, where they matter).

- Special forms:
  - `Term:Sort`, a type annotation;
  - `algebraic/2`, an algebraic number, `algebraic(Approx, root(Coefficients, Index))` (every `algebraic/2` term is read as one);
  - `bv_numeral/1`, a bit vector from a list of bits;
  - `mk_numeral/2` and `mk_unsigned_int64/2`, a numeral of a given sort;
  - `int2bv/2` and `bv2int/2`, conversions between integers and bit vectors (integer constants need none; see below);
  - `mk_rational/2`, a rational from a numerator and a denominator;
  - `fp_value/2`, a floating-point constant;
  - `isoneof/N` and `alldifferent/N`, macros (see above).
- Constants: `true`, `false`, and the rounding modes `rne`, `rna`, `rtp`, `rtn`, `rtz`; and
  `re_allchar`, `re_all` and `re_none`.
- Declared datatypes' constructors, recognizers (`is_C`) and field accessors, once declared.
- Sort names, in `Term:Sort` and declarations: `int` or `integer`, `real`, `bool` or `boolean`, `bv(N)`,
  `string`, `regex`, `array(IndexSort, ValueSort)`, `float16`, `float32`, `float64`, `float128`, `fp(Ebits, Sbits)`,
  `roundingmode`, and the names of declared enumeration sorts. `float` and `double` are errors (they
  used to mean `real`), and so are SMT-LIB2's names, such as `'Int'` or `'BitVec'`.
  Any other atom names an uninterpreted sort.
  [examples/uninterpreted_functions.pl](examples/uninterpreted_functions.pl) has worked examples of
  uninterpreted sorts and functions. Run it with `./examples/uninterpreted_functions.pl`.
- Logic: `and`, `or`, `not`, `implies`, `iff`, `xor`, `ite`, and the operators `,`, `;`, `->`, `<=>`.
- Equality and comparison: `=`, `==`, `equal`, `equals`, `<>`, `distinct`, `<`, `>`, `=<`, `>=`,
  `leq`, `geq`, `between`.
- Arithmetic: `+`, `-`, `minus`, `*`, `/`, `div`, `mod`, `rem`, `divides`, `power`, `**`, `^`,
  `is_int`, `int2real`, `real2int`.
  `/` and `div` divide as integers (rounding down) when both arguments are integers, and as reals
  otherwise.
- Pseudo-Boolean: `atleast`, `atmost`.
- Quantifiers: `forall(Vars, Body)` and `exists(Vars, Body)`.
- Arrays: `select(Array, Index)`, `store(Array, Index, Value)` (the array with `Index` set to `Value`), and
  `const_array(IndexSort, Value)` (the array with `Value` at every index).
- Strings, with arguments in the SMT-LIB order: `str_concat/N`, `str_len/1`, `str_substr/3` (string, offset,
  length), `str_at/2` (the one-character string at an index), `str_contains/2` (container, containee),
  `str_prefixof/2` and `str_suffixof/2` (prefix or suffix first), `str_indexof/3` (string, substring, start;
  -1 if absent), `str_replace/3` (the first occurrence), `str_lt/2` and `str_le/2` (lexicographic),
  `str_to_int/1` (-1 unless all digits), `int_to_str/1` ("" for negative numbers).
  [examples/strings.pl](examples/strings.pl) has worked examples: a password, a word equation, splitting an
  email address, digits, Unicode and lexicographic order.
- Regular expressions (see above): `str_in_re/2`, `str_to_re/1`, `re_range/2`, `re_allchar`, `re_all`, `re_none`,
  `re_concat/N`, `re_union/N`, `re_inter/N`, `re_star/1`, `re_plus/1`, `re_opt/1`, `re_loop/2`, `re_loop/3`,
  `re_comp/1`, `re_diff/2`.
- Floating point (see above): `fp_add`, `fp_sub`, `fp_mul`, `fp_div`, `fp_fma`, `fp_sqrt`, `fp_rem`,
  `fp_round_to_integral`, `fp_abs`, `fp_neg`, `fp_min`, `fp_max`, `fp_eq`, `fp_lt`, `fp_leq`, `fp_gt`,
  `fp_geq`, `fp_is_nan`, `fp_is_infinite`, `fp_is_zero`, `fp_is_normal`, `fp_is_subnormal`,
  `fp_is_negative`, `fp_is_positive`, `to_fp/3`, `to_fp_unsigned/3`, `fp_to_real/1`, `fp_to_sbv/3`,
  `fp_to_ubv/3`, `fp_to_ieee_bv/1`, `fp_from_ieee_bv/2`.
- Bit vectors:
  - arithmetic: `bvadd`, `bvsub`, `bvmul`, `bvudiv`, `bvsdiv`, `bvurem`, `bvsrem`, `bvsmod`, `bvneg`;
  - bitwise: `bvand`, `bvor`, `bvxor`, `bvnand`, `bvnor`, `bvxnor`, `bvnot`, `bvredand`, `bvredor`;
  - shifts: `bvshl`, `bvlshr`, `bvashr`;
  - rotations by a fixed number of bits: `rotate_left(N, X)`, `rotate_right(N, X)`;
  - changes of width: `zero_extend(N, X)` and `sign_extend(N, X)` add `N` bits, `extract(High, Low, X)` is
    bits `High` down to `Low` of `X` (bit 0 is the least significant), and `concat(X, Y, ...)` joins bit
    vectors, with the bits of `X` highest. Numbers of bits are integers, not formulas, and the width of
    `X` must be known when the formula is read, from left to right (annotate it, as in `x:bv(8)`);
  - comparisons: `bvult`, `bvule`, `bvugt`, `bvuge`, `bvslt`, `bvsle`, `bvsgt`, `bvsge`;
  - overflow checks: `bvadd_no_overflow/3`, `bvadd_no_underflow/2`, `bvsub_no_overflow/2`,
    `bvsub_no_underflow/3`, `bvmul_no_overflow/3`, `bvmul_no_underflow/2`, `bvneg_no_overflow/1`,
    `bvsdiv_no_overflow/2` (in the three-argument forms, the last argument says whether the check is signed).

  An integer is a bit vector where one is expected: `bvadd(x, 1)` and `x = 255` mean
  `bvadd(x, int2bv(8, 1))` and `x = int2bv(8, 255)` for `x:bv(8)`. It has to fit the width, as an unsigned
  or a signed number (-128 to 255 for 8 bits); otherwise the formula is a type error. The width must
  follow from the formula, or from earlier ones (an integer that could be either is an integer); `int2bv(Width, N)` gives it explicitly. This
  is done by type inference, so the low-level `z3_assert/2` still needs `int2bv/2`.

  Formulas that mix integers and bit vectors, with `bv2int` or with `int2bv` of an expression, can be very
  slow for Z3. Stay within bit vectors where possible, using wider ones for values that could overflow:
  `average` in [examples/bit_tricks.pl](examples/bit_tricks.pl) is proved in hundredths of a second by
  adding a bit with `zero_extend`, while the same property stated with `bv2int` did not finish in a minute.

Two places know these names: `type_inference.pl`, which types formulas for `z3.pl`, and the conversion in
`z3_swi_foreign.c`. A name added to one should be added to the other.

### Explanations and Relaxation

- We also include a generic Prolog implementation of Junker's QuickXplain algorithms,
for explanation (finding minimal unsatisfiable subsets) and relaxation (maximal satisfiable subsets).
See [https://cdn.aaai.org/AAAI/2004/AAAI04-027.pdf](https://cdn.aaai.org/AAAI/2004/AAAI04-027.pdf).
This code can be used on stand-alone basis, plugging in any monotonic `check` or `assert` predicate.
For this Z3 integration, we use `z3_push`.
See [quickexplain.pl](https://github.com/turibe/swi-prolog-z3/blob/main/quickexplain.pl).

- Z3 can also explain inconsistency directly, with unsat cores. `z3_unsat_core(Formulas, Core)` gives a
subset of `Formulas` that is inconsistent with the formulas pushed so far (and fails if there is none);
Z3 keeps cores small, but they need not be minimal. `z3_minimal_core(Formulas, Core)` makes the core
minimal with QuickXplain, which gives the same result as `qexplain(z3_push, Formulas, Core)`, much
faster when only a few of many formulas conflict:

```prolog
?- z3_push(x:int > 5), z3_unsat_core([x < 3, y:int = 1], Core).
Core = [x<3].
```

- `z3_explain(Formulas, Core)` and `z3_relax(Formulas, Kept)` run QuickXplain with Z3: `Core` is a
minimal subset of `Formulas` that conflict (with the formulas pushed so far), and `Kept` a maximal
subset that can all hold, preferring earlier formulas, so list the most important first. Use these
rather than `qexplain(z3_push, ...)` and `qrelax(z3_push, ...)`: QuickXplain pushes formulas one at a
time, and a formula pushed alone can get other types than with the rest (in `f(a) = f(b)`, `a` has no
numeric type yet, so a later `a = 1` is a type error), which `z3_push` reports by failing, as it does a
conflict. `z3_explain` and `z3_relax` type all the formulas together first. `z3_minimal_core(Formulas,
Core)` is `z3_unsat_core` followed by `z3_explain`. With quantifiers, their consistency checks of
subsets may each take until the timeout, while `z3_unsat_core/2` stays fast.

  When Z3 cannot decide such a check, they take the subset to be consistent, so `Core` can have formulas
that are not needed (it is still inconsistent), and `Kept` may be inconsistent without Z3 knowing.
`z3_explain(Formulas, Core, Minimal)` also gives `Minimal`: `yes` if `Core` is known to be minimal, and
`unknown` if not.

[examples/explanations.pl](examples/explanations.pl) has worked examples: scheduling a meeting and
configuring a car within a budget, explained, relaxed and optimized, and a quick unsat core. Run it with
`./examples/explanations.pl`.

At the lower level, `z3_check_assumptions(Handle, Literals, Status)` checks under Boolean assumptions,
and `z3_get_unsat_core(Handle, Core)` gives the ones an `l_false` result used.

## Documentation

From swipl, run
```prolog
?- doc_server(8080).
```
and navigate to [http://localhost:8080/pldoc/](http://localhost:8080/pldoc/) to see docs.

## Future Work

- The current version handles the following Z3 capabilities:
{int,real,bool} types, propositional logic, equality, arithmetic, bit vectors, and uninterpreted function symbols.
Other Z3 features such as arrays, sets and quantifiers are future work.

- Big integers and rationals could be passed between Prolog and Z3 using [GMP](https://gmplib.org/),
the arbitrary-precision library SWI-Prolog uses for them, instead of going through text.
Currently, an integer that does not fit in 64 bits is converted to a decimal string and given to `Z3_mk_numeral`,
a Prolog rational is split into numerator and denominator with `rational/3`,
and large numbers coming back from Z3 are parsed from Z3's string form.
With GMP, the C code could read them directly with `PL_get_mpz`/`PL_get_mpq` and build terms with `PL_unify_mpz`/`PL_unify_mpq`.
This would avoid the string round trips, though Z3's C API itself takes numerals as strings,
so the gain would mostly be on the way back to Prolog.
It would also add a build dependency on GMP: its headers on the include path
(for Homebrew, `-I/opt/homebrew/include`) and `-lgmp` when linking.
There is commented-out code for this in `z3_swi_foreign.c`.


