# Examples

Worked examples of using Z3 from SWI-Prolog. Most of them are short questions with Z3's answers, one
file per feature ([`access_policy.pl`](access_policy.pl) and
[`configurator.pl`](configurator.pl) combine several), using the high-level API in [`z3.pl`](../z3.pl).

## Before you start

Build the library first, from the repository root (see the main [README](../README.md) for installing
SWI-Prolog and Z3):

```bash
make
```

## Running an example

Each file is an executable script that prints its questions and answers. Run it from any directory:

```bash
./examples/strings.pl
```

or with `swipl` explicitly:

```bash
swipl examples/strings.pl
```

The output looks like this:

```
Find a password of 8 characters that starts with Z, ends with !, contains a 7, and has no spaces.
  "Z7ABCDE!"

Which 4-character string x makes x ++ "ab" equal to "ab" ++ x?
  "abab"
...
```

## Exploring interactively

Loading a file does not run it, so you can run one example at a time, or look at the code behind an
answer. Start `swipl` in the repository root:

```prolog
?- use_module(examples/strings).
?- example(password).                 % prints the question and the answer
?- example(password, Answer).         % just the answer, as a Prolog term
?- example(Name).                     % all of them, one at a time on backtracking
```

Each file is a module, and every example is a `question/2` and `answer/2` pair, so a new question is easy
to add next to the others.

## Running the tests

Each file has unit tests of its answers. Run them by name (the names are in the table below):

```bash
swipl -g "use_module(examples/strings), run_tests(string_examples)" -t halt
```

or, from inside `swipl`, after loading the file:

```prolog
?- run_tests(string_examples).
```

Name the unit: `run_tests` with no argument also runs the library's own tests, which every example
loads. To run the tests of all the examples:

```bash
for e in strings:string_examples arrays:array_examples algebraic_numbers:algebraic_examples \
         floating_point:floating_point_examples optimization:optimization_examples \
         quantifiers:quantifier_examples \
         uninterpreted_functions:uninterpreted_function_examples explanations:explanation_examples \
         timeouts:timeout_examples attributed_variables:attributed_variable_examples \
         datatypes:datatype_examples regular_expressions:regex_examples sudoku:sudoku_examples knights_knaves:knights_knaves \
         bit_tricks:bit_tricks access_policy:access_policy configurator:configurator \
         einstein:einstein; do
  swipl -g "use_module(examples/${e%%:*}), run_tests(${e#*:})" -t halt
done
```

(`make test` runs the library's own tests, not these.)

## The examples

| File | What it shows | Tests | Time |
|---|---|---|---|
| [`strings.pl`](strings.pl) | Solving for strings: a password, a word equation, splitting an email address, digits, Unicode, lexicographic order | `string_examples` | 0.4 s |
| [`regular_expressions.pl`](regular_expressions.pl) | Regular expressions: a serial number, a date that does not exist, a password, whether two match the same strings, overlapping routes | `regex_examples` | 0.4 s |
| [`arrays.pl`](arrays.pl) | Finding arrays, swapping elements, which stores commute, a lookup table, a matrix as an array of arrays | `array_examples` | 0.3 s |
| [`algebraic_numbers.pl`](algebraic_numbers.pl) | Irrational solutions, given exactly: the golden ratio, square and cube roots, a root that cannot be written with radicals | `algebraic_examples` | 0.2 s |
| [`floating_point.pl`](floating_point.pl) | IEEE floating point: `0.1 + 0.2`, NaN, rounding modes, associativity, summation order, an overflowing midpoint, `sqrt(x * x)` | `floating_point_examples` | 3 s |
| [`optimization.pl`](optimization.pl) | A production plan, a knapsack, lexicographic priorities, weighted preferences, unbounded objectives | `optimization_examples` | 0.3 s |
| [`quantifiers.pl`](quantifiers.pl) | `forall` and `exists`: a syllogism, properties of functions and arrays, a definition by an axiom, a question Z3 cannot settle | `quantifier_examples` | 1 s |
| [`uninterpreted_functions.pl`](uninterpreted_functions.pl) | Functions known only by "equal arguments give equal results": a puzzle about repeated application, proving a compiler optimization that real multiplication makes too hard, when that abstraction misleads, pairing people off, a database dependency, encryption | `uninterpreted_function_examples` | 1.5 s |
| [`explanations.pl`](explanations.pl) | Explaining and relaxing conflicts (`z3_explain`, `z3_relax`, unsat cores): scheduling a meeting, configuring a car within a budget | `explanation_examples` | 0.4 s |
| [`timeouts.pl`](timeouts.pl) | Stopping a long check: a timeout, `call_with_time_limit/2`, `z3_interrupt/1` from another thread | `timeout_examples` | 2 s |
| [`datatypes.pl`](datatypes.pl) | Algebraic datatypes: a list found by Z3, injectivity, no cycles, a tree of a given shape, a record, an option type, mutual recursion | `datatype_examples` | 0.3 s |
| [`attributed_variables.pl`](attributed_variables.pl) | Prolog variables in formulas: Prolog choosing values that Z3 prunes (SEND + MORE = MONEY, map coloring), and `z3_label/1` binding them from models | `attributed_variable_examples` | 0.5 s |
| [`sudoku.pl`](sudoku.pl) | Sudoku with an enumeration sort: the Wikipedia puzzle, "the world's hardest sudoku", checking that a solution is unique, counting solutions, which clues of an impossible puzzle conflict, a diagonal variant | `sudoku_examples` | 4.5 s |
| [`knights_knaves.pl`](knights_knaves.pl) | Smullyan's knights and knaves, in propositional logic: who is which, puzzles with no answer or with no solution, which statements conflict, the question to ask a guard at a fork | `knights_knaves` | 0.3 s |
| [`bit_tricks.pl`](bit_tricks.pl) | Bit vectors: proving tricks for every 32-bit value (powers of two, the lowest set bit, XOR swap, branch-free abs, overflow-free average, parallel bit count), the overflowing binary-search midpoint, finding the multiplier that divides by 3 | `bit_tricks` | 1.5 s |
| [`access_policy.pl`](access_policy.pl) | Several features together, to check an access policy with rules about people, paths and network addresses: a leak and the request that gets through, proving the fix, whether a change only takes permissions away, useless rules, who can do what, why a request is refused and what would change that. Uses datatypes, enumerations, regular expressions, bit vectors, explanations, labeling, optimization and SMT-LIB2 | `access_policy` | 0.4 s |
| [`configurator.pl`](configurator.pl) | Several features together, for a laptop sold with a choice of parts: the cheapest one that will do, the best one for the money, why a wish list is impossible and what to give up, how many there are, a part that nobody can choose. Uses datatypes, enumerations, uninterpreted functions, reals, `atmost`, optimization, explanations and labeling | `configurator` | 0.4 s |
| [`einstein.pl`](einstein.pl) | The Einstein (zebra) puzzle, with enumeration sorts and uninterpreted functions, formulated twice: with functions from each thing to its owner, where most clues are one equation, and from each person to their things. Also `make einstein` | `einstein` | 0.2 s |
| [`pigeonhole.pl`](pigeonhole.pl) | The pigeonhole problem with the low-level `z3_swi_foreign` API, timed for increasing sizes | — | 1.5 s |

Three of them take arguments or work differently, and [web pages](#web-pages) are below:

- `pigeonhole.pl` takes the largest size to try, 9 by default; each size takes roughly twice as long as
  the one before:

  ```bash
  ./examples/pigeonhole.pl 6
  ```

- [`smt2/`](smt2) has no Prolog: it holds the same 9x9 Latin square in SMT-LIB2 with three encodings
  of the values, for the `z3` command line. With integers from 1 to 9, Z3 takes 20 seconds or more;
  with an enumeration sort or bit-vectors, a few hundredths of a second. That is why `sudoku.pl` uses an
  enumeration. To time all three:

  ```bash
  examples/smt2/latin_squares.sh
  ```

- [`test_explain_clp.pl`](test_explain_clp.pl) uses QuickXplain with SWI-Prolog's CLP(FD) and CLP(R)
  libraries rather than Z3. It is not a script: load it from the repository root and call its
  predicates:

  ```bash
  swipl examples/test_explain_clp.pl
  ```
  ```prolog
  ?- test2(R).
  R = [{_A>_B}].
  ```

## Web pages

[`web.pl`](web.pl) has pages for four of the examples: the laptop, the access policy, the Einstein puzzle and sudoku. You
can change the choices and the rules, check the clues one by one to see what each house can still have and how many
solutions are left, or do the same with the digits of a sudoku, and Z3 answers again after each change. The pages also show the question as a Prolog program that you
can run, and as a formula in SMT-LIB2:

```bash
./examples/web.pl
```

Then open <http://127.0.0.1:8080/>. For another port, give its number, as in `./examples/web.pl 8081`. Ctrl-C stops the
server, which only accepts connections from the same computer. The pages and their questions to Z3 are in [`web/`](web);
Z3 runs in a process of its own, which the server replaces if a question gets it stuck. Z3 does not count solutions, so
the number of them for the puzzle, up to 24,883,200,000, comes from Prolog, in [`web/count.pl`](web/count.pl). The tests are
`web_examples`, for the server, and `web_worker`, for the questions:

```bash
swipl -g "use_module(examples/web), run_tests(web_examples)" -t halt
swipl -g "use_module(examples/web/worker), run_tests(web_worker)" -t halt
```
