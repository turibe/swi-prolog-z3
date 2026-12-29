# Code review findings

Findings of a code review of `main` at commit `6b1f9ef` (2026-12-28). Line numbers refer to that commit. The
review read the code without running it, so an open finding is **unconfirmed** unless it says otherwise:
reproduce it before fixing it. When one is fixed, tick its box and say where.

Fixed: 35 of 35. (Items 23 and 24 were found while fixing others; 25 to 35 are from a second review, at the end.)

## Crashes and hangs

- [x] **1. `z3_declare_enum` crashes when Z3 refuses the sort** (`z3_swi_foreign.c:1381`). Fixed in PR #70.
  - Z3 keeps the name of a rejected datatype, and `Z3_mk_enumeration_sort` then returns NULL; the code went on
    with uninitialized pointers.
  - Example: `z3_declare_datatype(stream, [scons(sh:int, st:stream)])`, then `z3_declare_enum(stream, [a, b])`.
- [x] **2. Names outside Latin-1 crash, or are confused with each other** (`z3_swi_foreign.c:4949`). Fixed in
  PR #74: names are UTF-8 in both directions.
  - `PL_atom_nchars` returns NULL for them, which reaches `strcmp`; `PL_get_atom_chars` gives raw wide
    characters, cut short when read as a C string.
  - Examples: `z3_push('λ'(a:int) = 1)` crashes; `z3_push('λx':int = 1 and 'λy':int = 2)` is inconsistent.
- [x] **3. Fractional model values read back as integer division** (`z3_swi_foreign.c:2634`). Fixed in PR #72:
  they are now Prolog rationals.
  - 1/3 is returned as the term `1/3`, which means `1 div 3`, that is 0, when given back to Z3. `z3_label/1`
    can then loop forever.
  - Example: `z3_push(3 * X:real = 1), z3_label([X])`.
- [x] **4. A time limit or Ctrl-C can be lost** (`z3_swi_foreign.c:682`). Fixed in
  PR #80.
  - `interruptible_run` calls `Z3_interrupt` once. Z3 clears its cancel flag when a check starts, so an
    interrupt sent before the helper thread has entered the check has no effect.
  - Confirmed with a 0.3 s delay added before the check: a time limit of 0.1 s took effect only when the check
    ended by itself, after 1.7 s. The test suite cannot reproduce it without such a delay.

## Wrong answers without an error

- [x] **5. `=>` in SMT-LIB2 scripts becomes an uninterpreted function** (`z3_swi_foreign.c:2283`). Fixed in PR #70.
  - So did other operations that formulas do not have, such as `abs`; importing them is now an error. Item 31
    of [FUTURE-WORK.md](FUTURE-WORK.md) lists what is left.
- [x] **6. SMT-LIB2 functions with reserved names get the built-in meaning** (`z3_swi_foreign.c:2113`). Fixed in
  PR #75: `z3_smtlib2_formulas/2` raises an error. The lower-level `z3_parse_smtlib2/4` does not.
  - Example: `z3_push_smtlib2("(declare-fun minus (Int Int) Int) (assert (= (minus 5 3) 7))")` fails, though
    the script is satisfiable.
- [x] **7. Constants made for variables clash with the user's** (`z3_utils.pl:65`). Fixed in PR #70.
  - Example: `z3_push(v_0:int = 1 and X:int = 2)` failed in a new session.
- [x] **8. A variable can be bound to a value of the wrong sort** (`z3.pl:287`, and `z3.pl:279` for two
  variables). Fixed in PR #71.
  - `attr_unify_hook/2` only rejected `l_false`, so after `l_type_error`, where nothing is pushed, the
    unification succeeded and the constraints were lost.
  - Example: `z3_push(X:int > 3), X = "abc"` succeeded.
- [x] **9. Datatype and enum names can overwrite each other** (`z3_swi_foreign.c:1601`). Fixed in
  PR #75. (Not checked for a script's datatypes in the lower-level `z3_parse_smtlib2/4`.)
  - `check_unused` only sees names registered before the call, so two constructors declared together can share
    a field name, and the accessor works for the last one only. `z3_declare_enum/3` does not check its values
    at all.
  - Examples: `z3_declare_datatype(shape, [circle(size:real), square(size:real)])`, then
    `z3_is_implied(size(circle(3.0)) = 3.0)` fails; enums `[red, orange]` and `[orange, apple]` turn `orange`
    into a value of the second.
- [x] **10. An unbound value in a floating-point constant is taken as NaN** (`type_inference.pl:315`). Fixed in
  PR #69.

- [x] **23. Function names with a null character are cut short** (`atom_utf8` in `z3_swi_foreign.c`). Fixed in
  PR #80.
  - Confirmed: `z3_push('f\0\b'(1) = 1 and 'f\0\c'(1) = 2)` is inconsistent, since both functions become `f`.
    Unlikely in practice. Constants with such names are rejected.

- [x] **24. SMT-LIB2 sorts with built-in names get the built-in meaning** (`prolog_sort_term` in
  `z3_swi_foreign.c`). Fixed in
  PR #80.
  - Confirmed: `(declare-sort regex 0)` makes its constants regular expressions, as `regex` is a built-in sort
    here but not in SMT-LIB2.

## Valid input rejected, or the wrong error

- [x] **11. Macros and nested quantifiers in a quantifier's body are not expanded** (`z3_utils.pl:226`). Fixed in
  PR #78.
  - Examples, both `l_type_error`: `z3_push(forall([x:int], exists([y], y > x)), S)` and
    `z3_push(forall([x:int], implies(isoneof(x, 1, 2), x < 3)), S)`.
- [x] **12. Whole-number reals inside compound model values cannot be used again** (`z3_swi_foreign.c:2628`). Fixed in
  PR #79.
  - 2.0 comes back as the integer 2, which type inference rejects inside a datatype term or an array.
  - Example: with `point(x:real, y:real)` declared, the model value of `p:point = point(1.0, 2.0)` is
    `point(1, 2)`, and `z3_push(q:point = point(1, 2), S)` gives `l_type_error`.
- [x] **13. Unifying with a variable that has only other attributes raises an error** (`z3.pl:284`). Fixed in
  PR #81.
  - `attr_unify_hook/2` calls `add_z3_attribute/2`, which `z3.pl` does not import, and which would make a new
    name anyway.
  - Example: `dif(Y, 1), z3_push(X:int > 3), X = Y`.
- [x] **14. `z3_minimal_core/2` loses sort annotations outside the core** (`z3.pl:484`). Fixed in
  PR #78.
  - Example: `z3_minimal_core([x:bv(8) = z, bvugt(x, 5), bvult(x, 3)], Core)` raises a `type_error`.
- [x] **15. `z3_eval/2` rejects macros and annotated compound terms** (`z3.pl:746`). Fixed in
  PR #78.
  - `z3_optimize/2` (`z3.pl:429`) does not expand macros in its objectives either.
  - Examples: after `z3_push(f(a:int):int = 5)`, `z3_eval(f(a:int):int, V)`; `z3_eval(alldifferent(a, b), V)`;
    `z3_optimize([soft(isoneof(x:int, 1, 2))], M)`.
- [x] **16. The sort names `integer` and `boolean` do not work** (`type_inference.pl:308`). Fixed in
  PR #81.
  - The README lists them as aliases, but `z3_push(x:integer > 3, S)` gives `l_type_error`.
- [x] **17. `z3_push_and_print/2` raises an assertion failure for ill-typed formulas** (`z3.pl:889`). Fixed in
  PR #81.
  - It asserts that a second check gives the same status, which is not so after `l_type_error`, nor always
    when Z3 cannot decide.
  - Example: `z3_push_and_print(x:int = true, R)`.

## Stateful REPL

- [x] **18. `implied/1` and `consistent/1` fail for new formulas with sort arguments** (`z3_utils.pl:123`). Fixed in
  PR #77.
  - `ground_version/3` reports sorts such as `int` as symbols; they are never declared, so `undo_push/1` fails
    to remove them (`stateful_repl.pl:207`).
  - Example: after `reset`, `implied(select(const_array(int, 0), 3) = 0)`.
- [x] **19. They also fail when bound variables are not in alphabetical order** (`z3_utils.pl:131`). Fixed in
  PR #81.
  - `ground_version/3` passes an unsorted list to `ord_subtract/3`.
  - Example: `implied(forall([y:int, x:int], x + y = y + x))`.
- [x] **20. An `add/1` that raises an error can leave symbols declared** (`stateful_repl.pl:186`). Fixed in
  PR #77.
  - Example: `add(a:int = 1 and x = bvadd(y, z))` raises an error, and `add(a:real = 1.5)` then fails.
- [x] **21. Saving and reloading loses the link between formulas that share a variable** (`stateful_repl.pl:430`). Fixed in
  PR #77.
  - Example: `add(X:int > 3), add(X < p:int), save_formulas(File), reset, add_formulas(File)`: `implied(p > 4)`
    holds before, and not after.
- [x] **22. `explain/2` can return a core with duplicates** (`stateful_repl.pl:411`). Fixed in
  PR #81.
  - Example: `add(x:int > 3), explain([x < 2, x < 2], Core)` gives both copies.

## Second review

Findings of a review of PRs #82 and #83, `main` at commit `ad55175` (2026-12-29), including older problems in the
code around them. Line numbers refer to that commit. All are confirmed.

- [x] **25. A constructor without fields cannot have a name such as `algebraic`** (`z3.pl:238`). Fixed in
  PR #84.
  - PR #82 introduced it. An enumeration can have such a value, so what `z3_smtlib2/1` wrote for it could not be read
    back.
  - Example: `z3_declare_enum(kind, [algebraic, other]), z3_push(x:kind = algebraic), z3_smtlib2(S), z3_reset,
    z3_push_smtlib2(S)`.
  - `mk_numeral` and `mk_unsigned_int64` could not be used as constants in formulas either.
- [x] **26. An SMT-LIB2 script's datatype used only inside another sort is lost** (`z3_swi_foreign.c:2144`). Fixed in
  PR #84.
  - A datatype that is only the sort of a field, or inside an array's sort, became an uninterpreted sort, so an
    inconsistent script could be accepted.
- [x] **27. The stateful REPL's `add_smtlib2/1` loses the script's datatypes** (`stateful_repl.pl:491`). Fixed in
  PR #84.
  - Example: a script with the enumeration `light`, `dark` that asserts `(= light dark)` was accepted.
- [x] **28. A script's own sort can become a datatype declared before** (`z3.pl:849`). Fixed in
  PR #84.
  - Example: after `z3_declare_enum(color, [red, green])`, a script with `(declare-sort color 0)` and three
    different constants of that sort was refused as inconsistent.
- [x] **29. SMT-LIB2 arrays with several indexes lose all but the first** (`z3_swi_foreign.c:2118`, `2420`). Fixed on
  branch `script-sorts`.
  - Example: `(declare-const a (Array Int Real Int)) (assert (= (select a 1 2.0) 3))` is a type error, as `a` becomes an
    `array(int, int)`. A script's own sort `regex`, as a later index, is not refused either.
- [x] **30. A constructor list that is not a proper list is accepted** (`z3.pl:237`). Fixed on
  branch `script-sorts`.
  - It also skips the check for built-in names, as in `z3_declare_datatype(bad, [select(a:int), other|_])`.
- [x] **31. A datatype can have the name of an uninterpreted sort in use** (`z3.pl:243`). Fixed on
  branch `script-sorts`.
  - Its values then cannot be used with the constants of that sort. The stateful REPL checks this, with `sort_in_use/1`.
  - Example: `z3_push(x:tint = y), z3_declare_datatype(tint, [red, green]), z3_push(x = red, S)` gives `l_type_error`.
- [x] **32. Sorts of a script that formulas do not have become uninterpreted** (`z3_swi_foreign.c:2429`). Fixed on
  branch `script-sorts`.
  - `(Seq Int)` and `(Seq Bool)` both became the sort `'Seq'`. Now they raise an error, as do arrays with several indexes (29) and
    one declared sort used with different parameters, as `(P Int)` and `(P Bool)`.
- [x] **33. A sort can have the name of an SMT-LIB2 sort, such as `'Int'`** (`z3_swi_foreign.c:1645`). Fixed on
  branch `script-sorts`.
  - `z3_smtlib2/1` then writes a script that cannot be read. Example: `z3_push(not(a:'Int' = b)), z3_smtlib2(S)`.
  - The standard's names are now errors. A few more that Z3 also reserves, `'List'`, `'Set'`, `'Proof'` and `'Unicode'`, can still
    be used, but not exported.
- [x] **34. A script cannot list an enumeration's values in another order** (`z3.pl:874`). Fixed on
  branch `script-sorts`.
  - It raises a `domain_error`, although `z3_declare_enum/2` accepts them in any order.
- [x] **35. The empty name `''` comes back as `<null>`** (`z3_swi_foreign.c:1559`). Fixed on
  branch `script-sorts`.
  - Example: `z3_push('':int = 3), z3_model(M)`. It would be better refused, like a name with a null character.
