%%% -*- Mode: Prolog; Module: z3_regex; -*-

:- module(z3_regex, [
              z3_regex/2          % +Pattern, -Regex  A pattern such as "[0-9]+" as a term for str_in_re/2
          ]).

/** <module> Regular expressions in the usual notation

z3_regex/2 translates a pattern such as `"[a-z]+-[0-9]{3}"` to the terms that formulas use for regular
expressions, re_concat, re_plus and so on. It only builds the term, and does not use Z3. z3.pl and
stateful_repl.pl export it too.

```prolog
?- z3_regex("[a-z]+-[0-9]{3}", R), z3_push(str_in_re(s:string, R)), z3_model(M).
```

str_in_re/2 is about the whole string, so a pattern has to match all of it: to look for one anywhere, put
`(.|\n)*` before and after it.

@license MIT
*/

:- use_module(library(lists)).
:- use_module(library(apply)).

%! z3_regex(+Pattern, -Regex) is det.
%  Regex is the regular expression written as Pattern, a string or an atom, in this subset of the usual
%  (Perl) notation:
%
%    - Characters stand for themselves, except `\ ^ $ . | ? * + ( ) [ ] { }`, which need a `\` before them.
%    - `.` is any character except a newline.
%    - `[a-z_]` is one of the characters or ranges listed, and `[^a-z_]` one that is not listed.
%    - `\d`, `\w` and `\s` are an ASCII digit, an ASCII letter, digit or `_`, and ASCII white space; `\D`, `\W`
%      and `\S` are any other character. `\n`, `\r`, `\t`, `\f` and `\v` are control characters. They can all be
%      used in `[...]` too.
%    - `RS` is R, then S; `R|S` is either.
%    - `R*`, `R+`, `R?`, `R{n}`, `R{n,}` and `R{n,m}` repeat R. A `?` after them ("lazy") changes nothing here.
%    - `(R)` and `(?:R)` are groups.
%    - `^` at the start of Pattern and `$` at its end are allowed, and change nothing.
%
%  Raises a `syntax_error`, with the position in Pattern, for anything else. In particular, back references
%  and lookahead are not regular expressions in Z3's sense.
%  In Prolog's double-quoted strings, a backslash is written twice: `"\\d+"`.
z3_regex(Pattern, Regex) :-
    must_be(nonvar, Pattern),
    (   ( string(Pattern) ; atom(Pattern) )
    ->  true
    ;   type_error(text, Pattern)
    ),
    string_codes(Pattern, Codes),
    catch(phrase(pattern(R), Codes), regex_error(Message, Rest), true),
    (   var(Message)
    ->  Regex = R
    ;   length(Codes, Length),
        length(Rest, RestLength),
        Position is Length - RestLength,
        text_to_string(Pattern, String),
        throw(error(syntax_error(Message), string(String, Position)))
    ).

% Every nonterminal below commits to its first solution. bad//1 raises an error at the current position.
bad(Message, Rest, _) :- throw(regex_error(Message, Rest)).

pattern(R) --> optional_code(0'^), alternatives(R), optional_code(0'$), pattern_end.

pattern_end --> \+ [_], !.
pattern_end --> ")", !, back(1), bad(regex_unmatched_parenthesis).
pattern_end --> bad(regex_unexpected_character).

optional_code(C) --> [C], !.
optional_code(_) --> [].

% Steps back over N codes that have just been read; only for the position of an error, so any codes do.
back(N, Rest0, Rest) :- length(Skipped, N), append(Skipped, Rest0, Rest).

alternatives(R) --> sequence(S), more_alternatives(Ss), { combine(re_union, [S|Ss], R) }.

more_alternatives([S|Ss]) --> "|", !, sequence(S), more_alternatives(Ss).
more_alternatives([]) --> [].

sequence(R) --> items(Items), { join_text(Items, Joined), sequence_term(Joined, R) }.

sequence_term([], R) :- !, R = str_to_re("").
sequence_term(Rs, R) :- combine(re_concat, Rs, R).

combine(_, [R], R) :- !.
combine(F, Rs, R) :- compound_name_arguments(R, F, Rs).

items([Item|Items]) --> atom(A), !, repetition(A, Item), items(Items).
items([]) --> [].

% Consecutive single characters become one string: "abc" is str_to_re("abc").
join_text([str_to_re(A), str_to_re(B)|Items], Joined) :- !,
    string_concat(A, B, AB),
    join_text([str_to_re(AB)|Items], Joined).
join_text([Item|Items], [Item|Joined]) :- !, join_text(Items, Joined).
join_text([], []).

% atom//1 fails at the end of a sequence: |, ), a $ that ends the pattern, or the end of the text.
atom(_) --> \+ [_], !, { fail }.
atom(_) --> peek(C), { memberchk(C, `|)`) }, !, { fail }.
atom(_) --> peek(0'$), dollar_at_end, !, { fail }.
atom(R) --> "(", !, group(R).
atom(R) --> "[", !, class(R).
atom(R) --> ".", !, { newline(N), R = re_diff(re_allchar, N) }.
atom(R) --> "\\", !, escape(E), { escape_regex(E, R) }.
atom(_) --> peek(C), { memberchk(C, `*+?{`) }, !, bad(regex_nothing_to_repeat).
atom(_) --> peek(C), { memberchk(C, `^$`) }, !, bad(regex_anchor_inside).
atom(_) --> peek(C), { memberchk(C, `]}`) }, !, bad(regex_unescaped_bracket).
atom(R) --> [C], { char_regex(C, R) }.

peek(C), [C] --> [C].

dollar_at_end, [0'$] --> [0'$], \+ [_].

group(R) --> "?:", !, group_body(R).
group(_) --> peek(0'?), !, bad(regex_unsupported_group).
group(R) --> group_body(R).

group_body(R) --> alternatives(R), group_end.

group_end --> ")", !.
group_end --> \+ [_], !, bad(regex_missing_parenthesis).
group_end --> bad(regex_unexpected_character).

repetition(R0, R) --> repeat(R0, R1), !, lazy, no_more_repeats, { R = R1 }.
repetition(R, R) --> [].

repeat(R, re_star(R)) --> "*", !.
repeat(R, re_plus(R)) --> "+", !.
repeat(R, re_opt(R)) --> "?", !.
repeat(R0, R) --> "{", bounds(R0, R).

bounds(R, re_loop(R, Low, High)) --> number(Low), ",", number(High), "}", !,
    (   { Low =< High } -> [] ; back(1), bad(regex_bounds_reversed) ).
bounds(R, re_loop(R, Low)) --> number(Low), ",}", !.
bounds(R, re_loop(R, N, N)) --> number(N), "}", !.
bounds(_, _) --> bad(regex_bounds).

number(N) --> digit(D), digits(Ds), { number_codes(N, [D|Ds]) }.

digits([D|Ds]) --> digit(D), !, digits(Ds).
digits([]) --> [].

digit(D) --> [D], { D >= 0'0, D =< 0'9 }.

lazy --> "?", !.
lazy --> [].

no_more_repeats --> peek(C), { memberchk(C, `*+?{`) }, !, bad(regex_double_repeat).
no_more_repeats --> [].

% escape(-E): what follows a backslash; E is char(Code), or set(Regex) for a set of characters.
escape(_) --> \+ [_], !, bad(regex_ends_with_backslash).
escape(E) --> peek(C), { escaped(C, E) }, !, [C].
escape(_) --> bad(regex_unsupported_escape).

escaped(0'd, set(R)) :- !, digit_set(R).
escaped(0'w, set(R)) :- !, word_set(R).
escaped(0's, set(R)) :- !, space_set(R).
escaped(0'D, set(re_diff(re_allchar, R))) :- !, digit_set(R).
escaped(0'W, set(re_diff(re_allchar, R))) :- !, word_set(R).
escaped(0'S, set(re_diff(re_allchar, R))) :- !, space_set(R).
escaped(0'n, char(0'\n)) :- !.
escaped(0'r, char(0'\r)) :- !.
escaped(0't, char(0'\t)) :- !.
escaped(0'f, char(0'\f)) :- !.
escaped(0'v, char(0'\v)) :- !.
escaped(C, char(C)) :- C < 128, \+ code_type(C, alnum), C >= 32.     % punctuation, or a space

digit_set(re_range("0", "9")).
word_set(re_union(re_range("a", "z"), re_range("A", "Z"), re_range("0", "9"), str_to_re("_"))).
space_set(re_union(str_to_re(" "), re_range("\t", "\r"))).           % \t \n \v \f \r are consecutive

newline(str_to_re("\n")).

escape_regex(char(C), R) :- char_regex(C, R).
escape_regex(set(R), R).

char_regex(C, str_to_re(S)) :- string_codes(S, [C]).

% [...], after the [
class(R) --> "^", !, class_items(Rs), { combine(re_union, Rs, R0), R = re_diff(re_allchar, R0) }.
class(R) --> class_items(Rs), { combine(re_union, Rs, R) }.

class_items(_) --> peek(0']), !, bad(regex_empty_class).
class_items([R|Rs]) --> class_item(R), more_class_items(Rs).

more_class_items([]) --> "]", !.
more_class_items([R|Rs]) --> class_item(R), more_class_items(Rs).

class_item(R) --> class_char(E), class_range(E, R).

class_range(E, R) --> "-", \+ peek(0']), !, class_char(E2), range(E, E2, R).
class_range(E, R) --> { escape_regex(E, R) }.

range(char(A), char(B), R) --> { A =< B }, !, { string_codes(S, [A]), string_codes(T, [B]), R = re_range(S, T) }.
range(_, _, _) --> bad(regex_bad_range).

class_char(_) --> \+ [_], !, bad(regex_missing_bracket).
class_char(_) --> "[", peek(C), { memberchk(C, `:.=`) }, !, bad(regex_unsupported_class).
class_char(E) --> "\\", !, escape(E).
class_char(char(C)) --> [C].

:- multifile prolog:(error_message//1).

prolog:error_message(syntax_error(Id)) --> { regex_message(Id, Text) }, [ 'Regular expression: ~w'-[Text] ].

regex_message(regex_unmatched_parenthesis, 'this ")" has no "("').
regex_message(regex_missing_parenthesis, 'a ")" is missing').
regex_message(regex_missing_bracket, 'a "]" is missing').
regex_message(regex_unexpected_character, 'unexpected character').
regex_message(regex_nothing_to_repeat, 'there is nothing to repeat before this').
regex_message(regex_double_repeat, 'this repeats a repetition; put it in a group first').
regex_message(regex_bounds, 'expected {n}, {n,} or {n,m}').
regex_message(regex_bounds_reversed, 'the first bound is larger than the second').
regex_message(regex_anchor_inside, '"^" is allowed only at the start, and "$" at the end; as characters, they need a "\\"').
regex_message(regex_unescaped_bracket, 'this bracket needs a "\\" before it').
regex_message(regex_unsupported_group, 'only groups (...) and (?:...) are supported').
regex_message(regex_unsupported_escape, 'unsupported escape').
regex_message(regex_unsupported_class, 'classes such as [:alpha:] are not supported; for the character "[", write "\\["').
regex_message(regex_ends_with_backslash, 'nothing after the last "\\"').
regex_message(regex_empty_class, 'nothing in the "[...]"; for the character "]", write "\\]"').
regex_message(regex_bad_range, 'not a range from a character to a later one').

:- begin_tests(z3_regex).

regex("", str_to_re("")).
regex(abc, str_to_re("abc")).                       % an atom
regex("a|b|", re_union(str_to_re("a"), str_to_re("b"), str_to_re(""))).
regex("ab|c", re_union(str_to_re("ab"), str_to_re("c"))).
regex("ab*", re_concat(str_to_re("a"), re_star(str_to_re("b")))).
regex("(ab)+", re_plus(str_to_re("ab"))).
regex("(?:ab)?", re_opt(str_to_re("ab"))).
regex("a+?", re_plus(str_to_re("a"))).
regex("a{2}", re_loop(str_to_re("a"), 2, 2)).
regex("a{2,}", re_loop(str_to_re("a"), 2)).
regex("a{2,13}", re_loop(str_to_re("a"), 2, 13)).
regex("[a-z_]", re_union(re_range("a", "z"), str_to_re("_"))).
regex("[^x]", re_diff(re_allchar, str_to_re("x"))).
regex("[-a.*\\]]", re_union(str_to_re("-"), str_to_re("a"), str_to_re("."), str_to_re("*"), str_to_re("]"))).
regex(".", re_diff(re_allchar, str_to_re("\n"))).
regex("\\d", re_range("0", "9")).
regex("\\.\\n\\ ", str_to_re(".\n ")).
regex("^a|b$", re_union(str_to_re("a"), str_to_re("b"))).
regex("é✓", str_to_re("é✓")).

test(terms, [forall(regex(Pattern, Expected))]) :-
    z3_regex(Pattern, Regex),
    assertion(Regex == Expected).

% bad(Pattern, Id, Position)
bad("a)", regex_unmatched_parenthesis, 1).
bad("(a", regex_missing_parenthesis, 2).
bad("[a", regex_missing_bracket, 2).
bad("*a", regex_nothing_to_repeat, 0).
bad("(|+)", regex_nothing_to_repeat, 2).
bad("a**", regex_double_repeat, 2).
bad("a++", regex_double_repeat, 2).
bad("a{,2}", regex_bounds, 2).
bad("a{3,2}", regex_bounds_reversed, 5).
bad("a^b", regex_anchor_inside, 1).
bad("(a$)", regex_anchor_inside, 2).
bad("a]", regex_unescaped_bracket, 1).
bad("(?=a)", regex_unsupported_group, 1).
bad("(a)\\1", regex_unsupported_escape, 4).
bad("\\ba", regex_unsupported_escape, 1).
bad("a\\", regex_ends_with_backslash, 2).
bad("[]", regex_empty_class, 1).
bad("[z-a]", regex_bad_range, 4).
bad("[a-\\d]", regex_bad_range, 5).
bad("[[:alpha:]]", regex_unsupported_class, 2).

test(errors, [forall(bad(Pattern, Id, Position))]) :-
    catch(z3_regex(Pattern, _), E, true),
    assertion(E = error(syntax_error(Id), string(Pattern, Position))),
    assertion(regex_message(Id, _)).

test(unbound, [error(instantiation_error)]) :- z3_regex(_, _).
test(not_text, [error(type_error(text, f(x)))]) :- z3_regex(f(x), _).

:- end_tests(z3_regex).
