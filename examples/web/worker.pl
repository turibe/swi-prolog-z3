%%% -*- Mode: Prolog; Module: web_worker; -*-

%% The part of the web pages (see ../web.pl) that uses Z3. It runs as a process of its own, which the server can kill
%% if Z3 does not answer: with Z3 5.3.3 to 5.4.2, some policies make it hang, and nothing in Prolog can stop that.
%%
%% It reads questions, one JSON object per line, such as
%%     {"op":"laptop", "goal":"cheapest", "choices":[{"id":"cpu", "value":"fast"}]}
%% and answers each with a line that starts with RESULT, and then has a JSON object. The questions are about the
%% products, policies and clues of ../configurator.pl, ../access_policy.pl and ../einstein.pl, and use their predicates.

:- module(web_worker, [
              worker/0,           % reads questions and writes answers until the end of the input
              reply/2             % reply(+Question, -Answer): both are dicts
          ]).

:- if(exists_source(library(json))).
:- use_module(library(json)).
:- else.
:- use_module(library(http/json)).                       % where it was before SWI-Prolog 10
:- endif.
:- use_module(library(readutil)).
:- use_module(library(time)).
:- use_module('../../z3').
:- use_module('../../z3_regex').
:- use_module('../configurator', []).
:- use_module('../access_policy', []).
:- use_module('../einstein', []).
:- use_module(program).
:- use_module(count).

:- discontiguous answer/3.

worker :-
    repeat,
    read_line_to_string(user_input, Line),
    (   string(Line)
    ->  (   catch(atom_json_dict(Line, Question, [value_string_as_atom(false)]), _, fail)
        ->  reply(Question, Answer)
        ;   Answer = _{error: "The question is not JSON."}
        ),
        with_output_to(string(Text), json_write_dict(current_output, Answer, [width(0)])),
        split_string(Text, "\n", " ", Lines),            % one line
        atomic_list_concat(Lines, ' ', Reply),
        format("RESULT ~w~n", [Reply]),
        flush_output,
        fail
    ;   !
    ).

% Each question starts from a fresh solver. Errors in what the user typed are answers too.
reply(Question, Answer) :-
    statistics(walltime, [T0|_]),
    fresh_solver,
    (   catch(answer(Question.op, Question, Answer0), Error, true)
    ->  (   var(Error)
        ->  true
        ;   Error = bad_input(Rule, Field, Message)
        ->  Answer0 = _{error: Message, rule: Rule, field: Field}
        ;   Error == undecided
        ->  Answer0 = _{error: "Z3 could not decide that in time."}
        ;   print_message(error, Error),
            Answer0 = _{error: "Something went wrong with that question. The terminal has the details."}
        )
    ;   Answer0 = _{error: "Z3 could not decide that in time."}
    ),
    statistics(walltime, [T1|_]),
    Ms is T1 - T0,
    Answer = Answer0.put(ms, Ms).

fresh_solver :-
    z3_reset,
    once(question_time(Seconds)),
    get_time(Now),
    Deadline is Now + Seconds,
    nb_setval(deadline, Deadline),
    ignore(time_left).                                   % z3_reset/0 keeps the timeout of the last question

% The most that the checks for one question can take together, in seconds. It has to be less than time_limit/1 in
% ../web.pl, after which the server takes Z3 for stuck, and there is no answer at all.
:- dynamic question_time/1.                              % for the tests
question_time(8).

% time_left: there is time for another check. Limits it to 3 seconds, or to what is left if that is less.
time_left :- time_left(3).

% time_left(+Seconds): the same, with another limit.
time_left(Seconds) :-
    nb_getval(deadline, Deadline),
    get_time(Now),
    Ms is truncate(min(Seconds, Deadline - Now) * 1000),
    Ms >= 20,
    z3_set_timeout(Ms).

% in_time(:Goal): once(Goal), which can make many checks. Throws undecided if it is not done before the deadline. A check
% cannot be interrupted, only limited, so this stops early enough for the last one to end in time.
in_time(Goal) :-
    nb_getval(deadline, Deadline),
    get_time(Now),
    Left is Deadline - Now,
    Check is min(3, Left / 2),
    (   time_left(Check)
    ->  Limit is Left - Check,
        catch(call_with_time_limit(Limit, Goal), time_limit_exceeded, throw(undecided))
    ;   throw(undecided)
    ).

%% ---------------------------------------- The laptop -------------------------------------------------

% option(?Id, ?Value, -Formula): what can be chosen. Id and strings in Value are as in the page.
option("cpu", Value, cpu(laptop:laptop) = Cpu) :-
    configurator:part(processor, Cpu, _, _, _),
    atom_string(Cpu, Value).
option("graphics", Value, graphics(laptop:laptop) = Graphics) :-
    configurator:part(graphics, Graphics, _, _, _),
    graphics_name(Graphics, Value).
option("memory", Value, memory:int = Value) :- member(Value, [16, 32, 64]).
option("screen", Value, screen(laptop:laptop) = Screen) :-
    configurator:part(display, Screen, _, _, _),
    atom_string(Screen, Value).
option(Extra, true, Constant:bool) :-
    configurator:extra(Constant, _, _),
    atom_string(Constant, Extra).

graphics_name(integrated, "integrated").
graphics_name(discrete(Chip), Name) :- atom_string(Chip, Name).

% choice_formula(+Id, +Value, -Formula): the same, and the limits, which can be any number.
choice_formula(Id, Value, Formula) :-
    memberchk(Id-Wish, ["price"-price(Limit), "weight"-weight(Limit), "battery"-battery(Limit)]), !,
    (   number(Value), Value >= 0, Value =< 100000
    ->  Limit is float(Value)
    ;   throw(bad_input(null, Id, "This limit has to be a number."))
    ),
    configurator:wish(Wish, Formula).
choice_formula(Id, Value, Formula) :- option(Id, Value, Formula), !.
choice_formula(Id, _, _) :- throw(bad_input(null, Id, "There is no such choice.")).

% The choices come with the most important first. If they cannot all be granted, conflict has a minimal set of them that
% cannot, and give_up the ones to drop; laptop is then for the others. available tells, for each option, if it goes with
% the choices made for the other parts, leaving out give_up.
answer("laptop", Question, Answer) :-
    configurator:declare_sorts,
    in_time(( configurator:push_all(catalogue), configurator:push_all(rule) )),
    maplist(choice, Question.choices, Choices),
    pairs_values(Choices, Formulas),
    (   consistent(Formulas)
    ->  Conflict = [], GiveUp = [], Kept = Formulas
    ;   in_time(z3_explain(Formulas, Core)),
        in_time(z3_relax(Formulas, Kept)),
        chosen_ids(Choices, [F1]>>memberchk_eq(F1, Core), Conflict),
        chosen_ids(Choices, [F2]>>( \+ memberchk_eq(F2, Kept) ), GiveUp)
    ),
    findall(_{id: Id, value: Value, available: Available},
            ( option(Id, Value, F), option_available(Id, F, Choices, GiveUp, Available) ),
            Options),
    goal(Question.goal, Objectives),
    in_time(best_laptop(Kept, Objectives, Laptop)),
    in_time(configurator_count(Kept, Count)),
    laptop_source(Formulas, Kept, Question.goal-Objectives, Source),
    Answer = _{options: Options, conflict: Conflict, give_up: GiveUp, laptop: Laptop, count: Count, source: Source}.

choice(Choice, Id-Formula) :-
    Id = Choice.id,
    choice_formula(Id, Choice.value, Formula).

memberchk_eq(X, Ys) :- member(Y, Ys), X == Y, !.

chosen_ids(Choices, Condition, Ids) :- findall(Id, ( member(Id-F, Choices), call(Condition, F) ), Ids).

option_available(Id, Formula, Choices, GiveUp, Available) :-
    findall(F, ( member(Other-F, Choices), Other \== Id, \+ memberchk(Other, GiveUp) ), Others),
    (   consistent([Formula|Others])
    ->  Available = true
    ;   Available = false
    ).

consistent([]) :- !.
consistent(Formulas) :-
    conjunction(Formulas, F),
    decided_consistent(F).

% Not knowing is not the same as no.
decided_consistent(F) :-
    ( time_left -> z3_is_consistent(F, Answer) ; Answer = unknown ),
    (   Answer == unknown -> throw(undecided) ; Answer == yes ).

conjunction([F|Fs], All) :- foldl([G, F0, F0 and G]>>true, Fs, F, All).

goal("cheapest", [minimize(price), minimize(weight)]).
goal("lightest", [minimize(weight), minimize(price)]).
goal("battery",  [minimize(watts), minimize(price)]).
goal("equipped", [soft(Oled, 3), soft(memory:int = 64, 2), soft(Discrete, 2), soft(modem:bool, 1), minimize(price)]) :-
    configurator:wish(oled, Oled),
    configurator:wish(discrete, Discrete).

best_laptop(Formulas, Objectives, Laptop) :-
    findall(L, ( maplist(z3_push, Formulas), z3_optimize(Objectives, Model), laptop_dict(Model.constants, L) ), [Laptop]).

laptop_dict(Constants, _{cpu: Cpu, graphics: Graphics, memory: Memory, screen: Screen, extras: Extras,
                         price: Price, weight: Weight, watts: Watts, hours: Hours}) :-
    memberchk(laptop = laptop(Cpu, Graphics0, Memory, Screen), Constants),
    graphics_name(Graphics0, Graphics),
    maplist([Name, Value]>>( memberchk(Name = V, Constants), Value is float(V) ), [price, weight, watts], [Price, Weight, Watts]),
    Hours is 60 / Watts,
    findall(E, ( configurator:extra(E, _, _), memberchk(E = true, Constants) ), Extras).

% The number of different laptops, not counting extras.
configurator_count(Formulas, Count) :-
    findall(L, ( maplist(z3_push, Formulas), z3_push(laptop:laptop = L), z3_label([L]) ), Laptops),
    length(Laptops, Count).

%% ---------------------------------------- The policy -------------------------------------------------

answer("policies", _, _{first: First, fixed: Fixed}) :-
    policy_dicts(first, First),
    policy_dicts(fixed, Fixed).

% What should never happen is given like a rule. The answer has a request that the policy allows although it should not,
% the useless rules (by number, from 0), and, if the policy is not the original one, a request that only one of them allows.
% undecided has the rules that may be useless or not, because there was not enough time. The leak matters most, so it
% comes first. source is a program that looks for it.
answer("policy", Question, _{leak: Leak, useless: Useless, undecided: Undecided, more: More, less: Less,
                            source: Source}) :-
    access_policy:declare_sorts,
    policy_rules(Question.rules, "rule", Rules),
    policy_rules(Question.original, "original", Original),
    policy_rules([Question.never], "never", [Never]),
    access_policy:allowed(Rules, Allowed),
    access_policy:allowed(Original, Before),
    findall(Name, ( nth0(I, Question.rules, D), rule_name(D, I, Name) ), Names),
    pairs_keys_values(NamedRules, Names, Rules),
    policy_formulas(NamedRules, Never, Definitions, NeverAllowed),
    conjunction([NeverAllowed|Definitions], LeakF),
    once(question_time(All)),
    example_request(LeakF, Rules, All, Leak, Tidy),      % it matters most, so it can take all the time
    policy_source(NamedRules, Never, Leak.found, Tidy, Source),
    example_request(Allowed and not(Before), Rules, More),
    example_request(Before and not(Allowed), Original, Less),
    findall(I-Answer, useless_rule(Rules, Allowed, I, Answer), Answers),
    findall(I, member(I-yes, Answers), Useless),
    findall(I, member(I-unknown, Answers), Undecided).

% Is this request allowed? If not, which of its facts are enough to refuse it, and what could change?
answer("request", Question, Answer) :-
    access_policy:declare_sorts,
    policy_rules(Question.rules, "rule", Rules),
    request_facts(Question.request, Facts),
    findall(I-Effect, ( nth0(I, Rules, Rule), Rule = rule(_, Effect, _, _, _, _),
                        access_policy:applies(Rule, F), possible(F, Facts) ),
            Matching),
    pairs_keys(Matching, Ids),
    access_policy:allowed(Rules, Allowed),
    (   possible(Allowed, Facts)
    ->  Answer = _{allowed: true, rules: Ids}
    ;   possible(Allowed, [])
    ->  Facts = [Who, Path, IP, Action],
        enough([Path, IP, Action, Who], Allowed, [], Blame),       % try to do without the path first
        keep(Facts, Allowed, [], Kept),
        findall(Id, ( member(Id-_, Facts), \+ memberchk(Id-_, Kept) ), Changed),
        new_values(Allowed, Kept, Changed, Changes),
        pairs_keys(Blame, BlameIds),
        Answer = _{allowed: false, rules: Ids, blame: BlameIds, changes: Changes}
    ;   Answer = _{allowed: false, rules: Ids, blame: [], changes: []}         % the policy allows nothing at all
    ).

% z3_explain/2 and z3_relax/2 could find the facts to blame and to keep, as in ../access_policy.pl. But they push facts
% such as resource = "/public/a" one by one, and with Z3 5.3.3 to 5.4.2 that often hangs here. So this puts the values
% that are known in the formula instead, and tries the facts, which are only four, in turn.

% possible(+Formula, +Facts): some request with these Facts satisfies Formula.
possible(Formula, Facts) :-
    with_facts(Facts, Formula, F),
    decided_consistent(F).

% The address stays an equation, since a number alone would not be a bit-vector.
with_facts(Facts, Formula, New) :-
    (   memberchk("ip"-IP, Facts) -> true ; IP = true ),
    exclude([Id-_]>>(Id == "ip"), Facts, Others),
    put_values(Others, Formula, F),
    New = (IP and F).

put_values(Facts, Constant:Sort, Value) :- member(_-(Constant0:Sort0 = Value0), Facts), Constant0:Sort0 == Constant:Sort, !, Value = Value0.
put_values(Facts, Term, New) :- compound(Term), !, mapargs(put_values(Facts), Term, New).
put_values(_, Term, Term).

% enough(+Facts, +Allowed, +Needed0, -Needed): a minimal set of facts with which Allowed is impossible.
enough([], _, Needed, Needed).
enough([Fact|Facts], Allowed, Needed0, Needed) :-
    append(Needed0, Facts, Others),
    (   possible(Allowed, Others)
    ->  append(Needed0, [Fact], Needed1)
    ;   Needed1 = Needed0
    ),
    enough(Facts, Allowed, Needed1, Needed).

% keep(+Facts, +Allowed, +Kept0, -Kept): as many facts as possible, preferring the first ones, with which Allowed is possible.
keep([], _, Kept, Kept).
keep([Fact|Facts], Allowed, Kept0, Kept) :-
    append(Kept0, [Fact], Kept1),
    (   possible(Allowed, Kept1)
    ->  keep(Facts, Allowed, Kept1, Kept)
    ;   keep(Facts, Allowed, Kept0, Kept)
    ).

new_values(Allowed, Kept, Changed, Changes) :-
    with_facts(Kept, Allowed, Formula),
    example_request(Formula, [], Example),
    (   Example.found == true
    ->  findall(_{id: Id, value: Value}, ( member(Id, Changed), atom_string(Key, Id), Value = Example.request.get(Key) ), Changes)
    ;   Changes = []
    ).

% example_request(+Formula, +Rules, -Answer): a request that satisfies Formula, with the Rules that apply to it.
% It has a well-formed path if there is one, but found is false only if there is no request at all.
example_request(Formula, Rules, Answer) :- example_request(Formula, Rules, 3, Answer, _).

% Seconds is the limit for the search with any path. Tidy is true if the Answer is for a well-formed path.
example_request(Formula, Rules, Seconds, Answer, Tidy) :-
    access_policy:well_formed_path(Path),
    first_example(Path and Formula, Rules, 3, Answer0),
    (   Answer0.found == true
    ->  Answer = Answer0,
        Tidy = true
    ;   first_example(Formula, Rules, Seconds, Answer),
        Tidy = false
    ).

first_example(Formula, Rules, Seconds, Answer) :-
    findall(A, ( time_left(Seconds), z3_push(Formula, Status), example_answer(Status, Rules, A) ), Answers),
    (   Answers = [Answer] -> true ; Answer = _{found: unknown} ).

% Fails if Z3 cannot decide.
example_answer(l_false, _, _{found: false}).
example_answer(l_true, Rules, _{found: true, request: Dict, rules: Ids}) :-
    maplist(access_policy:applies, Rules, Applies),
    values_found([who:principal, action:action, resource:string, ip:bv(32)|Applies], [Who, Action, Path, N|Values]),
    access_policy:ip_number(IP, N),
    request_dict(request(Who, Action, Path, IP), Dict),
    findall(I, nth0(I, Values, true), Ids).

% values_found(+Terms, -Values): the Values of Terms in the model that the last z3_push/2 found, which had the status l_true.
% As z3_eval/3, but that checks the formulas again first, and with hard ones the second check can take too long.
values_found(Terms, Values) :-
    z3:get_global_handle(Solver),
    maplist(z3:z3_expand_term, Terms, Expanded),
    maplist(z3:typed_numerals, Expanded, Typed),
    maplist(z3:remove_compound_annotations, Typed, Plain),
    setup_call_cleanup(
        z3_swi_foreign:z3_get_model(Solver, Model),
        maplist([Term, Value]>>z3_swi_foreign:z3_model_eval(Solver, Model, Term, true, Value), Plain, Values),
        z3_swi_foreign:z3_free_model(Solver, Model)).

% useless_rule(+Rules, +Allowed, -I, -Answer): Answer is yes, no or unknown, for each rule.
useless_rule(Rules, Allowed, I, Answer) :-
    nth0(I, Rules, _, Rest),
    (   time_left
    ->  access_policy:allowed(Rest, AllowedByRest),
        z3_is_implied(Allowed <=> AllowedByRest, Answer)
    ;   Answer = unknown
    ).

request_dict(request(Who, Action, Path, IP), _{who: WhoDict, action: Action, path: Path, ip: IP}) :-
    who_dict(Who, WhoDict).

who_dict(anonymous, _{kind: anonymous}).
who_dict(employee(Department), _{kind: employee, department: Department}).
who_dict(service(Name), _{kind: service, name: Name}).

% The facts in order of importance for z3_relax/2: what changes is one of the last ones, if possible.
request_facts(R, [ "who"-(who:principal = Who), "path"-(resource:string = Path), "ip"-(ip:bv(32) = N), "action"-(action:action = Action) ]) :-
    request_who(R.who, Who),
    text(R.path, null, "path", Path),
    address(R.ip, null, "ip", N),
    one_of(R.action, [read, write, delete], null, "action", Action).

request_who(Who, employee(Department)) :- Who.kind == "employee", !,
    one_of(Who.department, [engineering, finance, contractor], null, "who", Department).
request_who(Who, service(Name)) :- Who.kind == "service", !,
    text(Who.name, null, "who", Name).
request_who(_, anonymous).

%% Rules as dicts, and back. Everything that the user can type is checked, and no term is read from it.

policy_dicts(Version, Dicts) :-
    access_policy:policy(Version, Rules),
    maplist(rule_dict, Rules, Dicts).

rule_dict(rule(Name, Effect, Who, Actions, Path, From), _{name: Name, effect: Effect, who: WhoDict, actions: Actions, path: Path, from: FromText}) :-
    rule_who_dict(Who, WhoDict),
    (   From = Net/Bits
    ->  format(string(FromText), "~s/~d", [Net, Bits])
    ;   FromText = "anywhere"
    ).

rule_who_dict(anyone, _{kind: anyone}).
rule_who_dict(employees(Departments), _{kind: employees, departments: Departments}).
rule_who_dict(services(Pattern), _{kind: services, pattern: Pattern}).

policy_rules(Dicts, What, Rules) :-
    length(Dicts, N),
    (   N > 20
    ->  throw(bad_input(null, What, "A policy here can have at most 20 rules."))
    ;   true
    ),
    findall(Rule, ( nth0(I, Dicts, D), dict_rule(D, What, I, Rule) ), Rules).

dict_rule(D, What, I, rule(I, Effect, Who, Actions, Path, From)) :-
    (   What == "rule" -> Where = I ; Where = What ),
    one_of(D.effect, [allow, deny], Where, "effect", Effect),
    dict_who(D.who, Where, Who),
    maplist([A, Action]>>one_of(A, [read, write, delete], Where, "actions", Action), D.actions, Actions),
    pattern(D.path, Where, "path", Path),
    network(D.from, Where, From).

dict_who(Who, Where, employees(Departments)) :- Who.kind == "employees", !,
    maplist([D, Department]>>one_of(D, [engineering, finance, contractor], Where, "who", Department), Who.departments, Departments).
dict_who(Who, Where, services(Pattern)) :- Who.kind == "services", !,
    pattern(Who.pattern, Where, "who", Pattern).
dict_who(_, _, anyone).

% The name of a rule in formulas: rule_ and its name in the page, if that is a simple one, or its number.
rule_name(Dict, I, Name) :-
    (   Text = Dict.get(name),
        string(Text),
        string_length(Text, L), L >= 1, L =< 30,
        split_string(Text, " ", "", Words),
        forall(( member(W, Words), string_code(_, W, C) ), ( between(0'a, 0'z, C) ; between(0'0, 0'9, C) ))
    ->  atomic_list_concat([rule|Words], '_', Name)
    ;   atom_concat(rule_number_, I, Name)
    ).

one_of(Text, Atoms, Where, Field, Atom) :-
    (   member(Atom, Atoms), atom_string(Atom, Text)
    ->  true
    ;   throw(bad_input(Where, Field, "This is not one of the values it can have."))
    ).

text(Text, Where, Field, Text) :-
    (   string(Text), string_length(Text, L), L =< 200
    ->  true
    ;   throw(bad_input(Where, Field, "This text is too long."))
    ).

pattern(Text, Where, Field, Text) :-
    text(Text, Where, Field, _),
    catch(z3_regex(Text, _), error(Error, _),
          ( (   Error = syntax_error(Id), z3_regex:regex_message(Id, Problem)
            ->  true
            ;   Problem = "it is not a regular expression"
            ),
            format(string(Message), "This pattern has an error: ~w.", [Problem]),
            throw(bad_input(Where, Field, Message)) )).

% A block such as 10.0.0.0/8, one address, or anywhere.
network(Text0, Where, From) :-
    text(Text0, Where, "from", _),
    normalize_space(string(Text), Text0),
    (   memberchk(Text, ["", "anywhere"])
    ->  From = anywhere
    ;   split_string(Text, "/", "", [Net|Bits0]),
        address(Net, Where, "from", _),
        (   Bits0 == []
        ->  Bits = 32
        ;   Bits0 = [BitsText], decimal(BitsText, Bits), Bits =< 32
        ->  true
        ;   throw(bad_input(Where, "from", "After the slash, give a number from 0 to 32."))
        ),
        (   Bits =:= 0 -> From = anywhere ; From = Net/Bits )
    ).

address(Text, Where, Field, N) :-
    (   string(Text),
        split_string(Text, ".", "", Parts),
        length(Parts, 4),
        forall(member(P, Parts), ( decimal(P, B), B =< 255 ))
    ->  access_policy:ip_number(Text, N)
    ;   throw(bad_input(Where, Field, "Write an address as four numbers up to 255, such as 10.1.0.0."))
    ).

decimal(Text, N) :-
    string_length(Text, L), L >= 1, L =< 3,
    forall(sub_string(Text, _, 1, _, C), char_type(C, digit(_))),
    number_string(N, Text).

%% ---------------------------------------- The puzzle -------------------------------------------------

answer("clues", _, _{clues: Texts}) :- findall(T, clue_text(T), Texts).

% The clues of einstein:clues/1 in words, in the same order.
clue_text("The Brit lives in the red house.").
clue_text("The Swede keeps dogs.").
clue_text("The Dane drinks tea.").
clue_text("The green house is just to the left of the white house.").
clue_text("Whoever smokes Pall Mall keeps birds.").
clue_text("Whoever lives in the yellow house smokes Dunhill.").
clue_text("Whoever lives in the green house drinks coffee.").
clue_text("Milk is drunk in the middle house.").
clue_text("The Norwegian lives in the first house.").
clue_text("Whoever smokes Blends lives next to the one with cats.").
clue_text("Whoever keeps horses lives next to the one who smokes Dunhill.").
clue_text("Whoever smokes BlueMaster drinks beer.").
clue_text("The German smokes Prince.").
clue_text("The Norwegian lives next to the blue house.").
clue_text("Whoever smokes Blends lives next to the one who drinks water.").

% The clues are numbers, from 0. houses has the values that each house has in some solution, by sort, fish the people who
% keep the fish in some solution, count the number of solutions, and implied the other clues that follow from these.
answer("puzzle", Question, _{count: Count, houses: Houses, fish: Fish, implied: Implied, source: Source}) :-
    einstein:clues(All),
    findall(I, ( nth0(I, All, _), memberchk(I, Question.clues) ), Numbers),
    maplist([I, Clue]>>nth0(I, All, Clue), Numbers, Clues),
    count_solutions(Clues, Count),
    findall(I, ( nth0(I, All, Clue), \+ memberchk(I, Numbers), count_solutions([Clue|Clues], Count) ), Implied),
    einstein:declare_sorts,
    einstein:rules(Rules),
    append(Rules, Clues, Abbreviated),
    maplist(einstein:expand, Abbreviated, Formulas),
    in_time(maplist(z3_push, Formulas)),
    findall(Place, place(Place), Places),
    possible_places(Places, Possible),
    findall(House, ( between(1, 5, H), house_dict(H, Possible, House) ), Houses),
    einstein:people(People),
    include([Person]>>memberchk(place(fish, Person, _, _), Possible), People, Fish),
    puzzle_source(Numbers, Source).

house_dict(H, Possible, House) :-
    findall(Sort-Values,
            ( member(Sort, [color, person, drink, smoke, pet]),
              findall(V, member(place(Sort, V, _, H), Possible), Values) ),
            Pairs),
    dict_pairs(House, _, Pairs).

% place(-Place): Place is place(Sort, Value, Term, Result), something that can be true in a solution: Term = Result.
place(place(person, Person, house(Person), H)) :-
    einstein:people(People), member(Person, People), between(1, 5, H).
place(place(Sort, Value, house(Owner), H)) :-
    einstein:attribute(Sort, Function, Values), member(Value, Values), Owner =.. [Function, Value], between(1, 5, H).
place(place(fish, Person, keeper(fish), Person)) :-
    einstein:people(People), member(Person, People).

% possible_places(+Places, -Possible): those that are true in some solution. Each solution settles many of them, and in the
% end there is a proof that the rest are impossible, so this takes far fewer checks than there are Places.
possible_places(Places, Possible) :-
    findall(F, ( member(place(_, _, Term, Result), Places), F = (Term = Result) ), Formulas),
    foldl([F, F0, F0 or F]>>true, Formulas, false, Any),
    findall(Status-True, ( time_left -> z3_push(Any, Status), true_places(Status, Places, True) ; Status = l_undef ), Answers),
    (   Answers = [l_true-True]
    ->  exclude([P]>>memberchk(P, True), Places, Rest),
        possible_places(Rest, Possible0),
        append(True, Possible0, Possible)
    ;   Answers = [l_false-_]
    ->  Possible = []
    ;   throw(undecided)
    ).

true_places(l_true, Places, True) :- !,
    findall(Term, member(place(_, _, Term, _), Places), Terms),
    time_left,
    z3_eval(Terms, true, Results),
    findall(P, ( nth1(I, Places, P), P = place(_, _, _, Result), nth1(I, Results, Result) ), True).
true_places(_, _, []).

%% ---------------------------------------- Tests ------------------------------------------------------

:- begin_tests(web_worker).

:- use_module(library(process)).
:- use_module('../../z3_swi_foreign', [z3_eval_smtlib2/2]).

laptop(Goal, Choices, Answer) :-
    findall(_{id: Id, value: V}, member(Id-V, Choices), Cs),
    reply(_{op: "laptop", goal: Goal, choices: Cs}, Answer).

available(Answer, Id, Value) :- member(O, Answer.options), O.id == Id, O.value == Value, !, O.available == true.

test(no_choices) :-
    laptop("cheapest", [], A),
    assertion(A.count == 40),
    assertion(A.laptop.price =:= 630.0),
    assertion(\+ available(A, "graphics", "titan")),
    assertion(available(A, "graphics", "large")).

test(options_depend_on_choices) :-
    laptop("cheapest", ["cpu"-"basic"], A),
    assertion(\+ available(A, "memory", 64)),
    assertion(\+ available(A, "graphics", "small")),
    assertion(available(A, "cpu", "fast")),              % the choice of the same part does not count
    assertion(available(A, "second_disk", true)).

test(conflict) :-
    laptop("cheapest", ["graphics"-"large", "battery"-4, "screen"-"oled"], A),
    assertion(A.conflict == ["graphics", "battery"]),
    assertion(A.give_up == ["battery"]),
    assertion(A.laptop.graphics == "large"),
    assertion(available(A, "screen", "standard")),       % options go with the choices that are left
    assertion(\+ available(A, "cpu", "basic")).

test(goals, [forall(member(Goal-Key-Value, ["lightest"-weight-1.1, "battery"-hours-5.0, "cheapest"-price-630.0]))]) :-
    laptop(Goal, [], A),
    get_dict(Key, A.laptop, V),
    assertion(abs(V - Value) < 1.0e-9).

test(limits_are_exact) :-                                % 1.1 + 0.05, which floating point would not add up exactly
    laptop("equipped", ["weight"-1.15, "modem"-true], A),
    assertion(A.conflict == []),
    assertion(A.laptop.extras == [modem]).

test(bad_choice) :-
    laptop("cheapest", ["cpu"-"abacus"], A),
    assertion(A.field == "cpu").

never(_{effect: "deny", who: _{kind: "employees", departments: ["engineering", "contractor"]}, actions: ["read"],
        path: "/projects/payroll/.*", from: "anywhere"}).

% The policies as the page sends them back.
policy_json(Version, Rules) :-
    reply(_{op: "policies"}, A),
    with_output_to(string(S), json_write_dict(current_output, A)),
    atom_json_dict(S, D, [value_string_as_atom(false)]),
    get_dict(Version, D, Rules).

test(policy_leak) :-
    policy_json(first, First), never(Never),
    reply(_{op: "policy", rules: First, original: First, never: Never}, A),
    assertion(A.leak.found == true),
    assertion(A.leak.request.who.department == contractor),
    assertion(A.leak.rules == [3]),
    assertion(A.useless == [2]),
    assertion(A.undecided == []),
    assertion(A.more.found == false),
    assertion(A.less.found == false).

test(policy_fixed) :-
    policy_json(first, First), policy_json(fixed, Fixed), never(Never),
    reply(_{op: "policy", rules: Fixed, original: First, never: Never}, A),
    assertion(A.leak.found == false),
    assertion(A.more.found == false),
    assertion(A.less.found == true).

test(leak_with_unusual_path) :-                         % not a well-formed path, but still a leak
    never(Never0),
    Never = Never0.put(path, ".*"),
    Rule = Never.put(_{effect: "allow", path: "/Public/[A-Z]+"}),
    reply(_{op: "policy", rules: [Rule], original: [], never: Never}, A),
    assertion(A.leak.found == true),
    assertion(sub_string(A.leak.request.path, 0, _, _, "/Public/")).

test(empty_policy) :-
    never(Never),
    reply(_{op: "policy", rules: [], original: [], never: Never}, A),
    assertion(A.leak.found == false).

% As many rules as there can be, with patterns that take Z3 long: not all can be checked, but there is an answer.
test(slow_policy) :-
    policy_json(first, First), never(Never0),
    Never = Never0.put(who, _{kind: "services", pattern: ".*"}),
    findall(Rule,
            ( between(1, 20, I),
              format(string(Path), "/projects/[a-z0-9]+/(x~d|[a-z]*)/.*~d", [I, I]),
              Rule = _{effect: "allow", who: _{kind: "services", pattern: "backup-[0-9]+"}, actions: ["read"],
                       path: Path, from: "10.0.0.0/8"} ),
            Rules),
    reply(_{op: "policy", rules: Rules, original: First, never: Never}, A),
    assertion(A.ms < 10000),                              % time_limit/1 in ../web.pl
    (   A.leak.found == true
    ->  assertion(A.leak.rules \== [])
    ;   assertion(A.leak.found == unknown)                % on a slow computer; there is a leak, so never false
    ).

% There is not much time left for the source here, and it has as many formulas as there are rules.
test(slow_source) :-
    policy_json(first, First), never(Never0),
    Never = Never0.put(_{who: _{kind: "anyone"}, path: ".*"}),
    findall(Rule,
            ( between(1, 20, I),
              format(string(Path), "/projects/([a-z0-9]+/)*(x~d|[a-z]*)*/.*1(a|b|ab)*c", [I]),
              Rule = _{effect: "allow", who: _{kind: "anyone"}, actions: ["read"], path: Path, from: "10.0.0.0/8"} ),
            Rules),
    reply(_{op: "policy", rules: Rules, original: First, never: Never}, A),
    assertion(A.ms < 9000),
    assertion(A.leak.found \== false),
    assertion(sub_string(A.source.smtlib, _, _, _, "rule_number_19")).

% in_time/1 stops before the deadline, whatever the goal does.
test(in_time, [setup(asserta(web_worker:question_time(1), Ref)), cleanup(erase(Ref))]) :-
    fresh_solver,
    get_time(T0),
    catch(in_time(( repeat, sleep(0.01), fail )), Error, true),
    get_time(T1),
    assertion(Error == undecided),
    assertion(T1 - T0 < 1).

% When there is no time left, that is not the same as no.
test(no_time, [setup(asserta(web_worker:question_time(0), Ref)), cleanup(erase(Ref))]) :-
    policy_json(first, First), never(Never),
    reply(_{op: "policy", rules: First, original: First, never: Never}, A),
    assertion(A.leak.found == unknown),
    assertion(A.more.found == unknown),
    assertion(A.useless == []),
    length(First, N), length(A.undecided, N1),
    assertion(N1 == N),
    reply(_{op: "request", rules: First, request: _{who: _{kind: "anonymous"}, action: "read", path: "/x", ip: "10.0.0.1"}}, B),
    assertion(sub_string(B.error, _, _, _, "in time")),
    laptop("cheapest", [], C),
    assertion(sub_string(C.error, _, _, _, "in time")).

% A question does not depend on the timeout that the one before it left.
test(timeout_of_last_question) :-
    z3_set_timeout(1),
    laptop("cheapest", [], A),
    assertion(A.count == 40).

request(Who, Action, Path, IP, Answer) :-
    policy_json(fixed, Fixed),
    reply(_{op: "request", rules: Fixed, request: _{who: Who, action: Action, path: Path, ip: IP}}, Answer).

test(request_allowed) :-
    request(_{kind: "service", name: "backup-7"}, "read", "/projects/payroll/may", "10.1.2.3", A),
    assertion(A.allowed == true),
    assertion(A.rules == [5]).

test(request_refused) :-
    request(_{kind: "employee", department: "contractor"}, "write", "/projects/apollo/docs/plan.txt", "203.0.113.9", A),
    assertion(A.allowed == false),
    assertion(msort(A.blame, ["action", "who"])),
    assertion(A.changes = [_{id: "action", value: read}]).

test(known_path_does_not_hang) :-                        % it did, with Z3 5.4.2 and a push for each fact
    request(_{kind: "employee", department: "finance"}, "delete", "/projects/lab/x", "10.2.0.1", A),
    assertion(A.allowed == false),
    assertion(A.changes = [_{id: "action", value: _}]).

test(request_denied_by_rule) :-
    request(_{kind: "employee", department: "contractor"}, "read", "/projects/payroll/docs/may", "203.0.113.9", A),
    assertion(A.allowed == false),
    assertion(A.rules == [3, 6]).

test(bad_rule, [forall(member(Key-Value-Field, [path-"/a(b"-"path", from-"10.0.0"-"from", from-"10.0.0.0/33"-"from",
                                                from-"300.0.0.1"-"from", effect-"maybe"-"effect"]))]) :-
    never(Never),
    put_dict(Key, Never, Value, Bad),
    reply(_{op: "policy", rules: [Never, Bad], original: [], never: Never}, A),
    assertion(A.rule == 1),
    assertion(\+ sub_string(A.error, _, _, _, "_")),     % a message, not the name of an error
    assertion(A.field == Field).

puzzle(Clues, Answer) :- reply(_{op: "puzzle", clues: Clues}, Answer).

test(clues_in_words, N == N1) :-
    reply(_{op: "clues"}, A),
    length(A.clues, N),
    einstein:clues(Clues),
    length(Clues, N1).

test(puzzle_without_clues) :-
    puzzle([], A),
    assertion(A.count =:= 120 ** 5),
    forall(( member(H, A.houses), member(Sort, [color, person, drink, smoke, pet]) ),
           ( get_dict(Sort, H, Values), assertion(length(Values, 5)) )),
    assertion(length(A.fish, 5)),
    assertion(A.implied == []).

test(puzzle_solved) :-
    numlist(0, 13, Clues),
    puzzle(Clues, A),
    assertion(A.count == 1),
    assertion(A.fish == [german]),
    assertion(A.implied == [14]),                        % the last clue is not needed
    A.houses = [First|_],
    assertion(First = _{color: [yellow], person: [norwegian], drink: [water], smoke: [dunhill], pet: [cats]}).

test(puzzle_one_clue) :-                                 % the first house is not the white one, nor the last one the green one
    puzzle([3], A),
    A.houses = [First, _, _, _, Last],
    assertion(\+ memberchk(white, First.color)),
    assertion(\+ memberchk(green, Last.color)),
    assertion(length(First.color, 4)).

% The count is made in Prolog, so compare it with the solutions that Z3 finds.
test(count_solutions, [forall(member(Without, [[], [1], [12, 13], [2, 4, 14], [9, 10]]))]) :-
    findall(I, ( between(0, 14, I), \+ memberchk(I, Without) ), Numbers),
    puzzle(Numbers, A),
    fresh_solver,
    einstein:clues(All),
    findall(C, ( member(I, Numbers), nth0(I, All, C) ), Clues),
    findall(Vars, all_solutions(Clues, Vars), Solutions),
    length(Solutions, N),
    assertion(A.count == N).

all_solutions(Clues, Vars) :-
    einstein:declare_sorts,
    einstein:rules(Rules),
    append(Rules, Clues, Abbreviated),
    maplist(einstein:expand, Abbreviated, Formulas),
    maplist(z3_push, Formulas),
    findall(Term, place(place(_, _, Term, 1)), Terms),   % the house of each value
    length(Terms, 25),
    maplist([Term, V]>>z3_push(V:int = Term), Terms, Vars),
    z3_label(Vars).

% The programs in the answers give the same results as the answers.

run_program(Program, Output) :-
    module_property(web_program, file(File)),
    file_directory_name(File, Web),
    absolute_file_name('../..', Root, [relative_to(Web), file_type(directory)]),
    current_prolog_flag(executable, Swipl),
    setup_call_cleanup(
        ( tmp_file_stream(Path, Stream, [extension(pl), encoding(utf8)]), write(Stream, Program), close(Stream) ),
        setup_call_cleanup(
            process_create(Swipl, ['-q', Path], [cwd(Root), stdin(null), stdout(pipe(Out)), stderr(null), process(Pid)]),
            read_string(Out, _, Output),
            ( close(Out), process_wait(Pid, _) )),
        delete_file(Path)).

contains(Text, Part) :- sub_string(Text, _, _, _, Part), !.

test(program_policy, [forall(member(Version-Output-Sat, [first-"It can happen: employee(contractor) can read \"/projects/payroll/"-"sat",
                                                         fixed-"It cannot happen"-"unsat"]))]) :-
    policy_json(Version, Rules), never(Never),
    reply(_{op: "policy", rules: Rules, original: Rules, never: Never}, A),
    run_program(A.source.prolog, Printed),
    assertion(contains(Printed, Output)),
    z3_eval_smtlib2(A.source.smtlib, Result),
    assertion(sub_string(Result, 0, _, _, Sat)).

test(program_laptop, [forall(member(Goal-Choices, ["cheapest"-[], "lightest"-["screen"-"oled"], "battery"-["memory"-64],
                                                   "equipped"-["price"-1200],
                                                   "cheapest"-["battery"-4, "graphics"-"large"]]))]) :-
    laptop(Goal, Choices, A),
    assertion(\+ contains(A.source.prolog, "and(")),     % operators are between their arguments
    run_program(A.source.prolog, Printed),
    Dollars is integer(A.laptop.price),
    format(string(Price), "price = ~d\n", [Dollars]),
    assertion(contains(Printed, Price)),
    z3_eval_smtlib2(A.source.smtlib, Result),
    assertion(sub_string(Result, 0, _, _, "sat")),
    format(string(SmtPrice), "~w)", [A.laptop.price]),
    assertion(contains(Result, SmtPrice)).

test(program_puzzle, [forall(member(Clues-Output, [[]-"There are other solutions", [0, 3, 9]-"There are other solutions",
                                                    [0,1,2,3,4,5,6,7,8,9,10,11,12,13]-"This is the only solution"]))]) :-
    puzzle(Clues, A),
    run_program(A.source.prolog, Printed),
    assertion(contains(Printed, "house 5: ")),
    assertion(contains(Printed, Output)),
    z3_eval_smtlib2(A.source.smtlib, Result),
    assertion(sub_string(Result, 0, _, _, "sat")).

test(rule_names, Names == [rule_new_1, rule_number_1, rule_number_2]) :-
    findall(N, ( nth0(I, [_{name: "new 1"}, _{name: "x) :- halt."}, _{}], D), rule_name(D, I, N) ), Names).

:- end_tests(web_worker).
