#!/usr/bin/env -S swipl -q
%%% -*- Mode: Prolog; Module: configurator; -*-

%% A product configurator, as on the web site of a computer maker: a laptop has parts to choose, a catalogue with
%% prices, weights and power, and rules about which parts go together. Some questions are the customer's (the
%% cheapest laptop that will do, the best one for the money, why a wish list is impossible, what to give up), and
%% some the maker's (how many laptops are there, is there an option that nobody can choose?).
%%
%% This example combines several features:
%%
%%     laptop:laptop               a datatype, a record whose fields are the parts; graphics is another datatype
%%     cpu(laptop), screen(laptop) enumerations
%%     part_price(P):real          uninterpreted functions, given by the catalogue
%%     price:real, weight:real     sums over the parts
%%     modem:bool, ...             extras, for two slots (atmost)
%%
%% and z3_optimize/2 with soft constraints, z3_explain/2, z3_relax/2, z3_label/1 and z3_is_implied/2.
%%
%% Run it as a script, to print each question and answer:
%%     ./examples/configurator.pl
%% or load it and run one example, or the tests:
%%     ?- use_module(examples/configurator).
%%     ?- example(cheapest).
%%     ?- run_tests(configurator).

:- module(configurator, [
              example/1,          % example(?Name): runs the example called Name, printing it
              example/2           % example(?Name, -Answer): Answer is the example's result
          ]).

:- use_module('../z3').

:- prolog_load_context(source, This),
   (   current_prolog_flag(associated_file, This)
   ->  initialization(main, main)
   ;   true
   ).

% Each example starts from a fresh solver, with the sorts declared, and the catalogue and the rules pushed.
example(Name, Answer) :-
    question(Name, _),
    z3_reset,
    declare_sorts,
    push_all(catalogue),
    push_all(rule),
    answer(Name, Answer).

example(Name) :-
    question(Name, Question),
    example(Name, Answer),
    format("~w~n  ~W~n~n", [Question, Answer, [module(configurator), quoted(true)]]).

main :- forall(question(Name, _), example(Name)).

%% ---------------------------------------- The product ------------------------------------------------

declare_sorts :-
    z3_declare_enum(processor, [basic, fast, workstation]),
    z3_declare_enum(chip, [small, large, titan]),
    z3_declare_enum(display, [standard, oled]),
    z3_declare_datatype(graphics, [integrated, discrete(chip:chip)]),
    z3_declare_datatype(laptop, [laptop(cpu:processor, graphics:graphics, memory:int, screen:display)]).

% part(Sort, Part, Price, Weight in kg, Power in watts)
part(processor, basic,           250.0, 0.0,  8.0).
part(processor, fast,            400.0, 0.0, 12.0).
part(processor, workstation,     700.0, 0.1, 25.0).
part(graphics,  integrated,        0.0, 0.0,  0.0).
part(graphics,  discrete(small), 300.0, 0.2, 15.0).
part(graphics,  discrete(large), 600.0, 0.4, 30.0).
part(graphics,  discrete(titan), 900.0, 0.6, 50.0).
part(display,   standard,        100.0, 0.0,  4.0).
part(display,   oled,            250.0, 0.0,  7.0).

% extra(Constant, Price, Weight). Extras go in slots; they use little power.
extra(modem,         120.0, 0.05).
extra(card_reader,    30.0, 0.05).
extra(second_disk,   150.0, 0.1).

% The catalogue as formulas about functions, one function for each sort of part and each property.
catalogue(F) :-
    part(Sort, Part, Price, Weight, Watts),
    member(Property-Value, [price-Price, weight-Weight, watts-Watts]),
    property(Sort, Property, Part:Sort, Term),
    F = (Term = Value).

% property(+Sort, +Property, +Part, -Term): for example, processor_price(Part):real
property(Sort, Property, Part, Term:real) :-
    atomic_list_concat([Sort, '_', Property], Function),
    Term =.. [Function, Part].

% The rules that every laptop follows.
rule(memory:int = memory(laptop:laptop)).
rule(memory = 16 or memory = 32 or memory = 64).
rule(price:real = 200.0 + Parts + 5.0 * int2real(memory) + Extras) :- parts(price, Parts), extras(Extras, _).
rule(weight:real = 1.1 + Parts + Extras) :- parts(weight, Parts), extras(_, Extras).
rule(watts:real = Parts) :- parts(watts, Parts).
rule(watts =< 65.0).                                                         % the most that the case can cool
rule(implies(memory = 64, cpu(laptop:laptop) <> basic)).
rule(implies(is_discrete(graphics(laptop:laptop)), cpu(laptop) <> basic)).
rule(implies(chip(graphics(laptop:laptop)) = titan and is_discrete(graphics(laptop)), cpu(laptop) = workstation)).
rule(atmost(modem:bool, card_reader:bool, second_disk:bool, 2)).             % there are two slots
rule(implies(is_discrete(graphics(laptop:laptop)), not(second_disk:bool))).  % which needs the same space

% The sum of a property over the parts of the laptop.
parts(Property, P1 + P2 + P3) :-
    property(processor, Property, cpu(laptop:laptop), P1),
    property(graphics, Property, graphics(laptop:laptop), P2),
    property(display, Property, screen(laptop:laptop), P3).

% The price and the weight of the extras chosen.
extras(Price, Weight) :-
    findall(ite(E:bool, P, 0.0), extra(E, P, _), Ps),
    findall(ite(E:bool, W, 0.0), extra(E, _, W), Ws),
    foldl([X, S, S + X]>>true, Ps, 0.0, Price),
    foldl([X, S, S + X]>>true, Ws, 0.0, Weight).

% Pushes every formula that catalogue/1 or rule/1 gives.
push_all(Kind) :-
    findall(F, call(Kind, F), Fs),
    maplist(z3_push, Fs).

% wish(Name, Formula): what customers ask for. The battery has 60 watt-hours, so it lasts 60 / watts hours; as the
% number of hours is known, a product says the same without dividing by an unknown, which is harder for Z3.
wish(price(Max),       price:real =< Max).
wish(weight(Max),      weight:real =< Max).
wish(battery(Hours),   Hours * watts:real =< 60.0).
wish(memory(Min),      memory:int >= Min).
wish(oled,             screen(laptop:laptop) = oled).
wish(gaming,           graphics(laptop:laptop) = discrete(large)).
wish(discrete,         is_discrete(graphics(laptop:laptop))).
wish(modem,            modem:bool).

%% ---------------------------------------- Questions --------------------------------------------------

question(cheapest,
         "What is the cheapest laptop with discrete graphics and at least 32 GB?").
question(best_for_1200,
         "With 1200 to spend: OLED matters most (3), then 64 GB (2), a modem and under 1.2 kg (1 each). What to buy?").
question(why_impossible,
         "Why is there no laptop with large graphics, 32 GB, OLED, 4 hours of battery, under 1.6 kg, for 1500?").
question(what_to_give_up,
         "With those wishes in that order of importance, which ones have to go, and what is left to buy?").
question(battery_means_integrated,
         "Does a battery life of 1.5 hours rule out discrete graphics? And one of 3 hours?").
question(how_many,
         "How many different laptops are there, not counting extras? And for at most 900?").
question(dead_options,
         "Is there a part in the catalogue that no laptop can have?").

answer(cheapest, Laptop) :-
    push_wishes([discrete, memory(32)]),
    z3_optimize([minimize(price)], Model),
    bought(Model, Laptop).

% Soft constraints with weights: Z3 minimizes the total weight of those that do not hold. Then, among the best, the
% lowest price.
answer(best_for_1200, Laptop) :-
    push_wishes([price(1200.0)]),
    findall(soft(F, W), ( member(Wish-W, [oled-3, memory(64)-2, modem-1, weight(1.2)-1]), wish(Wish, F) ), Soft),
    append(Soft, [minimize(price)], Objectives),
    z3_optimize(Objectives, Model),
    bought(Model, Laptop).

% A minimal set of wishes that cannot all be granted.
answer(why_impossible, Conflict) :-
    wish_list(Wishes, Formulas),
    z3_explain(Formulas, Core),
    named(Core, Formulas, Wishes, Conflict).

% As many wishes as possible, the first ones preferred, and the cheapest laptop that grants them.
answer(what_to_give_up, [give_up-Dropped, buy-Laptop]) :-
    wish_list(Wishes, Formulas),
    z3_relax(Formulas, Kept),
    named(Kept, Formulas, Wishes, KeptWishes),
    subtract(Wishes, KeptWishes, Dropped),
    maplist(z3_push, Kept),
    z3_optimize([minimize(price)], Model),
    bought(Model, Laptop).

answer(battery_means_integrated, Answers) :-
    findall(hours(Hours)-Answer,
            ( member(Hours, [1.5, 3.0]),
              wish(battery(Hours), Battery),
              wish(discrete, Discrete),
              z3_is_implied(implies(Battery, not(Discrete)), Answer) ),
            Answers).

% z3_label/1 binds a Prolog variable to each value of the record in turn.
answer(how_many, [all-All, up_to_900-Cheap]) :-
    count_laptops([], All),
    count_laptops([price(900.0)], Cheap).

answer(dead_options, Dead) :-
    findall(Part,
            ( part(Sort, Part, _, _, _),
              part_of(Sort, Place),
              z3_is_consistent(Place = Part, no) ),
            Dead).

part_of(processor, cpu(laptop:laptop)).
part_of(graphics,  graphics(laptop:laptop)).
part_of(display,   screen(laptop:laptop)).

push_wishes(Wishes) :-
    maplist(wish, Wishes, Formulas),
    maplist(z3_push, Formulas).

wish_list(Wishes, Formulas) :-
    Wishes = [gaming, memory(32), oled, battery(4.0), weight(1.6), price(1500.0)],
    maplist(wish, Wishes, Formulas).

% named(+Some, +Formulas, +Wishes, -Names): Names is the Wishes whose Formulas are in Some.
named(Some, Formulas, Wishes, Names) :-
    findall(Wish, ( nth1(I, Formulas, F), memberchk(F, Some), nth1(I, Wishes, Wish) ), Names).

count_laptops(Wishes, Count) :-
    findall(L, ( push_wishes(Wishes), z3_push(laptop:laptop = L), z3_label([L]) ), Laptops),
    length(Laptops, Count).

% The laptop of an optimal model, with its price and extras.
bought(Model, buy(Laptop, Extras, Price)) :-
    memberchk(laptop = Laptop, Model.constants),
    memberchk(price = Price, Model.constants),
    findall(E, ( extra(E, _, _), memberchk(E = true, Model.constants) ), Extras).

%% ---------------------------------------- Tests ------------------------------------------------------

:- begin_tests(configurator).

% The laptops without extras, found by trying all the combinations in Prolog, to check Z3's answers.
prolog_laptop(laptop(Cpu, Graphics, Memory, Screen), Price, Watts) :-
    part(processor, Cpu, P1, _, W1),
    part(graphics, Graphics, P2, _, W2),
    member(Memory, [16, 32, 64]),
    part(display, Screen, P3, _, W3),
    \+ ( Memory == 64, Cpu == basic ),
    \+ ( Graphics = discrete(_), Cpu == basic ),
    \+ ( Graphics == discrete(titan), Cpu \== workstation ),
    Price is 200 + P1 + P2 + P3 + 5 * Memory,
    Watts is W1 + W2 + W3,
    Watts =< 65.

test(cheapest) :-
    example(cheapest, buy(Laptop, Extras, Price)),
    findall(P-L, ( prolog_laptop(L, P, _), L = laptop(_, discrete(_), M, _), M >= 32 ), All),
    keysort(All, [Best-_|_]),
    assertion(Price =:= Best),
    assertion(memberchk(_-Laptop, All)),
    assertion(Extras == []).

% OLED and 64 GB fit the budget, but not with a modem.
test(best_for_1200) :-
    example(best_for_1200, buy(Laptop, Extras, Price)),
    assertion(Laptop == laptop(fast, integrated, 64, oled)),
    assertion(Extras == []),
    assertion(Price =:= 1170).

test(why_impossible) :-
    example(why_impossible, Conflict),
    assertion(Conflict == [gaming, battery(4.0)]).

test(what_to_give_up) :-
    example(what_to_give_up, [give_up-Dropped, buy-buy(Laptop, _, Price)]),
    assertion(Dropped == [battery(4.0), price(1500.0)]),
    assertion(Laptop == laptop(fast, discrete(large), 32, oled)),
    assertion(prolog_laptop(Laptop, 1610.0, _)),
    assertion(Price =:= 1610).

test(battery_means_integrated) :-
    example(battery_means_integrated, Answers),
    assertion(Answers == [hours(1.5)-no, hours(3.0)-yes]),
    assertion(( prolog_laptop(laptop(_, discrete(_), _, _), _, W1), 1.5 * W1 =< 60 )),
    assertion(\+ ( prolog_laptop(laptop(_, discrete(_), _, _), _, W2), 3 * W2 =< 60 )).

test(how_many) :-
    example(how_many, [all-All, up_to_900-Cheap]),
    aggregate_all(count, prolog_laptop(_, _, _), All1),
    aggregate_all(count, ( prolog_laptop(_, P, _), P =< 900 ), Cheap1),
    assertion(All == All1),
    assertion(Cheap == Cheap1).

test(dead_options) :-
    example(dead_options, Dead),
    assertion(Dead == [discrete(titan)]),
    assertion(\+ prolog_laptop(laptop(_, discrete(titan), _, _), _, _)).

:- end_tests(configurator).
