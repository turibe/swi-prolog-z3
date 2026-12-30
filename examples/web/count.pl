%%% -*- Mode: Prolog; Module: web_count; -*-

%% The number of solutions of the puzzle in ../einstein.pl with only some of its clues, for its web page. Z3 finds
%% solutions, but does not count them, and with few clues there are thousands of millions. So this counts in Prolog.
%%
%% The five colors are in the five houses in one of 120 orders, and so are the people, the drinks, the smokes and the
%% pets. A set of orders is an integer with 120 bits. For each order of the people and of the smokes, the clues leave a set
%% of orders for each of the others, and how many combinations those give is a sum of products.

:- module(web_count, [
              count_solutions/2        % count_solutions(+Clues, -Count): Clues are some of those of einstein:clues/1
          ]).

:- use_module('../../z3', []).                            % for the operators
:- use_module('../einstein', []).

count_solutions(Clues, Count) :-
    maplist(clue_relation, Clues, Relations),
    orders(Orders),
    maplist(allowed_alone(Relations, Orders), [person, smoke, color, drink, pet], [People, Smokes, Colors, Drinks, Pets]),
    maplist(between_sorts(Relations),
            [person-smoke, person-color, person-drink, person-pet, smoke-color, smoke-drink, smoke-pet, color-drink],
            [PersonSmoke, PersonColor, PersonDrink, PersonPet, SmokeColor, SmokeDrink, SmokePet, ColorDrink]),
    length(Clues, N),
    findall(x, ( member(R, [PersonSmoke, PersonColor, PersonDrink, PersonPet, SmokeColor, SmokeDrink, SmokePet, ColorDrink]),
                 member(_, R) ), Used),
    findall(x, ( member(rel(_, S-_, S-_), Relations) ; member(at(_, _), Relations) ), Alone),
    length(Used, N1), length(Alone, N2),
    ( N =:= N1 + N2 -> true ; domain_error(countable_clues, Clues) ),   % a clue about a pet and a color, for example
    findall(OrderColors-OrderDrinks,
            ( member(Bit-Order, Orders), Colors /\ (1 << Bit) =\= 0,
              allowed(ColorDrink, Order, Drinks, OrderDrinks), OrderColors is 1 << Bit ),
            Pairs),
    colors_by_drinks(Pairs, Groups),
    findall(smoke(Bit, C, D, P),
            ( member(Bit-Order, Orders), Smokes /\ (1 << Bit) =\= 0,
              allowed(SmokeColor, Order, Colors, C), allowed(SmokeDrink, Order, Drinks, D), allowed(SmokePet, Order, Pets, P) ),
            SmokeOrders),
    findall(Sum,
            ( member(Bit-Order, Orders), People /\ (1 << Bit) =\= 0,
              allowed(PersonSmoke, Order, Smokes, S), allowed(PersonColor, Order, Colors, C),
              allowed(PersonDrink, Order, Drinks, D), allowed(PersonPet, Order, Pets, P),
              foldl(add_smokes(S, C, D, P, Groups), SmokeOrders, 0, Sum) ),
            Sums),
    sum_list(Sums, Count).

add_smokes(S, C1, D1, P1, Groups, smoke(Bit, C2, D2, P2), Sum0, Sum) :-
    (   S /\ (1 << Bit) =\= 0,
        Pets is popcount(P1 /\ P2),
        Pets > 0
    ->  C is C1 /\ C2,
        D is D1 /\ D2,
        foldl(add_group(C, D), Groups, 0, N),
        Sum is Sum0 + Pets * N
    ;   Sum = Sum0
    ).

add_group(C, D, Drinks-Colors, N0, N) :- N is N0 + popcount(C /\ Colors) * popcount(D /\ Drinks).

% Drinks-Colors: the orders of the colors for which the clues leave the same orders of the drinks.
colors_by_drinks(Pairs, Groups) :-
    findall(D-C, member(C-D, Pairs), Swapped),
    keysort(Swapped, Sorted),
    group_pairs_by_key(Sorted, Lists),
    maplist([D-Cs, D-Sum]>>sum_list(Cs, Sum), Lists, Groups).

% An order is a term with the house of each value, as Bit-order(H1, ..., H5).
orders(Orders) :-
    findall(Order, ( permutation([1, 2, 3, 4, 5], P), Order =.. [order|P] ), All),
    findall(Bit-Order, nth0(Bit, All, Order), Orders).

%% ---------------------------------------- Clues as relations ----------------------------------------

% clue_relation(+Clue, -Relation): at(Thing, House), or rel(Offsets, A, B): the house of B is that of A plus one of
% Offsets. A thing is Sort-Index, such as color-1 for red.
clue_relation(house(A) = House, at(T, House)) :- integer(House), !, thing(A, T).
clue_relation(house(A) = house(B) - 1, rel([1], TA, TB)) :- !, thing(A, TA), thing(B, TB).
clue_relation(next_to(A, B), rel([-1, 1], TA, TB)) :- !, thing(A, TA), thing(B, TB).
clue_relation(A = B, rel([0], TA, TB)) :- thing(A, TA), thing(B, TB).

thing(Person, person-I) :- atom(Person), !, einstein:people(People), nth1(I, People, Person).
thing(Term, Sort-I) :-
    Term =.. [Function, Value],
    einstein:attribute(Sort, Function, Values),
    nth1(I, Values, Value), !.

% The orders of Sort that satisfy the relations about Sort alone.
allowed_alone(Relations, Orders, Sort, Set) :-
    findall(Mask, ( member(Bit-Order, Orders), forall(member(R, Relations), holds_alone(R, Sort, Order)), Mask is 1 << Bit ), Masks),
    sum_list(Masks, Set).

holds_alone(at(Sort-I, House), Sort, Order) :- !, arg(I, Order, House).
holds_alone(rel(Offsets, Sort-I, Sort-J), Sort, Order) :- !,
    arg(I, Order, A), arg(J, Order, B), Offset is B - A, memberchk(Offset, Offsets).
holds_alone(_, _, _).

% between_sorts(+Relations, +Sort1-Sort2, -Sets): Sets has I-Houses for each relation between the two: if value I of Sort1
% is in house H, argument H of Houses is the set of orders of Sort2 that satisfy the relation.
between_sorts(Relations, Sort1-Sort2, Sets) :-
    orders(Orders),
    findall(I-Houses,
            ( member(rel(Offsets0, A, B), Relations),
              (   A = Sort1-I, B = Sort2-J
              ->  Offsets = Offsets0
              ;   A = Sort2-J, B = Sort1-I,
                  maplist([O0, O]>>(O is -O0), Offsets0, Offsets)
              ),
              findall(Set, ( between(1, 5, H), orders_near(Orders, J, H, Offsets, Set) ), Sets0),
              Houses =.. [houses|Sets0] ),
            Sets).

orders_near(Orders, J, H, Offsets, Set) :-
    findall(Mask, ( member(Bit-Order, Orders), arg(J, Order, H1), Offset is H1 - H, memberchk(Offset, Offsets), Mask is 1 << Bit ),
            Masks),
    sum_list(Masks, Set).

% The orders of a set that satisfy relations with an Order of another sort.
allowed([], _, Set, Set).
allowed([I-Houses|Rest], Order, Set0, Set) :-
    arg(I, Order, H),
    arg(H, Houses, Near),
    Set1 is Set0 /\ Near,
    allowed(Rest, Order, Set1, Set).
