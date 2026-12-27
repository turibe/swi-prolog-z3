#!/usr/bin/env -S swipl -q
%%% -*- Mode: Prolog; Module: einstein; -A*-

%% Run it as a script from any directory (for example ./examples/einstein.pl), or with make einstein
%% from the repository root; or load it with consult/1, which does not run it.
%% Running from outside the repository root needs a library built with make (see the README).

:- module(einstein, [
              solve/1,
              solve_enums/1,
              declare_enums/0,
              print_solution/0,
              print_solution_by_person/0
              ]).

% Run main only when this file is the script swipl was started with, not when it is consulted.
:- prolog_load_context(source, This),
   (   current_prolog_flag(associated_file, This)
   ->  initialization(main, main)
   ;   true
   ).

%% The so-called "Einstein puzzle":
%% From, e.g., https://www.freecodecamp.org/news/einsteins-riddle/
/****
There are 5 houses painted five different colors.
In each house lives a person with a different nationality.
These five owners drink a certain type of beverage, smoke a certain brand of cigar, and keep a certain pet.
No owners have the same pet, smoke the same brand of cigar, or drink the same beverage.

The Brit lives in the red house
The Swede keeps dogs as pets
The Dane drinks tea
The green house is on the left of the white house
The person who smokes Pall Malls rears birds
The owner of the yellow house smokes Dunhill
The green house’s owner drinks coffee
The man living in the center house drinks milk
The Norwegian lives in the first (leftmost) house
The man who smokes Blends lives next to the one who keeps cats
The man who keeps horses lives next to the man who smokes Dunhill
The owner who smokes BlueMaster drinks beer
The German smokes Princes
The Norwegian lives next to the blue house
The man who smokes Blends has a neighbor who drinks water
Now to solve, tell me who owns the fish?
****/

%% load from parent directoryy, with consult(examples/einstein).

:- use_module('../z3').

%% The puzzle is formulated twice, to show how much the direction of the functions matters:
%%
%% 1. From each thing to its owner: owner(red), drinker(tea), smoker(blends), keeper(fish). Most clues
%%    are then a single equation, such as smoker(pallmall) = keeper(birds). This is the one that
%%    print_solution/0 and the script use.
%% 2. From each person to their things: drinks(dane), smokes(german), pet(swede). A clue about "the
%%    person who smokes Pall Malls" then needs a constant for that person, and the sorts of the
%%    values must be spelled out. This one also uses one integer for a person and for their house.
%%    See print_solution_by_person/0, solve/1 and solve_enums/1.
%%
%% Both say the same: with five people and five values, all different, each function matches them one to
%% one, so nothing is lost by using its inverse. The first takes about a fifth of the time.

% ------------------------------------------------------------------------------------------------
% 1. Functions from each thing to its owner.

%! attribute(?Sort, ?Function, ?Values) is nondet.
%  Function(V) is the person that V belongs to, for each V in Values, an enumeration called Sort.
attribute(color, owner, [red, green, white, yellow, blue]).
attribute(drink, drinker, [tea, coffee, milk, beer, water]).
attribute(smoke, smoker, [pallmall, dunhill, blends, bluemaster, prince]).
attribute(pet, keeper, [dogs, birds, cats, horses, fish]).

people([brit, swede, dane, norwegian, german]).

declare_sorts :-
    people(People),
    z3_declare_enum(person, People),
    findall(Sort-Values, attribute(Sort, _, Values), Sorts),
    maplist([Sort-Values]>>z3_declare_enum(Sort, Values), Sorts).

%! rules(-Formulas) is det.
%  Everything has a different owner, and everyone has a different house, from 1 to 5.
rules([distinct_values(house, int, People)|Rules]) :-
    people(People),
    findall(distinct_values(Function, person, Values), attribute(_, Function, Values), Distinct),
    findall(between(house(P), 1, 5), member(P, People), Positions),
    append(Distinct, Positions, Rules).

%! clues(-Clues) is det.
%  The clues, in the order of the text above. next_to(A, B) stands for a formula; see expand/2.
clues([
    %% The Brit lives in the red house
    owner(red) = brit,
    %% The Swede keeps dogs as pets
    keeper(dogs) = swede,
    %% The Dane drinks tea
    drinker(tea) = dane,
    %% The green house is on the left of the white house
    house(owner(green)) = house(owner(white)) - 1,
    %% The person who smokes Pall Malls rears birds
    smoker(pallmall) = keeper(birds),
    %% The owner of the yellow house smokes Dunhill
    owner(yellow) = smoker(dunhill),
    %% The green house's owner drinks coffee
    owner(green) = drinker(coffee),
    %% The man living in the center house drinks milk
    house(drinker(milk)) = 3,
    %% The Norwegian lives in the first (leftmost) house
    house(norwegian) = 1,
    %% The man who smokes Blends lives next to the one who keeps cats
    next_to(smoker(blends), keeper(cats)),
    %% The man who keeps horses lives next to the man who smokes Dunhill
    next_to(keeper(horses), smoker(dunhill)),
    %% The owner who smokes BlueMaster drinks beer
    smoker(bluemaster) = drinker(beer),
    %% The German smokes Princes
    smoker(prince) = german,
    %% The Norwegian lives next to the blue house
    next_to(norwegian, owner(blue)),
    %% The man who smokes Blends has a neighbor who drinks water
    next_to(smoker(blends), drinker(water))
]).

%! expand(+Abbreviation, -Formula) is det.
%  Writes out the two abbreviations used above as formulas; any other formula is left as it is.
expand(next_to(A, B), (house(A) = house(B) + 1 or house(B) = house(A) + 1)) :- !.
expand(distinct_values(Function, Sort, Values), Formula) :- !,
    maplist([V, Term:Sort]>>(Term =.. [Function, V]), Values, Terms),
    Formula =.. [distinct|Terms].
expand(Formula, Formula).

%! push_puzzle is semidet.
%  Pushes the puzzle, in formulation 1, on a fresh solver.
push_puzzle :-
    z3:reset_globals,
    declare_sorts,
    rules(Rules),
    clues(Clues),
    append(Rules, Clues, Abbreviated),
    maplist(expand, Abbreviated, Formulas),
    maplist(z3_push, Formulas).

%! solution_row(+House, -Row) is semidet.
%  Row describes House in the current model: row(House, Color, Nationality, Drink, Smoke, Pet).
solution_row(H, row(H, Color, Nat, Drink, Smoke, Pet)) :-
    people(People),
    once(( member(Nat, People), z3_eval(house(Nat), true, H) )),
    maplist(belongs_to(Nat), [color, drink, smoke, pet], [Color, Drink, Smoke, Pet]).

% belongs_to(+Person, +Sort, -Value): Value is Person's color, drink, smoke or pet in the model.
belongs_to(Person, Sort, Value) :-
    attribute(Sort, Function, Values),
    once(( member(Value, Values), Term =.. [Function, Value], z3_eval(Term, true, Person) )).

%! print_solution is det.
%  Solves the puzzle and prints one row per house, then who owns the fish.
print_solution :-
    push_puzzle,
    findall(Row, (between(1, 5, H), solution_row(H, Row)), Rows),
    print_rows(Rows),
    z3_eval(keeper(fish), true, Owner),
    print_owner(Owner).

print_rows(Rows) :-
    format("~w~t~8|~w~t~16|~w~t~28|~w~t~38|~w~t~50|~w~n",
           ['House', 'Color', 'Nationality', 'Drinks', 'Smokes', 'Pet']),
    forall(member(row(H, C, N, D, S, P), Rows),
           format("~w~t~8|~w~t~16|~w~t~28|~w~t~38|~w~t~50|~w~n", [H, C, N, D, S, P])).

print_owner(Owner) :- format("~nThe ~w owns the fish.~n", [Owner]).

% ------------------------------------------------------------------------------------------------
% 2. Functions from each person to their things: pet, drinks, smokes. A person is the number of
%    their house, so that owner(H) = H.

assertions(L) :-
    L = [
        distinct(yellowhouse:int, greenhouse, redhouse, bluehouse, whitehouse),
        distinct(norwegian:int, brit, swede, dane, german),
        distinct(cats:pet_enum, birds, horses, dogs, fish),
        distinct(beer:beverage_enum, water, milk, coffee, tea),
        distinct(dunhill:smoke_enum, blends, prince, pallmall, bluemaster),

        distinct(owner(yellowhouse):int, owner(greenhouse), owner(redhouse), owner(bluehouse), owner(whitehouse)),
        distinct(smokes(norwegian):smoke_enum, smokes(brit), smokes(swede), smokes(dane), smokes(german)),
        distinct(pet(norwegian):pet_enum, pet(brit), pet(swede), pet(dane), pet(german)),
        distinct(drinks(norwegian):beverage_enum, drinks(brit), drinks(swede), drinks(dane), drinks(german)),

        %% The Brit lives in the red house
        owner(redhouse) = brit,
        %% The Swede keeps dogs as pets
        pet(swede) = dogs,
        %% The Dane drinks tea
        drinks(dane) = tea,
        
        %% The green house is on the left of the white house
        greenhouse:int = whitehouse - 1,
        
        %% The person who smokes Pall Malls rears birds
        smokes(pallmallbirdperson) = pallmall and pet(pallmallbirdperson) = birds and between(pallmallbirdperson, 1, 5),

        %% The owner of the yellow house smokes Dunhill
        owner(yellowhouse) = dunhillsmoker:int and smokes(dunhillsmoker) = dunhill and between(dunhillsmoker, 1, 5),
        
        %% The green house’s owner drinks coffee
        drinks(owner(greenhouse)) = coffee,

        %% The man living in the center house drinks milk
        drinks(owner(3)) = milk,

        %% The Norwegian lives in the first (leftmost) house
        owner(1) = norwegian,

        %% The man who smokes Blends lives next to the one who keeps cats:
        smokes(blendssmoker) = blends and pet(catkeeper) = cats and ((blendssmoker = catkeeper - 1) or (blendssmoker = catkeeper + 1))
                                                           and between(blendssmoker, 1, 5) and between(catkeeper, 1, 5),

        %% The man who keeps horses lives next to the man who smokes Dunhill
        pet(horsekeeper) = horses and smokes(dunhillsmoker) = dunhill and ((horsekeeper = dunhillsmoker+1) or (horsekeeper = dunhillsmoker - 1 ))
                                                              and between(horsekeeper, 1, 5) and between(dunhillsmoker, 1, 5),

        %% The owner who smokes BlueMaster drinks beer
        %% drinks(smoker(bluemaster)) = beer,
        smokes(bluemasterbeerperson) = bluemaster and drinks(bluemasterbeerperson) = beer
               and between(bluemasterbeerperson, 1, 5),

        %% The German smokes Princes
        smokes(german) = prince,

        %% The Norwegian lives next to the blue house
        %% (owner(y)=norwegian and (y = bluehouse-1 or y = bluehouse + 1)) and y>=1 and y=<5,
        %% since we identify people and houses we can write it like this:
        (norwegian = bluehouse-1 or norwegian = bluehouse + 1),

        
        %% The man who smokes Blends has a neighbor who drinks water
        smokes(blendssmoker) = blends and drinks(waterdrinker) = water and ((blendssmoker = waterdrinker - 1) or (blendssmoker = waterdrinker + 1))
             and between(blendssmoker, 1, 5) and between(waterdrinker, 1, 5),
                
        true
    ].


basic_assertions(L) :- L = [
                               between(greenhouse, 1, 5),
                               between(bluehouse, 1, 5),
                               between(redhouse, 1, 5),
                               between(whitehouse, 1, 5),
                               between(yellowhouse, 1, 5),

                               dane >=1, dane =<5,
                               swede >=1, swede =<5,
                               german >=1, german =<5,
                               brit >=1, brit =<5,
                               norwegian >=1, norwegian =<5,

                               owner(greenhouse) = greenhouse,
                               owner(bluehouse) = bluehouse,
                               owner(redhouse) = redhouse,
                               owner(whitehouse) = whitehouse,
                               owner(yellowhouse) = yellowhouse,

                               %% not needed if enums are used:
                               isoneof(pet(1), dogs, fish, horses, cats, birds),
                               isoneof(pet(2), dogs, fish, horses, cats, birds),
                               isoneof(pet(3), dogs, fish, horses, cats, birds),
                               isoneof(pet(4), dogs, fish, horses, cats, birds),
                               isoneof(pet(5), dogs, fish, horses, cats, birds),

                               %% not required, but here for good measure:
                               isoneof(smokes(1), pallmall, prince, blends, bluemaster,  dunhill),
                               isoneof(smokes(2), pallmall, prince, blends, bluemaster,  dunhill),
                               isoneof(smokes(3), pallmall, prince, blends, bluemaster,  dunhill),
                               isoneof(smokes(4), pallmall, prince, blends, bluemaster,  dunhill),
                               isoneof(smokes(5), pallmall, prince, blends, bluemaster,  dunhill),

                               true ].

all_assertions(L) :- assertions(A), basic_assertions(G), append(A, G, L).

declare_enums :-
    z3:z3_declare_enum(pet_enum, [dogs,fish,horses,cats,birds]),
    z3:z3_declare_enum(beverage_enum, [beer, water, milk, coffee, tea]),
    z3:z3_declare_enum(smoke_enum, [pallmall, prince, blends, bluemaster, dunhill] ).

push_assertions(L) :- maplist(z3_push, L).
%% push_assertions(L) :- F =.. [and | L], z3_push(F).

print_model(M) :- print_term(M, [right_margin(10)] ).

assert_puzzle(M) :- all_assertions(All), push_assertions(All), z3_model(M).

solve(M) :- must_be(var, M), z3:reset_globals, assert_puzzle(M), print_model(M).
solve_enums(M) :- must_be(var, M), z3:reset_globals, declare_enums, assert_puzzle(M), print_model(M).

%% Solves the puzzle with enums and prints one row per house, then who owns the fish.
%% Values are read with z3_eval/3 (with completion), so entries the model folds into a
%% function's "else" case are still shown.

nationality(N) :- member(N, [brit, swede, dane, norwegian, german]).
house_color(C, Const) :- member(C-Const, [red-redhouse, green-greenhouse, white-whitehouse,
                                          yellow-yellowhouse, blue-bluehouse]).

house_row(H, row(H, Color, Nat, Drink, Smoke, Pet)) :-
    once((house_color(Color, Const), z3_eval(Const, true, H))),
    once((nationality(Nat), z3_eval(Nat, true, H))),
    z3_eval(drinks(H), true, Drink),
    z3_eval(smokes(H), true, Smoke),
    z3_eval(pet(H), true, Pet).

print_solution_by_person :-
    z3:reset_globals,
    declare_enums,
    all_assertions(A),
    push_assertions(A),
    findall(Row, (between(1, 5, H), house_row(H, Row)), Rows),
    print_rows(Rows),
    memberchk(row(_, _, Owner, _, _, fish), Rows),
    print_owner(Owner).

% ------------------------------------------------------------------------------------------------

main :-
    print_solution,
    z3:free_globals.

implies_test1 :- all_assertions(A), push_assertions(A),
                 z3_is_implied(norwegian = 1 and dane = 2 and brit = 3 and german = 4 and swede = 5).

puzzle_implies_formula(F) :- all_assertions(A), push_assertions(A), z3_is_implied(F).

house_order(F) :- F = (yellowhouse = 1 and bluehouse = 2 and redhouse = 3 and greenhouse = 4 and whitehouse = 5).
puzzle_implies_house_order :- house_order(F), puzzle_implies_formula(F).

%% fails, so house order is implied:
counterexample(F, M) :- all_assertions(A), push_assertions(A), z3_push(not(F)), z3_model(M), print_model(M).
alternate_house_order(M) :- house_order(Order), counterexample(Order, M).

%% pet(3) is getting fish, pet(4) birds,
%% pet order not implied?
pet_order(F) :- F = (pet(1) = cats and pet(2) = horses and pet(3) = birds and pet(4) = fish and pet(5) = dogs).
puzzle_implies_pet_order :- pet_order(F), puzzle_implies_formula(F).
alternate_pet_order(M) :- pet_order(Order), counterexample(Order, M).

%% smokes order checks out:
smokes_order(F) :- F = (smokes(1) = dunhill and smokes(2) = blends and smokes(3) = pallmall and smokes(4) = prince and smokes(5) = bluemaster).
puzzle_implies_smokes_order :- smokes_order(F), puzzle_implies_formula(F).
alternate_smokes_order(M) :- smokes_order(Order), counterexample(Order, M).

%% drinks order also checks out:
drinks_order(F) :- F = (drinks(1) = water and drinks(2) = tea and drinks(3) = milk and drinks(4) = coffee and drinks(5) = beer).
puzzle_implies_drinks_order :- drinks_order(F), puzzle_implies_formula(F).
alternate_drinks_order(M) :- drinks_order(Order), counterexample(Order, M).


:- begin_tests(einstein).

expected_rows([row(1, yellow, norwegian, water, dunhill, cats),
               row(2, blue, dane, tea, blends, horses),
               row(3, red, brit, milk, pallmall, birds),
               row(4, green, german, coffee, prince, fish),
               row(5, white, swede, beer, bluemaster, dogs)]).

test(by_owner, [cleanup(z3:free_globals)]) :-
    push_puzzle,
    findall(Row, (between(1, 5, H), solution_row(H, Row)), Rows),
    expected_rows(Expected),
    assertion(Rows == Expected).

% The clues leave no other solution.
test(by_owner_unique, [cleanup(z3:free_globals)]) :-
    push_puzzle,
    expected_rows(Expected),
    forall(member(row(H, Color, Nat, Drink, Smoke, Pet), Expected),
           assertion(z3_is_implied(house(Nat) = H and owner(Color) = Nat and drinker(Drink) = Nat
                                   and smoker(Smoke) = Nat and keeper(Pet) = Nat))).

% Both formulations print the same table and the same answer.
test(same_solution, [cleanup(z3:free_globals)]) :-
    with_output_to(string(ByOwner), print_solution),
    with_output_to(string(ByPerson), print_solution_by_person),
    assertion(sub_string(ByOwner, _, _, _, "The german owns the fish.")),
    assertion(ByOwner == ByPerson).

test(no_enums, [setup(z3:z3_reset), cleanup(z3:free_globals)]) :-
    assert_puzzle(M),
    assertion(member(bluehouse = 2, M.constants)),
    assertion(member(german = 4, M.constants)),
    puzzle_implies_pet_order,
    puzzle_implies_smokes_order,
    puzzle_implies_drinks_order,
    \+ alternate_pet_order(_),
    \+ alternate_smokes_order(_),
    \+ alternate_drinks_order(_).

test(enums, [setup(z3:z3_reset), cleanup(z3:free_globals)]) :-
    declare_enums,
    assert_puzzle(M),
    assertion(member(pet(4) = fish, M.functions)),
    puzzle_implies_pet_order,
    puzzle_implies_smokes_order.

:- end_tests(einstein).
