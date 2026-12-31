# Paper 2: the formal proofs

This folder contains formal proofs of the theorems and corollaries of *The Standard Model as the Least Theory of Its Kind* and its Technical Supplement in the proof assistant Lean 4.

**To see what is assumed, read four structures.** `Other` in [`EveryAlgebra`](EveryAlgebra.lean) lists the facts that are used of the simple algebras other than SU(3) and SU(2). `GAnomalyFree` in [`EveryAlgebraMain`](EveryAlgebraMain.lean) contains the anomaly conditions. `EveryStartingPoint` in the same file lists what is taken from Papers 1 and 5 of the series, in the definitions of their own files, and what is taken from the theory of fields. `NeededForMasses` in [`EveryAlgebraAlike`](EveryAlgebraAlike.lean) states which consequences of the masses of all quarks are used.

The `.lean` files are those of the archive `Paper_2_Lean_files_v9.6.zip`, which is published with the supplement ([doi:10.5281/zenodo.19714959](https://doi.org/10.5281/zenodo.19714959)), without change.

## The results and their formal counterparts

The numbers are those of the [Technical Supplement](../paper/Paper_2_Standard_Model_Least_Theory_Supplement_v9.6.pdf), version 9.6. In the paper the first seven theorems have the same numbers without the prefix S. Tables S9 and S10 of the supplement state for each result what is proved in Lean and what the text adds.

| Result | What it states | Formal counterpart |
|---|---|---|
| **Theorem S1** | A set of records that shows which of *K* kinds of states are present contains at least *K* records | [`a_record_for_each_kind`](FromPaper1.lean#L21), [`Paper1.how_many_can_be_told_apart`](WhatAChangeCosts.lean#L19), [`Paper1.theorem1`](WhatCannotBeUndone.lean#L51), [`one_record_each_is_enough`](FromPaper1.lean#L32) |
| **Theorem S2** | For two or more identical copies, no mass is allowed if and only if the gauge transformations alone form the quarter turn of Paper 5 | [`copies_are_a_system_of_paper_5`](FromPaper5.lean#L285), [`no_mass_of_copies`](FromPaper5.lean#L290), [`matter_is_a_system_of_paper_5`](FromPaper5.lean#L231), [`PaperFive.QuarterTurn`](AQuarterTurnIsEnough.lean#L20), [`the_forces_are_unitary_matrices`](FromPaper5.lean#L236), [`PaperFive.complex_matrices`](AQuarterTurnIsEnough.lean#L186) |
| **Theorem S3** | The forces can change the amount of matter if and only if the simple factors distinguish the content from its conjugate | [`every_matter`](EveryAlgebraMain.lean#L586), [`quarks_in_a_generation`](MatterIsNotConserved.lean#L168) |
| **Theorem S4** | At least 57 kinds, and exactly 57 only for the Standard Model with three generations | [`every_algebra`](EveryAlgebraMain.lean#L379), [`every_algebra_odd`](EveryAlgebraMain.lean#L395), [`every_budget`](EveryAlgebraMain.lean#L706), [`every_budget_below`](EveryAlgebraMain.lean#L718), [`EveryStartingPoint`](EveryAlgebraMain.lean#L668), [`the_standard_model_in_general`](EveryAlgebraExamples.lean#L300), [`standard_model_meets_every`](EveryAlgebraExamples.lean#L313), [`at_least_three`](AtLeastThree.lean#L105), [`generations`](WhatMassesLeave.lean#L146) |
| **Theorem S5** | At least 61 kinds if a quark couples to a scalar field, and exactly 61 only with one complex doublet | [`every_algebra_with_a_scalar`](EveryAlgebraMain.lean#L462), [`every_algebra_odd_with_a_scalar`](EveryAlgebraMain.lean#L488), [`every_budget_with_a_scalar`](EveryAlgebraMain.lean#L725), [`the_standard_model_in_general`](EveryAlgebraExamples.lean#L300), [`the_number_is_attained`](TheScalarField.lean#L312) |
| **Theorem S6** | The same for other weights of the kinds, and 106.75 degrees of freedom in a hot gas | [`every_price`](EveryAlgebraMain.lean#L414), [`every_hot_gas`](EveryAlgebraMain.lean#L478), [`every_price_without_scalars`](EveryAlgebraMain.lean#L518) |
| **Theorem S7** | Copies whose charges may differ: at least 54, and at least 61 if all quarks obtain mass from scalar fields | [`every_algebra_alike`](EveryAlgebraAlike.lean#L383), [`fifty_four_is_attained`](ChargesThatDiffer.lean#L493), [`every_algebra_alike_with_masses`](EveryAlgebraAlike.lean#L716), [`every_budget_alike`](EveryAlgebraAlike.lean#L775), [`the_charges`](AtLeastThree.lean#L348), [`five_copies_with_fewer_kinds`](ChargesThatDiffer.lean#L520) |
| **Theorem S8** | For SU(3) × SU(2) and any number of factors U(1), a copy has at least 15 components, and 15 only for a generation | [`least_theory`](LeastTheory.lean#L778), [`generation_meets`](LeastTheory.lean#L881), [`components_generation`](LeastTheory.lean#L805) |
| **Theorem S9** | Without a factor U(1) a copy has at least 18 components | [`without_charges`](LeastTheory.lean#L945), [`eighteen_meets`](LeastTheory.lean#L1012), [`components_eighteen`](LeastTheory.lean#L1005), [`only_eighteen`](EighteenAndABudget.lean#L163) |
| **Theorem S10** | The bound of 15 components for every gauge algebra | [`fifteen_with_rest`](OnlyTheStandardModel.lean#L166), [`sixteen_rest_ge_three`](WithoutU1.lean#L99), [`sixteen_larger_first_factor`](OnlyTheStandardModel.lean#L207), [`sixteen_with_rest`](WithoutU1.lean#L79), [`sixteen_larger`](WithoutU1.lean#L111), [`attains`](WithoutU1.lean#L165) |
| **Theorem S11** | What follows from the condition on matter alone, for other numbers of copies | [`every_algebra_odd`](EveryAlgebraMain.lean#L395), [`no_copies`](EveryAlgebraAlike.lean#L790), [`the_exception`](WhatMassesLeave.lean#L200) |
| **Theorem S12** | The contents with 16 components are a generation with a charged right-handed neutrino | [`only_sixteen`](TheNextContent.lean#L306), [`withNeutrino_meets`](TheNextContent.lean#L349), [`below_the_next`](TheNextContent.lean#L444) |
| **Corollary S13** | For every cost that grows with both numbers only two theories can be the least | [`least_for_every_cost`](OneCopyAndEveryCost.lean#L38), [`least_without_a_charge`](OneCopyAndEveryCost.lean#L59), [`more_generators_for_every_cost`](OneCopyAndEveryCost.lean#L64), [`least_cost`](LeastTheory.lean#L1183), [`without_a_charge_is_cheaper`](LeastTheory.lean#L1221), [`more_generators_cost_more`](EveryGaugeGroup.lean#L374) |
| **Theorem S14** | What follows if both couplings are asymptotically free | [`free_three`](AsymptoticFreedom.lean#L297), [`freeContent_meets`](AsymptoticFreedom.lean#L331), [`free_five`](AsymptoticFreedom.lean#L307), [`generation_free`](AsymptoticFreedom.lean#L348), [`free_cost`](AsymptoticFreedom.lean#L373) |
| **Corollary S15** | The same as Theorem S8 for a finite budget | [`finite_budget`](EighteenAndABudget.lean#L249), [`finite_budget_other`](EighteenAndABudget.lean#L280), [`budget_is_attained`](EighteenAndABudget.lean#L291), [`with_a_scalar`](TheNextContent.lean#L459) |
| **Theorem S16** | Orthogonal states that the forces do not distinguish. The first direction is formalized | [`same_chance_for_the_partner`](ToldApartByTheForces.lean#L29), [`same_chance_for_the_copy`](ToldApartByTheForces.lean#L41), [`partner_is_orthogonal`](ToldApartByTheForces.lean#L51), [`partner_in_a_real_field`](ToldApartByTheForces.lean#L63) |
| **Proposition B** | What is left if every allowed mass is present | [`what_masses_leave`](WhatMassesLeave.lean#L108), [`balanced_of_pair`](WhatMassesLeave.lean#L48), [`balanced_of_real`](WhatMassesLeave.lean#L73), [`copies_make_the_turn`](WhatMassesLeave.lean#L130) |
| **Proposition C** | One quarter turn for all fields, and the exclusion of conjugate fields | [`one_quarter_turn`](OneQuarterTurn.lean#L30), [`matter_is_a_system_of_paper_5`](FromPaper5.lean#L231) |
| **Proposition D** | The scalar doublet | [`one_scalar_doublet`](EachConditionIsNeeded.lean#L230) |
| **Proposition E** | For each requirement, a smaller theory that violates it | the files [`EachConditionIsNeeded`](EachConditionIsNeeded.lean), the files [`AnomalyByAnomaly`](AnomalyByAnomaly.lean) |
| **Proposition F** | Other numbers of copies | [`twelve`](LeastTheory.lean#L1042), [`fourteen`](LeastTheory.lean#L1072), [`other_numbers_of_copies`](EachConditionIsNeeded.lean#L204), [`fourteen_with_rest`](OneCopyAndEveryCost.lean#L136), [`twelve_larger`](OneCopyAndEveryCost.lean#L156), [`six_two`](OneCopyAndEveryCost.lean#L192) |
| **Lemma 4** | SU(3) alone needs 27 components | [`feels_both_or_twenty_seven`](OneQuarterTurn.lean#L275), [`color_alone`](OneQuarterTurn.lean#L439), [`color_alone_attains`](OneQuarterTurn.lean#L450) |
| **Lemma 5** | A quark of a generation couples only to scalar fields with at least four real components | [`four_are_needed`](TheScalarField.lean#L144), [`small_scalar`](TheScalarField.lean#L40), [`not_even`](TheScalarField.lean#L126) |
| **Lemma 6** | With at most three real scalar components a copy has at least 18 components | [`eighteen_of_small`](EveryAlgebraScalars.lean#L235) |
| **Lemma 7** | The smallest system that moves in three directions has a hand | [`nothing_anticommutes`](HandOfAMover.lean#L30), [`opposite_hands`](HandOfAMover.lean#L50), [`three_directions_make_i`](HandOfAMover.lean#L70), [`two_directions`](HandOfAMover.lean#L65), [`the_antilinear_mass`](HandOfAMover.lean#L80) |
| **Example S1** | A generation has this property | [`i_from_hypercharge`](AGenerationIsSuchASystem.lean#L152), [`a_generation_is_a_system_of_paper_5`](AGenerationIsSuchASystem.lean#L200), [`no_mass_for_the_generations`](AGenerationIsSuchASystem.lean#L218) |

Further statements that the supplement makes in the text:

| Section | What it is about | Formal counterpart |
|---|---|---|
| S7 | Steps of the proof for every gauge algebra. The facts used of the other simple groups hold for SU(4). A theory with SU(4) × SU(2) that satisfies the conditions | [`fifteen_of_other`](EveryAlgebra.lean#L382), [`twenty_seven_alone`](EveryAlgebraBounds.lean#L196), [`three_cases`](EveryAlgebraMain.lean#L52), [`gtwelve`](EveryAlgebraBounds.lean#L221), [`fourteen_shape`](EveryAlgebraBounds.lean#L301), [`gfifteen`](EveryAlgebraBounds.lean#L469), [`su4`](EveryAlgebraExamples.lean#L96), [`pati_salam_like`](EveryAlgebraExamples.lean#L339) |
| S8 | The forces do not distinguish identical copies | [`one_copy_only`](ToldApartByTheForces.lean#L113) |
| S9 | Fields for which the forces conserve matter, and theories that show why the conditions are needed | [`five_singlets`](TheStartingPointAlone.lean#L17), [`five_charges`](OneQuarterTurn.lean#L496), [`without_handedness`](OneQuarterTurn.lean#L487), [`without_a_second_factor`](EachConditionIsNeeded.lean#L193), [`only_the_charges_differ`](OneQuarterTurn.lean#L505) |
| S10 | The costs of the three theories that remain, with 15, 18 and 27 components in each copy | [`three_candidates`](OneQuarterTurn.lean#L456) |
| S10 | Two prices that are used elsewhere for counting the particles of a theory | [`hot_gas`](PricesAndCopies.lean#L23), [`a_function_three`](PricesAndCopies.lean#L31), [`a_function_five`](PricesAndCopies.lean#L36), [`the_numbers`](PricesAndCopies.lean#L45) |
| S11 | Copies that are not identical | [`copies_that_differ`](PricesAndCopies.lean#L63), [`copies_that_differ_cost_less`](PricesAndCopies.lean#L76) |
| S11 | Mass terms excluded for the fields with color only | [`fourteen_with_protected_quarks`](EighteenAndABudget.lean#L306), [`protected_quarks_and_a_doublet`](EighteenAndABudget.lean#L337) |
| S12 | A doublet with and without a charge | [`uncharged_doublet`](ToldApartByTheForces.lean#L92), [`weak_combination`](ToldApartByTheForces.lean#L86), [`charged_doublet`](ToldApartByTheForces.lean#L107) |
| S12 | The gauge fields | [`force_carriers`](WhatMassesLeave.lean#L244) |

## Files of the main argument

| File | Contents |
|---|---|
| [`WhatCannotBeUndone`](WhatCannotBeUndone.lean), [`WhatAChangeCosts`](WhatAChangeCosts.lean) | From the [files of Paper 1](https://github.com/Ethan-Brooke/APF-Paper-1-The-Enforceability-of-Distinction), without change: the price and the least cost of a record (`Paper1.Floor`), and how many cases records distinguish |
| [`AQuarterTurnIsEnough`](AQuarterTurnIsEnough.lean) | From the [files of Paper 5](https://github.com/Ethan-Brooke/APF-Paper-5-Quantum-Structure-Hilbert-Born), without change: finite systems with a quarter turn (`PaperFive.QuarterTurn`), and that they are described by complex matrices |
| [`FromPaper1`](FromPaper1.lean) | Theorem S1: records that show which kinds of particle states are present are at least as many as the kinds |
| [`FromPaper5`](FromPaper5.lean) | Theorem S2: two or more identical copies have no mass that the forces allow if and only if the forces alone form the quarter turn of Paper 5. The double commutant theorem for finite systems |
| [`AGenerationIsSuchASystem`](AGenerationIsSuchASystem.lean) | All transformations of SU(3) x SU(2) x U(1) on the 15 components of a generation, and that four transformations of hypercharge, with real coefficients, add up to the number i |
| [`WhatMassesLeave`](WhatMassesLeave.lean) | Proposition B: what is left if every allowed mass is present. Theorem S11(a), for an odd number of copies, three or more. Theorem S11(b), for a single copy, with the exception of an uncharged doublet. The force carriers |
| [`MatterIsNotConserved`](MatterIsNotConserved.lean) | Theorem S3: the forces can change the amount of matter if and only if the simple factors distinguish the content from its conjugate |
| [`FromPapers1And5`](FromPapers1And5.lean) | Theorem S4: the least theory whose forces can change the amount of matter is the Standard Model. With a smaller budget the forces conserve matter. The Standard Model satisfies the conditions |
| [`TheScalarField`](TheScalarField.lean) | Theorem S5 and Lemma 5: a quark that couples to a scalar field needs four real scalar components, and the least number of kinds is 16 + 15 N, for three copies 61, attained only with one scalar doublet |
| [`ChargesThatDiffer`](ChargesThatDiffer.lean) | Theorem S7 for SU(3) x SU(2) x U(1)^k: three copies that agree only as representations of SU(3) and SU(2). At least 54 kinds, and at least 61 if scalar fields give mass to all quarks. For five copies the second statement is false |
| [`AtLeastThree`](AtLeastThree.lean) | Theorems S4, S5 and S6 for SU(3) x SU(2) x U(1)^k and every number of copies from three on, Theorem S7(c) (the charges of three generations) and the extension of S7(a) and (b) to every number of copies from three on |
| [`EveryAlgebra`](EveryAlgebra.lean) | Every gauge algebra: a finite family of simple algebras and any number of factors U(1). Definitions of fields, contents and condition H. A complex representation of a factor other than SU(3) needs 15 components |
| [`EveryAlgebraBounds`](EveryAlgebraBounds.lean) | Every gauge algebra: at least 12 components, 14 with the anomaly of Witten, and 15 for an odd number of copies. The only contents with at most 14 components |
| [`EveryAlgebraScalars`](EveryAlgebraScalars.lean) | Lemma 6: if all scalar fields have at most three real components and one of them couples to a quark, there are at least 18 components |
| [`EveryAlgebraMain`](EveryAlgebraMain.lean) | Theorems S3, S4, S5 and S6 and Theorem S11(a) and (c) for every gauge algebra |
| [`EveryAlgebraAlike`](EveryAlgebraAlike.lean) | Theorem S7(a) and (b) and Theorem S11(b) for every gauge algebra |
| [`EveryAlgebraExamples`](EveryAlgebraExamples.lean) | SU(4) satisfies the facts in `Other`. The Standard Model satisfies all conditions with 61 kinds. A theory with SU(4) x SU(2) and 66 kinds |
| [`EveryNumberOfCopies`](EveryNumberOfCopies.lean) | For every gauge algebra, N copies have at least 11 + 12 N kinds. For an even N the quarks alone attain this number |
| [`TheStartingPointAlone`](TheStartingPointAlone.lean) | Five fields with charges and without color or weak isospin satisfy the conditions of Theorem S4, and their forces conserve matter |
| [`LeastTheory`](LeastTheory.lean) | Definitions of a field, its numbers and the absence of anomalies. Theorems S8 and S9, Corollary S13 for SU(3) x SU(2) with any number of factors U(1), Proposition F |
| [`EveryGaugeGroup`](EveryGaugeGroup.lean) | The bound of Theorem S10(a), in three parts, and the last case of Corollary S13 |
| [`WithoutU1`](WithoutU1.lean) | Theorem S10(b): without a factor U(1) at least 16 components, and SU(4) x SU(2) has 16 |
| [`OnlyTheStandardModel`](OnlyTheStandardModel.lean) | The case of equality in Theorem S10(a): with 15 components, whatever the gauge algebra is, the copy is a generation of the Standard Model |
| [`OneQuarterTurn`](OneQuarterTurn.lean) | Theorem S11(c) and Lemma 4. One direction of Proposition C. Examples which show that the question of Theorem S4 is needed |
| [`TheNextContent`](TheNextContent.lean) | Theorem S12: the only content with 16 components is a generation with a right-handed neutrino that carries a charge |

## Files of the cross-check and of the further properties

| File | Contents |
|---|---|
| [`EachConditionIsNeeded`](EachConditionIsNeeded.lean) | Proposition E(a): for each requirement and for the cubic and the Witten anomaly, a theory of lower cost that violates it and meets the others. The charges of a scalar field |
| [`AnomalyByAnomaly`](AnomalyByAnomaly.lean) | Proposition E for the anomalies of the charges: which of them the bound needs, and which only the case of equality |
| [`OneCopyAndEveryCost`](OneCopyAndEveryCost.lean) | Corollary S13(a), for every cost that grows with both numbers. Proposition F(c), the least content of a single copy for every gauge algebra |
| [`EighteenAndABudget`](EighteenAndABudget.lean) | The case of equality in Theorem S9. Corollary S15, on a finite budget. What happens if mass terms are excluded for the colored fields only |
| [`AsymptoticFreedom`](AsymptoticFreedom.lean) | Theorem S14: if the couplings of SU(3) and SU(2) are asymptotically free |
| [`PricesAndCopies`](PricesAndCopies.lean) | Corollary S13 with the prices of the free energy and of the quantity a. An example which shows that the copies have to be identical |
| [`ToldApartByTheForces`](ToldApartByTheForces.lean) | Theorem S16, first direction: if two fields are conjugate or equivalent, there are orthogonal states with the same chance for every answer that is a real combination of gauge transformations |
| [`HandOfAMover`](HandOfAMover.lean) | Lemma 7: the smallest system that moves in three directions has a hand and no complex linear mass. The antilinear mass with its own conjugate |
| [`Checked`](Checked.lean) | Prints the axioms used by 201 results, among them all that the supplement names |

Without the three files of Papers 1 and 5 there are 520 theorems. The numbers of theorems in the comments are those of the supplement, except in these three files, which keep the numbers of their own papers.

The folder [`Programs`](../Programs) contains four short Python programs. Three list contents of fields. `small_representations.py` computes all representations with at most 14 dimensions of the simple algebras other than SU(2) and SU(3) and checks the facts in `Other`. The programs are cross-checks, and the proofs do not use them.

## What is taken over

The formulas for the dimension, the cubic anomaly and the index of the representations of SU(3) and SU(2) are definitions. `known_values` compares them with the known values for five representations of SU(3) and three of SU(2). For the other simple groups the main theorems use the facts in the structure `Other`. They can be read off from the tables of representations. `su4` proves them for SU(4), and the program named above has checked them for all others. The files on Theorem S10 use the structures `Rest` and `Larger` in `EveryGaugeGroup` instead. Propositions A and G of the supplement, on the number of kinds of particle states and on complex representations, are proved in the text only, and so are a part of Lemma 3 and the second direction of Theorem S16.

That a gauge field with a winding number changes a matter number by the sum in `byFactor` is taken over from physics. In `EveryStartingPoint` the space of the states is linked to the labels of the fields by one hypothesis, `pairing`: conjugate fields have an invariant pairing. A coupling to a scalar field enters only through what it requires (`Alg.couples`): for SU(3) the center acts trivially, and the two fermion fields are conjugate if the scalar field is trivial; for SU(2) the spins satisfy the triangle rule; the charges add to zero. The masses of all quarks enter through two consequences (`NeededForMasses`). Some quark has a coupling to a scalar field that leaves its group unbroken. And if the quarks are (3,2) and antitriplets and there is only one scalar doublet that is trivial under all other factors, the mass matrix that it forms is not singular. The structure is not a definition of such masses.

## Building

Install Lean as described at [lean-lang.org/install](https://lean-lang.org/install/), open a terminal in the main folder of this repository, and run

```
lake exe cache get
lake build
```

The versions of Lean (4.33.1) and of the library Mathlib are fixed in `lean-toolchain` and `lake-manifest.json`. `Checked` lists the axioms behind 201 results. Only `propext`, `Classical.choice` and `Quot.sound` occur, which are standard in Lean.

## What a formal proof shows

It shows that a conclusion follows from the definitions in the files. Whether the definitions express what is meant physically has to be judged by reading them. That the theory realized in nature is the least one is an assumption of the paper and is not part of the files.

## Author and license

The conceptual framework, the questions and the interpretations are due to Ethan S. Brooke. The Lean code was written by the language models Claude (Anthropic) and Codex (OpenAI) under his direction. The files are under the [Apache License 2.0](../LICENSE).
