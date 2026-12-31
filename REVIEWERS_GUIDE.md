# For reviewers: Paper 2

This page lists what *The Standard Model as the Least Theory of Its Kind* assumes, and states where the argument can be attacked. The numbers refer to the [paper](paper/Paper_2_Standard_Model_Least_Theory_v8.3.pdf), version 8.3. In the [Technical Supplement](paper/Paper_2_Standard_Model_Least_Theory_Supplement_v9.6.pdf) the seven theorems have the same numbers with the prefix S.

## The main statement

Let a gauge theory contain at least three identical copies of a list of left-handed fermion fields, with any gauge algebra and any representations. Let the anomalies cancel, let the gauge symmetry allow no mass term of these fields, and let the forces be able to change the amount of matter. Then there are at least 57 kinds of particle states. If there are exactly 57, the gauge algebra is that of the Standard Model, each copy is a generation, and there are three (Theorem 4). If in addition a quark has an invariant coupling to a scalar field, there are at least 61, and with 61 the scalar field is one complex doublet (Theorem 5).

## The assumptions

| | Assumption | Where it comes from | What it is used for |
|---|---|---|---|
| 1 | *Anomalies.* The cubic anomaly vanishes for every factor SU(*m*) with *m* ≥ 3, the number of doublets of every SU(2) is even, and the sums over the charges of the factors U(1) vanish | The theory of quantum fields. The conditions are necessary for a theory to exist | Everything. With the cubic anomaly and assumption 4 alone the bound is 11 + 12*N* for *N* copies |
| 2 | *No allowed mass.* No two fields of a copy are conjugate to each other, and none to itself | A property that is asked for. Fields with an allowed mass may be present in addition | It excludes leptons without a charge, and with them every theory without a factor U(1) that would be smaller |
| 3 | *Copies.* The fields that are protected from mass form at least three identical copies | Observation | Without it the least number is 25, for one copy |
| 4 | *Matter.* Some matter number is changed by a gauge field of a simple factor with a winding number | A property that is asked for. That a gauge field changes a matter number by the sum of the indices is due to 't Hooft | It requires a group with complex representations |
| 5 | *Coupling.* A quark has an invariant coupling to a field of the copy and a scalar field | Needed if a quark is to obtain mass from a scalar field | Only for the number 61 |
| 6 | *Counting.* The kinds are those of the free fields. The symmetries of space-time and CPT are admitted, and the gauge transformations are not | A choice | The meaning of the numbers |

That nature realizes the least theory is not among these assumptions. It is a further one, and the theorems do not depend on it.

## Where the argument can be attacked

1. **What is counted.** If the gauge transformations were admitted, all components of a multiplet would be one kind, and the Standard Model would not be the least theory (Section 2.3). The count of degrees of freedom in a hot gas does not depend on single components, and the result is the same for it (Theorem 6).
2. **The number of copies.** At least three are required. For an even number the quarks alone are sufficient, without leptons and without charge: four copies have at least 59 kinds, five at least 87 (Section 6.6).
3. **Identical copies.** If the charges of the copies may differ, there is a theory with 54 kinds, in which each copy is a generation without the electron. The number 61 remains if all quarks obtain mass from scalar fields (Theorem 7). For five copies the corresponding statement is false.
4. **The other simple groups.** The proof uses a short list of facts on representations with at most 14 dimensions. They belong to the known classification. They are proved in Lean for SU(4), and a program has checked them for all groups of rank at most 14. Groups of higher rank have no nontrivial representation with so few dimensions.
5. **The weights.** The condition *g* < 3*f* in Theorem 6 is sharp. The condition *σ* < 2*f* is used in the proof, and it is not known whether it is necessary.
6. **Couplings and masses.** In the formal proofs they enter through necessary conditions only. The lower bounds hold for a class of theories that is at least as large as the one described in the text.
7. **The budget.** That one set of records shows which kinds of particles are present is a condition. No measurement in the interacting theory that would form such records is described (Section 3.1).
8. **Novelty.** The search of the literature was limited. Section 9 of the paper and Section S14 of the supplement compare the result with the work of Geng and Marshak, of Frampton and Mohapatra, of Froggatt, Nielsen and Smith, of Herms and Ruhdorfer, and of Cacciapaglia, Deandrea, Kollias and Sannino.

## What would contradict it

The theorems are mathematical statements. What can be tested is the assumption that the least theory is realized, for the fields whose masses the gauge symmetry forbids.

- A fourth generation would contradict it.
- So would a further gauge field that acts on the known fermions, or a further fermion field whose mass is forbidden by the gauge symmetry and that is not part of a generation.
- Neutrinos have mass, and in the least theory with renormalizable couplings they do not. The least theory is therefore not complete. If the mass is due to right-handed neutrinos that carry a charge, nature realizes one of the next theories, which have 60 or 61 kinds without scalar fields (Section 8.1). This is the most serious objection to the assumption.
- The same holds if dark matter consists of particles whose mass the gauge symmetry forbids.

## The formal proofs

The [guide to the Lean files](Lean/README.md) lists the formal counterpart of every result. To see what is assumed, read four structures: [`Other`](Lean/EveryAlgebra.lean), the facts on the other simple algebras; [`GAnomalyFree`](Lean/EveryAlgebraMain.lean), the anomaly conditions; [`EveryStartingPoint`](Lean/EveryAlgebraMain.lean), what is taken from Papers 1 and 5 and from the theory of fields; and [`NeededForMasses`](Lean/EveryAlgebraAlike.lean), what is used of the masses of the quarks.

**Not formalized.** The number of kinds of the free fields (Proposition A), the relation of the quarter turn to complex representations (Proposition G), a part of Lemma 3, and the second direction of Theorem S16. In the theorems of the cross-check on every gauge algebra (S10, S12(b), S13, S14 and S15), the text combines cases that are verified one by one. The formula for the change of a matter number is taken over from physics.

## Contact

No outside expert has reviewed the work yet. Corrections and questions are welcome at brooke.ethan@gmail.com or as an [issue](https://github.com/Ethan-Brooke/APF-Paper-2-The-Standard-Model-as-the-Least-Theory/issues) in this repository.
