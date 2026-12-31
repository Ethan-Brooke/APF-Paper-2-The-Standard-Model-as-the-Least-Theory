# The Standard Model as the Least Theory of Its Kind

**Paper 2 of the [Admissibility Physics Framework](https://admissibilityphysics.com)**, by Ethan S. Brooke

[Paper, version 8.3 (PDF)](paper/Paper_2_Standard_Model_Least_Theory_v8.3.pdf) · [Technical Supplement, version 9.6 (PDF)](paper/Paper_2_Standard_Model_Least_Theory_Supplement_v9.6.pdf) · [Proofs in Lean 4](Lean/README.md) · [For reviewers](REVIEWERS_GUIDE.md)

[![Check the proofs](https://github.com/Ethan-Brooke/APF-Paper-2-The-Standard-Model-as-the-Least-Theory/actions/workflows/build.yml/badge.svg)](https://github.com/Ethan-Brooke/APF-Paper-2-The-Standard-Model-as-the-Least-Theory/actions/workflows/build.yml)

The Standard Model has the gauge group SU(3) × SU(2) × U(1) and three copies of five multiplets of fermions. The theory explains neither the group nor the multiplets nor their number. This paper leaves all three open and asks for a property of the forces. Electromagnetism creates and destroys particles only together with their antiparticles. The weak force can change the number of quarks minus that of antiquarks. The paper asks for which gauge theories this is possible, and which of them is the least.

## The result

The size of a theory is the number of kinds of particle states of its free fields: one for each generator of the gauge algebra, one for each component of a fermion field, and one for each real component of a scalar field.

| Condition | Least theory | Kinds |
|---|---|---:|
| The forces can change the amount of matter. There are at least three identical copies of the fields. The anomalies cancel, and the gauge symmetry allows no mass term | The gauge algebra and the fermions of the Standard Model, with exactly three generations | 57 |
| In addition a quark has an invariant coupling to a scalar field | The Standard Model with one complex scalar doublet | 61 |

No other theory with these properties has as few (Theorems 4 and 5). Neither the group, nor the representations, nor leptons, nor a factor U(1) are mentioned in the conditions.

![The 61 kinds of particle states of the least theory](figures/kinds.png)

*The 61 kinds. Each square is one. Shaded: the generators of the gauge algebra. White: the components of the fermion fields in three copies. With a diagonal line: the scalar doublet.*

**The three sorts of fields need not count alike.** The result remains the same for other weights, within wide limits. One case has a direct physical meaning: no theory of this class has fewer than 106.75 degrees of freedom in a hot gas, the value of the Standard Model (Theorem 6). If the copies have equal representations of the simple groups but different charges, and all quarks obtain mass from scalar fields, the least number is still 61, under the conditions of Theorem 7.

## How the number arises

![How the 15 components of a copy follow](figures/chain.png)

*Each square is a component of one copy. Below each field is the condition that requires it.*

A force can change the amount of matter only if it distinguishes particles from antiparticles. U(1) and SU(2) by themselves do not do this in the required sense, and the smallest group that does is SU(3). Acting alone it needs 27 components in each copy. Fewer are sufficient if SU(2) acts on the quarks as well: a quark doublet and two antitriplets. The anomaly of Witten then requires a further doublet, the leptons. Several copies of it are protected from mass only by a charge, which is hypercharge. Its anomalies require one more field, the electron, and fix all charges. Three copies with 15 components and 12 gauge fields give 57.

## The connection to Papers 1 and 5

- **Records.** In [Paper 1](https://github.com/Ethan-Brooke/APF-Paper-1-The-Enforceability-of-Distinction) a distinction is held by records, and each additional record costs at least a fixed amount *ε*. If one set of records, held together, shows which kinds of particles are present, there are at least as many records as kinds. The numbers 57 and 61 are then lower bounds on the budget, in units of *ε* (Theorem 1).
- **The quarter turn.** [Paper 5](https://github.com/Ethan-Brooke/APF-Paper-5-Quantum-Structure-in-Finite-Systems) obtains the complex numbers of quantum mechanics from one operator. For two or more identical copies, the forces allow no mass of the fields if and only if the gauge transformations alone form this operator (Theorem 2).

## What is assumed

- The anomalies cancel. These conditions are taken from the theory of quantum fields.
- The fields that the forces protect from mass form at least three copies. This number is taken from observation. That there are exactly three is a result.
- What is counted are the kinds of the free fields, without the gauge transformations among the symmetries. With them the components of a multiplet would be one kind, and the Standard Model would not be the least theory.
- For the number 61, a quark couples to a scalar field.

## What is not shown

- That nature realizes the least theory. This is a separate assumption. The masses of neutrinos and dark matter may contradict it.
- Why the forces should be able to change the amount of matter, and why there should be at least three copies.
- The masses, the mixing of the generations, the strengths of the forces and the global form of the gauge group.

## What is in this repository

| | |
|---|---|
| [`paper/`](paper) | The paper and its Technical Supplement, with the LaTeX source |
| [`Lean/`](Lean) | The formal proofs. The [guide](Lean/README.md) lists every numbered result with its formal counterpart |
| [`Programs/`](Programs) | Four short Python programs that were used as cross-checks. The proofs do not use them |
| [`REVIEWERS_GUIDE.md`](REVIEWERS_GUIDE.md) | The assumptions, where the argument can be attacked, what would contradict it, and what has not been formalized |

The seven theorems of the paper have been verified in Lean, Theorem 3 and the following ones for every gauge algebra. Known facts on small representations enter there as hypotheses.

## Checking the proofs

Install Lean as described at [lean-lang.org/install](https://lean-lang.org/install/), download this repository, open a terminal in its folder, and run

```
lake exe cache get
lake build
```

The first command fetches Mathlib, the library on which the proofs rest. The second checks every proof, which takes a few minutes on a machine with Mathlib in place. At the end the axioms behind 201 results are listed, among them all that the supplement names. Only the three that are standard in Lean should occur: `propext`, `Classical.choice` and `Quot.sound`. The same check runs on GitHub whenever a file changes.

A proof in Lean shows that a conclusion follows from the stated definitions. Whether the definitions describe the world has to be judged by reading them.

## Related papers of the series

| Paper | Title | Subject |
|---|---|---|
| [1](https://github.com/Ethan-Brooke/APF-Paper-1-The-Enforceability-of-Distinction) | [The Enforceability of Distinction](https://github.com/Ethan-Brooke/APF-Paper-1-The-Enforceability-of-Distinction) | What it takes to hold a record, and what cannot be undone |
| **2** | **The Standard Model as the Least Theory of Its Kind** | Which gauge theory is the least one whose forces can change the amount of matter |
| [5](https://github.com/Ethan-Brooke/APF-Paper-5-Quantum-Structure-in-Finite-Systems) | [Quantum Structure in Finite Systems](https://github.com/Ethan-Brooke/APF-Paper-5-Quantum-Structure-in-Finite-Systems) | Which conditions lead to the formalism of quantum mechanics |
| [13](https://github.com/Ethan-Brooke/APF-Paper-13-The-Minimal-Admissibility-Core) | [The Minimal Admissibility Core](https://github.com/Ethan-Brooke/APF-Paper-13-The-Minimal-Admissibility-Core) | The assumptions of Papers 1 and 5 in one list, and what a kind of states is |
| [50](https://github.com/Ethan-Brooke/A-Finite-Foundation-For-Quantum-Mechanics) | [A Finite Foundation for Quantum Mechanics from Bits and Records](https://github.com/Ethan-Brooke/A-Finite-Foundation-For-Quantum-Mechanics) | One finite model, constructed from pairs of bits and records |

Paper 2 can be read without the others. An illustrated introduction to the series is at [admissibilityphysics.com](https://admissibilityphysics.com), and all papers are listed in its [Reading Room](https://admissibilityphysics.com/reading-room.html).

## Citation

> E. S. Brooke, *The Standard Model as the Least Theory of Its Kind*, APF Paper 2, version 8.3, 2026. [doi:10.5281/zenodo.18439274](https://doi.org/10.5281/zenodo.18439274)
>
> E. S. Brooke, *The Standard Model as the Least Theory of Its Kind. Technical Supplement*, version 9.6, 2026. [doi:10.5281/zenodo.19714959](https://doi.org/10.5281/zenodo.19714959)

These DOIs lead to the newest version. Each version also has a DOI of its own, which is given on its page.

## Authorship and licenses

The ideas, the questions and the interpretations are Ethan S. Brooke's. The Lean files, the proofs and the greater part of the text were produced by the language models Claude (Anthropic) and Codex (OpenAI) under his direction.

No outside expert has reviewed the work yet. Corrections and questions are welcome at brooke.ethan@gmail.com.

The paper and its supplement are © 2026 Ethan S. Brooke, under the Creative Commons Attribution 4.0 license ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)). The Lean files are under the [Apache License 2.0](LICENSE).

Earlier editions of the paper, and the code that belonged to them, are superseded. They are kept in the branch [`earlier-editions`](https://github.com/Ethan-Brooke/APF-Paper-2-The-Standard-Model-as-the-Least-Theory/tree/earlier-editions).
