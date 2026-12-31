/-
Corollary S13 with two prices that are used elsewhere for counting the particles of a theory, for three copies.

* The free energy of a hot gas of free particles: 1 for a generator, 7/8 for a component. Multiplied by 8: 8 and 7.
* The a-function of free fields: 124 for a generator, 11 for a component, in units of 1/720.

With the first the Standard Model is the least theory. With the second a theory without a factor U(1) costs less
for three copies, and the Standard Model is again the least for five copies or more.

The last part shows that the copies have to be identical. Without this a theory of SU(3) x SU(2) with no factor
U(1) and 38 components in all, fewer than the 45 of three generations, meets the other conditions.
-/
import EveryGaugeGroup

set_option autoImplicit false

namespace Paper2

variable {ι : Type}

/-- **The hot gas.** For three copies the Standard Model has the least free energy, and no other theory with
SU(3) x SU(2) and factors U(1) has as little. -/
theorem hot_gas {κ : Type} [Fintype κ] [Fintype ι] {F : κ → Field ι} (h : Meets 3 F) :
    cost 8 7 1 (3 * 15) ≤ cost 8 7 (Fintype.card ι) (3 * components F) ∧
      (cost 8 7 (Fintype.card ι) (3 * components F) = cost 8 7 1 (3 * 15) ↔
        Fintype.card ι = 1 ∧ OneGeneration (content F)) :=
  least_cost (by decide) le_rfl h (by norm_num) (by norm_num)

/-- **The a-function, three copies.** Every theory with a factor U(1) costs more than the content with 18
components without one. -/
theorem a_function_three {κ : Type} [Fintype κ] [Fintype ι] {F : κ → Field ι} (h : Meets 3 F)
    (hk : 1 ≤ Fintype.card ι) : cost 124 11 0 (3 * 18) < cost 124 11 (Fintype.card ι) (3 * components F) :=
  without_a_charge_is_cheaper (by decide) le_rfl h hk (by norm_num) (by norm_num)

/-- **The a-function, five copies or more.** The Standard Model is the least again. -/
theorem a_function_five {κ : Type} [Fintype κ] [Fintype ι] {N : ℕ} (hodd : Odd N) (h5 : 5 ≤ N)
    {F : κ → Field ι} (h : Meets N F) :
    cost 124 11 1 (N * 15) ≤ cost 124 11 (Fintype.card ι) (N * components F) ∧
      (cost 124 11 (Fintype.card ι) (N * components F) = cost 124 11 1 (N * 15) ↔
        Fintype.card ι = 1 ∧ OneGeneration (content F)) := by
  have : (5 : ℝ) ≤ N := by exact_mod_cast h5
  exact least_cost hodd (by omega) h (by norm_num) (by linarith)

/-- The numbers of the text: 51.375 against 58.25, and 991.5 against 979. -/
theorem the_numbers : cost 1 (7 / 8) 1 45 = 51.375 ∧ cost 1 (7 / 8) 0 54 = 58.25 ∧
    cost 62 (11 / 2) 1 45 = 991.5 ∧ cost 62 (11 / 2) 0 54 = 979 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [cost]

/-- If a theory without a factor U(1) needs 24 components, the Standard Model costs less for every price of a
generator below that of 27 components. -/
theorem with_twenty_four (g f : ℝ) : cost g f 1 45 < cost g f 0 (3 * 24) ↔ g < 27 * f := by
  unfold cost; push_cast; constructor <;> intro h <;> linarith

/-! ## Copies that are not identical -/

/-- Three quark doublets, six antitriplets and one doublet without colour, for SU(3) x SU(2). As three sets: two
with (3,2) + 2 (3bar,1), and one with a further (1,2). -/
def unequal (a : Fin 10) : Field Empty :=
  if a.val < 3 then ⟨1, 0, 1, Empty.elim⟩ else if a.val < 9 then ⟨0, 1, 0, Empty.elim⟩ else ⟨0, 0, 1, Empty.elim⟩

/-- **The copies have to be identical.** The content `unequal` as a whole, without any copy of it, has a field on
which both groups act, no anomaly and no mass term, and it has 38 components. -/
theorem copies_that_differ : FeelsBoth unequal ∧ AnomalyFree unequal ∧ NoMass unequal ∧ components unequal = 38 := by
  refine ⟨⟨0, by decide⟩, ⟨by decide, by decide, fun i => i.elim, fun i => i.elim, fun i => i.elim,
    fun i => i.elim⟩, ⟨fun a b hab hc => ?_, fun a hc => ?_⟩, by decide⟩
  · obtain ⟨h1, h2, h3, -⟩ := hc
    revert hab h1 h2 h3
    revert a b
    decide
  · obtain ⟨h1, h2, -, -⟩ := hc
    revert h1 h2
    revert a
    decide

/-- It costs less than the Standard Model with three copies, for all prices. -/
theorem copies_that_differ_cost_less {g f : ℝ} (hg : 0 < g) (hf : 0 < f) :
    cost g f 0 (components unequal) < cost g f 1 (3 * 15) := by
  rw [copies_that_differ.2.2.2]
  unfold cost
  push_cast
  linarith

end Paper2
