/-
From Paper 1 to Paper 2: how many records a content needs.

The definitions of the price and of the least cost of a record are those of Paper 1 (`Paper1.Floor`), and the count is its
Theorem S1 (`Paper1.how_many_can_be_told_apart`). Each kind of particle state may be present or absent, whatever the others are.
If records with two values distinguish all these cases, there are at least as many records as kinds. That each kind takes a record
of its own is therefore not an assumption.
-/
import WhatAChangeCosts
import EighteenAndABudget

set_option autoImplicit false

namespace Paper2

variable {R : Type} [DecidableEq R] {price : Finset R → ℝ} {C ε : ℝ}

/-- **A record for each kind.** `stands c` gives the values of the records in `B` if the kinds in `c` are present and the others
absent. If different cases have different values, there are at least as many records as kinds, and the budget is at least `ε` for
each kind. -/
theorem a_record_for_each_kind (pos : 0 < ε) (md : Paper1.Floor price C ε) (none : price ∅ = 0) (B : Finset R) (a1 : price B ≤ C)
    {K : ℕ} (stands : (Fin K → Bool) → B → Bool) (apart : Function.Injective stands) :
    K ≤ B.card ∧ ε * K ≤ price B ∧ (K : ℝ) ≤ C / ε := by
  have h := Paper1.how_many_can_be_told_apart pos md none B a1
    (stands ∘ (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin K → Bool) = 2 ^ K)).symm)
    (apart.comp (Equiv.injective _))
  have h1 : K ≤ B.card := (Nat.pow_le_pow_iff_right (by norm_num)).1 h.1
  have h2 : (K : ℝ) ≤ B.card := by exact_mod_cast h1
  exact ⟨h1, (mul_le_mul_of_nonneg_left h2 pos.le).trans (Paper1.theorem1 pos md none B a1).1, h2.trans h.2⟩

/-- One record for each kind is also enough. -/
theorem one_record_each_is_enough (K : ℕ) : Function.Injective fun (c : Fin K → Bool) (r : (Finset.univ : Finset (Fin K))) => c r.1 := by
  intro c d h
  funext i
  exact congrFun h ⟨i, Finset.mem_univ i⟩

/-- The structure `Priced` of this paper consists of the assumptions of Paper 1. -/
theorem priced_iff : Priced price C ε ↔ 0 < ε ∧ price ∅ = 0 ∧ Paper1.Floor price C ε :=
  ⟨fun h => ⟨h.positive, h.nothing, h.floor⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

end Paper2
