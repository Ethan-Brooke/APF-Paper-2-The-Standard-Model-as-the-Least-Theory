/-
Handedness and matter.

A matter number counts the particles of a representation of the simple factors as positive and those of the conjugate
representation as negative. The gauge interactions conserve it classically. A field configuration of a simple factor with
winding number 1 changes it by the sum of (matter number) times (index). A factor U(1) has no such configurations.

* The simple factors distinguish the content from its conjugate if and only if there is a matter number that they can
  change. Handedness is therefore the statement that matter is not conserved by the forces.
* In one generation of the Standard Model the weak factor changes the number of quarks by 3, which is one baryon.
-/
import WhatMassesLeave

set_option autoImplicit false

namespace Paper2

variable {ι : Type}

/-- The labels of a field under the simple factors. -/
def Field.labels (f : Field ι) : ℕ × ℕ × ℕ := (f.p, f.q, f.t)

/-- The labels of the conjugate representation. -/
def swapLabels (l : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (l.2.1, l.1, l.2.2)

/-- A matter number: opposite for conjugate representations of the simple factors. -/
def MatterNumber (X : ℕ × ℕ × ℕ → ℤ) : Prop := ∀ l, X (swapLabels l) = -X l

/-- The change of `X` in a configuration of SU(3) with winding number 1. -/
def byColor (X : ℕ × ℕ × ℕ → ℤ) (M : Multiset (Field ι)) : ℤ := (M.map fun f => X f.labels * f.gluon).sum

/-- The change of `X` in a configuration of SU(2) with winding number 1. -/
def byWeak (X : ℕ × ℕ × ℕ → ℤ) (M : Multiset (Field ι)) : ℤ := (M.map fun f => X f.labels * f.doublets).sum

/-- Some matter number is changed by a simple factor. -/
def MatterChanges (M : Multiset (Field ι)) : Prop := ∃ X, MatterNumber X ∧ (byColor X M ≠ 0 ∨ byWeak X M ≠ 0)

theorem number_eq_count (M : Multiset (Field ι)) (p q t : ℕ) :
    number M p q t = (M.map Field.labels).count (p, q, t) := by
  rw [number, Multiset.count_map, Multiset.countP_eq_card_filter]
  congr 1
  refine Multiset.filter_congr fun f _ => ?_
  simp only [Field.labels, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨a.symm, b.symm, c.symm⟩
  · rintro ⟨a, b, c⟩
    exact ⟨a.symm, b.symm, c.symm⟩

theorem swap_swap (l : ℕ × ℕ × ℕ) : swapLabels (swapLabels l) = l := rfl

/-- If the simple factors do not distinguish the content from its conjugate, the labels are the same after the exchange. -/
theorem labels_of_not_handed {M : Multiset (Field ι)} (h : ¬ Handed M) :
    (M.map Field.labels).map swapLabels = M.map Field.labels := by
  classical
  have h1 : ∀ p q t, number M p q t = number M q p t := by
    intro p q t
    by_contra hne
    exact h ⟨p, q, t, hne⟩
  refine Multiset.ext.2 fun ⟨p, q, t⟩ => ?_
  have h2 : ((M.map Field.labels).map swapLabels).count (swapLabels (q, p, t)) = (M.map Field.labels).count (q, p, t) :=
    Multiset.count_map_eq_count' swapLabels _ (fun a b hab => by
      have := congrArg swapLabels hab
      simpa [swap_swap] using this) _
  have h3 : swapLabels (q, p, t) = (p, q, t) := rfl
  rw [h3] at h2
  rw [h2, ← number_eq_count, ← number_eq_count, h1]

/-- A sum over the content of a function that is opposite for conjugate representations vanishes, if the simple factors do
not distinguish the content from its conjugate. -/
theorem sum_eq_zero_of_not_handed {M : Multiset (Field ι)} (h : ¬ Handed M) {φ : ℕ × ℕ × ℕ → ℤ}
    (hφ : ∀ l, φ (swapLabels l) = -φ l) : (M.map fun f => φ f.labels).sum = 0 := by
  have h1 : (M.map fun f => φ f.labels) = (M.map Field.labels).map φ := by rw [Multiset.map_map]; rfl
  have h2 : ((M.map Field.labels).map φ).sum = -((M.map Field.labels).map φ).sum := by
    conv_lhs => rw [← labels_of_not_handed h, Multiset.map_map]
    rw [← Multiset.sum_map_neg]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun l _ => ?_)
    exact hφ l
  rw [h1]
  omega

theorem colorIndex_pos {p q : ℕ} (h : p ≠ q) : colorIndex p q ≠ 0 := by
  have hs : 1 ≤ p + q := by omega
  have h1 : 3 ≤ (p + 1) * (q + 1) * (p + q + 2) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have a : 2 ≤ (p + 1) * (q + 1) := by nlinarith [Nat.zero_le (p * q)]
    calc 3 * 2 = 2 * 3 := by norm_num
      _ ≤ (p + 1) * (q + 1) * (p + q + 2) := Nat.mul_le_mul a (by omega)
  have h2 : 4 ≤ p ^ 2 + q ^ 2 + p * q + 3 * p + 3 * q := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · have : 1 ≤ q := by omega
      nlinarith
    · nlinarith
  have h3 : 1 ≤ colorIndex p q := by
    rw [colorIndex, Nat.le_div_iff_mul_le (by norm_num)]
    calc 1 * 12 = 3 * 4 := by norm_num
      _ ≤ colorDim p q * (p ^ 2 + q ^ 2 + p * q + 3 * p + 3 * q) := Nat.mul_le_mul h1 h2
  omega

/-- **Handedness is the statement that matter is not conserved by the forces.** The simple factors distinguish the content
from its conjugate if and only if some matter number is changed by one of them. -/
theorem handed_iff_matter_changes (M : Multiset (Field ι)) : Handed M ↔ MatterChanges M := by
  classical
  constructor
  · rintro ⟨p, q, t, hne⟩
    have hpq : p ≠ q := by
      rintro rfl
      exact hne rfl
    refine ⟨fun l => (if l = (p, q, t) then 1 else 0) - (if l = (q, p, t) then 1 else 0), fun l => ?_, Or.inl ?_⟩
    · obtain ⟨a, b, c⟩ := l
      simp only [swapLabels, Prod.mk.injEq]
      have e1 : (if b = p ∧ a = q ∧ c = t then (1 : ℤ) else 0) = if a = q ∧ b = p ∧ c = t then 1 else 0 :=
        if_congr (by tauto) rfl rfl
      have e2 : (if b = q ∧ a = p ∧ c = t then (1 : ℤ) else 0) = if a = p ∧ b = q ∧ c = t then 1 else 0 :=
        if_congr (by tauto) rfl rfl
      rw [e1, e2]
      ring
    · have key : ∀ S : Multiset (Field ι),
          byColor (fun l => (if l = (p, q, t) then 1 else 0) - (if l = (q, p, t) then 1 else 0)) S =
            ((number S p q t : ℤ) - number S q p t) * (colorIndex p q * (t + 1) : ℕ) := by
        intro S
        induction S using Multiset.induction_on with
        | empty => simp [byColor, number]
        | cons f S ih =>
          have hs : byColor (fun l => (if l = (p, q, t) then 1 else 0) - (if l = (q, p, t) then 1 else 0)) (f ::ₘ S) =
              ((if f.labels = (p, q, t) then (1 : ℤ) else 0) - (if f.labels = (q, p, t) then 1 else 0)) * f.gluon +
                byColor (fun l => (if l = (p, q, t) then 1 else 0) - (if l = (q, p, t) then 1 else 0)) S := by
            simp [byColor]
          rw [hs, ih, number_cons, number_cons]
          by_cases a : f.p = p ∧ f.q = q ∧ f.t = t
          · have b : ¬ (f.p = q ∧ f.q = p ∧ f.t = t) := fun h => hpq (a.1.symm.trans h.1)
            have ga : f.gluon = colorIndex p q * (t + 1) := (size_eq f a).2.2.2
            rw [if_pos a, if_neg b, if_pos (by simp [Field.labels, a]), if_neg (by simpa [Field.labels] using b), ga]
            push_cast
            ring
          · by_cases b : f.p = q ∧ f.q = p ∧ f.t = t
            · have gb : f.gluon = colorIndex p q * (t + 1) := by
                rw [(size_eq f b).2.2.2, colorIndex_swap]
              rw [if_neg a, if_pos b, if_neg (by simpa [Field.labels] using a), if_pos (by simp [Field.labels, b]), gb]
              push_cast
              ring
            · rw [if_neg a, if_neg b, if_neg (by simpa [Field.labels] using a), if_neg (by simpa [Field.labels] using b)]
              push_cast
              ring
      rw [key]
      refine mul_ne_zero (sub_ne_zero.2 fun h => hne (by exact_mod_cast h)) ?_
      have := colorIndex_pos hpq
      exact_mod_cast Nat.mul_ne_zero this (Nat.succ_ne_zero t)
  · rintro ⟨X, hX, h⟩
    by_contra hh
    rcases h with h | h
    · refine h (sum_eq_zero_of_not_handed (φ := fun l => X l * (colorIndex l.1 l.2.1 * (l.2.2 + 1) : ℕ)) hh fun l => ?_)
      rw [hX]
      simp only [swapLabels]
      rw [colorIndex_swap]
      ring
    · refine h (sum_eq_zero_of_not_handed (φ := fun l => X l * (colorDim l.1 l.2.1 * weakIndex l.2.2 : ℕ)) hh fun l => ?_)
      rw [hX]
      simp only [swapLabels]
      rw [colorDim_swap]
      ring

/-- The number of quarks: 1 for a triplet, -1 for an antitriplet. -/
def quarkNumber (l : ℕ × ℕ × ℕ) : ℤ := if l.1 = 1 ∧ l.2.1 = 0 then 1 else if l.1 = 0 ∧ l.2.1 = 1 then -1 else 0

/-- **One generation.** The weak factor changes the number of quarks by 3 for winding number 1, that is, by one baryon.
SU(3) does not change it. -/
theorem quarks_in_a_generation (v : ι → ℝ) :
    byWeak quarkNumber (content (generation v)) = 3 ∧ byColor quarkNumber (content (generation v)) = 0 := by
  rw [content_generation]
  constructor <;> simp only [byWeak, byColor, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton] <;>
  · simp [generation, Field.labels, quarkNumber, Field.doublets, Field.gluon]
    try decide

/-- **From matter to the Standard Model.** Let the remainder consist of an odd number of identical copies, three or more,
without anomaly, and let the forces change some matter number. Then there are at least 12 + 15 N kinds of states, and only
the Standard Model with N generations has this number. -/
theorem generations_from_matter {κ : Type} [Fintype κ] [Fintype ι] {N : ℕ} (hodd : Odd N) (h2 : 2 ≤ N) {F : κ → Field ι}
    (hA : AnomalyFree (copies N F)) (hr : Remainder (N • content F)) (hm : MatterChanges (content F)) :
    12 + 15 * N ≤ 11 + Fintype.card ι + N * components F ∧
      (11 + Fintype.card ι + N * components F = 12 + 15 * N ↔ Fintype.card ι = 1 ∧ OneGeneration (content F)) :=
  generations hodd h2 hA hr ((handed_iff_matter_changes _).2 hm)

end Paper2
