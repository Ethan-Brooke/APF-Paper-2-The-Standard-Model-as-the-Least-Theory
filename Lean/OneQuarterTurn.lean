/-
The requirements in terms of the quarter turn.

* If the number i is a real linear combination of the gauge transformations on two fields, the same one for both, then the
  representation of one is not the conjugate of the other. With one field in both places this says that a field is not
  its own conjugate. So no mass term is invariant.
* If the simple factors tell a content from its conjugate, then some field feels two simple factors, or there are at least
  27 components. The case of SU(3) is treated here.
* One generation of the Standard Model is therefore the least content, for one copy as well. That there is a second simple
  factor and a field that feels both does not have to be assumed.
-/
import TheNextContent
import EachConditionIsNeeded
import Mathlib.Data.Complex.BigOperators

set_option autoImplicit false

namespace Paper2

/-! ## One quarter turn excludes mass terms -/

section Turn

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W] {K : Type}

/-- **One quarter turn.** Let `ρ k` and `σ k` be the actions of the gauge transformations on two fields. Let finitely many
of them, with real coefficients, add up to the multiplication by `i` on both fields. Then an antilinear map that commutes
with the gauge transformations vanishes: the second field is not the conjugate of the first. For `σ = ρ` the field is not
its own conjugate. -/
theorem one_quarter_turn (ρ : K → V → V) (σ : K → W → W) (s : Finset K) (c : K → ℝ)
    (hρ : ∀ v, ∑ k ∈ s, (c k : ℂ) • ρ k v = Complex.I • v) (hσ : ∀ w, ∑ k ∈ s, (c k : ℂ) • σ k w = Complex.I • w)
    (T : V →ₛₗ[starRingEnd ℂ] W) (hT : ∀ k v, T (ρ k v) = σ k (T v)) : ∀ v, T v = 0 := by
  intro v
  have h1 : T (Complex.I • v) = -(Complex.I • T v) := by
    rw [LinearMap.map_smulₛₗ, Complex.conj_I, neg_smul]
  have h2 : T (Complex.I • v) = Complex.I • T v := by
    rw [← hρ v, map_sum, ← hσ (T v)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.map_smulₛₗ, Complex.conj_ofReal, hT]
  have h3 : (2 * Complex.I) • T v = 0 := by
    rw [mul_smul, two_smul]
    nth_rewrite 1 [← h2]
    rw [h1, neg_add_cancel]
  have hne : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  calc T v = ((2 * Complex.I)⁻¹ * (2 * Complex.I)) • T v := by rw [inv_mul_cancel₀ hne, one_smul]
    _ = 0 := by rw [mul_smul, h3, smul_zero]

end Turn

variable {ι : Type}

/-! ## Contents of SU(3) alone -/

/-- As `small_cases`, for fields with color and without weak charge, with at most 26 components. -/
theorem small_colors (P : ℕ → ℕ → Prop) (H : ∀ p q : Fin 6, colorDim p q ≤ 26 → P p q) (f : Field ι) (ht : f.t = 0)
    (h : f.size ≤ 26) : P f.p f.q := by
  have h1 : f.size = colorDim f.p f.q := by rw [Field.size, ht, zero_add, mul_one]
  have h3 := le_colorDim f.p f.q
  have h5 : f.p + f.q < 6 := by
    by_contra hc
    rw [not_lt] at hc
    have : 7 * 8 / 2 ≤ (f.p + f.q + 1) * (f.p + f.q + 2) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    omega
  obtain ⟨p1, p2⟩ : f.p < 6 ∧ f.q < 6 := by omega
  exact H ⟨_, p1⟩ ⟨_, p2⟩ (by rw [← h1]; exact h)

/-- The fields of SU(3) alone with complex representations and at most 26 components. -/
theorem color_list (f : Field ι) (ht : f.t = 0) (hpq : f.p ≠ f.q) (h : f.size ≤ 26) :
    ((f.p = 1 ∧ f.q = 0 ∧ f.size = 3 ∧ f.cubic = 1) ∨ (f.p = 0 ∧ f.q = 1 ∧ f.size = 3 ∧ f.cubic = -1)) ∨
    ((f.p = 2 ∧ f.q = 0 ∧ f.size = 6 ∧ f.cubic = 7) ∨ (f.p = 0 ∧ f.q = 2 ∧ f.size = 6 ∧ f.cubic = -7)) ∨
    ((f.p = 3 ∧ f.q = 0 ∧ f.size = 10 ∧ f.cubic = 27) ∨ (f.p = 0 ∧ f.q = 3 ∧ f.size = 10 ∧ f.cubic = -27)) ∨
    ((f.p = 2 ∧ f.q = 1 ∧ f.size = 15 ∧ f.cubic = 14) ∨ (f.p = 1 ∧ f.q = 2 ∧ f.size = 15 ∧ f.cubic = -14)) ∨
    ((f.size = 15 ∧ (f.cubic = 77 ∨ f.cubic = -77)) ∨ (21 ≤ f.size ∧ (30 ≤ f.cubic ∨ f.cubic ≤ -30))) := by
  have key := small_colors (fun p q => p ≠ q →
    ((p = 1 ∧ q = 0 ∧ colorDim p q = 3 ∧ colorCubic p q = 1) ∨ (p = 0 ∧ q = 1 ∧ colorDim p q = 3 ∧ colorCubic p q = -1)) ∨
    ((p = 2 ∧ q = 0 ∧ colorDim p q = 6 ∧ colorCubic p q = 7) ∨ (p = 0 ∧ q = 2 ∧ colorDim p q = 6 ∧ colorCubic p q = -7)) ∨
    ((p = 3 ∧ q = 0 ∧ colorDim p q = 10 ∧ colorCubic p q = 27) ∨
      (p = 0 ∧ q = 3 ∧ colorDim p q = 10 ∧ colorCubic p q = -27)) ∨
    ((p = 2 ∧ q = 1 ∧ colorDim p q = 15 ∧ colorCubic p q = 14) ∨
      (p = 1 ∧ q = 2 ∧ colorDim p q = 15 ∧ colorCubic p q = -14)) ∨
    ((colorDim p q = 15 ∧ (colorCubic p q = 77 ∨ colorCubic p q = -77)) ∨
      (21 ≤ colorDim p q ∧ (30 ≤ colorCubic p q ∨ colorCubic p q ≤ -30)))) (by decide) f ht h hpq
  have h1 : f.size = colorDim f.p f.q := by rw [Field.size, ht, zero_add, mul_one]
  have h2 : f.cubic = colorCubic f.p f.q := by rw [Field.cubic, ht]; push_cast; ring
  rw [h1, h2]
  exact key

/-- With at most 16 components, and none with 10 or more, the anomaly is at most 7/6 of the number of components. -/
theorem seven_sixths (M : Multiset (Field ι)) (h : ∀ g ∈ M, g.t = 0 ∧ g.p ≠ g.q ∧ g.size ≤ 9) :
    -(7 * sz M : ℤ) ≤ 6 * cb M ∧ 6 * cb M ≤ 7 * sz M := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons f R ih =>
    have h1 := h f (Multiset.mem_cons_self f R)
    have h2 := ih fun g hg => h g (Multiset.mem_cons_of_mem hg)
    have h3 := color_list f h1.1 h1.2.1 (by omega)
    rw [sz_cons, cb_cons]
    push_cast
    omega

/-- **SU(3) alone.** A content without anomaly in which every field has a complex representation of SU(3) and no two have
conjugate ones has at least 27 components. -/
theorem twenty_seven {M : Multiset (Field ι)} (hne : M ≠ 0) (hc : cb M = 0) (ht : ∀ f ∈ M, f.t = 0)
    (hown : ∀ f ∈ M, f.p ≠ f.q) (hpair : ∀ f ∈ M, ∀ g ∈ M, ¬ (g.p = f.q ∧ g.q = f.p)) : 27 ≤ sz M := by
  by_contra hn
  have small : ∀ g ∈ M, g.size ≤ 26 := fun g hg => by
    have := size_le_of_mem hg
    omega
  have list := fun g (hg : g ∈ M) => color_list g (ht g hg) (hown g hg) (small g hg)
  by_cases big : ∃ f ∈ M, 10 ≤ f.size
  · obtain ⟨f, hf, h10⟩ := big
    obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hf
    have hc' := hc
    have hn' := hn
    rw [hR, cb_cons] at hc'
    rw [hR, sz_cons] at hn'
    by_cases two : ∃ g ∈ R, 10 ≤ g.size
    · obtain ⟨g, hg, g10⟩ := two
      have hgM : g ∈ M := by rw [hR]; exact Multiset.mem_cons_of_mem hg
      obtain ⟨S, rfl⟩ := Multiset.exists_cons_of_mem hg
      rw [cb_cons] at hc'
      rw [sz_cons] at hn'
      have lS := seven_sixths S fun x hx => by
        have hxM : x ∈ M := by
          rw [hR]
          exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)
        have := size_le_of_mem hx
        exact ⟨ht x hxM, hown x hxM, by omega⟩
      have lf := list f hf
      have lg := list g hgM
      have np := hpair f hf g hgM
      omega
    · have lR := seven_sixths R fun x hx => by
        have hxM : x ∈ M := by rw [hR]; exact Multiset.mem_cons_of_mem hx
        have : ¬ 10 ≤ x.size := fun h => two ⟨x, hx, h⟩
        exact ⟨ht x hxM, hown x hxM, by omega⟩
      have lf := list f hf
      omega
  · have list9 : ∀ g ∈ M, ((g.p = 1 ∧ g.q = 0 ∧ g.size = 3 ∧ g.cubic = 1) ∨ (g.p = 0 ∧ g.q = 1 ∧ g.size = 3 ∧ g.cubic = -1)) ∨
        ((g.p = 2 ∧ g.q = 0 ∧ g.size = 6 ∧ g.cubic = 7) ∨ (g.p = 0 ∧ g.q = 2 ∧ g.size = 6 ∧ g.cubic = -7)) := by
      intro g hg
      have h1 : ¬ 10 ≤ g.size := fun h => big ⟨g, hg, h⟩
      have := list g hg
      omega
    by_cases six : ∃ f ∈ M, f.size = 6
    · obtain ⟨f, hf, h6⟩ := six
      obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hf
      have hc' := hc
      have hn' := hn
      rw [hR, cb_cons] at hc'
      rw [hR, sz_cons] at hn'
      have mem : ∀ x ∈ R, x ∈ M := fun x hx => by rw [hR]; exact Multiset.mem_cons_of_mem hx
      rcases (list9 f hf) with (h | h) | (h | h)
      · omega
      · omega
      · have low : ∀ (S : Multiset (Field ι)), (∀ x ∈ S, x ∈ M) → -(sz S : ℤ) ≤ 3 * cb S := by
          intro S
          induction S using Multiset.induction_on with
          | empty => intro _; simp
          | cons x S ih =>
            intro hS
            have h1 := ih fun y hy => hS y (Multiset.mem_cons_of_mem hy)
            have hxM := hS x (Multiset.mem_cons_self _ _)
            have h2 := list9 x hxM
            have h3 := hpair f hf x hxM
            rw [sz_cons, cb_cons]
            push_cast
            omega
        have := low R mem
        omega
      · have low : ∀ (S : Multiset (Field ι)), (∀ x ∈ S, x ∈ M) → 3 * cb S ≤ (sz S : ℤ) := by
          intro S
          induction S using Multiset.induction_on with
          | empty => intro _; simp
          | cons x S ih =>
            intro hS
            have h1 := ih fun y hy => hS y (Multiset.mem_cons_of_mem hy)
            have hxM := hS x (Multiset.mem_cons_self _ _)
            have h2 := list9 x hxM
            have h3 := hpair f hf x hxM
            rw [sz_cons, cb_cons]
            push_cast
            omega
        have := low R mem
        omega
    · obtain ⟨f, hf⟩ := Multiset.exists_mem_of_ne_zero hne
      obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hf
      have hc' := hc
      rw [hR, cb_cons] at hc'
      have mem : ∀ x ∈ R, x ∈ M := fun x hx => by rw [hR]; exact Multiset.mem_cons_of_mem hx
      have h6 : ∀ x ∈ M, x.size ≠ 6 := fun x hx h => six ⟨x, hx, h⟩
      rcases (list9 f hf) with (h | h) | (h | h)
      · have low : ∀ (S : Multiset (Field ι)), (∀ x ∈ S, x ∈ M) → 0 ≤ cb S := by
          intro S
          induction S using Multiset.induction_on with
          | empty => intro _; simp
          | cons x S ih =>
            intro hS
            have h1 := ih fun y hy => hS y (Multiset.mem_cons_of_mem hy)
            have hxM := hS x (Multiset.mem_cons_self _ _)
            have h2 := list9 x hxM
            have h3 := hpair f hf x hxM
            have h4 := h6 x hxM
            rw [cb_cons]
            omega
        have := low R mem
        omega
      · have low : ∀ (S : Multiset (Field ι)), (∀ x ∈ S, x ∈ M) → cb S ≤ 0 := by
          intro S
          induction S using Multiset.induction_on with
          | empty => intro _; simp
          | cons x S ih =>
            intro hS
            have h1 := ih fun y hy => hS y (Multiset.mem_cons_of_mem hy)
            have hxM := hS x (Multiset.mem_cons_self _ _)
            have h2 := list9 x hxM
            have h3 := hpair f hf x hxM
            have h4 := h6 x hxM
            rw [cb_cons]
            omega
        have := low R mem
        omega
      · exact absurd h.2.2.1 (h6 f hf)
      · exact absurd h.2.2.1 (h6 f hf)

/-! ## Simple factors that tell a content from its conjugate -/

/-- The number of fields with the labels `p`, `q`, `t`. -/
def number (M : Multiset (Field ι)) (p q t : ℕ) : ℕ := M.countP fun f => f.p = p ∧ f.q = q ∧ f.t = t

/-- As a representation of the simple factors SU(3) and SU(2), without the charges, the content is not equivalent to its
conjugate. -/
def Handed (M : Multiset (Field ι)) : Prop := ∃ p q t, number M p q t ≠ number M q p t

theorem number_cons (f : Field ι) (M : Multiset (Field ι)) (p q t : ℕ) :
    number (f ::ₘ M) p q t = number M p q t + if f.p = p ∧ f.q = q ∧ f.t = t then 1 else 0 := by
  rw [number, Multiset.countP_cons]
  rfl

theorem handed_of_self {f : Field ι} {M : Multiset (Field ι)} (h : f.p = f.q) (hh : Handed (f ::ₘ M)) : Handed M := by
  obtain ⟨p, q, t, hne⟩ := hh
  refine ⟨p, q, t, fun he => hne ?_⟩
  rw [number_cons, number_cons, he]
  congr 1
  refine if_congr ?_ rfl rfl
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨by omega, by omega, c⟩

theorem handed_of_pair {f g : Field ι} {M : Multiset (Field ι)} (h1 : g.p = f.q) (h2 : g.q = f.p) (h3 : g.t = f.t)
    (hh : Handed (f ::ₘ g ::ₘ M)) : Handed M := by
  obtain ⟨p, q, t, hne⟩ := hh
  refine ⟨p, q, t, fun he => hne ?_⟩
  rw [number_cons, number_cons, number_cons, number_cons, he]
  have a : (if f.p = p ∧ f.q = q ∧ f.t = t then 1 else 0) = (if g.p = q ∧ g.q = p ∧ g.t = t then 1 else 0) := by
    refine if_congr ?_ rfl rfl
    constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨by omega, by omega, by omega⟩
  have b : (if g.p = p ∧ g.q = q ∧ g.t = t then 1 else 0) = (if f.p = q ∧ f.q = p ∧ f.t = t then 1 else 0) := by
    refine if_congr ?_ rfl rfl
    constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨by omega, by omega, by omega⟩
  rw [a, b]
  ring

theorem cubic_self {f : Field ι} (h : f.p = f.q) : f.cubic = 0 := by
  have := colorCubic_swap f.p f.p
  rw [Field.cubic, ← h]
  have h0 : colorCubic f.p f.p = 0 := by omega
  rw [h0, zero_mul]

theorem cubic_pair {f g : Field ι} (h1 : g.p = f.q) (h2 : g.q = f.p) (h3 : g.t = f.t) : g.cubic = -f.cubic := by
  rw [Field.cubic, Field.cubic, h1, h2, h3, colorCubic_swap]
  ring

/-- **A second simple factor is needed for a small content.** If SU(3) and SU(2) tell a content without anomaly from its
conjugate, some field feels both, or there are at least 27 components. -/
theorem feels_both_or_twenty_seven : ∀ (n : ℕ) (M : Multiset (Field ι)), Multiset.card M = n → cb M = 0 → Handed M →
    (∃ f ∈ M, (f.p ≠ 0 ∨ f.q ≠ 0) ∧ f.t ≠ 0) ∨ 27 ≤ sz M := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M hM hc hh
    by_cases both : ∃ f ∈ M, (f.p ≠ 0 ∨ f.q ≠ 0) ∧ f.t ≠ 0
    · exact Or.inl both
    right
    by_cases self : ∃ f ∈ M, f.p = f.q
    · obtain ⟨f, hf, h⟩ := self
      obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hf
      rw [cb_cons, cubic_self h, zero_add] at hc
      rw [Multiset.card_cons] at hM
      rcases ih (Multiset.card R) (by omega) R rfl hc (handed_of_self h hh) with ⟨g, hg, hb⟩ | h27
      · exact absurd ⟨g, Multiset.mem_cons_of_mem hg, hb⟩ both
      · rw [sz_cons]
        omega
    by_cases pair : ∃ f ∈ M, ∃ g ∈ M, g.p = f.q ∧ g.q = f.p ∧ g.t = f.t
    · obtain ⟨f, hf, g, hg, h1, h2, h3⟩ := pair
      obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hf
      have hgR : g ∈ R := by
        rcases Multiset.mem_cons.1 hg with rfl | h
        · exact absurd ⟨g, hg, h1⟩ self
        · exact h
      obtain ⟨S, rfl⟩ := Multiset.exists_cons_of_mem hgR
      rw [cb_cons, cb_cons, cubic_pair h1 h2 h3, add_neg_cancel_left] at hc
      rw [Multiset.card_cons, Multiset.card_cons] at hM
      rcases ih (Multiset.card S) (by omega) S rfl hc (handed_of_pair h1 h2 h3 hh) with ⟨x, hx, hb⟩ | h27
      · exact absurd ⟨x, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx), hb⟩ both
      · rw [sz_cons, sz_cons]
        omega
    have t0 : ∀ f ∈ M, f.t = 0 := by
      intro f hf
      by_contra ht
      refine both ⟨f, hf, ?_, ht⟩
      by_contra hpq
      rw [not_or, not_not, not_not] at hpq
      exact self ⟨f, hf, by omega⟩
    refine twenty_seven ?_ hc t0 (fun f hf h => self ⟨f, hf, h⟩) fun f hf g hg h =>
      pair ⟨f, hf, g, hg, h.1, h.2, by rw [t0 f hf, t0 g hg]⟩
    rintro rfl
    obtain ⟨p, q, t, hne⟩ := hh
    exact hne rfl

/-! ## One generation as the least content -/

/-- No mass term in the strict form: no two fields of a copy, and no field with itself, are conjugate. This is what one
quarter turn requires, for one copy as well. -/
def OneTurn {κ : Type} (F : κ → Field ι) : Prop := ∀ a b, ¬ IsConj (F a) (F b)

/-- **One generation.** Let SU(3) x SU(2) and factors U(1) act on an odd number of identical copies, one copy included.
If the anomalies cancel, the strict form of the absence of mass terms holds and the simple factors tell the content from
its conjugate, a copy has at least 15 components, and 15 only if it is one generation of the Standard Model. -/
theorem one_generation {κ : Type} [Fintype κ] {N : ℕ} (hodd : Odd N) {F : κ → Field ι} (hA : AnomalyFree (copies N F))
    (h1 : OneTurn F) (hh : Handed (content F)) :
    15 ≤ components F ∧ (components F = 15 ↔ OneGeneration (content F)) := by
  have hown : ∀ f ∈ content F, ¬ IsConj f f := by
    intro f hf
    obtain ⟨a, rfl⟩ := mem_content.1 hf
    exact h1 a a
  have hg : Good (content F) := by
    refine ⟨balanced_of_copies hodd hA, fun f hf g hg _ => ?_⟩
    obtain ⟨a, rfl⟩ := mem_content.1 hf
    obtain ⟨b, rfl⟩ := mem_content.1 hg
    exact h1 a b
  have hsmall : components F ≤ 15 → OneGeneration (content F) := by
    intro hs
    rw [components_eq] at hs
    rcases feels_both_or_twenty_seven _ (content F) rfl hg.cubic hh with ⟨f, hf, a, b⟩ | h27
    · rcases the_field_that_feels_both hg.cubic hs hf a b with hq | hq
      · exact Or.inl (is_generation hg hown hf hq hs)
      · exact Or.inr (is_generation hg.conj (not_isConj_self_conj hown) (Multiset.mem_map_of_mem _ hf)
          (Is_conj hq) (by rw [sz_conj]; exact hs))
    · omega
  have hback : OneGeneration (content F) → components F = 15 := fun h => by
    rw [components_eq]
    exact size_of_one_generation h
  refine ⟨?_, fun he => hsmall he.le, hback⟩
  by_contra hn
  have := hback (hsmall (by omega))
  omega

/-- Without a factor U(1) at least 18 components are needed. -/
theorem one_generation_without_charges [IsEmpty ι] {κ : Type} [Fintype κ] {N : ℕ} (hodd : Odd N) {F : κ → Field ι}
    (hA : AnomalyFree (copies N F)) (h1 : OneTurn F) (hh : Handed (content F)) : 18 ≤ components F := by
  by_contra hn
  have hb := balanced_of_copies hodd hA
  have own : ∀ f ∈ content F, f.p ≠ f.q := by
    intro f hf e
    obtain ⟨a, rfl⟩ := mem_content.1 hf
    exact h1 a a ⟨e, e.symm, rfl, fun i => isEmptyElim i⟩
  have pair : ∀ f ∈ content F, ∀ g ∈ content F, ¬ (g.p = f.q ∧ g.q = f.p ∧ g.t = f.t) := by
    intro f hf g hg e
    obtain ⟨a, rfl⟩ := mem_content.1 hf
    obtain ⟨b, rfl⟩ := mem_content.1 hg
    exact h1 a b ⟨e.1, e.2.1, e.2.2, fun i => isEmptyElim i⟩
  rw [components_eq] at hn
  rcases feels_both_or_twenty_seven _ (content F) rfl hb.cubic hh with ⟨f, hf, a, b⟩ | h27
  · have hq : f.Is 1 0 1 ∨ f.Is 0 1 1 := by
      obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hf
      have hc := hb.cubic
      have hn' := hn
      rw [hR, cb_cons] at hc
      rw [hR, sz_cons] at hn'
      exact only_quark_doublet f R b (own _ hf) (by omega) hc
    rcases hq with hq | hq
    · exact hn (eighteen hb.cubic hb.even own pair hf hq)
    · have := eighteen (M := (content F).map Field.conj) hb.conj.cubic hb.conj.even
        (fun f hf => by
          obtain ⟨g, hg', rfl⟩ := Multiset.mem_map.1 hf
          exact fun e => own g hg' e.symm)
        (fun f hf g hg' e => by
          obtain ⟨f', hf', rfl⟩ := Multiset.mem_map.1 hf
          obtain ⟨g', hg'', rfl⟩ := Multiset.mem_map.1 hg'
          exact pair f' hf' g' hg'' ⟨e.2.1, e.1, e.2.2⟩)
        (Multiset.mem_map_of_mem _ hf) (Is_conj hq)
      rw [sz_conj] at this
      exact hn this
  · omega

/-- **The number of kinds.** Under the same conditions there are at least 12 + 15 N kinds of states, for one copy 27, and
this number is attained only by the Standard Model with N generations. -/
theorem least_kinds {κ : Type} [Fintype κ] [Fintype ι] {N : ℕ} (hodd : Odd N) {F : κ → Field ι}
    (hA : AnomalyFree (copies N F)) (h1 : OneTurn F) (hh : Handed (content F)) :
    12 + 15 * N ≤ 11 + Fintype.card ι + N * components F ∧
      (11 + Fintype.card ι + N * components F = 12 + 15 * N ↔ Fintype.card ι = 1 ∧ OneGeneration (content F)) := by
  obtain ⟨h15, hone⟩ := one_generation hodd hA h1 hh
  have hN : 1 ≤ N := by
    rcases hodd with ⟨m, rfl⟩
    omega
  have hn : N * 15 ≤ N * components F := Nat.mul_le_mul_left N h15
  by_cases hk : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hk
    have h18 : N * 18 ≤ N * components F := Nat.mul_le_mul_left N (one_generation_without_charges hodd hA h1 hh)
    exact ⟨by omega, ⟨fun he => by omega, fun he => by omega⟩⟩
  · refine ⟨by omega, ⟨fun he => ?_, fun ⟨a, b⟩ => ?_⟩⟩
    · have h2 : components F = 15 := by
        by_contra hne
        have : N * 16 ≤ N * components F := Nat.mul_le_mul_left N (by omega)
        omega
      rw [h2] at he
      exact ⟨by omega, hone.1 h2⟩
    · rw [hone.2 b]
      omega

/-- **No copies assumed.** For any content without anomaly, with the strict form of the absence of mass terms, that the
simple factors tell from its conjugate, there are at least 27 kinds of states, and 27 only for one generation. -/
theorem the_least_content {κ : Type} [Fintype κ] [Fintype ι] {F : κ → Field ι} (hA : AnomalyFree F) (h1 : OneTurn F)
    (hh : Handed (content F)) :
    27 ≤ 11 + Fintype.card ι + components F ∧
      (11 + Fintype.card ι + components F = 27 ↔ Fintype.card ι = 1 ∧ OneGeneration (content F)) := by
  have hc : AnomalyFree (copies 1 F) := by
    refine ⟨?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j k => ?_⟩ <;>
      simp only [copies, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul]
    · exact hA.color
    · exact hA.witten
    · exact hA.gluons i
    · exact hA.weak i
    · exact hA.gravity i
    · exact hA.charges i j k
  simpa using least_kinds odd_one hc h1 hh

/-- **SU(3) as the only simple factor.** Then there are at least 27 components. -/
theorem color_alone {M : Multiset (Field ι)} (ht : ∀ f ∈ M, f.t = 0) (hc : cb M = 0) (hh : Handed M) : 27 ≤ sz M := by
  rcases feels_both_or_twenty_seven _ M rfl hc hh with ⟨f, hf, _, h⟩ | h
  · exact absurd (ht f hf) h
  · exact h

/-- Two contents of SU(3) alone with 27 components, given by the labels: a sextet with seven antitriplets, and the
representation (2,1) of dimension 15 with two conjugate sextets. The anomaly is zero and no field is conjugate to another
or to itself. -/
def sextetAndTriplets : List (ℕ × ℕ) := [(2, 0), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)]
def fifteenAndSextets : List (ℕ × ℕ) := [(2, 1), (0, 2), (0, 2)]

theorem color_alone_attains : ∀ M ∈ [sextetAndTriplets, fifteenAndSextets],
    (M.map fun f => colorDim f.1 f.2).sum = 27 ∧ (M.map fun f => colorCubic f.1 f.2).sum = 0 ∧
      ∀ f ∈ M, ∀ g ∈ M, ¬ (g.1 = f.2 ∧ g.2 = f.1) := by decide

/-- The costs of the three theories that remain, with 12, 11 and 8 generators and 15, 18 and 27 components in each of `N`
copies, order themselves in the same way: a generator that costs less than `3 N` components decides for the first. -/
theorem three_candidates {g f N : ℝ} :
    (12 * g + 15 * N * f < 11 * g + 18 * N * f ↔ g < 3 * N * f) ∧
    (12 * g + 15 * N * f < 8 * g + 27 * N * f ↔ g < 3 * N * f) ∧
    (8 * g + 27 * N * f < 11 * g + 18 * N * f ↔ 3 * N * f < g) := by
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- A generation meets the conditions. -/
theorem generation_is_handed {v : ι → ℝ} (hv : v ≠ 0) :
    OneTurn (generation v) ∧ Handed (content (generation v)) := by
  constructor
  · intro a b hc
    have h := (generation_meets hv 2).chiral.pair (⟨0, by omega⟩, a) (⟨1, by omega⟩, b) (fun hab => by
      have := congrArg (fun x => x.1.val) hab
      simp at this)
    exact h hc
  · refine ⟨1, 0, 1, ?_⟩
    rw [content_generation]
    have : ∀ x : Field ι, ({x} : Multiset (Field ι)) = x ::ₘ 0 := fun x => rfl
    rw [this]
    simp only [number_cons]
    change _ ≠ _
    simp [number, generation]

/-! ## The feature is needed -/

/-- Three fields of SU(2) x U(1), given by dimension and charge. -/
def tripletQuartetSinglet : List (ℤ × ℤ) := [(3, -5), (4, 2), (1, 7)]

/-- SU(2) x U(1) with a triplet, a quartet and a singlet: an even number of doublets, no anomaly, and no field that is
conjugate to another or to itself. It has 4 + 8 = 12 kinds of states. SU(2) alone does not tell it from its conjugate. -/
theorem without_handedness :
    Even (tripletQuartetSinglet.map fun f => indexOfDim f.1).sum ∧
    (tripletQuartetSinglet.map fun f => indexOfDim f.1 * f.2).sum = 0 ∧
    (tripletQuartetSinglet.map fun f => f.1 * f.2).sum = 0 ∧
    (tripletQuartetSinglet.map fun f => f.1 * f.2 ^ 3).sum = 0 ∧
    (∀ f ∈ tripletQuartetSinglet, ∀ g ∈ tripletQuartetSinglet, ¬ (g.1 = f.1 ∧ g.2 = -f.2)) ∧
    (tripletQuartetSinglet.map fun f => f.1).sum = 8 := by decide

/-- A single factor U(1) with five fields: one quarter turn, no anomaly, and no simple factor at all. -/
theorem five_charges : ([1, 5, -7, -8, 9] : List ℤ).sum = 0 ∧ (([1, 5, -7, -8, 9] : List ℤ).map (· ^ 3)).sum = 0 ∧
    ∀ y ∈ ([1, 5, -7, -8, 9] : List ℤ), -y ∉ ([1, 5, -7, -8, 9] : List ℤ) := by decide

/-- The charges of (3,2), (3,2), (3*,2), (3*,2). -/
def onlyTheCharges : List (ℤ × ℤ) := [(1, -8), (1, 8), (-1, -7), (-1, 7)]

/-- **Handedness does not follow from the other requirements.** SU(3) x SU(2) x U(1) with two fields (3,2) of the charges
-8 and 8 and two fields (3*,2) of the charges -7 and 7: the sums of the anomalies vanish, there are twelve doublets, and
no two fields are conjugate. Without the charges the content is its own conjugate. -/
theorem only_the_charges_differ :
    (onlyTheCharges.map fun f => 2 * f.1).sum = 0 ∧ (onlyTheCharges.map fun f => f.2).sum = 0 ∧
    (onlyTheCharges.map fun f => f.2 ^ 3).sum = 0 ∧ Even (3 * onlyTheCharges.length) ∧
    (∀ f ∈ onlyTheCharges, ∀ g ∈ onlyTheCharges, ¬ (g.1 = -f.1 ∧ g.2 = -f.2)) ∧
    (onlyTheCharges.map fun f => f.1).count 1 = (onlyTheCharges.map fun f => f.1).count (-1) := by decide

end Paper2
