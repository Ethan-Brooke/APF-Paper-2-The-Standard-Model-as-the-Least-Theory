/-
Which of the conditions on the charges is needed for the bound of Theorem S8, and which only for its case of equality.

* The mixed anomalies with SU(3) and SU(2) are needed for the bound: without them 14 components are enough.
* Of the mixed gravitational anomaly and the anomaly of three charges either one is enough for the bound. If both are
  omitted, a generation without the electron, with 14 components, meets the rest.
* Both are needed for the hypercharges: if one of them is omitted, there is a content with 15 components that is not a
  generation.
-/
import EachConditionIsNeeded
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

namespace Paper2

variable {ι : Type}

/-- The anomalies in which a simple factor takes part: the cubic one of SU(3), the one of Witten, and the mixed ones of
the charges with SU(3) and with SU(2). -/
structure WithAGroup {κ : Type} [Fintype κ] (F : κ → Field ι) : Prop where
  color : ∑ a, (F a).cubic = 0
  witten : Even (∑ a, (F a).doublets)
  gluons : ∀ i, ∑ a, ((F a).gluon : ℝ) * (F a).y i = 0
  weak : ∀ i, ∑ a, ((F a).doublets : ℝ) * (F a).y i = 0

/-- The mixed gravitational anomaly vanishes. -/
def Gravity {κ : Type} [Fintype κ] (F : κ → Field ι) : Prop := ∀ i, ∑ a, ((F a).size : ℝ) * (F a).y i = 0

/-- The anomaly of three charges vanishes. -/
def ThreeCharges {κ : Type} [Fintype κ] (F : κ → Field ι) : Prop :=
  ∀ i j k, ∑ a, ((F a).size : ℝ) * ((F a).y i * (F a).y j * (F a).y k) = 0

theorem anomalyFree_iff_three {κ : Type} [Fintype κ] (F : κ → Field ι) :
    AnomalyFree F ↔ WithAGroup F ∧ Gravity F ∧ ThreeCharges F :=
  ⟨fun h => ⟨⟨h.color, h.witten, h.gluons, h.weak⟩, h.gravity, h.charges⟩,
    fun h => ⟨h.1.color, h.1.witten, h.1.gluons, h.1.weak, h.2.1, h.2.2⟩⟩

/-! ## The bound with one of the two -/

/-- `WithAGroup` for the content of one copy. -/
structure Part (M : Multiset (Field ι)) : Prop where
  cubic : cb M = 0
  even : Even (db M)
  gluons : ∀ i, (M.map fun f => (f.gluon : ℝ) * f.y i).sum = 0
  weak : ∀ i, (M.map fun f => (f.doublets : ℝ) * f.y i).sum = 0

/-- One of the two remaining conditions. -/
def OneOfTwo (M : Multiset (Field ι)) : Prop :=
  (∀ i, (M.map fun f => (f.size : ℝ) * f.y i).sum = 0) ∨
    ∀ i, (M.map fun f => (f.size : ℝ) * (f.y i * f.y i * f.y i)).sum = 0

theorem sum_conj_neg (M : Multiset (Field ι)) (w : Field ι → ℝ) (h : ∀ f : Field ι, w f.conj = -w f)
    (h0 : (M.map w).sum = 0) : ((M.map Field.conj).map w).sum = 0 := by
  rw [Multiset.map_map]
  have : (M.map (w ∘ Field.conj)).sum = -(M.map w).sum := by
    rw [← Multiset.sum_map_neg]
    exact congrArg _ (Multiset.map_congr rfl fun f _ => h f)
  rw [this, h0, neg_zero]

theorem Part.conj {M : Multiset (Field ι)} (h : Part M) : Part (M.map Field.conj) where
  cubic := by rw [cb_conj, h.cubic, neg_zero]
  even := by rw [db_conj]; exact h.even
  gluons i := sum_conj_neg M _ (fun f => by rw [gluon_conj, conj_y]; ring) (h.gluons i)
  weak i := sum_conj_neg M _ (fun f => by rw [doublets_conj, conj_y]; ring) (h.weak i)

theorem OneOfTwo.conj {M : Multiset (Field ι)} (h : OneOfTwo M) : OneOfTwo (M.map Field.conj) := by
  rcases h with h | h
  · exact Or.inl fun i => sum_conj_neg M _ (fun f => by rw [size_conj, conj_y]; ring) (h i)
  · exact Or.inr fun i => sum_conj_neg M _ (fun f => by rw [size_conj, conj_y]; ring) (h i)

/-- As `with_a_lepton_doublet`, which does not use the two conditions on the charges alone. -/
theorem a_lepton_doublet {M : Multiset (Field ι)} (h : Part M) {f : Field ι} (hf : f ∈ M)
    (hq : f.Is 1 0 1) (hp : ∀ g ∈ M, ¬ IsConj f g) (hs : sz M ≤ 15) :
    ∃ u d l S, M = f ::ₘ u ::ₘ d ::ₘ l ::ₘ S ∧ u.Is 0 1 0 ∧ d.Is 0 1 0 ∧ l.Is 0 0 1 ∧ sz S ≤ 1 := by
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hf
  have hc := h.cubic
  rw [cb_cons] at hc
  rw [sz_cons] at hs
  rcases beside_the_doublet f R hq hs hc with ⟨g, S, rfl, hg, hS, hcS⟩ | ⟨u, d, S, rfl, hu, hd, hS, hcS⟩
  · exfalso
    refine hp g (by simp)
      ⟨by rw [hg.1, hq.2.1], by rw [hg.2.1, hq.1], by rw [hg.2.2, hq.2.2], fun i => ?_⟩
    have := h.gluons i
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
      sum_gluon_colorless (colorless_of_three hS hcS), (size_eq f hq).2.2.2, (size_eq g hg).2.2.2,
      show colorIndex 1 0 * (1 + 1) = 2 by decide, show colorIndex 0 1 * (1 + 1) = 2 by decide] at this
    push_cast at this
    linarith
  · have he := h.even
    rw [db_cons, db_cons, db_cons, (size_eq f hq).2.2.1, (size_eq u hu).2.2.1, (size_eq d hd).2.2.1,
      show colorDim 1 0 * weakIndex 1 = 3 by decide, show colorDim 0 1 * weakIndex 0 = 0 by decide] at he
    have hcl := colorless_of_three hS hcS
    by_cases hl : ∃ l ∈ S, ¬ Even l.doublets
    · obtain ⟨l, hl, hodd⟩ := hl
      obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hl
      have hl0 := hcl l hl
      rw [sz_cons] at hS
      have key := small_cases (fun p q t => p = 0 → q = 0 → colorDim p q * (t + 1) ≤ 3 →
        ¬ Even (colorDim p q * weakIndex t) → t = 1) (by decide) l (by omega) hl0.1 hl0.2 (by
          have : l.size ≤ 3 := by omega
          exact this) hodd
      have hl' : l.Is 0 0 1 := ⟨hl0.1, hl0.2, key⟩
      have := (size_eq l hl').1
      rw [show colorDim 0 0 * (1 + 1) = 2 by decide] at this
      exact ⟨u, d, l, T, rfl, hu, hd, hl', by omega⟩
    · have : Even (db S) := even_db fun g hg => by
        by_contra hn
        exact hl ⟨g, hg, hn⟩
      exfalso
      rw [zero_add, zero_add, Nat.even_add] at he
      exact absurd (he.2 this) (by decide)

/-- In a content of 14 components the doublet without color has no charge, if one of the two conditions holds. For the
anomaly of three charges this uses that a square is not negative. -/
theorem neutral_with_either {f u d l : Field ι} (h : Part (f ::ₘ u ::ₘ d ::ₘ l ::ₘ 0))
    (hx : OneOfTwo (f ::ₘ u ::ₘ d ::ₘ l ::ₘ 0))
    (hq : f.Is 1 0 1) (hu : u.Is 0 1 0) (hd : d.Is 0 1 0) (hl : l.Is 0 0 1) : ∀ i, l.y i = 0 := by
  obtain ⟨f1, -, f3, f4⟩ := size_eq f hq
  obtain ⟨u1, -, u3, u4⟩ := size_eq u hu
  obtain ⟨d1, -, d3, d4⟩ := size_eq d hd
  obtain ⟨l1, -, l3, l4⟩ := size_eq l hl
  rw [show colorDim 1 0 * (1 + 1) = 6 by decide] at f1
  rw [show colorDim 1 0 * weakIndex 1 = 3 by decide] at f3
  rw [show colorIndex 1 0 * (1 + 1) = 2 by decide] at f4
  rw [show colorDim 0 1 * (0 + 1) = 3 by decide] at u1 d1
  rw [show colorDim 0 1 * weakIndex 0 = 0 by decide] at u3 d3
  rw [show colorIndex 0 1 * (0 + 1) = 1 by decide] at u4 d4
  rw [show colorDim 0 0 * (1 + 1) = 2 by decide] at l1
  rw [show colorDim 0 0 * weakIndex 1 = 1 by decide] at l3
  rw [show colorIndex 0 0 * (1 + 1) = 0 by decide] at l4
  intro i
  have h1 := h.gluons i
  have h2 := h.weak i
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_zero, Multiset.sum_zero,
    f3, f4, u3, u4, d3, d4, l3, l4] at h1 h2
  push_cast at h1 h2
  rcases hx with hx | hx
  · have h3 := hx i
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_zero, Multiset.sum_zero, f1, u1, d1, l1] at h3
    push_cast at h3
    linarith
  · have h3 := hx i
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_zero, Multiset.sum_zero, f1, u1, d1, l1] at h3
    push_cast at h3
    have e1 : d.y i = -2 * f.y i - u.y i := by linarith
    have e2 : l.y i = -3 * f.y i := by linarith
    rw [e1, e2] at h3
    -- Q ((u + Q)^2 + 3 Q^2) = 0
    have h4 : f.y i * ((u.y i + f.y i) ^ 2 + 3 * f.y i ^ 2) = 0 := by nlinarith
    rw [e2]
    rcases mul_eq_zero.1 h4 with h5 | h5
    · rw [h5, mul_zero]
    · have : f.y i = 0 := by
        have a := sq_nonneg (u.y i + f.y i)
        have b := sq_nonneg (f.y i)
        exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
      rw [this, mul_zero]

/-- **The bound with one of the two.** For an odd number of copies, three or more, let the anomalies in which a simple
factor takes part vanish, and one of the two others. Then each copy has at least 15 components. -/
theorem fifteen_with_either {κ : Type} [Fintype κ] {N : ℕ} (hodd : Odd N) (h3 : 3 ≤ N) {F : κ → Field ι}
    (hboth : FeelsBoth F) (hA : WithAGroup (copies N F)) (hx : Gravity (copies N F) ∨ ThreeCharges (copies N F))
    (hm : NoMass (copies N F)) : 15 ≤ components F := by
  have hR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hZ : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have real : ∀ w : Field ι → ℝ, ∑ x, w (copies N F x) = 0 → ((content F).map w).sum = 0 := by
    intro w hw
    rw [sum_copies] at hw
    exact (mul_eq_zero.1 hw).resolve_left hR
  have hP : Part (content F) := by
    refine ⟨?_, ?_, fun i => real _ (hA.gluons i), fun i => real _ (hA.weak i)⟩
    · have := hA.color
      rw [sum_copies] at this
      exact (mul_eq_zero.1 this).resolve_left hZ
    · have := hA.witten
      rw [sum_copies] at this
      rcases Nat.even_mul.1 this with h1 | h1
      · exact absurd h1 (Nat.not_even_iff_odd.2 hodd)
      · exact h1
  have hO : OneOfTwo (content F) := hx.imp (fun h i => real _ (h i)) (fun h i => real _ (h i i i))
  have pair : ∀ f ∈ content F, ∀ g ∈ content F, ¬ IsConj f g := by
    intro f hf g hg hc
    obtain ⟨a, rfl⟩ := mem_content.1 hf
    obtain ⟨b, rfl⟩ := mem_content.1 hg
    refine hm.pair (⟨0, by omega⟩, a) (⟨1, by omega⟩, b) (fun hab => ?_) hc
    exact absurd (congrArg (fun x => x.1.val) hab) (by simp)
  have main : ∀ {M : Multiset (Field ι)} {f : Field ι}, Part M → OneOfTwo M →
      (∀ f ∈ M, ∀ g ∈ M, ¬ IsConj f g) → f ∈ M → f.Is 1 0 1 → sz M ≤ 14 → False := by
    intro M f hP hO hp hf hq hs
    obtain ⟨u, d, l, S, rfl, hu, hd, hl, -⟩ := a_lepton_doublet hP hf hq (hp f hf) (by omega)
    have f1 := (size_eq f hq).1.trans (show colorDim 1 0 * (1 + 1) = 6 by decide)
    have u1 := (size_eq u hu).1.trans (show colorDim 0 1 * (0 + 1) = 3 by decide)
    have d1 := (size_eq d hd).1.trans (show colorDim 0 1 * (0 + 1) = 3 by decide)
    have l1 := (size_eq l hl).1.trans (show colorDim 0 0 * (1 + 1) = 2 by decide)
    have hS : S = 0 := by
      apply eq_zero_of_sz
      rw [sz_cons, sz_cons, sz_cons, sz_cons] at hs
      omega
    subst hS
    have hy := neutral_with_either hP hO hq hu hd hl
    exact hp l (by simp) l (by simp)
      ⟨by rw [hl.1, hl.2.1], by rw [hl.1, hl.2.1], rfl, fun i => by rw [hy i, neg_zero]⟩
  by_contra hn
  rw [components_eq] at hn
  obtain ⟨a, h1, h2⟩ := hboth
  have ha : F a ∈ content F := mem_content.2 ⟨a, rfl⟩
  rcases the_field_that_feels_both hP.cubic (by omega) ha h1 h2 with hq | hq
  · exact main hP hO pair ha hq (by omega)
  · refine main hP.conj hO.conj ?_ (Multiset.mem_map_of_mem _ ha) (Is_conj hq) (by rw [sz_conj]; omega)
    intro f hf g hg hc
    obtain ⟨f', hf', rfl⟩ := Multiset.mem_map.1 hf
    obtain ⟨g', hg', rfl⟩ := Multiset.mem_map.1 hg
    refine pair f' hf' g' hg' ⟨hc.2.1, hc.1, hc.2.2.1, fun i => ?_⟩
    have := hc.2.2.2 i
    rw [conj_y, conj_y] at this
    linarith

/-! ## The examples -/

section Examples

/-- (3,2), (3bar,2) and two singlets with the charges 4, -7, 11, 7. -/
def mixedOmitted : Fin 4 → Field ι :=
  ![⟨1, 0, 1, fun _ => 4⟩, ⟨0, 1, 1, fun _ => -7⟩, ⟨0, 0, 0, fun _ => 11⟩, ⟨0, 0, 0, fun _ => 7⟩]

/-- **Without the mixed anomalies** with SU(3) and SU(2) 14 components are enough. -/
theorem without_the_mixed_anomalies [Nonempty ι] (N : ℕ) :
    FeelsBoth (mixedOmitted (ι := ι)) ∧ ∑ x, (copies N (mixedOmitted (ι := ι)) x).cubic = 0 ∧
      Even (∑ x, (copies N (mixedOmitted (ι := ι)) x).doublets) ∧ Gravity (copies N (mixedOmitted (ι := ι))) ∧
      ThreeCharges (copies N (mixedOmitted (ι := ι))) ∧ NoMass (copies N (mixedOmitted (ι := ι))) ∧
      components (mixedOmitted (ι := ι)) = 14 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have y0 : ∀ i, (mixedOmitted (ι := ι) 0).y i = 4 := fun _ => rfl
  have y1 : ∀ i, (mixedOmitted (ι := ι) 1).y i = -7 := fun _ => rfl
  have y2 : ∀ i, (mixedOmitted (ι := ι) 2).y i = 11 := fun _ => rfl
  have y3 : ∀ i, (mixedOmitted (ι := ι) 3).y i = 7 := fun _ => rfl
  have z0 : (mixedOmitted (ι := ι) 0).size = 6 := by change colorDim 1 0 * (1 + 1) = 6; decide
  have z1 : (mixedOmitted (ι := ι) 1).size = 6 := by change colorDim 0 1 * (1 + 1) = 6; decide
  have z2 : (mixedOmitted (ι := ι) 2).size = 1 := by change colorDim 0 0 * (0 + 1) = 1; decide
  have z3 : (mixedOmitted (ι := ι) 3).size = 1 := by change colorDim 0 0 * (0 + 1) = 1; decide
  have key : ∀ a b : Fin 4, ¬ IsConj (mixedOmitted (ι := ι) a) (mixedOmitted b) := by
    intro a b hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    have h4 := h4 i₀
    fin_cases a <;> fin_cases b <;>
      first
        | exact absurd h1 zero_ne_one
        | exact absurd h1 one_ne_zero
        | exact absurd h2 zero_ne_one
        | exact absurd h2 one_ne_zero
        | exact absurd h3 zero_ne_one
        | exact absurd h3 one_ne_zero
        | (norm_num [mixedOmitted] at h4)
  refine ⟨⟨0, Or.inl one_ne_zero, one_ne_zero⟩, ?_, ?_, fun i => ?_, fun i j k => ?_,
    ⟨fun x y _ => key _ _, fun x hx => absurd hx (key _ _)⟩, ?_⟩
  · rw [sum_copies', Fin.sum_univ_four]
    have : (mixedOmitted (ι := ι) 0).cubic + (mixedOmitted (ι := ι) 1).cubic + (mixedOmitted (ι := ι) 2).cubic
        + (mixedOmitted (ι := ι) 3).cubic = 0 := by
      change colorCubic 1 0 * ((1 : ℕ) + 1) + colorCubic 0 1 * ((1 : ℕ) + 1) + colorCubic 0 0 * ((0 : ℕ) + 1)
        + colorCubic 0 0 * ((0 : ℕ) + 1) = 0
      decide
    rw [this, mul_zero]
  · rw [sum_copies', Fin.sum_univ_four]
    refine Even.mul_left ?_ _
    change Even (colorDim 1 0 * weakIndex 1 + colorDim 0 1 * weakIndex 1 + colorDim 0 0 * weakIndex 0
      + colorDim 0 0 * weakIndex 0)
    decide
  · rw [sum_copies' N mixedOmitted fun f => (f.size : ℝ) * f.y i, Fin.sum_univ_four, z0, z1, z2, z3, y0, y1, y2, y3]
    norm_num
  · rw [sum_copies' N mixedOmitted fun f => (f.size : ℝ) * (f.y i * f.y j * f.y k), Fin.sum_univ_four, z0, z1, z2, z3]
    simp only [y0, y1, y2, y3]
    norm_num
  · rw [components, Fin.sum_univ_four, z0, z1, z2, z3]

/-- A generation of the Standard Model without the electron. -/
def noElectron : Fin 4 → Field ι :=
  ![⟨1, 0, 1, fun _ => 1⟩, ⟨0, 1, 0, fun _ => -4⟩, ⟨0, 1, 0, fun _ => 2⟩, ⟨0, 0, 1, fun _ => -3⟩]

/-- **Without both** the gravitational anomaly and the one of three charges 14 components are enough. -/
theorem without_the_two [Nonempty ι] (N : ℕ) :
    FeelsBoth (noElectron (ι := ι)) ∧ WithAGroup (copies N (noElectron (ι := ι))) ∧
      NoMass (copies N (noElectron (ι := ι))) ∧ components (noElectron (ι := ι)) = 14 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have y0 : ∀ i, (noElectron (ι := ι) 0).y i = 1 := fun _ => rfl
  have y1 : ∀ i, (noElectron (ι := ι) 1).y i = -4 := fun _ => rfl
  have y2 : ∀ i, (noElectron (ι := ι) 2).y i = 2 := fun _ => rfl
  have y3 : ∀ i, (noElectron (ι := ι) 3).y i = -3 := fun _ => rfl
  have g0 : (noElectron (ι := ι) 0).gluon = 2 := by change colorIndex 1 0 * (1 + 1) = 2; decide
  have g1 : (noElectron (ι := ι) 1).gluon = 1 := by change colorIndex 0 1 * (0 + 1) = 1; decide
  have g2 : (noElectron (ι := ι) 2).gluon = 1 := by change colorIndex 0 1 * (0 + 1) = 1; decide
  have g3 : (noElectron (ι := ι) 3).gluon = 0 := by change colorIndex 0 0 * (1 + 1) = 0; decide
  have d0 : (noElectron (ι := ι) 0).doublets = 3 := by change colorDim 1 0 * weakIndex 1 = 3; decide
  have d1 : (noElectron (ι := ι) 1).doublets = 0 := by change colorDim 0 1 * weakIndex 0 = 0; decide
  have d2 : (noElectron (ι := ι) 2).doublets = 0 := by change colorDim 0 1 * weakIndex 0 = 0; decide
  have d3 : (noElectron (ι := ι) 3).doublets = 1 := by change colorDim 0 0 * weakIndex 1 = 1; decide
  have key : ∀ a b : Fin 4, ¬ IsConj (noElectron (ι := ι) a) (noElectron b) := by
    intro a b hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    have h4 := h4 i₀
    fin_cases a <;> fin_cases b <;>
      first
        | exact absurd h1 zero_ne_one
        | exact absurd h1 one_ne_zero
        | exact absurd h2 zero_ne_one
        | exact absurd h2 one_ne_zero
        | exact absurd h3 zero_ne_one
        | exact absurd h3 one_ne_zero
        | (norm_num [noElectron] at h4)
  refine ⟨⟨0, Or.inl one_ne_zero, one_ne_zero⟩, ⟨?_, ?_, fun i => ?_, fun i => ?_⟩,
    ⟨fun x y _ => key _ _, fun x hx => absurd hx (key _ _)⟩, ?_⟩
  · rw [sum_copies', Fin.sum_univ_four]
    have : (noElectron (ι := ι) 0).cubic + (noElectron (ι := ι) 1).cubic + (noElectron (ι := ι) 2).cubic
        + (noElectron (ι := ι) 3).cubic = 0 := by
      change colorCubic 1 0 * ((1 : ℕ) + 1) + colorCubic 0 1 * ((0 : ℕ) + 1) + colorCubic 0 1 * ((0 : ℕ) + 1)
        + colorCubic 0 0 * ((1 : ℕ) + 1) = 0
      decide
    rw [this, mul_zero]
  · rw [sum_copies', Fin.sum_univ_four, d0, d1, d2, d3]
    exact Even.mul_left (by decide) _
  · rw [sum_copies' N noElectron fun f => (f.gluon : ℝ) * f.y i, Fin.sum_univ_four, g0, g1, g2, g3, y0, y1, y2, y3]
    norm_num
  · rw [sum_copies' N noElectron fun f => (f.doublets : ℝ) * f.y i, Fin.sum_univ_four, d0, d1, d2, d3, y0, y1, y2, y3]
    norm_num
  · rw [components, Fin.sum_univ_four]
    change colorDim 1 0 * (1 + 1) + colorDim 0 1 * (0 + 1) + colorDim 0 1 * (0 + 1) + colorDim 0 0 * (1 + 1) = 14
    decide

/-- The fields of a generation with equal charges of the two antitriplets, and the charge `x` of the electron. -/
def alike (x : ℝ) : Fin 5 → Field ι :=
  ![⟨1, 0, 1, fun _ => 1⟩, ⟨0, 1, 0, fun _ => -1⟩, ⟨0, 1, 0, fun _ => -1⟩, ⟨0, 0, 1, fun _ => -3⟩,
    ⟨0, 0, 0, fun _ => x⟩]

/-- **Without one of the two** the hypercharges are not determined. The content `alike x`, with 15 components, is no
generation. All conditions but these two hold for every `x` other than zero, the gravitational one for `x = 6`, and the
one of three charges for `x ^ 3 = 54`. -/
theorem without_one_of_the_two [Nonempty ι] {N : ℕ} (hN : N ≠ 0) {x : ℝ} (hx : x ≠ 0) :
    FeelsBoth (alike (ι := ι) x) ∧ WithAGroup (copies N (alike (ι := ι) x)) ∧
      (Gravity (copies N (alike (ι := ι) x)) ↔ x = 6) ∧ (ThreeCharges (copies N (alike (ι := ι) x)) ↔ x ^ 3 = 54) ∧
      NoMass (copies N (alike (ι := ι) x)) ∧ components (alike (ι := ι) x) = 15 ∧
      ¬ OneGeneration (content (alike (ι := ι) x)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have y0 : ∀ i, (alike (ι := ι) x 0).y i = 1 := fun _ => rfl
  have y1 : ∀ i, (alike (ι := ι) x 1).y i = -1 := fun _ => rfl
  have y2 : ∀ i, (alike (ι := ι) x 2).y i = -1 := fun _ => rfl
  have y3 : ∀ i, (alike (ι := ι) x 3).y i = -3 := fun _ => rfl
  have y4 : ∀ i, (alike (ι := ι) x 4).y i = x := fun _ => rfl
  have g0 : (alike (ι := ι) x 0).gluon = 2 := by change colorIndex 1 0 * (1 + 1) = 2; decide
  have g1 : (alike (ι := ι) x 1).gluon = 1 := by change colorIndex 0 1 * (0 + 1) = 1; decide
  have g2 : (alike (ι := ι) x 2).gluon = 1 := by change colorIndex 0 1 * (0 + 1) = 1; decide
  have g3 : (alike (ι := ι) x 3).gluon = 0 := by change colorIndex 0 0 * (1 + 1) = 0; decide
  have g4 : (alike (ι := ι) x 4).gluon = 0 := by change colorIndex 0 0 * (0 + 1) = 0; decide
  have d0 : (alike (ι := ι) x 0).doublets = 3 := by change colorDim 1 0 * weakIndex 1 = 3; decide
  have d1 : (alike (ι := ι) x 1).doublets = 0 := by change colorDim 0 1 * weakIndex 0 = 0; decide
  have d2 : (alike (ι := ι) x 2).doublets = 0 := by change colorDim 0 1 * weakIndex 0 = 0; decide
  have d3 : (alike (ι := ι) x 3).doublets = 1 := by change colorDim 0 0 * weakIndex 1 = 1; decide
  have d4 : (alike (ι := ι) x 4).doublets = 0 := by change colorDim 0 0 * weakIndex 0 = 0; decide
  have z0 : (alike (ι := ι) x 0).size = 6 := by change colorDim 1 0 * (1 + 1) = 6; decide
  have z1 : (alike (ι := ι) x 1).size = 3 := by change colorDim 0 1 * (0 + 1) = 3; decide
  have z2 : (alike (ι := ι) x 2).size = 3 := by change colorDim 0 1 * (0 + 1) = 3; decide
  have z3 : (alike (ι := ι) x 3).size = 2 := by change colorDim 0 0 * (1 + 1) = 2; decide
  have z4 : (alike (ι := ι) x 4).size = 1 := by change colorDim 0 0 * (0 + 1) = 1; decide
  have key : ∀ a b : Fin 5, ¬ IsConj (alike (ι := ι) x a) (alike x b) := by
    intro a b hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    have h4 := h4 i₀
    fin_cases a <;> fin_cases b <;>
      first
        | exact absurd h1 zero_ne_one
        | exact absurd h1 one_ne_zero
        | exact absurd h2 zero_ne_one
        | exact absurd h2 one_ne_zero
        | exact absurd h3 zero_ne_one
        | exact absurd h3 one_ne_zero
        | (have h5 : (-3 : ℝ) = - -3 := h4
           norm_num at h5)
        | (have h5 : x = -x := h4
           exact hx (by linarith))
  have gen : ∀ {w : ℝ}, (∀ i, (∀ g ∈ content (alike (ι := ι) x), g.p = 0 → g.q = 1 → g.y i = -1)) →
      ¬ IsGeneration (content (alike (ι := ι) x)) := by
    intro _ hall hg
    obtain ⟨Q, u, d, l, e, v, hM, hQ, hu, hd, hl, he, hv, hy⟩ := hg
    have hum : u ∈ content (alike (ι := ι) x) := by rw [hM]; simp
    have hdm : d ∈ content (alike (ι := ι) x) := by rw [hM]; simp
    have a := hall i₀ u hum hu.1 hu.2.1
    have b := hall i₀ d hdm hd.1 hd.2.1
    rw [(hy i₀).2.1] at a
    rw [(hy i₀).2.2.1] at b
    linarith
  have anti : ∀ i, ∀ g ∈ content (alike (ι := ι) x), g.p = 0 → g.q = 1 → g.y i = -1 := by
    intro i g hg _ hq
    obtain ⟨a, rfl⟩ := mem_content.1 hg
    fin_cases a
    · exact absurd hq zero_ne_one
    · rfl
    · rfl
    · exact absurd hq zero_ne_one
    · exact absurd hq zero_ne_one
  refine ⟨⟨0, Or.inl one_ne_zero, one_ne_zero⟩, ⟨?_, ?_, fun i => ?_, fun i => ?_⟩, ⟨fun h => ?_, fun h i => ?_⟩,
    ⟨fun h => ?_, fun h i j k => ?_⟩, ⟨fun x y _ => key _ _, fun x hx => absurd hx (key _ _)⟩, ?_, ?_⟩
  · rw [sum_copies', Fin.sum_univ_five]
    have : (alike (ι := ι) x 0).cubic + (alike (ι := ι) x 1).cubic + (alike (ι := ι) x 2).cubic
        + (alike (ι := ι) x 3).cubic + (alike (ι := ι) x 4).cubic = 0 := by
      change colorCubic 1 0 * ((1 : ℕ) + 1) + colorCubic 0 1 * ((0 : ℕ) + 1) + colorCubic 0 1 * ((0 : ℕ) + 1)
        + colorCubic 0 0 * ((1 : ℕ) + 1) + colorCubic 0 0 * ((0 : ℕ) + 1) = 0
      decide
    rw [this, mul_zero]
  · rw [sum_copies', Fin.sum_univ_five, d0, d1, d2, d3, d4]
    exact Even.mul_left (by decide) _
  · rw [sum_copies' N (alike x) fun f => (f.gluon : ℝ) * f.y i, Fin.sum_univ_five, g0, g1, g2, g3, g4, y0, y1, y2, y3, y4]
    norm_num
  · rw [sum_copies' N (alike x) fun f => (f.doublets : ℝ) * f.y i, Fin.sum_univ_five, d0, d1, d2, d3, d4, y0, y1, y2,
      y3, y4]
    norm_num
  · have := h i₀
    rw [sum_copies' N (alike x) fun f => (f.size : ℝ) * f.y i₀, Fin.sum_univ_five, z0, z1, z2, z3, z4, y0, y1, y2, y3,
      y4] at this
    have := (mul_eq_zero.1 this).resolve_left hR
    push_cast at this
    linarith
  · rw [sum_copies' N (alike x) fun f => (f.size : ℝ) * f.y i, Fin.sum_univ_five, z0, z1, z2, z3, z4, y0, y1, y2, y3,
      y4, h]
    norm_num
  · have := h i₀ i₀ i₀
    rw [sum_copies' N (alike x) fun f => (f.size : ℝ) * (f.y i₀ * f.y i₀ * f.y i₀), Fin.sum_univ_five, z0, z1, z2, z3,
      z4, y0, y1, y2, y3, y4] at this
    have := (mul_eq_zero.1 this).resolve_left hR
    push_cast at this
    linarith
  · rw [sum_copies' N (alike x) fun f => (f.size : ℝ) * (f.y i * f.y j * f.y k), Fin.sum_univ_five, z0, z1, z2, z3, z4]
    simp only [y0, y1, y2, y3, y4]
    have : x * x * x = 54 := by linarith [h, pow_succ x 2, sq x]
    rw [this]
    norm_num
  · rw [components, Fin.sum_univ_five, z0, z1, z2, z3, z4]
  · rintro (h | h)
    · exact gen (w := 0) anti h
    · -- the conjugate content has a field with the color labels (0,1) only if the content has one with (1,0) of spin 0
      obtain ⟨Q, u, d, l, e, v, hM, hQ, hu, hd, hl, he, hv, hy⟩ := h
      have hum : u ∈ (content (alike (ι := ι) x)).map Field.conj := by rw [hM]; simp
      obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hum
      obtain ⟨a, rfl⟩ := mem_content.1 hg
      have h1 := hu.2.1
      have h2 := hu.2.2
      fin_cases a
      · exact absurd h2 (by change ¬ (1 : ℕ) = 0; decide)
      · exact absurd h1 (by change ¬ (0 : ℕ) = 1; decide)
      · exact absurd h1 (by change ¬ (0 : ℕ) = 1; decide)
      · exact absurd h1 (by change ¬ (0 : ℕ) = 1; decide)
      · exact absurd h1 (by change ¬ (0 : ℕ) = 1; decide)

/-- There is a number whose third power is 54, and it is not zero. -/
theorem a_cube_root : ∃ x : ℝ, x ≠ 0 ∧ x ^ 3 = 54 := by
  refine ⟨(54 : ℝ) ^ ((3 : ℕ) : ℝ)⁻¹, ?_, Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)⟩
  exact (Real.rpow_pos_of_pos (by norm_num) _).ne'

end Examples

end Paper2
