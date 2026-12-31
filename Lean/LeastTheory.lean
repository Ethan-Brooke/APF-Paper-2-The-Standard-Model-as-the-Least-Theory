/-
Paper 2. The least content of matter for which SU(3) and SU(2) act on a common field.

A field is a left-handed Weyl fermion in an irreducible representation of SU(3) x SU(2) with a charge
for each factor U(1). The representation of SU(3) is given by its two Dynkin labels `p` and `q`, that of
SU(2) by twice its spin `t`. The index set `ι` counts the factors U(1). It may be empty.

The formulas for the dimension, the cubic anomaly and the index of a representation are standard and
are taken over here. Everything else is proved.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Paper2

/-! ## Fields and their numbers -/

/-- A left-handed Weyl fermion field. -/
structure Field (ι : Type) where
  /-- first Dynkin label of the representation of SU(3) -/
  p : ℕ
  /-- second Dynkin label -/
  q : ℕ
  /-- twice the spin of the representation of SU(2) -/
  t : ℕ
  /-- the charges -/
  y : ι → ℝ

/-- Dimension of the representation `(p, q)` of SU(3). -/
def colorDim (p q : ℕ) : ℕ := (p + 1) * (q + 1) * (p + q + 2) / 2

/-- Cubic anomaly of the representation `(p, q)` of SU(3), equal to 1 for the triplet. -/
def colorCubic (p q : ℕ) : ℤ :=
  (((p : ℤ) - q) * (p + 2 * q + 3) * (2 * p + q + 3) * colorDim p q).tdiv 60

/-- Index of the representation `(p, q)` of SU(3), equal to 1 for the triplet. -/
def colorIndex (p q : ℕ) : ℕ := colorDim p q * (p ^ 2 + q ^ 2 + p * q + 3 * p + 3 * q) / 12

/-- Index of the representation of SU(2) with twice the spin `t`, equal to 1 for the doublet. -/
def weakIndex (t : ℕ) : ℕ := t * (t + 1) * (t + 2) / 6

/-- The formulas give the known values: dimension, cubic anomaly and index of the triplet, the sextet,
the octet, the decuplet and the representation of dimension 15, and the index of the doublet, triplet and
quadruplet of SU(2). -/
theorem known_values :
    (colorDim 1 0, colorCubic 1 0, colorIndex 1 0) = (3, 1, 1) ∧
    (colorDim 0 1, colorCubic 0 1, colorIndex 0 1) = (3, -1, 1) ∧
    (colorDim 2 0, colorCubic 2 0, colorIndex 2 0) = (6, 7, 5) ∧
    (colorDim 1 1, colorCubic 1 1, colorIndex 1 1) = (8, 0, 6) ∧
    (colorDim 3 0, colorCubic 3 0, colorIndex 3 0) = (10, 27, 15) ∧
    (colorDim 2 1, colorCubic 2 1, colorIndex 2 1) = (15, 14, 20) ∧
    (weakIndex 1, weakIndex 2, weakIndex 3) = (1, 4, 10) := by decide

variable {ι : Type}

/-- Number of components of a field. -/
def Field.size (f : Field ι) : ℕ := colorDim f.p f.q * (f.t + 1)

/-- Contribution of a field to the cubic anomaly of SU(3). -/
def Field.cubic (f : Field ι) : ℤ := colorCubic f.p f.q * (f.t + 1)

/-- Contribution of a field to the anomaly of Witten, in doublets. -/
def Field.doublets (f : Field ι) : ℕ := colorDim f.p f.q * weakIndex f.t

/-- Contribution of a field to the anomaly with two gluons, for each unit of charge. -/
def Field.gluon (f : Field ι) : ℕ := colorIndex f.p f.q * (f.t + 1)

/-- The conjugate field. -/
def Field.conj (f : Field ι) : Field ι := ⟨f.q, f.p, f.t, fun i => -f.y i⟩

/-- `g` transforms as the conjugate of `f`. Two different fields that do so can form a mass term. -/
def IsConj (f g : Field ι) : Prop := g.p = f.q ∧ g.q = f.p ∧ g.t = f.t ∧ ∀ i, g.y i = -f.y i

/-! ## Theories -/

section Theory

variable {κ : Type} [Fintype κ]

/-- All anomalies cancel: the cubic one of SU(3), the one of Witten, and those of the charges with two
gluons, with two weak bosons, with gravity and with one another. -/
structure AnomalyFree (F : κ → Field ι) : Prop where
  color : ∑ a, (F a).cubic = 0
  witten : Even (∑ a, (F a).doublets)
  gluons : ∀ i, ∑ a, ((F a).gluon : ℝ) * (F a).y i = 0
  weak : ∀ i, ∑ a, ((F a).doublets : ℝ) * (F a).y i = 0
  gravity : ∀ i, ∑ a, ((F a).size : ℝ) * (F a).y i = 0
  charges : ∀ i j k, ∑ a, ((F a).size : ℝ) * ((F a).y i * (F a).y j * (F a).y k) = 0

/-- The symmetry allows no mass term. Two different fields can form one if they are conjugate to each
other. A single field can form one with itself if its representation is real. If it is pseudoreal
(`t` odd), the term vanishes, because the components anticommute. -/
structure NoMass (F : κ → Field ι) : Prop where
  pair : ∀ a b, a ≠ b → ¬ IsConj (F a) (F b)
  own : ∀ a, IsConj (F a) (F a) → ¬ Even (F a).t

/-- Some field feels both SU(3) and SU(2). -/
def FeelsBoth (F : κ → Field ι) : Prop := ∃ a, ((F a).p ≠ 0 ∨ (F a).q ≠ 0) ∧ (F a).t ≠ 0

/-- `N` identical copies. -/
def copies (N : ℕ) (F : κ → Field ι) : Fin N × κ → Field ι := fun x => F x.2

/-- Number of components of one copy. -/
def components (F : κ → Field ι) : ℕ := ∑ a, (F a).size

/-- What is asked of a theory with `N` identical copies of the content `F`. -/
structure Meets (N : ℕ) (F : κ → Field ι) : Prop where
  both : FeelsBoth F
  anomalies : AnomalyFree (copies N F)
  chiral : NoMass (copies N F)

end Theory

/-! ## Contents as multisets -/

/-- Components of a content. -/
def sz (M : Multiset (Field ι)) : ℕ := (M.map Field.size).sum
/-- Cubic anomaly of a content. -/
def cb (M : Multiset (Field ι)) : ℤ := (M.map Field.cubic).sum
/-- Doublets of a content. -/
def db (M : Multiset (Field ι)) : ℕ := (M.map Field.doublets).sum

@[simp] theorem sz_cons (f : Field ι) (M : Multiset (Field ι)) : sz (f ::ₘ M) = f.size + sz M := by
  simp [sz]
@[simp] theorem cb_cons (f : Field ι) (M : Multiset (Field ι)) : cb (f ::ₘ M) = f.cubic + cb M := by
  simp [cb]
@[simp] theorem db_cons (f : Field ι) (M : Multiset (Field ι)) : db (f ::ₘ M) = f.doublets + db M := by
  simp [db]
@[simp] theorem sz_zero : sz (0 : Multiset (Field ι)) = 0 := rfl
@[simp] theorem cb_zero : cb (0 : Multiset (Field ι)) = 0 := rfl
@[simp] theorem db_zero : db (0 : Multiset (Field ι)) = 0 := rfl

theorem le_colorDim (p q : ℕ) : (p + q + 1) * (p + q + 2) / 2 ≤ colorDim p q := by
  unfold colorDim
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_right
  nlinarith [Nat.zero_le (p * q)]

theorem one_le_colorDim (p q : ℕ) : 1 ≤ colorDim p q := by
  refine le_trans ?_ (le_colorDim p q)
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  nlinarith [Nat.zero_le (p + q)]

theorem one_le_size (f : Field ι) : 1 ≤ f.size :=
  Nat.mul_pos (one_le_colorDim _ _) (Nat.succ_pos _)

theorem size_le_of_mem {f : Field ι} {M : Multiset (Field ι)} (h : f ∈ M) : f.size ≤ sz M := by
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem h
  simp

theorem eq_zero_of_sz {M : Multiset (Field ι)} (h : sz M = 0) : M = 0 := by
  by_contra hne
  obtain ⟨f, hf⟩ := Multiset.exists_mem_of_ne_zero hne
  have := size_le_of_mem hf
  have := one_le_size f
  omega

/-- A field with at most 17 components has small labels. -/
theorem labels_small (f : Field ι) (h : f.size ≤ 17) : f.p < 5 ∧ f.q < 5 ∧ f.t < 17 := by
  have h1 := one_le_colorDim f.p f.q
  have h2 : colorDim f.p f.q ≤ f.size := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h3 := le_colorDim f.p f.q
  have h4 : f.t + 1 ≤ f.size := Nat.le_mul_of_pos_left _ h1
  have h5 : f.p + f.q < 5 := by
    by_contra hc
    rw [not_lt] at hc
    have : 6 * 7 / 2 ≤ (f.p + f.q + 1) * (f.p + f.q + 2) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    omega
  omega

/-- Reduction of a statement about a small field to finitely many cases. -/
theorem small_cases (P : ℕ → ℕ → ℕ → Prop)
    (H : ∀ (p q : Fin 5) (t : Fin 17), colorDim p q * (t + 1) ≤ 17 → P p q t)
    (f : Field ι) (h : f.size ≤ 17) : P f.p f.q f.t := by
  obtain ⟨h1, h2, h3⟩ := labels_small f h
  exact H ⟨_, h1⟩ ⟨_, h2⟩ ⟨_, h3⟩ h

/-! ## What small contents can do about the cubic anomaly -/

theorem exists_cubic_neg {M : Multiset (Field ι)} (h : cb M < 0) :
    ∃ g R, M = g ::ₘ R ∧ g.cubic < 0 := by
  by_contra hc
  have h0 : ∀ x ∈ M.map Field.cubic, 0 ≤ x := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hx
    by_contra hn
    obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hg
    exact hc ⟨g, R, hR, not_le.1 hn⟩
  exact absurd (Multiset.sum_nonneg h0) (not_le.2 h)

theorem cubic_bound_sum (M : Multiset (Field ι))
    (h : ∀ g ∈ M, -(g.size : ℤ) ≤ 3 * g.cubic ∧ 3 * g.cubic ≤ g.size) :
    -(sz M : ℤ) ≤ 3 * cb M ∧ 3 * cb M ≤ sz M := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons f R ih =>
    have h1 := h f (Multiset.mem_cons_self f R)
    have h2 := ih fun g hg => h g (Multiset.mem_cons_of_mem hg)
    rw [sz_cons, cb_cons]
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem field_eight (f : Field ι) (h : f.size ≤ 8) :
    (-(f.size : ℤ) ≤ 3 * f.cubic ∧ 3 * f.cubic ≤ f.size) ∨
      (f.size = 6 ∧ (f.cubic = 7 ∨ f.cubic = -7)) := by
  have := small_cases (fun p q t => colorDim p q * (t + 1) ≤ 8 →
    (-((colorDim p q * (t + 1) : ℕ) : ℤ) ≤ 3 * (colorCubic p q * (t + 1)) ∧
      3 * (colorCubic p q * (t + 1)) ≤ ((colorDim p q * (t + 1) : ℕ) : ℤ)) ∨
      (colorDim p q * (t + 1) = 6 ∧
        (colorCubic p q * (t + 1) = 7 ∨ colorCubic p q * (t + 1) = -7))) (by decide) f (by omega) h
  exact this

/-- With at most 5 components, three times the anomaly does not exceed the number of components. -/
theorem cubic_five {M : Multiset (Field ι)} (h : sz M ≤ 5) :
    -(sz M : ℤ) ≤ 3 * cb M ∧ 3 * cb M ≤ sz M := by
  refine cubic_bound_sum M fun g hg => ?_
  have h1 := size_le_of_mem hg
  rcases field_eight g (by omega) with h2 | ⟨h2, -⟩
  · exact h2
  · omega

/-- With at most 8 components the anomaly is at most 2 in size, or it is 7 in size. -/
theorem cubic_eight {M : Multiset (Field ι)} (h : sz M ≤ 8) :
    (-2 ≤ cb M ∧ cb M ≤ 2) ∨ cb M = 7 ∨ cb M = -7 := by
  by_cases hs : ∃ g ∈ M, g.size = 6 ∧ (g.cubic = 7 ∨ g.cubic = -7)
  · obtain ⟨g, hg, h1, h2⟩ := hs
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hg
    rw [sz_cons] at h
    have h3 := cubic_five (M := R) (by omega)
    rw [cb_cons]
    omega
  · have h3 := cubic_bound_sum M fun g hg => by
      have h1 := size_le_of_mem hg
      rcases field_eight g (by omega) with h2 | h2
      · exact h2
      · exact absurd ⟨g, hg, h2⟩ hs
    omega

/-- A field that feels both groups, in a content of at most 17 components without cubic anomaly, is a
triplet and a doublet. (The octet doublet has 16 components and is set aside by `p ≠ q`.) -/
theorem only_quark_doublet (f : Field ι) (R : Multiset (Field ι)) (ht : f.t ≠ 0) (hpq : f.p ≠ f.q)
    (hs : f.size + sz R ≤ 17) (hc : f.cubic + cb R = 0) :
    (f.p = 1 ∧ f.q = 0 ∧ f.t = 1) ∨ (f.p = 0 ∧ f.q = 1 ∧ f.t = 1) := by
  have key := small_cases (fun p q t => t ≠ 0 → p ≠ q →
    ((p = 1 ∧ q = 0 ∧ t = 1) ∨ (p = 0 ∧ q = 1 ∧ t = 1)) ∨
    (colorDim p q * (t + 1) = 9 ∧
      (colorCubic p q * (t + 1) = 3 ∨ colorCubic p q * (t + 1) = -3)) ∨
    (12 ≤ colorDim p q * (t + 1) ∧
      (4 ≤ colorCubic p q * (t + 1) ∨ colorCubic p q * (t + 1) ≤ -4))) (by decide) f (by omega) ht hpq
  change _ ∨ (f.size = 9 ∧ (f.cubic = 3 ∨ f.cubic = -3)) ∨
    (12 ≤ f.size ∧ (4 ≤ f.cubic ∨ f.cubic ≤ -4)) at key
  rcases key with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h
  · have := cubic_eight (M := R) (by omega)
    omega
  · have := cubic_five (M := R) (by omega)
    omega

/-- With at most 3 components and no cubic anomaly nothing has color. -/
theorem colorless_of_three {M : Multiset (Field ι)} (h : sz M ≤ 3) (hc : cb M = 0) :
    ∀ g ∈ M, g.p = 0 ∧ g.q = 0 := by
  intro g hg
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hg
  rw [sz_cons] at h
  rw [cb_cons] at hc
  have key := small_cases (fun p q t => colorDim p q * (t + 1) ≤ 3 → (p = 0 ∧ q = 0) ∨
    (colorDim p q * (t + 1) = 3 ∧ colorCubic p q * (t + 1) ≠ 0)) (by decide) g (by omega) (by
      have : g.size ≤ 3 := by omega
      exact this)
  change _ ∨ (g.size = 3 ∧ g.cubic ≠ 0) at key
  rcases key with h1 | ⟨h1, h2⟩
  · exact h1
  · have := cubic_five (M := R) (by omega)
    omega

/-- The fields that can lower the cubic anomaly with at most 9 components. -/
theorem lowering (g : Field ι) (h : g.size ≤ 9) (hc : g.cubic < 0) :
    (g.p = 0 ∧ g.q = 1 ∧ g.t = 0) ∨ (g.p = 0 ∧ g.q = 1 ∧ g.t = 1) ∨
      (g.size = 9 ∧ g.cubic = -3) ∨ (g.size = 6 ∧ g.cubic = -7) := by
  have := small_cases (fun p q t => colorDim p q * (t + 1) ≤ 9 → colorCubic p q * (t + 1) < 0 →
    (p = 0 ∧ q = 1 ∧ t = 0) ∨ (p = 0 ∧ q = 1 ∧ t = 1) ∨
      (colorDim p q * (t + 1) = 9 ∧ colorCubic p q * (t + 1) = -3) ∨
      (colorDim p q * (t + 1) = 6 ∧ colorCubic p q * (t + 1) = -7)) (by decide) g (by omega) h hc
  exact this

theorem size_eq (f : Field ι) {p q t : ℕ} (h : f.p = p ∧ f.q = q ∧ f.t = t) :
    f.size = colorDim p q * (t + 1) ∧ f.cubic = colorCubic p q * (t + 1) ∧
      f.doublets = colorDim p q * weakIndex t ∧ f.gluon = colorIndex p q * (t + 1) := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- What accompanies a quark doublet in a content of at most 15 components: its conjugate, or two
antitriplets, and besides at most 3 components without color. -/
theorem beside_the_doublet (f : Field ι) (R : Multiset (Field ι)) (hf : f.p = 1 ∧ f.q = 0 ∧ f.t = 1)
    (hs : f.size + sz R ≤ 15) (hc : f.cubic + cb R = 0) :
    (∃ g S, R = g ::ₘ S ∧ (g.p = 0 ∧ g.q = 1 ∧ g.t = 1) ∧ sz S ≤ 3 ∧ cb S = 0) ∨
    (∃ u d S, R = u ::ₘ d ::ₘ S ∧ (u.p = 0 ∧ u.q = 1 ∧ u.t = 0) ∧ (d.p = 0 ∧ d.q = 1 ∧ d.t = 0) ∧
      sz S ≤ 3 ∧ cb S = 0) := by
  obtain ⟨f1, f2, -, -⟩ := size_eq f hf
  have e1 : colorDim 1 0 * (1 + 1) = 6 := by decide
  have e2 : colorCubic 1 0 * ((1 : ℕ) + 1) = 2 := by decide
  have a1 : colorDim 0 1 * (0 + 1) = 3 := by decide
  have a2 : colorCubic 0 1 * ((0 : ℕ) + 1) = -1 := by decide
  have b1 : colorDim 0 1 * (1 + 1) = 6 := by decide
  have b2 : colorCubic 0 1 * ((1 : ℕ) + 1) = -2 := by decide
  rw [e1] at f1
  rw [e2] at f2
  obtain ⟨g, S, rfl, hg⟩ := exists_cubic_neg (M := R) (by omega)
  rw [sz_cons] at hs
  rw [cb_cons] at hc
  rcases lowering g (by omega) hg with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨g1, g2, -, -⟩ := size_eq g h
    rw [a1] at g1
    rw [a2] at g2
    obtain ⟨d, T, rfl, hd⟩ := exists_cubic_neg (M := S) (by omega)
    rw [sz_cons] at hs
    rw [cb_cons] at hc
    rcases lowering d (by omega) hd with k | k | ⟨k1, k2⟩ | ⟨k1, k2⟩
    · obtain ⟨d1, d2, -, -⟩ := size_eq d k
      rw [a1] at d1
      rw [a2] at d2
      exact Or.inr ⟨g, d, T, rfl, h, k, by omega, by omega⟩
    · obtain ⟨d1, d2, -, -⟩ := size_eq d k
      rw [b1] at d1
      rw [b2] at d2
      have := cubic_five (M := T) (by omega)
      omega
    · omega
    · have := cubic_five (M := T) (by omega)
      omega
  · obtain ⟨g1, g2, -, -⟩ := size_eq g h
    rw [b1] at g1
    rw [b2] at g2
    exact Or.inl ⟨g, S, rfl, h, by omega, by omega⟩
  · have := cubic_five (M := S) (by omega)
    omega
  · have := cubic_five (M := S) (by omega)
    omega

/-! ## Conjugation -/

theorem colorDim_swap (p q : ℕ) : colorDim q p = colorDim p q := by
  unfold colorDim
  congr 1
  ring

theorem colorCubic_swap (p q : ℕ) : colorCubic q p = -colorCubic p q := by
  unfold colorCubic
  rw [colorDim_swap, ← Int.neg_tdiv]
  congr 1
  ring

theorem colorIndex_swap (p q : ℕ) : colorIndex q p = colorIndex p q := by
  unfold colorIndex
  rw [colorDim_swap]
  congr 1
  ring

theorem size_conj (f : Field ι) : f.conj.size = f.size := by
  simp only [Field.size, Field.conj, colorDim_swap]

theorem cubic_conj (f : Field ι) : f.conj.cubic = -f.cubic := by
  simp only [Field.cubic, Field.conj, colorCubic_swap f.p f.q, neg_mul]

theorem doublets_conj (f : Field ι) : f.conj.doublets = f.doublets := by
  simp only [Field.doublets, Field.conj, colorDim_swap]

theorem gluon_conj (f : Field ι) : f.conj.gluon = f.gluon := by
  simp only [Field.gluon, Field.conj, colorIndex_swap]

@[simp] theorem conj_y (f : Field ι) (i : ι) : f.conj.y i = -f.y i := rfl

theorem sz_conj (M : Multiset (Field ι)) : sz (M.map Field.conj) = sz M := by
  simp only [sz, Multiset.map_map, Function.comp_def, size_conj]

theorem db_conj (M : Multiset (Field ι)) : db (M.map Field.conj) = db M := by
  simp only [db, Multiset.map_map, Function.comp_def, doublets_conj]

theorem cb_conj (M : Multiset (Field ι)) : cb (M.map Field.conj) = -cb M := by
  simp only [cb, Multiset.map_map, Function.comp_def, cubic_conj, Multiset.sum_map_neg]

/-! ## The conditions for one copy -/

/-- What the absence of anomalies in an odd number of identical copies says of one copy. -/
structure Balanced (M : Multiset (Field ι)) : Prop where
  cubic : cb M = 0
  even : Even (db M)
  gluons : ∀ i, (M.map fun f => (f.gluon : ℝ) * f.y i).sum = 0
  weak : ∀ i, (M.map fun f => (f.doublets : ℝ) * f.y i).sum = 0
  gravity : ∀ i, (M.map fun f => (f.size : ℝ) * f.y i).sum = 0
  charges : ∀ i j k, (M.map fun f => (f.size : ℝ) * (f.y i * f.y j * f.y k)).sum = 0

/-- In addition no two different fields form a mass term. -/
structure Good (M : Multiset (Field ι)) : Prop extends Balanced M where
  pairs : ∀ f ∈ M, ∀ g ∈ M, f.p ≠ f.q → ¬ IsConj f g

theorem Balanced.conj {M : Multiset (Field ι)} (h : Balanced M) : Balanced (M.map Field.conj) where
  cubic := by rw [cb_conj, h.cubic, neg_zero]
  even := by rw [db_conj]; exact h.even
  gluons i := by
    have := h.gluons i
    simp only [Multiset.map_map, Function.comp_def, gluon_conj, conj_y, mul_neg,
      Multiset.sum_map_neg]
    rw [this, neg_zero]
  weak i := by
    have := h.weak i
    simp only [Multiset.map_map, Function.comp_def, doublets_conj, conj_y, mul_neg,
      Multiset.sum_map_neg]
    rw [this, neg_zero]
  gravity i := by
    have := h.gravity i
    simp only [Multiset.map_map, Function.comp_def, size_conj, conj_y, mul_neg,
      Multiset.sum_map_neg]
    rw [this, neg_zero]
  charges i j k := by
    have := h.charges i j k
    simp only [Multiset.map_map, Function.comp_def, size_conj, conj_y, mul_neg, neg_mul,
      neg_neg, Multiset.sum_map_neg]
    rw [this, neg_zero]

theorem Good.conj {M : Multiset (Field ι)} (h : Good M) : Good (M.map Field.conj) where
  toBalanced := h.toBalanced.conj
  pairs := by
    intro f hf g hg hpq hc
    obtain ⟨f', hf', rfl⟩ := Multiset.mem_map.1 hf
    obtain ⟨g', hg', rfl⟩ := Multiset.mem_map.1 hg
    refine h.pairs f' hf' g' hg' (fun e => hpq e.symm) ⟨hc.2.1, hc.1, hc.2.2.1, fun i => ?_⟩
    have := hc.2.2.2 i
    simp only [Field.conj, neg_neg] at this
    linarith

theorem not_isConj_self_conj {M : Multiset (Field ι)} (h : ∀ f ∈ M, ¬ IsConj f f) :
    ∀ f ∈ M.map Field.conj, ¬ IsConj f f := by
  intro f hf hc
  obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hf
  refine h g hg ⟨hc.2.1, hc.1, rfl, fun i => ?_⟩
  have := hc.2.2.2 i
  simp only [Field.conj, neg_neg] at this
  linarith

/-- The representation of a field, by its three labels. -/
def Field.Is (f : Field ι) (p q t : ℕ) : Prop := f.p = p ∧ f.q = q ∧ f.t = t

theorem gluon_colorless {f : Field ι} (h : f.p = 0 ∧ f.q = 0) : f.gluon = 0 := by
  have : colorIndex 0 0 = 0 := by decide
  simp only [Field.gluon, h.1, h.2, this, zero_mul]

theorem sum_gluon_colorless {M : Multiset (Field ι)} (h : ∀ g ∈ M, g.p = 0 ∧ g.q = 0) (i : ι) :
    (M.map fun f => (f.gluon : ℝ) * f.y i).sum = 0 := by
  refine Multiset.sum_eq_zero fun x hx => ?_
  obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hx
  rw [gluon_colorless (h g hg), Nat.cast_zero, zero_mul]

theorem even_db {M : Multiset (Field ι)} (h : ∀ g ∈ M, Even g.doublets) : Even (db M) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons f R ih =>
    rw [db_cons]
    exact (h f (Multiset.mem_cons_self f R)).add (ih fun g hg => h g (Multiset.mem_cons_of_mem hg))

/-- A quark doublet in a content of at most 15 components is accompanied by two antitriplets and a
doublet without color, and at most one component is left. -/
theorem with_a_lepton_doublet {M : Multiset (Field ι)} (h : Balanced M) {f : Field ι} (hf : f ∈ M)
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

/-! ## One generation of the Standard Model -/

/-- The content is one generation of the Standard Model. In the order Q, u, d, L, e of left-handed
fields the charges are 1, -4, 2, -3, 6 times one vector `v`, which is not zero. With several factors
U(1) this says that a single combination of them acts. -/
def IsGeneration (M : Multiset (Field ι)) : Prop :=
  ∃ (Q u d l e : Field ι) (v : ι → ℝ), M = Q ::ₘ u ::ₘ d ::ₘ l ::ₘ {e} ∧
    Q.Is 1 0 1 ∧ u.Is 0 1 0 ∧ d.Is 0 1 0 ∧ l.Is 0 0 1 ∧ e.Is 0 0 0 ∧ v ≠ 0 ∧
    ∀ i, Q.y i = v i ∧ u.y i = -4 * v i ∧ d.y i = 2 * v i ∧ l.y i = -3 * v i ∧ e.y i = 6 * v i

theorem at_most_one {S : Multiset (Field ι)} (h : sz S ≤ 1) : S = 0 ∨ ∃ e, S = {e} ∧ e.Is 0 0 0 := by
  by_cases h0 : S = 0
  · exact Or.inl h0
  · obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero h0
    obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem he
    rw [sz_cons] at h
    have h1 := one_le_size e
    have hT : T = 0 := eq_zero_of_sz (by omega)
    subst hT
    refine Or.inr ⟨e, rfl, ?_⟩
    have key := small_cases (fun p q t => colorDim p q * (t + 1) ≤ 1 → p = 0 ∧ q = 0 ∧ t = 0)
      (by decide) e (by omega) (by
        have : e.size ≤ 1 := by omega
        exact this)
    exact key

/-- In a content of 14 components the doublet without color has no charge. -/
theorem neutral_doublet {f u d l : Field ι} (h : Balanced (f ::ₘ u ::ₘ d ::ₘ l ::ₘ 0))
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
  have h3 := h.gravity i
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_zero, Multiset.sum_zero,
    f1, f3, f4, u1, u3, u4, d1, d3, d4, l1, l3, l4] at h1 h2 h3
  push_cast at h1 h2 h3
  linarith

/-- If no field can form a mass term with a copy of itself, a quark doublet in a content of at most 15
components belongs to one generation of the Standard Model. -/
theorem is_generation {M : Multiset (Field ι)} (h : Good M) (hown : ∀ f ∈ M, ¬ IsConj f f)
    {f : Field ι} (hf : f ∈ M) (hq : f.Is 1 0 1) (hs : sz M ≤ 15) : IsGeneration M := by
  obtain ⟨u, d, l, S, rfl, hu, hd, hl, hS⟩ := with_a_lepton_doublet h.toBalanced hf hq
    (fun g hg => h.pairs f hf g hg (by rw [hq.1, hq.2.1]; decide)) hs
  have hl0 : ¬ ∀ i, l.y i = 0 := by
    intro hz
    refine hown l (by simp) ⟨by rw [hl.1, hl.2.1], by rw [hl.1, hl.2.1], rfl, fun i => ?_⟩
    rw [hz i, neg_zero]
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
  rcases at_most_one hS with rfl | ⟨e, rfl, he⟩
  · exact absurd (neutral_doublet h.toBalanced hq hu hd hl) hl0
  · obtain ⟨e1, -, e3, e4⟩ := size_eq e he
    rw [show colorDim 0 0 * (0 + 1) = 1 by decide] at e1
    rw [show colorDim 0 0 * weakIndex 0 = 0 by decide] at e3
    rw [show colorIndex 0 0 * (0 + 1) = 0 by decide] at e4
    have h1 := h.gluons
    have h2 := h.weak
    have h3 := h.gravity
    have h4 := h.charges
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton,
      f1, f3, f4, u1, u3, u4, d1, d3, d4, l1, l3, l4, e1, e3, e4] at h1 h2 h3 h4
    push_cast at h1 h2 h3 h4
    have yl : ∀ i, l.y i = -3 * f.y i := fun i => by linarith [h2 i]
    have yd : ∀ i, d.y i = -2 * f.y i - u.y i := fun i => by linarith [h1 i]
    have ye : ∀ i, e.y i = 6 * f.y i := fun i => by linarith [h3 i, yl i, yd i]
    have hv : f.y ≠ 0 := fun hz => hl0 fun i => by rw [yl i, hz]; simp
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hv
    have ha : f.y a ≠ 0 := ha
    have tri : ∀ i j k, 162 * (f.y i * f.y j * f.y k) = 6 * (f.y i * (u.y j + f.y j) * (u.y k + f.y k)
        + f.y j * (u.y i + f.y i) * (u.y k + f.y k) + f.y k * (u.y i + f.y i) * (u.y j + f.y j)) := by
      intro i j k
      have := h4 i j k
      rw [yl i, yl j, yl k, yd i, yd j, yd k, ye i, ye j, ye k] at this
      linear_combination this
    have hsq : (u.y a + 4 * f.y a) * (u.y a - 2 * f.y a) = 0 := by
      have := tri a a a
      have h5 : f.y a * ((u.y a + 4 * f.y a) * (u.y a - 2 * f.y a)) = 0 := by
        linear_combination -this / 18
      exact (mul_eq_zero.1 h5).resolve_left ha
    rcases mul_eq_zero.1 hsq with hu4 | hu2
    · have hall : ∀ c, u.y c = -4 * f.y c := by
        intro c
        have e5 : u.y a = -4 * f.y a := by linarith
        have := tri a a c
        rw [e5] at this
        have h6 : f.y a ^ 2 * (u.y c + 4 * f.y c) = 0 := by linear_combination this / 36
        have := (mul_eq_zero.1 h6).resolve_left (pow_ne_zero 2 ha)
        linarith
      exact ⟨f, u, d, l, e, f.y, rfl, hq, hu, hd, hl, he, hv, fun i =>
        ⟨rfl, hall i, by rw [yd i, hall i]; ring, yl i, ye i⟩⟩
    · have hall : ∀ c, u.y c = 2 * f.y c := by
        intro c
        have e5 : u.y a = 2 * f.y a := by linarith
        have := tri a a c
        rw [e5] at this
        have h6 : f.y a ^ 2 * (u.y c - 2 * f.y c) = 0 := by linear_combination -this / 36
        have := (mul_eq_zero.1 h6).resolve_left (pow_ne_zero 2 ha)
        linarith
      exact ⟨f, d, u, l, e, f.y, by rw [Multiset.cons_swap u d], hq, hd, hu, hl, he, hv, fun i =>
        ⟨rfl, by rw [yd i, hall i]; ring, hall i, yl i, ye i⟩⟩

/-! ## From a theory to one copy -/

section Copies

variable {κ : Type} [Fintype κ]

/-- The fields of one copy, as a multiset. -/
def content (F : κ → Field ι) : Multiset (Field ι) := Finset.univ.val.map F

theorem mem_content {F : κ → Field ι} {f : Field ι} : f ∈ content F ↔ ∃ a, F a = f := by
  simp [content]

theorem components_eq (F : κ → Field ι) : components F = sz (content F) := by
  rw [sz, content, Multiset.map_map]
  rfl

theorem sum_copies {R : Type} [Semiring R] (N : ℕ) (F : κ → Field ι) (w : Field ι → R) :
    ∑ x, w (copies N F x) = N * ((content F).map w).sum := by
  have h : ((content F).map w).sum = ∑ a, w (F a) := by
    rw [content, Multiset.map_map]
    rfl
  rw [h, Fintype.sum_prod_type]
  simp [copies]

theorem balanced_of_copies {N : ℕ} (hodd : Odd N) {F : κ → Field ι}
    (h : AnomalyFree (copies N F)) : Balanced (content F) := by
  have hN : N ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  have hR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hZ : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have real : ∀ w : Field ι → ℝ, ∑ x, w (copies N F x) = 0 → ((content F).map w).sum = 0 := by
    intro w hw
    rw [sum_copies] at hw
    exact (mul_eq_zero.1 hw).resolve_left hR
  refine ⟨?_, ?_, fun i => real _ (h.gluons i), fun i => real _ (h.weak i),
    fun i => real _ (h.gravity i), fun i j k => real _ (h.charges i j k)⟩
  · have := h.color
    rw [sum_copies] at this
    exact (mul_eq_zero.1 this).resolve_left hZ
  · have := h.witten
    rw [sum_copies] at this
    rcases Nat.even_mul.1 this with h1 | h1
    · exact absurd h1 (Nat.not_even_iff_odd.2 hodd)
    · exact h1

theorem good_of_meets {N : ℕ} (hodd : Odd N) {F : κ → Field ι} (h : Meets N F) :
    Good (content F) := by
  refine ⟨balanced_of_copies hodd h.anomalies, ?_⟩
  have hN : N ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  intro f hf g hg hpq hc
  obtain ⟨a, rfl⟩ := mem_content.1 hf
  obtain ⟨b, rfl⟩ := mem_content.1 hg
  refine h.chiral.pair (⟨0, by omega⟩, a) (⟨0, by omega⟩, b) (fun hab => ?_) hc
  obtain rfl : a = b := congrArg Prod.snd hab
  exact hpq hc.1

theorem not_self_conj {N : ℕ} (h2 : 2 ≤ N) {F : κ → Field ι} (h : Meets N F) :
    ∀ f ∈ content F, ¬ IsConj f f := by
  intro f hf hc
  obtain ⟨a, rfl⟩ := mem_content.1 hf
  refine h.chiral.pair (⟨0, by omega⟩, a) (⟨1, by omega⟩, a) (fun hab => ?_) hc
  exact absurd (congrArg (fun x => x.1.val) hab) (by simp)

theorem cubic_of_meets {N : ℕ} (hN : N ≠ 0) {F : κ → Field ι} (h : Meets N F) :
    cb (content F) = 0 := by
  have := h.anomalies.color
  rw [sum_copies] at this
  exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 hN)

end Copies

theorem sixteen_of_real (f : Field ι) (hc : f.p ≠ 0 ∨ f.q ≠ 0) (ht : f.t ≠ 0) (hpq : f.p = f.q) :
    16 ≤ f.size := by
  by_contra hn
  have := small_cases (fun p q t => (p ≠ 0 ∨ q ≠ 0) → t ≠ 0 → p = q → 16 ≤ colorDim p q * (t + 1))
    (by decide) f (by omega) hc ht hpq
  exact hn this

theorem Is_conj {f : Field ι} {p q t : ℕ} (h : f.Is p q t) : f.conj.Is q p t := ⟨h.2.1, h.1, h.2.2⟩

/-- The field that feels both groups is a quark doublet, or its conjugate, if there are at most 15
components. -/
theorem the_field_that_feels_both {M : Multiset (Field ι)} (hc : cb M = 0) (hs : sz M ≤ 15)
    {f : Field ι} (hf : f ∈ M) (h1 : f.p ≠ 0 ∨ f.q ≠ 0) (h2 : f.t ≠ 0) :
    f.Is 1 0 1 ∨ f.Is 0 1 1 := by
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hf
  rw [cb_cons] at hc
  rw [sz_cons] at hs
  have hpq : f.p ≠ f.q := fun h => by
    have := sixteen_of_real f h1 h2 h
    omega
  exact only_quark_doublet f R h2 hpq (by omega) hc

/-! ## The least content for an odd number of copies, three or more -/

/-- The content is one generation of the Standard Model, written with left-handed fields or with their
conjugates. -/
def OneGeneration (M : Multiset (Field ι)) : Prop := IsGeneration M ∨ IsGeneration (M.map Field.conj)

theorem size_of_generation {M : Multiset (Field ι)} (h : IsGeneration M) : sz M = 15 := by
  obtain ⟨Q, u, d, l, e, v, rfl, hQ, hu, hd, hl, he, -, -⟩ := h
  have hz : sz ({e} : Multiset (Field ι)) = e.size := by simp [sz]
  rw [sz_cons, sz_cons, sz_cons, sz_cons, hz, (size_eq Q hQ).1, (size_eq u hu).1, (size_eq d hd).1,
    (size_eq l hl).1, (size_eq e he).1]
  decide

theorem size_of_one_generation {M : Multiset (Field ι)} (h : OneGeneration M) : sz M = 15 := by
  rcases h with h | h
  · exact size_of_generation h
  · rw [← sz_conj]
    exact size_of_generation h

section Main

variable {κ : Type} [Fintype κ]

/-- A theory with an odd number of copies, three or more, that has at most 15 components in each copy
has the content of the Standard Model. -/
theorem content_of_least {N : ℕ} (hodd : Odd N) (h3 : 3 ≤ N) {F : κ → Field ι} (h : Meets N F)
    (hs : components F ≤ 15) : OneGeneration (content F) := by
  have hg := good_of_meets hodd h
  have hown := not_self_conj (by omega) h
  rw [components_eq] at hs
  obtain ⟨a, h1, h2⟩ := h.both
  have ha : F a ∈ content F := mem_content.2 ⟨a, rfl⟩
  rcases the_field_that_feels_both hg.cubic hs ha h1 h2 with hq | hq
  · exact Or.inl (is_generation hg hown ha hq hs)
  · exact Or.inr (is_generation hg.conj (not_isConj_self_conj hown) (Multiset.mem_map_of_mem _ ha)
      (Is_conj hq) (by rw [sz_conj]; exact hs))

/-- **Theorem S8.** Let SU(3) x SU(2) and any number of factors U(1) act on an odd number of identical
copies, three or more. If some field feels both SU(3) and SU(2), all anomalies cancel and no mass term is
allowed, each copy has at least 15 components. It has 15 if and only if it is one generation of the
Standard Model with its hypercharges. -/
theorem least_theory {N : ℕ} (hodd : Odd N) (h3 : 3 ≤ N) {F : κ → Field ι} (h : Meets N F) :
    15 ≤ components F ∧ (components F = 15 ↔ OneGeneration (content F)) := by
  have hback : OneGeneration (content F) → components F = 15 := fun hg => by
    rw [components_eq]
    exact size_of_one_generation hg
  refine ⟨?_, fun he => content_of_least hodd h3 h he.le, hback⟩
  by_contra hn
  have := hback (content_of_least hodd h3 h (by omega))
  omega

end Main

/-! ## The Standard Model is an example -/

/-- One generation of the Standard Model, for a vector `v` of charges. -/
def generation (v : ι → ℝ) : Fin 5 → Field ι :=
  ![⟨1, 0, 1, fun i => v i⟩, ⟨0, 1, 0, fun i => -4 * v i⟩, ⟨0, 1, 0, fun i => 2 * v i⟩,
    ⟨0, 0, 1, fun i => -3 * v i⟩, ⟨0, 0, 0, fun i => 6 * v i⟩]

theorem content_generation (v : ι → ℝ) : content (generation v) =
    generation v 0 ::ₘ generation v 1 ::ₘ generation v 2 ::ₘ generation v 3 ::ₘ {generation v 4} := by
  rfl

theorem generation_is_generation {v : ι → ℝ} (hv : v ≠ 0) : IsGeneration (content (generation v)) :=
  ⟨_, _, _, _, _, v, content_generation v, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, hv, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

theorem components_generation (v : ι → ℝ) : components (generation v) = 15 := by
  rw [components, Fin.sum_univ_five]
  change colorDim 1 0 * (1 + 1) + colorDim 0 1 * (0 + 1) + colorDim 0 1 * (0 + 1)
    + colorDim 0 0 * (1 + 1) + colorDim 0 0 * (0 + 1) = 15
  decide

theorem generation_anomalies (v : ι → ℝ) (N : ℕ) : AnomalyFree (copies N (generation v)) := by
  have s : ∀ {R : Type} [Semiring R] (w : Field ι → R), ∑ x, w (copies N (generation v) x) =
      N * (w (generation v 0) + w (generation v 1) + w (generation v 2) + w (generation v 3)
        + w (generation v 4)) := by
    intro R _ w
    rw [sum_copies, content_generation]
    simp [add_assoc]
  have g0 : (generation v 0).gluon = 2 :=
    (size_eq _ (p := 1) (q := 0) (t := 1) ⟨rfl, rfl, rfl⟩).2.2.2.trans (by decide)
  have g1 : (generation v 1).gluon = 1 :=
    (size_eq _ (p := 0) (q := 1) (t := 0) ⟨rfl, rfl, rfl⟩).2.2.2.trans (by decide)
  have g2 : (generation v 2).gluon = 1 :=
    (size_eq _ (p := 0) (q := 1) (t := 0) ⟨rfl, rfl, rfl⟩).2.2.2.trans (by decide)
  have g3 : (generation v 3).gluon = 0 :=
    (size_eq _ (p := 0) (q := 0) (t := 1) ⟨rfl, rfl, rfl⟩).2.2.2.trans (by decide)
  have g4 : (generation v 4).gluon = 0 :=
    (size_eq _ (p := 0) (q := 0) (t := 0) ⟨rfl, rfl, rfl⟩).2.2.2.trans (by decide)
  have d0 : (generation v 0).doublets = 3 :=
    (size_eq _ (p := 1) (q := 0) (t := 1) ⟨rfl, rfl, rfl⟩).2.2.1.trans (by decide)
  have d1 : (generation v 1).doublets = 0 :=
    (size_eq _ (p := 0) (q := 1) (t := 0) ⟨rfl, rfl, rfl⟩).2.2.1.trans (by decide)
  have d2 : (generation v 2).doublets = 0 :=
    (size_eq _ (p := 0) (q := 1) (t := 0) ⟨rfl, rfl, rfl⟩).2.2.1.trans (by decide)
  have d3 : (generation v 3).doublets = 1 :=
    (size_eq _ (p := 0) (q := 0) (t := 1) ⟨rfl, rfl, rfl⟩).2.2.1.trans (by decide)
  have d4 : (generation v 4).doublets = 0 :=
    (size_eq _ (p := 0) (q := 0) (t := 0) ⟨rfl, rfl, rfl⟩).2.2.1.trans (by decide)
  have z0 : (generation v 0).size = 6 :=
    (size_eq _ (p := 1) (q := 0) (t := 1) ⟨rfl, rfl, rfl⟩).1.trans (by decide)
  have z1 : (generation v 1).size = 3 :=
    (size_eq _ (p := 0) (q := 1) (t := 0) ⟨rfl, rfl, rfl⟩).1.trans (by decide)
  have z2 : (generation v 2).size = 3 :=
    (size_eq _ (p := 0) (q := 1) (t := 0) ⟨rfl, rfl, rfl⟩).1.trans (by decide)
  have z3 : (generation v 3).size = 2 :=
    (size_eq _ (p := 0) (q := 0) (t := 1) ⟨rfl, rfl, rfl⟩).1.trans (by decide)
  have z4 : (generation v 4).size = 1 :=
    (size_eq _ (p := 0) (q := 0) (t := 0) ⟨rfl, rfl, rfl⟩).1.trans (by decide)
  have y0 : ∀ i, (generation v 0).y i = v i := fun _ => rfl
  have y1 : ∀ i, (generation v 1).y i = -4 * v i := fun _ => rfl
  have y2 : ∀ i, (generation v 2).y i = 2 * v i := fun _ => rfl
  have y3 : ∀ i, (generation v 3).y i = -3 * v i := fun _ => rfl
  have y4 : ∀ i, (generation v 4).y i = 6 * v i := fun _ => rfl
  refine ⟨?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j k => ?_⟩
  · rw [s]
    have : (generation v 0).cubic + (generation v 1).cubic + (generation v 2).cubic
      + (generation v 3).cubic + (generation v 4).cubic = 0 := by
      rw [(size_eq _ (p := 1) (q := 0) (t := 1) ⟨rfl, rfl, rfl⟩ : (generation v 0).size = _ ∧ _).2.1,
        (size_eq _ (p := 0) (q := 1) (t := 0) ⟨rfl, rfl, rfl⟩ : (generation v 1).size = _ ∧ _).2.1,
        (size_eq _ (p := 0) (q := 1) (t := 0) ⟨rfl, rfl, rfl⟩ : (generation v 2).size = _ ∧ _).2.1,
        (size_eq _ (p := 0) (q := 0) (t := 1) ⟨rfl, rfl, rfl⟩ : (generation v 3).size = _ ∧ _).2.1,
        (size_eq _ (p := 0) (q := 0) (t := 0) ⟨rfl, rfl, rfl⟩ : (generation v 4).size = _ ∧ _).2.1]
      decide
    rw [this, mul_zero]
  · rw [s, d0, d1, d2, d3, d4]
    exact Even.mul_left (by decide) _
  · rw [s (fun f => (f.gluon : ℝ) * f.y i), g0, g1, g2, g3, g4, y0, y1, y2, y3, y4]
    push_cast
    ring
  · rw [s (fun f => (f.doublets : ℝ) * f.y i), d0, d1, d2, d3, d4, y0, y1, y2, y3, y4]
    push_cast
    ring
  · rw [s (fun f => (f.size : ℝ) * f.y i), z0, z1, z2, z3, z4, y0, y1, y2, y3, y4]
    push_cast
    ring
  · rw [s (fun f => (f.size : ℝ) * (f.y i * f.y j * f.y k)), z0, z1, z2, z3, z4]
    simp only [y0, y1, y2, y3, y4]
    push_cast
    ring

/-- The Standard Model meets the conditions for any number of copies. -/
theorem generation_meets {v : ι → ℝ} (hv : v ≠ 0) (N : ℕ) : Meets N (generation v) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have hi : v i ≠ 0 := hi
  have key : ∀ a b : Fin 5, ¬ IsConj (generation v a) (generation v b) := by
    intro a b hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    have h4 := h4 i
    fin_cases a <;> fin_cases b <;>
      first
        | exact absurd h1 (by decide)
        | exact absurd h2 (by decide)
        | exact absurd h3 (by decide)
        | (simp only [generation] at h4
           apply hi
           have h5 : (0 : ℝ) = v i := by
             simp at h4 ⊢
             first
               | exact h4.symm
               | linarith
           exact h5.symm)
  exact ⟨⟨0, Or.inl one_ne_zero, one_ne_zero⟩, generation_anomalies v N, ⟨fun x y _ => key _ _,
    fun x hx => absurd hx (key _ _)⟩⟩

/-! ## Without a factor U(1) -/

/-- Without charges a field whose two color labels are equal is its own conjugate, so with two copies or
more every field has `p ≠ q`, and no two fields have opposite color labels and the same spin. A content of
at most 17 components cannot meet this with an even number of doublets. -/
theorem eighteen {M : Multiset (Field ι)} (hc : cb M = 0) (he : Even (db M))
    (hown : ∀ f ∈ M, f.p ≠ f.q) (hpair : ∀ f ∈ M, ∀ g ∈ M, ¬ (g.p = f.q ∧ g.q = f.p ∧ g.t = f.t))
    {f : Field ι} (hf : f ∈ M) (hq : f.Is 1 0 1) : 18 ≤ sz M := by
  by_contra hn
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hf
  obtain ⟨f1, f2, f3, -⟩ := size_eq f hq
  rw [show colorDim 1 0 * (1 + 1) = 6 by decide] at f1
  rw [show colorCubic 1 0 * ((1 : ℕ) + 1) = 2 by decide] at f2
  rw [show colorDim 1 0 * weakIndex 1 = 3 by decide] at f3
  rw [cb_cons] at hc
  rw [db_cons, f3, Nat.even_add] at he
  rw [sz_cons] at hn
  have hR : ¬ Even (db R) := fun h => absurd (he.2 h) (by decide)
  obtain ⟨g, hg, hodd⟩ : ∃ g ∈ R, ¬ Even g.doublets := by
    by_contra hno
    refine hR (even_db fun g hg => ?_)
    by_contra h
    exact hno ⟨g, hg, h⟩
  have hgM : g ∈ f ::ₘ R := Multiset.mem_cons_of_mem hg
  obtain ⟨S, rfl⟩ := Multiset.exists_cons_of_mem hg
  rw [cb_cons] at hc
  rw [sz_cons] at hn
  have key := small_cases (fun p q t => colorDim p q * (t + 1) ≤ 11 → p ≠ q →
    ¬ Even (colorDim p q * weakIndex t) → (p = 1 ∧ q = 0 ∧ t = 1) ∨ (p = 0 ∧ q = 1 ∧ t = 1))
    (by decide) g (by omega) (by
      have : g.size ≤ 11 := by omega
      exact this) (hown g hgM) hodd
  rcases key with k | k
  · obtain ⟨g1, g2, -, -⟩ := size_eq g k
    rw [show colorDim 1 0 * (1 + 1) = 6 by decide] at g1
    rw [show colorCubic 1 0 * ((1 : ℕ) + 1) = 2 by decide] at g2
    have := cubic_five (M := S) (by omega)
    omega
  · exact hpair f hf g hgM ⟨by rw [k.1, hq.2.1], by rw [k.2.1, hq.1], by rw [k.2.2, hq.2.2]⟩

/-- A theory without a factor U(1): `ι` is empty. -/
theorem without_charges [IsEmpty ι] {κ : Type} [Fintype κ] {N : ℕ} (hodd : Odd N) (h3 : 3 ≤ N)
    {F : κ → Field ι} (h : Meets N F) : 18 ≤ components F := by
  by_contra hn
  have hg := good_of_meets hodd h
  have hown := not_self_conj (by omega) h
  rw [components_eq] at hn
  have own : ∀ f ∈ content F, f.p ≠ f.q := fun f hf e => hown f hf ⟨e, e.symm, rfl, fun i => isEmptyElim i⟩
  have pair : ∀ f ∈ content F, ∀ g ∈ content F, ¬ (g.p = f.q ∧ g.q = f.p ∧ g.t = f.t) :=
    fun f hf g hg' e => hg.pairs f hf g hg' (own f hf) ⟨e.1, e.2.1, e.2.2, fun i => isEmptyElim i⟩
  obtain ⟨a, h1, h2⟩ := h.both
  have ha : F a ∈ content F := mem_content.2 ⟨a, rfl⟩
  have hq : (F a).Is 1 0 1 ∨ (F a).Is 0 1 1 := by
    obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem ha
    have hc := hg.cubic
    rw [hR, cb_cons] at hc
    rw [hR, sz_cons] at hn
    exact only_quark_doublet (F a) R h2 (own _ ha) (by omega) hc
  rcases hq with hq | hq
  · exact hn (eighteen hg.cubic hg.even own pair ha hq)
  · have := eighteen (M := (content F).map Field.conj) hg.conj.cubic hg.conj.even
      (fun f hf => by
        obtain ⟨g, hg', rfl⟩ := Multiset.mem_map.1 hf
        exact fun e => own g hg' e.symm)
      (fun f hf g hg' e => by
        obtain ⟨f', hf', rfl⟩ := Multiset.mem_map.1 hf
        obtain ⟨g', hg'', rfl⟩ := Multiset.mem_map.1 hg'
        exact pair f' hf' g' hg'' ⟨e.2.1, e.1, e.2.2⟩)
      (Multiset.mem_map_of_mem _ ha) (Is_conj hq)
    rw [sz_conj] at this
    exact hn this

/-! ## Neutral contents -/

/-- The conditions on the charges hold for fields without charge. -/
theorem neutral_anomalies {κ : Type} [Fintype κ] {G : κ → Field ι} (h0 : ∀ a i, (G a).y i = 0)
    (hc : ∑ a, (G a).cubic = 0) (he : Even (∑ a, (G a).doublets)) : AnomalyFree G where
  color := hc
  witten := he
  gluons i := by simp [h0]
  weak i := by simp [h0]
  gravity i := by simp [h0]
  charges i j k := by simp [h0]

/-- A field that is a triplet of SU(3) and a triplet of SU(2), and three antitriplets of SU(3). -/
def eighteenContent : Fin 4 → Field ι :=
  ![⟨1, 0, 2, fun _ => 0⟩, ⟨0, 1, 0, fun _ => 0⟩, ⟨0, 1, 0, fun _ => 0⟩, ⟨0, 1, 0, fun _ => 0⟩]

/-- A quark doublet and two antitriplets. -/
def quarksOnly : Fin 3 → Field ι :=
  ![⟨1, 0, 1, fun _ => 0⟩, ⟨0, 1, 0, fun _ => 0⟩, ⟨0, 1, 0, fun _ => 0⟩]

/-- A quark doublet, two antitriplets and a doublet without color. -/
def quarksAndADoublet : Fin 4 → Field ι :=
  ![⟨1, 0, 1, fun _ => 0⟩, ⟨0, 1, 0, fun _ => 0⟩, ⟨0, 1, 0, fun _ => 0⟩, ⟨0, 0, 1, fun _ => 0⟩]

theorem sum_copies' {κ R : Type} [Fintype κ] [Semiring R] (N : ℕ) (F : κ → Field ι)
    (w : Field ι → R) : ∑ x, w (copies N F x) = N * ∑ a, w (F a) := by
  rw [Fintype.sum_prod_type]
  simp [copies]

theorem components_eighteen : components (eighteenContent (ι := ι)) = 18 := by
  rw [components, Fin.sum_univ_four]
  change colorDim 1 0 * (2 + 1) + colorDim 0 1 * (0 + 1) + colorDim 0 1 * (0 + 1)
    + colorDim 0 1 * (0 + 1) = 18
  decide

/-- Eighteen components are enough without charges, for any number of copies. -/
theorem eighteen_meets (N : ℕ) : Meets N (eighteenContent (ι := ι)) := by
  have key : ∀ a b : Fin 4, ¬ IsConj (eighteenContent (ι := ι) a) (eighteenContent b) := by
    intro a b hc
    obtain ⟨h1, h2, h3, -⟩ := hc
    fin_cases a <;> fin_cases b <;>
      first
        | exact absurd h1 one_ne_zero
        | exact absurd h1 zero_ne_one
        | exact absurd h3 (Nat.succ_ne_zero _)
        | exact absurd h3 (Nat.succ_ne_zero _).symm
  refine ⟨⟨0, Or.inl one_ne_zero, two_ne_zero⟩, neutral_anomalies ?_ ?_ ?_, ⟨fun x y _ => key _ _,
    fun x hx => absurd hx (key _ _)⟩⟩
  · rintro ⟨-, a⟩ i
    fin_cases a <;> rfl
  · rw [sum_copies', Fin.sum_univ_four]
    have : (eighteenContent (ι := ι) 0).cubic + (eighteenContent (ι := ι) 1).cubic
        + (eighteenContent (ι := ι) 2).cubic + (eighteenContent (ι := ι) 3).cubic = 0 := by
      change colorCubic 1 0 * ((2 : ℕ) + 1) + colorCubic 0 1 * ((0 : ℕ) + 1)
        + colorCubic 0 1 * ((0 : ℕ) + 1) + colorCubic 0 1 * ((0 : ℕ) + 1) = 0
      decide
    rw [this, mul_zero]
  · rw [sum_copies', Fin.sum_univ_four]
    refine Even.mul_left ?_ _
    change Even (colorDim 1 0 * weakIndex 2 + colorDim 0 1 * weakIndex 0
      + colorDim 0 1 * weakIndex 0 + colorDim 0 1 * weakIndex 0)
    decide

/-! ## Other numbers of copies -/

/-- Twelve components are necessary for any number of copies. -/
theorem twelve {κ : Type} [Fintype κ] {N : ℕ} (hN : N ≠ 0) {F : κ → Field ι} (h : Meets N F) :
    12 ≤ components F := by
  by_contra hn
  have hc := cubic_of_meets hN h
  rw [components_eq] at hn
  obtain ⟨a, h1, h2⟩ := h.both
  have ha : F a ∈ content F := mem_content.2 ⟨a, rfl⟩
  have main : ∀ {M : Multiset (Field ι)} {f : Field ι}, f ∈ M → f.Is 1 0 1 → cb M = 0 →
      sz M ≤ 15 → 12 ≤ sz M := by
    intro M f hf hq hc hs
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hf
    rw [cb_cons] at hc
    rw [sz_cons] at hs ⊢
    have f1 := (size_eq f hq).1.trans (show colorDim 1 0 * (1 + 1) = 6 by decide)
    rcases beside_the_doublet f R hq hs hc with ⟨g, S, rfl, hg, -, -⟩ | ⟨u, d, S, rfl, hu, hd, -, -⟩
    · have g1 := (size_eq g hg).1.trans (show colorDim 0 1 * (1 + 1) = 6 by decide)
      rw [sz_cons]
      omega
    · have u1 := (size_eq u hu).1.trans (show colorDim 0 1 * (0 + 1) = 3 by decide)
      have d1 := (size_eq d hd).1.trans (show colorDim 0 1 * (0 + 1) = 3 by decide)
      rw [sz_cons, sz_cons]
      omega
  rcases the_field_that_feels_both hc (by omega) ha h1 h2 with hq | hq
  · exact hn (main ha hq hc (by omega))
  · have := main (Multiset.mem_map_of_mem Field.conj ha) (Is_conj hq) (by rw [cb_conj, hc, neg_zero])
      (by rw [sz_conj]; omega)
    rw [sz_conj] at this
    exact hn this

/-- Fourteen components are necessary for any odd number of copies. -/
theorem fourteen {κ : Type} [Fintype κ] {N : ℕ} (hodd : Odd N) {F : κ → Field ι} (h : Meets N F) :
    14 ≤ components F := by
  by_contra hn
  have hg := good_of_meets hodd h
  rw [components_eq] at hn
  obtain ⟨a, h1, h2⟩ := h.both
  have ha : F a ∈ content F := mem_content.2 ⟨a, rfl⟩
  have main : ∀ {M : Multiset (Field ι)} {f : Field ι}, Good M → f ∈ M → f.Is 1 0 1 → sz M ≤ 15 →
      14 ≤ sz M := by
    intro M f hg hf hq hs
    obtain ⟨u, d, l, S, rfl, hu, hd, hl, -⟩ := with_a_lepton_doublet hg.toBalanced hf hq
      (fun g hg' => hg.pairs f hf g hg' (by rw [hq.1, hq.2.1]; decide)) hs
    have f1 := (size_eq f hq).1.trans (show colorDim 1 0 * (1 + 1) = 6 by decide)
    have u1 := (size_eq u hu).1.trans (show colorDim 0 1 * (0 + 1) = 3 by decide)
    have d1 := (size_eq d hd).1.trans (show colorDim 0 1 * (0 + 1) = 3 by decide)
    have l1 := (size_eq l hl).1.trans (show colorDim 0 0 * (1 + 1) = 2 by decide)
    rw [sz_cons, sz_cons, sz_cons, sz_cons]
    omega
  rcases the_field_that_feels_both hg.cubic (by omega) ha h1 h2 with hq | hq
  · exact hn (main hg ha hq (by omega))
  · have := main hg.conj (Multiset.mem_map_of_mem Field.conj ha) (Is_conj hq) (by rw [sz_conj]; omega)
    rw [sz_conj] at this
    exact hn this

theorem components_quarksOnly : components (quarksOnly (ι := ι)) = 12 := by
  rw [components, Fin.sum_univ_three]
  change colorDim 1 0 * (1 + 1) + colorDim 0 1 * (0 + 1) + colorDim 0 1 * (0 + 1) = 12
  decide

theorem quarksOnly_not_conj (a b : Fin 3) :
    ¬ IsConj (quarksOnly (ι := ι) a) (quarksOnly b) := by
  rintro ⟨h1, h2, h3, -⟩
  fin_cases a <;> fin_cases b <;>
    first
      | exact absurd h1 one_ne_zero
      | exact absurd h1 zero_ne_one
      | exact absurd h3 (Nat.succ_ne_zero _)
      | exact absurd h3 (Nat.succ_ne_zero _).symm

theorem quarksOnly_color (N : ℕ) : ∑ x, (copies N (quarksOnly (ι := ι)) x).cubic = 0 := by
  rw [sum_copies', Fin.sum_univ_three]
  have : (quarksOnly (ι := ι) 0).cubic + (quarksOnly (ι := ι) 1).cubic
      + (quarksOnly (ι := ι) 2).cubic = 0 := by
    change colorCubic 1 0 * ((1 : ℕ) + 1) + colorCubic 0 1 * ((0 : ℕ) + 1)
      + colorCubic 0 1 * ((0 : ℕ) + 1) = 0
    decide
  rw [this, mul_zero]

/-- For an even number of copies twelve components are enough: the quarks alone. -/
theorem quarksOnly_meets {N : ℕ} (hN : Even N) : Meets N (quarksOnly (ι := ι)) := by
  refine ⟨⟨0, Or.inl one_ne_zero, one_ne_zero⟩, neutral_anomalies ?_ (quarksOnly_color N) ?_,
    ⟨fun x y _ => quarksOnly_not_conj _ _, fun x hx => absurd hx (quarksOnly_not_conj _ _)⟩⟩
  · rintro ⟨-, a⟩ i
    fin_cases a <;> rfl
  · rw [sum_copies' N quarksOnly Field.doublets]
    exact Even.mul_right hN _

theorem components_quarksAndADoublet : components (quarksAndADoublet (ι := ι)) = 14 := by
  rw [components, Fin.sum_univ_four]
  change colorDim 1 0 * (1 + 1) + colorDim 0 1 * (0 + 1) + colorDim 0 1 * (0 + 1)
    + colorDim 0 0 * (1 + 1) = 14
  decide

/-- For a single copy fourteen components are enough: the quarks and one doublet without charge. -/
theorem quarksAndADoublet_meets : Meets 1 (quarksAndADoublet (ι := ι)) := by
  have key : ∀ a b : Fin 4, IsConj (quarksAndADoublet (ι := ι) a) (quarksAndADoublet b) →
      a = 3 ∧ b = 3 := by
    rintro a b ⟨h1, h2, h3, -⟩
    fin_cases a <;> fin_cases b <;>
      first
        | exact ⟨rfl, rfl⟩
        | exact absurd h1 one_ne_zero
        | exact absurd h1 zero_ne_one
        | exact absurd h2 one_ne_zero
        | exact absurd h2 zero_ne_one
        | exact absurd h3 (Nat.succ_ne_zero _)
        | exact absurd h3 (Nat.succ_ne_zero _).symm
  refine ⟨⟨0, Or.inl one_ne_zero, one_ne_zero⟩, neutral_anomalies ?_ ?_ ?_, ⟨?_, ?_⟩⟩
  · rintro ⟨-, a⟩ i
    fin_cases a <;> rfl
  · rw [sum_copies', Fin.sum_univ_four]
    have : (quarksAndADoublet (ι := ι) 0).cubic + (quarksAndADoublet (ι := ι) 1).cubic
        + (quarksAndADoublet (ι := ι) 2).cubic + (quarksAndADoublet (ι := ι) 3).cubic = 0 := by
      change colorCubic 1 0 * ((1 : ℕ) + 1) + colorCubic 0 1 * ((0 : ℕ) + 1)
        + colorCubic 0 1 * ((0 : ℕ) + 1) + colorCubic 0 0 * ((1 : ℕ) + 1) = 0
      decide
    rw [this, mul_zero]
  · rw [sum_copies', Fin.sum_univ_four]
    refine Even.mul_left ?_ _
    change Even (colorDim 1 0 * weakIndex 1 + colorDim 0 1 * weakIndex 0
      + colorDim 0 1 * weakIndex 0 + colorDim 0 0 * weakIndex 1)
    decide
  · rintro ⟨m, a⟩ ⟨n, b⟩ hne hc
    obtain ⟨ha, hb⟩ := key a b hc
    exact hne (by rw [ha, hb, Subsingleton.elim m n])
  · rintro ⟨m, a⟩ hc
    obtain ⟨ha, -⟩ := key a a hc
    change ¬ Even (quarksAndADoublet (ι := ι) a).t
    rw [ha]
    change ¬ Even 1
    decide

/-! ## Least cost -/

/-- The cost of a theory in which each generator of the symmetry costs `g` and each component of a field
costs `f`: SU(3) has 8 generators, SU(2) has 3, and there are `k` factors U(1). -/
def cost (g f : ℝ) (k : ℕ) (n : ℕ) : ℝ := g * (8 + 3 + k) + f * n

/-- **Corollary S13.** For an odd number `N` of copies, three or more, and a generator that costs less than
`3 N` components, the Standard Model is the theory of least cost, with one factor U(1). No other theory
costs as little. -/
theorem least_cost {κ : Type} [Fintype κ] [Fintype ι] {N : ℕ} (hodd : Odd N) (h3 : 3 ≤ N)
    {F : κ → Field ι} (h : Meets N F) {g f : ℝ} (hg : 0 < g) (hf : g < 3 * N * f) :
    cost g f 1 (N * 15) ≤ cost g f (Fintype.card ι) (N * components F) ∧
      (cost g f (Fintype.card ι) (N * components F) = cost g f 1 (N * 15) ↔
        Fintype.card ι = 1 ∧ OneGeneration (content F)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hNf : 0 < N * f := by nlinarith
  obtain ⟨h15, hone⟩ := least_theory hodd h3 h
  unfold cost
  push_cast
  rcases Nat.lt_trichotomy (Fintype.card ι) 1 with hk | hk | hk
  · have hk0 : Fintype.card ι = 0 := by omega
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hk0
    have h18 : (18 : ℝ) ≤ components F := by exact_mod_cast without_charges hodd h3 h
    have hm := mul_le_mul_of_nonneg_left h18 hNf.le
    have hkR : (Fintype.card ι : ℝ) = 0 := by rw [hk0, Nat.cast_zero]
    rw [hkR]
    exact ⟨by nlinarith, ⟨fun e => by nlinarith, fun e => absurd e.1 (by omega)⟩⟩
  · have h15' : (15 : ℝ) ≤ components F := by exact_mod_cast h15
    have hm := mul_le_mul_of_nonneg_left h15' hNf.le
    have hkR : (Fintype.card ι : ℝ) = 1 := by rw [hk, Nat.cast_one]
    rw [hkR]
    refine ⟨by nlinarith, ⟨fun e => ⟨hk, hone.1 ?_⟩, fun e => ?_⟩⟩
    · have e1 : (N * f) * ((components F : ℝ) - 15) = 0 := by linear_combination e
      have e2 := (mul_eq_zero.1 e1).resolve_left hNf.ne'
      have e3 : (components F : ℝ) = 15 := by linarith
      exact_mod_cast e3
    · rw [hone.2 e.2]
      push_cast
      ring
  · have h15' : (15 : ℝ) ≤ components F := by exact_mod_cast h15
    have hm := mul_le_mul_of_nonneg_left h15' hNf.le
    have hk2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hk
    have hm2 := mul_le_mul_of_nonneg_left hk2 hg.le
    exact ⟨by nlinarith, ⟨fun e => by nlinarith, fun e => absurd e.1 (by omega)⟩⟩

/-- If a generator costs more than `3 N` components, the theory of 18 components without a factor U(1)
costs less than every theory that has one. -/
theorem without_a_charge_is_cheaper {κ : Type} [Fintype κ] [Fintype ι] {N : ℕ} (hodd : Odd N)
    (h3 : 3 ≤ N) {F : κ → Field ι} (h : Meets N F) (hk : 1 ≤ Fintype.card ι) {g f : ℝ} (hf : 0 ≤ f)
    (hg : 3 * N * f < g) : cost g f 0 (N * 18) < cost g f (Fintype.card ι) (N * components F) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hNf : 0 ≤ N * f := mul_nonneg hN.le hf
  have h15 : (15 : ℝ) ≤ components F := by exact_mod_cast (least_theory hodd h3 h).1
  have hm := mul_le_mul_of_nonneg_left h15 hNf
  have hk1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hk
  have hm2 := mul_le_mul_of_nonneg_left hk1 (show 0 ≤ g by nlinarith)
  unfold cost
  push_cast
  nlinarith

end Paper2
