/-
Paper 2. Each condition of Theorem S8 is needed, and one scalar doublet serves all masses.

If one condition is dropped and the others are kept, there is a theory with fewer than 15 components in
each copy. The conditions are taken in this order: some field feels both groups, the cubic anomaly of
SU(3), the anomaly of Witten, the anomalies of the charges, no mass term, an odd number of copies, and
three copies or more. Two further examples concern the gauge group itself: a group without complex
representations, and a group with a single simple factor.
-/
import LeastTheory

set_option autoImplicit false

namespace Paper2

variable {ι : Type}

/-! ## The conditions one by one -/

/-- The conditions on the charges alone. -/
structure ChargesFree {κ : Type} [Fintype κ] (F : κ → Field ι) : Prop where
  gluons : ∀ i, ∑ a, ((F a).gluon : ℝ) * (F a).y i = 0
  weak : ∀ i, ∑ a, ((F a).doublets : ℝ) * (F a).y i = 0
  gravity : ∀ i, ∑ a, ((F a).size : ℝ) * (F a).y i = 0
  charges : ∀ i j k, ∑ a, ((F a).size : ℝ) * ((F a).y i * (F a).y j * (F a).y k) = 0

theorem neutral_charges {κ : Type} [Fintype κ] {G : κ → Field ι} (h0 : ∀ a i, (G a).y i = 0) :
    ChargesFree G where
  gluons i := by simp [h0]
  weak i := by simp [h0]
  gravity i := by simp [h0]
  charges i j k := by simp [h0]

theorem anomalyFree_iff {κ : Type} [Fintype κ] (F : κ → Field ι) :
    AnomalyFree F ↔ ∑ a, (F a).cubic = 0 ∧ Even (∑ a, (F a).doublets) ∧ ChargesFree F :=
  ⟨fun h => ⟨h.color, h.witten, h.gluons, h.weak, h.gravity, h.charges⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, h.2.2.3, h.2.2.4⟩⟩

/-! ## A field that feels both groups -/

/-- A theory without matter meets every condition but the first. -/
theorem without_a_common_field (N : ℕ) (F : Fin 0 → Field ι) :
    ¬ FeelsBoth F ∧ AnomalyFree (copies N F) ∧ NoMass (copies N F) ∧ components F = 0 := by
  refine ⟨fun ⟨a, _⟩ => a.elim0, neutral_anomalies (fun x => x.2.elim0) ?_ ?_,
    ⟨fun x => x.2.elim0, fun x => x.2.elim0⟩, rfl⟩
  · simp
  · simp

/-! ## The cubic anomaly of SU(3) -/

/-- Two quark doublets. -/
def twoQuarkDoublets : Fin 2 → Field ι := ![⟨1, 0, 1, fun _ => 0⟩, ⟨1, 0, 1, fun _ => 0⟩]

theorem without_the_cubic_anomaly {N : ℕ} (hN : N ≠ 0) :
    FeelsBoth (twoQuarkDoublets (ι := ι)) ∧
      ∑ x, (copies N (twoQuarkDoublets (ι := ι)) x).cubic ≠ 0 ∧
      Even (∑ x, (copies N (twoQuarkDoublets (ι := ι)) x).doublets) ∧
      ChargesFree (copies N (twoQuarkDoublets (ι := ι))) ∧
      NoMass (copies N (twoQuarkDoublets (ι := ι))) ∧ components (twoQuarkDoublets (ι := ι)) = 12 := by
  have key : ∀ a b : Fin 2, ¬ IsConj (twoQuarkDoublets (ι := ι) a) (twoQuarkDoublets b) := by
    rintro a b ⟨h1, -⟩
    fin_cases a <;> fin_cases b <;> exact absurd h1 one_ne_zero
  refine ⟨⟨0, Or.inl one_ne_zero, one_ne_zero⟩, ?_, ?_, neutral_charges ?_,
    ⟨fun x y _ => key _ _, fun x hx => absurd hx (key _ _)⟩, ?_⟩
  · rw [sum_copies', Fin.sum_univ_two]
    refine mul_ne_zero (Nat.cast_ne_zero.2 hN) ?_
    change colorCubic 1 0 * ((1 : ℕ) + 1) + colorCubic 1 0 * ((1 : ℕ) + 1) ≠ 0
    decide
  · rw [sum_copies', Fin.sum_univ_two]
    refine Even.mul_left ?_ _
    change Even (colorDim 1 0 * weakIndex 1 + colorDim 1 0 * weakIndex 1)
    decide
  · rintro ⟨-, a⟩ i
    fin_cases a <;> rfl
  · rw [components, Fin.sum_univ_two]
    change colorDim 1 0 * (1 + 1) + colorDim 1 0 * (1 + 1) = 12
    decide

/-! ## The anomaly of Witten -/

theorem without_the_anomaly_of_witten {N : ℕ} (hN : Odd N) :
    FeelsBoth (quarksOnly (ι := ι)) ∧
      ∑ x, (copies N (quarksOnly (ι := ι)) x).cubic = 0 ∧
      ¬ Even (∑ x, (copies N (quarksOnly (ι := ι)) x).doublets) ∧
      ChargesFree (copies N (quarksOnly (ι := ι))) ∧
      NoMass (copies N (quarksOnly (ι := ι))) ∧ components (quarksOnly (ι := ι)) = 12 := by
  refine ⟨⟨0, Or.inl one_ne_zero, one_ne_zero⟩, quarksOnly_color N, ?_, neutral_charges ?_,
    ⟨fun x y _ => quarksOnly_not_conj _ _, fun x hx => absurd hx (quarksOnly_not_conj _ _)⟩,
    components_quarksOnly⟩
  · rw [sum_copies', Fin.sum_univ_three, Nat.not_even_iff_odd]
    refine Odd.mul hN ?_
    change Odd (colorDim 1 0 * weakIndex 1 + colorDim 0 1 * weakIndex 0 + colorDim 0 1 * weakIndex 0)
    decide
  · rintro ⟨-, a⟩ i
    fin_cases a <;> rfl

/-! ## The anomalies of the charges -/

/-- The quarks and one doublet without color, all with charge 1. -/
def allChargedAlike : Fin 4 → Field ι :=
  ![⟨1, 0, 1, fun _ => 1⟩, ⟨0, 1, 0, fun _ => 1⟩, ⟨0, 1, 0, fun _ => 1⟩, ⟨0, 0, 1, fun _ => 1⟩]

theorem without_the_anomalies_of_the_charges [Nonempty ι] (N : ℕ) :
    FeelsBoth (allChargedAlike (ι := ι)) ∧
      ∑ x, (copies N (allChargedAlike (ι := ι)) x).cubic = 0 ∧
      Even (∑ x, (copies N (allChargedAlike (ι := ι)) x).doublets) ∧
      NoMass (copies N (allChargedAlike (ι := ι))) ∧ components (allChargedAlike (ι := ι)) = 14 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hy : ∀ a : Fin 4, (allChargedAlike (ι := ι) a).y i = 1 := by
    intro a
    fin_cases a <;> rfl
  have key : ∀ a b : Fin 4, ¬ IsConj (allChargedAlike (ι := ι) a) (allChargedAlike b) := by
    intro a b hc
    have := hc.2.2.2 i
    rw [hy a, hy b] at this
    norm_num at this
  refine ⟨⟨0, Or.inl one_ne_zero, one_ne_zero⟩, ?_, ?_,
    ⟨fun x y _ => key _ _, fun x hx => absurd hx (key _ _)⟩, ?_⟩
  · rw [sum_copies', Fin.sum_univ_four]
    have : (allChargedAlike (ι := ι) 0).cubic + (allChargedAlike (ι := ι) 1).cubic
        + (allChargedAlike (ι := ι) 2).cubic + (allChargedAlike (ι := ι) 3).cubic = 0 := by
      change colorCubic 1 0 * ((1 : ℕ) + 1) + colorCubic 0 1 * ((0 : ℕ) + 1)
        + colorCubic 0 1 * ((0 : ℕ) + 1) + colorCubic 0 0 * ((1 : ℕ) + 1) = 0
      decide
    rw [this, mul_zero]
  · rw [sum_copies', Fin.sum_univ_four]
    refine Even.mul_left ?_ _
    change Even (colorDim 1 0 * weakIndex 1 + colorDim 0 1 * weakIndex 0
      + colorDim 0 1 * weakIndex 0 + colorDim 0 0 * weakIndex 1)
    decide
  · rw [components, Fin.sum_univ_four]
    change colorDim 1 0 * (1 + 1) + colorDim 0 1 * (0 + 1) + colorDim 0 1 * (0 + 1)
      + colorDim 0 0 * (1 + 1) = 14
    decide

/-! ## No mass term -/

/-- A quark doublet and its conjugate. -/
def doubletAndConjugate : Fin 2 → Field ι := ![⟨1, 0, 1, fun _ => 0⟩, ⟨0, 1, 1, fun _ => 0⟩]

theorem with_mass_terms {N : ℕ} (hN : N ≠ 0) :
    FeelsBoth (doubletAndConjugate (ι := ι)) ∧
      AnomalyFree (copies N (doubletAndConjugate (ι := ι))) ∧
      ¬ NoMass (copies N (doubletAndConjugate (ι := ι))) ∧
      components (doubletAndConjugate (ι := ι)) = 12 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨⟨0, Or.inl one_ne_zero, one_ne_zero⟩, neutral_anomalies ?_ ?_ ?_, fun h => ?_, ?_⟩
  · rintro ⟨-, a⟩ i
    fin_cases a <;> rfl
  · rw [sum_copies', Fin.sum_univ_two]
    have : (doubletAndConjugate (ι := ι) 0).cubic + (doubletAndConjugate (ι := ι) 1).cubic = 0 := by
      change colorCubic 1 0 * ((1 : ℕ) + 1) + colorCubic 0 1 * ((1 : ℕ) + 1) = 0
      decide
    rw [this, mul_zero]
  · rw [sum_copies', Fin.sum_univ_two]
    refine Even.mul_left ?_ _
    change Even (colorDim 1 0 * weakIndex 1 + colorDim 0 1 * weakIndex 1)
    decide
  · exact h.pair (⟨0, Nat.pos_of_ne_zero hN⟩, 0) (⟨0, Nat.pos_of_ne_zero hN⟩, 1)
      (fun e => h01 (congrArg Prod.snd e))
      ⟨rfl, rfl, rfl, fun _ => (neg_zero : -(0 : ℝ) = 0).symm⟩
  · rw [components, Fin.sum_univ_two]
    change colorDim 1 0 * (1 + 1) + colorDim 0 1 * (1 + 1) = 12
    decide

/-! ## Other gauge groups -/

/-- Index of the representation of SU(2) of dimension `m`, equal to 1 for the doublet. -/
def indexOfDim (m : ℤ) : ℤ := m * (m ^ 2 - 1) / 6

/-- Seven fields under SU(2) x SU(2) x U(1): the two dimensions and the charge. -/
def twoWeakGroups : List (ℤ × ℤ × ℤ) :=
  [(2, 2, 1), (2, 1, -6), (2, 1, 4), (1, 2, -6), (1, 2, 4), (1, 1, -5), (1, 1, 9)]

/-- With SU(2) x SU(2) x U(1), a group whose simple factors have no complex representations, 14
components are enough: the numbers of doublets are even, the anomalies of the charge with either group,
with gravity and with itself vanish, and no two fields, a field with itself included, are conjugate. -/
theorem without_complex_representations :
    Even (twoWeakGroups.map fun f => indexOfDim f.1 * f.2.1).sum ∧
    Even (twoWeakGroups.map fun f => f.1 * indexOfDim f.2.1).sum ∧
    (twoWeakGroups.map fun f => indexOfDim f.1 * f.2.1 * f.2.2).sum = 0 ∧
    (twoWeakGroups.map fun f => f.1 * indexOfDim f.2.1 * f.2.2).sum = 0 ∧
    (twoWeakGroups.map fun f => f.1 * f.2.1 * f.2.2).sum = 0 ∧
    (twoWeakGroups.map fun f => f.1 * f.2.1 * f.2.2 ^ 3).sum = 0 ∧
    (∀ f ∈ twoWeakGroups, ∀ g ∈ twoWeakGroups, ¬ (g.1 = f.1 ∧ g.2.1 = f.2.1 ∧ g.2.2 = -f.2.2)) ∧
    (twoWeakGroups.map fun f => f.1 * f.2.1).sum = 14 := by decide

/-- Four fields under SU(3) x U(1): the cubic anomaly, 1 for a triplet and -1 for an antitriplet, and
the charge. -/
def colorAndCharge : List (ℤ × ℤ) := [(1, -8), (1, 8), (-1, -7), (-1, 7)]

/-- With SU(3) x U(1), a group with a single simple factor, 12 components are enough. -/
theorem without_a_second_factor :
    (colorAndCharge.map fun f => f.1).sum = 0 ∧
    (colorAndCharge.map fun f => f.2).sum = 0 ∧
    (colorAndCharge.map fun f => 3 * f.2).sum = 0 ∧
    (colorAndCharge.map fun f => 3 * f.2 ^ 3).sum = 0 ∧
    (∀ f ∈ colorAndCharge, ∀ g ∈ colorAndCharge, ¬ (g.1 = -f.1 ∧ g.2 = -f.2)) ∧
    (colorAndCharge.map fun _ => (3 : ℤ)).sum = 12 := by decide

/-! ## The number of copies -/

/-- For an even number of copies 12 components are the least, for a single copy 14. -/
theorem other_numbers_of_copies :
    (∀ N, N ≠ 0 → Even N → Meets N (quarksOnly (ι := ι)) ∧ components (quarksOnly (ι := ι)) = 12 ∧
      ∀ {κ : Type} [Fintype κ] {F : κ → Field ι}, Meets N F → 12 ≤ components F) ∧
    (Meets 1 (quarksAndADoublet (ι := ι)) ∧ components (quarksAndADoublet (ι := ι)) = 14 ∧
      ∀ {κ : Type} [Fintype κ] {F : κ → Field ι}, Meets 1 F → 14 ≤ components F) :=
  ⟨fun _ h0 hN => ⟨quarksOnly_meets hN, components_quarksOnly, fun h => twelve h0 h⟩,
    quarksAndADoublet_meets, components_quarksAndADoublet, fun h => fourteen odd_one h⟩

/-! ## A neutral field and the scalar field -/

/-- A field without color, without weak charge and without charge can form a mass term with itself, so a
right-handed neutrino is excluded by the condition that there is no mass term. -/
theorem no_neutral_singlet {κ : Type} {F : κ → Field ι} (h : NoMass F) (a : κ) :
    ¬ ((F a).p = 0 ∧ (F a).q = 0 ∧ (F a).t = 0 ∧ ∀ i, (F a).y i = 0) := by
  rintro ⟨h1, h2, h3, h4⟩
  refine h.own a ⟨by rw [h1, h2], by rw [h1, h2], rfl, fun i => by rw [h4 i, neg_zero]⟩ ?_
  rw [h3]
  exact ⟨0, rfl⟩

/-- Two fields and a scalar field with charges `h`, or its conjugate, form a neutral combination. -/
def Couples (f g : Field ι) (h : ι → ℝ) : Prop :=
  (∀ i, f.y i + g.y i + h i = 0) ∨ ∀ i, f.y i + g.y i = h i

/-- A scalar doublet gives mass to the up quarks if and only if its charge is 3 or -3 times that of the
quark doublet, and the same holds for the down quarks and for the electrons. So one doublet serves all
three. -/
theorem one_scalar_doublet (v h : ι → ℝ) :
    (Couples (generation v 0) (generation v 1) h ↔ (h = fun i => 3 * v i) ∨ h = fun i => -3 * v i) ∧
    (Couples (generation v 0) (generation v 2) h ↔ (h = fun i => 3 * v i) ∨ h = fun i => -3 * v i) ∧
    (Couples (generation v 3) (generation v 4) h ↔ (h = fun i => 3 * v i) ∨ h = fun i => -3 * v i) := by
  have y0 : ∀ i, (generation v 0).y i = v i := fun _ => rfl
  have y1 : ∀ i, (generation v 1).y i = -4 * v i := fun _ => rfl
  have y2 : ∀ i, (generation v 2).y i = 2 * v i := fun _ => rfl
  have y3 : ∀ i, (generation v 3).y i = -3 * v i := fun _ => rfl
  have y4 : ∀ i, (generation v 4).y i = 6 * v i := fun _ => rfl
  simp only [Couples, y0, y1, y2, y3, y4, funext_iff]
  refine ⟨or_congr ?_ ?_, Iff.trans or_comm (or_congr ?_ ?_), Iff.trans or_comm (or_congr ?_ ?_)⟩ <;>
    refine forall_congr' fun i => ⟨fun e => ?_, fun e => ?_⟩ <;> linarith

/-- The Standard Model with three generations: 12 generators, 45 components of fermions and 4 of the
scalar doublet. -/
theorem sixty_one : (8 + 3 + 1) + 3 * 15 + 2 * 2 = 61 := by decide

end Paper2
