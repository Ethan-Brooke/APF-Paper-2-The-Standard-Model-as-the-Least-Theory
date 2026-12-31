/-
One generation of the Standard Model is a finite system of Paper 5, with the forces for its operations.

The 15 components are those of the fields Q, u^c, d^c, L, e^c with the hypercharges 1, -4, 2, -3, 6 (in units of 1/6). The forces are all
matrices of SU(3) x SU(2) x U(1) on them. A fifth of the full turn of hypercharge, applied once, twice, three and four times, with real
coefficients adds up to the number i, the same for all 15 components. So the forces alone make the quarter turn of Paper 5, and by
`matter_is_a_system_of_paper_5` they allow no mass.
-/
import FromPaper5
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false

open Complex LinearMap Matrix
open scoped InnerProductSpace ComplexConjugate Kronecker

namespace Paper2

/-! ## Matrices on a space of complex columns, for any set of rows -/

section Acts

variable {κ : Type} [Fintype κ] [DecidableEq κ]

instance finite_columns : FiniteDimensional ℝ (EuclideanSpace ℂ κ) :=
  have : Module.Finite ℝ ℂ := Module.Finite.of_basis Complex.basisOneI
  Module.Finite.trans ℂ (EuclideanSpace ℂ κ)

omit [DecidableEq κ] in
theorem comparison_is (x y : EuclideanSpace ℂ κ) : ⟪x, y⟫_ℝ = (star x.ofLp ⬝ᵥ y.ofLp).re := by
  rw [PiLp.inner_apply, dotProduct, re_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.inner, mul_comm]; rfl

/-- What a matrix does to the columns. -/
noncomputable def acts : Matrix κ κ ℂ →ₐ[ℝ] (EuclideanSpace ℂ κ →ₗ[ℝ] EuclideanSpace ℂ κ) where
  toFun M := { toFun := fun x => WithLp.toLp 2 (M *ᵥ x.ofLp), map_add' := fun x y => by simp [mulVec_add]
               map_smul' := fun r x => by simp [mulVec_smul] }
  map_one' := by ext x : 1; simp
  map_mul' M N := by ext x : 1; simp [mulVec_mulVec]
  map_zero' := by ext x : 1; simp
  map_add' M N := by ext x : 1; simp [add_mulVec]
  commutes' r := by ext x : 1; simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]

theorem acts_is (M : Matrix κ κ ℂ) (x : EuclideanSpace ℂ κ) : acts M x = WithLp.toLp 2 (M *ᵥ x.ofLp) := rfl

theorem acts_adjoint (M : Matrix κ κ ℂ) : adjoint (acts M) = acts Mᴴ := by
  symm; rw [eq_adjoint_iff]; intro x y
  rw [comparison_is, comparison_is, acts_is, acts_is, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

/-- The number i on all columns. -/
noncomputable abbrev theNumberI : EuclideanSpace ℂ κ →ₗ[ℝ] EuclideanSpace ℂ κ := acts (I • (1 : Matrix κ κ ℂ))

theorem i_twice : (theNumberI : EuclideanSpace ℂ κ →ₗ[ℝ] EuclideanSpace ℂ κ) * theNumberI = -1 := by
  rw [← map_mul, smul_mul_smul_comm, I_mul_I, one_mul, neg_smul, one_smul, map_neg, map_one]

theorem i_adjoint : adjoint (theNumberI : EuclideanSpace ℂ κ →ₗ[ℝ] EuclideanSpace ℂ κ) = -theNumberI := by
  rw [acts_adjoint, conjTranspose_smul, conjTranspose_one, ← map_neg]
  congr 1
  rw [← neg_smul]
  congr 1
  simp

theorem i_along (M : Matrix κ κ ℂ) : acts M * theNumberI = theNumberI * acts M := by
  rw [← map_mul, ← map_mul, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

end Acts

/-! ## The generation -/

/-- The 15 components: Q, u^c, d^c, L, e^c. -/
abbrev Rows : Type := (Fin 3 × Fin 2) ⊕ (Fin 3 ⊕ (Fin 3 ⊕ (Fin 2 ⊕ Unit)))

/-- The matrix of a gauge transformation on the 15 components. `z` is the phase of hypercharge for the charge 1. -/
def gauge (U : Matrix (Fin 3) (Fin 3) ℂ) (L : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : Matrix Rows Rows ℂ :=
  fromBlocks (z • (U ⊗ₖ L)) 0 0 (fromBlocks ((conj z) ^ 4 • U.map conj) 0 0 (fromBlocks (z ^ 2 • U.map conj) 0 0
    (fromBlocks ((conj z) ^ 3 • L) 0 0 (z ^ 6 • 1))))

/-- The gauge transformations of the Standard Model on one generation. -/
def standardForces : Set (EuclideanSpace ℂ Rows →ₗ[ℝ] EuclideanSpace ℂ Rows) :=
  {f | ∃ U L z, Uᴴ * U = 1 ∧ U.det = 1 ∧ Lᴴ * L = 1 ∧ L.det = 1 ∧ conj z * z = 1 ∧ f = acts (gauge U L z)}

theorem gauge_mul (U U' : Matrix (Fin 3) (Fin 3) ℂ) (L L' : Matrix (Fin 2) (Fin 2) ℂ) (z z' : ℂ) :
    gauge U L z * gauge U' L' z' = gauge (U * U') (L * L') (z * z') := by
  simp only [gauge, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_mul_smul_comm, Matrix.map_mul, map_mul,
    mul_pow, mul_kronecker_mul, Matrix.mul_one]

theorem gauge_one : gauge 1 1 1 = 1 := by
  simp only [gauge, map_one, one_pow, one_smul, one_kronecker_one, Matrix.map_one conj (map_zero _) (map_one _), fromBlocks_one]

theorem gauge_adjoint (U : Matrix (Fin 3) (Fin 3) ℂ) (L : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : (gauge U L z)ᴴ = gauge Uᴴ Lᴴ (conj z) := by
  have h : ∀ M : Matrix (Fin 3) (Fin 3) ℂ, (M.map conj)ᴴ = Mᴴ.map conj := fun M => by ext i j; simp
  simp only [gauge, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_smul, conjTranspose_kronecker, conjTranspose_one, h,
    ← starRingEnd_apply, map_pow, Complex.conj_conj]

theorem standard_forces : Forces standardForces (theNumberI (κ := Rows)) := by
  refine ⟨?_, ?_, i_twice, i_adjoint⟩
  · rintro _ ⟨U, L, z, hU, dU, hL, dL, hz, rfl⟩
    have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
    have hL' : L * Lᴴ = 1 := mul_eq_one_comm.1 hL
    refine ⟨⟨Uᴴ, Lᴴ, conj z, by rwa [conjTranspose_conjTranspose], by rw [det_conjTranspose, dU, star_one], by rwa [conjTranspose_conjTranspose],
      by rw [det_conjTranspose, dL, star_one], by rw [Complex.conj_conj, mul_comm]; exact hz, by rw [acts_adjoint, gauge_adjoint]⟩, ?_⟩
    rw [acts_adjoint, gauge_adjoint, ← map_mul, gauge_mul, hU, hL, hz, gauge_one, map_one]
  · rintro _ ⟨U, L, z, -, -, -, -, -, rfl⟩
    exact i_along _

/-! ## A fifth of the turn of hypercharge -/

/-- The phase of a fifth of the full turn. -/
noncomputable def fifth : ℂ := exp ((2 * Real.pi / 5 : ℝ) * I)

theorem fifth_five : fifth ^ 5 = 1 := by
  rw [fifth, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I]
  congr 1
  push_cast
  ring

theorem fifth_unit : conj fifth * fifth = 1 := by
  rw [mul_comm, mul_conj, normSq_eq_norm_sq, fifth, norm_exp_ofReal_mul_I]
  norm_num

theorem fifth_im : 0 < fifth.im := by
  rw [fifth, exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

theorem four_is_back : fifth ^ 4 = conj fifth := by
  have h : conj fifth * (fifth ^ 5) = fifth ^ 4 := by
    calc conj fifth * (fifth ^ 5) = (conj fifth * fifth) * fifth ^ 4 := by ring
      _ = fifth ^ 4 := by rw [fifth_unit, one_mul]
  rw [← h, fifth_five, mul_one]

/-- The two equations for the real coefficients. -/
theorem two_equations : ∃ c d : ℝ, (c : ℂ) * (fifth - conj fifth) + d * (fifth ^ 2 - conj fifth ^ 2) = I ∧
    (c : ℂ) * (fifth ^ 2 - conj fifth ^ 2) + d * (conj fifth - fifth) = I := by
  let a := fifth.im
  let b := (fifth ^ 2).im
  have ha : fifth - conj fifth = (2 * a : ℝ) * I := by rw [sub_conj]
  have hb : fifth ^ 2 - conj fifth ^ 2 = (2 * b : ℝ) * I := by rw [← map_pow, sub_conj]
  have hD : a ^ 2 + b ^ 2 ≠ 0 := by have := fifth_im; positivity
  have ha' : conj fifth - fifth = -((2 * a : ℝ) * I) := by rw [← ha]; ring
  refine ⟨(a + b) / (2 * (a ^ 2 + b ^ 2)), (b - a) / (2 * (a ^ 2 + b ^ 2)), ?_, ?_⟩
  · rw [ha, hb, ← mul_assoc, ← mul_assoc, ← add_mul, ← ofReal_mul, ← ofReal_mul, ← ofReal_add]
    have : (a + b) / (2 * (a ^ 2 + b ^ 2)) * (2 * a) + (b - a) / (2 * (a ^ 2 + b ^ 2)) * (2 * b) = 1 := by field_simp; ring
    rw [this, ofReal_one, one_mul]
  · rw [ha', hb, mul_neg, ← neg_mul, ← mul_assoc, ← mul_assoc, ← add_mul, ← ofReal_neg, ← ofReal_mul, ← ofReal_mul, ← ofReal_add]
    have : (a + b) / (2 * (a ^ 2 + b ^ 2)) * (2 * b) + -((b - a) / (2 * (a ^ 2 + b ^ 2))) * (2 * a) = 1 := by field_simp; ring
    rw [this, ofReal_one, one_mul]

/-- **The turn from hypercharge.** Real multiples of four gauge transformations add up to the number i on all 15 components. -/
theorem i_from_hypercharge : ∃ c d : ℝ, c • gauge 1 1 fifth - c • gauge 1 1 (conj fifth) + d • gauge 1 1 (fifth ^ 2) - d • gauge 1 1 (conj fifth ^ 2) =
    I • (1 : Matrix Rows Rows ℂ) := by
  obtain ⟨c, d, h1, h2⟩ := two_equations
  refine ⟨c, d, ?_⟩
  have w5 := fifth_five
  have w4 := four_is_back
  have v5 : conj fifth ^ 5 = 1 := by rw [← map_pow, w5, map_one]
  have v4 : conj fifth ^ 4 = fifth := by rw [← map_pow, w4, Complex.conj_conj]
  have u : conj fifth * fifth = 1 := fifth_unit
  have w3 : fifth ^ 3 = conj fifth ^ 2 := by
    calc fifth ^ 3 = fifth ^ 3 * (conj fifth * fifth) := by rw [u, mul_one]
      _ = conj fifth * fifth ^ 4 := by ring
      _ = conj fifth ^ 2 := by rw [w4]; ring
  have v3 : conj fifth ^ 3 = fifth ^ 2 := by rw [← map_pow, w3, map_pow, Complex.conj_conj]
  have w6 : fifth ^ 6 = fifth := by rw [show (6 : ℕ) = 5 + 1 from rfl, pow_succ, w5, one_mul]
  have v6 : conj fifth ^ 6 = conj fifth := by rw [show (6 : ℕ) = 5 + 1 from rfl, pow_succ, v5, one_mul]
  have one' : (1 : Matrix (Fin 3) (Fin 3) ℂ).map conj = 1 := Matrix.map_one conj (map_zero _) (map_one _)
  have cc : ∀ r : ℝ, ∀ x : ℂ, r • x = (r : ℂ) * x := fun r x => Complex.real_smul
  have e1 : ∀ k : ℕ, (fifth ^ 2) ^ k = (fifth ^ k) ^ 2 := fun k => by ring
  have e2 : ∀ k : ℕ, (conj fifth ^ 2) ^ k = (conj fifth ^ k) ^ 2 := fun k => by ring
  have hQ : (c • fifth - c • conj fifth + d • fifth ^ 2 - d • conj fifth ^ 2 : ℂ) = I := by simp only [cc]; linear_combination h1
  have hu : (c • conj fifth ^ 4 - c • fifth ^ 4 + d • (conj fifth ^ 2) ^ 4 - d • (fifth ^ 2) ^ 4 : ℂ) = I := by
    simp only [cc, e1, e2, w4, v4]; linear_combination h1
  have hd : (c • fifth ^ 2 - c • conj fifth ^ 2 + d • (fifth ^ 2) ^ 2 - d • (conj fifth ^ 2) ^ 2 : ℂ) = I := by
    have a1 : (fifth ^ 2) ^ 2 = conj fifth := by rw [← pow_mul]; exact w4
    have a2 : (conj fifth ^ 2) ^ 2 = fifth := by rw [← pow_mul]; exact v4
    simp only [cc, a1, a2]; linear_combination h2
  have hL : (c • conj fifth ^ 3 - c • fifth ^ 3 + d • (conj fifth ^ 2) ^ 3 - d • (fifth ^ 2) ^ 3 : ℂ) = I := by
    have a1 : (fifth ^ 2) ^ 3 = fifth := by rw [← pow_mul]; exact w6
    have a2 : (conj fifth ^ 2) ^ 3 = conj fifth := by rw [← pow_mul]; exact v6
    simp only [cc, a1, a2, w3, v3]; linear_combination h2
  have he : (c • fifth ^ 6 - c • conj fifth ^ 6 + d • (fifth ^ 2) ^ 6 - d • (conj fifth ^ 2) ^ 6 : ℂ) = I := by
    simp only [cc, e1, e2, w6, v6]; linear_combination h1
  have comb : ∀ {κ : Type} [DecidableEq κ] (z1 z2 z3 z4 : ℂ), (c • z1 - c • z2 + d • z3 - d • z4 : ℂ) = I →
      c • (z1 • (1 : Matrix κ κ ℂ)) - c • (z2 • (1 : Matrix κ κ ℂ)) + d • (z3 • (1 : Matrix κ κ ℂ)) - d • (z4 • (1 : Matrix κ κ ℂ)) = I • 1 := by
    intro κ _ z1 z2 z3 z4 h
    rw [← h]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, cc, smul_eq_mul]
    ring
  have split : (I • (1 : Matrix Rows Rows ℂ)) = fromBlocks (I • 1) 0 0 (fromBlocks (I • 1) 0 0 (fromBlocks (I • 1) 0 0 (fromBlocks (I • 1) 0 0 (I • 1)))) := by
    simp only [← fromBlocks_one, fromBlocks_smul, smul_zero]
  rw [split]
  simp only [gauge, one_kronecker_one, one', map_pow, Complex.conj_conj, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, smul_zero, neg_zero, add_zero]
  simp only [← sub_eq_add_neg]
  rw [comb _ _ _ _ hQ, comb _ _ _ _ hu, comb _ _ _ _ hd, comb _ _ _ _ hL, comb _ _ _ _ he]

/-- **One generation of the Standard Model is a finite system of Paper 5, with the forces for its operations.** -/
theorem a_generation_is_a_system_of_paper_5 : PaperFive.QuarterTurn (made standardForces) (theNumberI (κ := Rows)) := by
  have h := standard_forces
  refine ⟨made_back h, ?_, h.twice, made_along h⟩
  have mem : ∀ z : ℂ, conj z * z = 1 → acts (gauge 1 1 z) ∈ made standardForces := fun z hz =>
    Algebra.subset_adjoin ⟨1, 1, z, by simp, det_one, by simp, det_one, hz, rfl⟩
  have u := fifth_unit
  have u1 : conj (conj fifth) * conj fifth = 1 := by rw [Complex.conj_conj, mul_comm]; exact u
  have u2 : conj (fifth ^ 2) * fifth ^ 2 = 1 := by rw [map_pow, ← mul_pow, u, one_pow]
  have u3 : conj (conj fifth ^ 2) * conj fifth ^ 2 = 1 := by rw [map_pow, ← mul_pow, u1, one_pow]
  obtain ⟨c, d, hcd⟩ := i_from_hypercharge
  have : theNumberI (κ := Rows) = c • acts (gauge 1 1 fifth) - c • acts (gauge 1 1 (conj fifth)) + d • acts (gauge 1 1 (fifth ^ 2)) -
      d • acts (gauge 1 1 (conj fifth ^ 2)) := by
    rw [theNumberI, ← hcd, map_sub, map_add, map_sub, map_smul, map_smul, map_smul, map_smul]
  rw [this]
  exact sub_mem (add_mem (sub_mem (Subalgebra.smul_mem _ (mem _ u) c) (Subalgebra.smul_mem _ (mem _ u1) c)) (Subalgebra.smul_mem _ (mem _ u2) d))
    (Subalgebra.smul_mem _ (mem _ u3) d)

/-- So the forces allow no mass for any number of generations. -/
theorem no_mass_for_the_generations {N : ℕ} {B : (Fin N → EuclideanSpace ℂ Rows) →ₗ[ℝ] (Fin N → EuclideanSpace ℂ Rows) →ₗ[ℝ] ℝ}
    (m : MassOfCopies standardForces theNumberI B) : B = 0 := no_mass_of_copies standard_forces a_generation_is_a_system_of_paper_5 m

end Paper2
