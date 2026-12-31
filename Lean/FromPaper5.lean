/-
From Paper 5 to Paper 2: matter and the quarter turn.

A finite system is that of Paper 5: a real space `V` with a positive comparison and a real algebra of operators that contains with each
operator its adjoint. The quarter turn is `PaperFive.QuarterTurn`. Here the operations are the forces: a set `G` of operators that preserve
the comparison, have their inverses in `G`, and commute with a given quarter turn `J`, the number i of the moving particle.

A mass is an invariant pairing of the states that is linear in the sense of `J`. The result is an equivalence:

  the forces allow no mass  if and only if  the forces alone make the quarter turn `J`.

So what the forces protect from mass is a finite system of Paper 5 with the forces for its operations, and nothing else is.
-/
import AQuarterTurnIsEnough
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

open LinearMap
open scoped InnerProductSpace

namespace Paper2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ## What commutes with everything that commutes with the algebra belongs to the algebra -/

section Double

variable (A : Subalgebra ℝ (V →ₗ[ℝ] V))

/-- As many copies of `V` as a basis has members. -/
abbrev Many (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Type _ := PiLp 2 fun _ : Fin (Module.finrank ℝ V) => V

/-- The same operator on each copy. -/
noncomputable def onEach (a : V →ₗ[ℝ] V) : Many V →ₗ[ℝ] Many V where
  toFun w := WithLp.toLp 2 fun i => a (w i)
  map_add' x y := by ext i; simp
  map_smul' r x := by ext i; simp

omit [FiniteDimensional ℝ V] in
theorem onEach_apply (a : V →ₗ[ℝ] V) (w : Many V) (i : Fin (Module.finrank ℝ V)) : onEach a w i = a (w i) := rfl

/-- The vector in the copy `j`. -/
noncomputable def inCopy (j : Fin (Module.finrank ℝ V)) (v : V) : Many V := WithLp.toLp 2 (Pi.single j v)

omit [FiniteDimensional ℝ V] in
theorem onEach_inCopy (a : V →ₗ[ℝ] V) (j : Fin (Module.finrank ℝ V)) (v : V) : onEach a (inCopy j v) = inCopy j (a v) := by
  ext i
  change a ((Pi.single j v : Fin (Module.finrank ℝ V) → V) i) = (Pi.single j (a v) : Fin (Module.finrank ℝ V) → V) i
  by_cases h : i = j
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

omit [FiniteDimensional ℝ V] in
theorem sum_inCopy (w : Many V) : ∑ j, inCopy j (w j) = w := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  change ∑ j, (Pi.single j (w j) : Fin (Module.finrank ℝ V) → V) i = w i
  rw [Finset.sum_eq_single i (fun j _ h => Pi.single_eq_of_ne (Ne.symm h) _) (fun h => absurd (Finset.mem_univ i) h)]
  simp

theorem onEach_adjoint (a : V →ₗ[ℝ] V) (x y : Many V) : ⟪x, onEach a y⟫_ℝ = ⟪onEach (adjoint a) x, y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [onEach_apply, onEach_apply, adjoint_inner_left]

/-- **The double commutant.** In a finite system an operator that commutes with every operator that commutes with the algebra belongs to the
algebra. -/
theorem double_commutant (back : ∀ a ∈ A, adjoint a ∈ A) (T : V →ₗ[ℝ] V)
    (hT : ∀ S : V →ₗ[ℝ] V, (∀ a ∈ A, S * a = a * S) → S * T = T * S) : T ∈ A := by
  classical
  let b := stdOrthonormalBasis ℝ V
  let φ : (V →ₗ[ℝ] V) →ₗ[ℝ] Many V :=
    { toFun := fun a => WithLp.toLp 2 fun i => a (b i), map_add' := fun x y => by ext i; simp, map_smul' := fun r x => by ext i; simp }
  let M : Submodule ℝ (Many V) := (Subalgebra.toSubmodule A).map φ
  have φmul : ∀ a c : V →ₗ[ℝ] V, φ (a * c) = onEach a (φ c) := fun _ _ => rfl
  have stable : ∀ a ∈ A, ∀ m ∈ M, onEach a m ∈ M := by
    rintro a ha _ ⟨c, hc, rfl⟩
    exact ⟨a * c, A.mul_mem ha hc, φmul a c⟩
  have commutes : ∀ a ∈ A, ∀ w, M.starProjection (onEach a w) = onEach a (M.starProjection w) := by
    intro a ha w
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (stable a ha _ (M.starProjection_apply_mem w)) (fun m hm => ?_)
    rw [← map_sub, real_inner_comm, onEach_adjoint, real_inner_comm]
    exact M.starProjection_inner_eq_zero w _ (stable _ (back a ha) m hm)
  let S : Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → V →ₗ[ℝ] V := fun i j =>
    { toFun := fun v => M.starProjection (inCopy j v) i
      map_add' := fun x y => by
        have : inCopy j (x + y) = inCopy j x + inCopy j y := by simp [inCopy, Pi.single_add]
        rw [this, map_add]; rfl
      map_smul' := fun r x => by
        have : inCopy j (r • x) = r • inCopy j x := by simp [inCopy, Pi.single_smul]
        rw [this, map_smul]; rfl }
  have hS : ∀ i j, S i j * T = T * S i j := fun i j => hT _ fun a ha => LinearMap.ext fun v => by
    change M.starProjection (inCopy j (a v)) i = a (M.starProjection (inCopy j v) i)
    rw [← onEach_inCopy, commutes a ha, onEach_apply]
  have hP : ∀ w, M.starProjection (onEach T w) = onEach T (M.starProjection w) := by
    intro w
    conv_lhs => rw [← sum_inCopy w]
    conv_rhs => rw [← sum_inCopy w]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext i
    rw [onEach_inCopy, onEach_apply]
    exact congrArg (fun f : V →ₗ[ℝ] V => f (w j)) (hS i j)
  have one : φ 1 ∈ M := ⟨1, A.one_mem, rfl⟩
  have key : φ T ∈ M := by
    have h1 : φ T = onEach T (φ 1) := by rw [← φmul, mul_one]
    have h2 : M.starProjection (φ 1) = φ 1 := Submodule.starProjection_eq_self_iff.2 one
    rw [h1, ← h2, ← hP]
    exact M.starProjection_apply_mem _
  obtain ⟨a, ha, h⟩ := key
  have : a = T := b.toBasis.ext fun i => by
    rw [b.coe_toBasis]
    exact congrFun (congrArg WithLp.ofLp h) i
  exact this ▸ ha

end Double

/-! ## The forces and the masses -/

/-- The forces on a set of particles: reversible operations that preserve the comparison and commute with the quarter turn `J` of the moving
particle. -/
structure Forces (G : Set (V →ₗ[ℝ] V)) (J : V →ₗ[ℝ] V) : Prop where
  undo : ∀ g ∈ G, adjoint g ∈ G ∧ adjoint g * g = 1
  along : ∀ g ∈ G, g * J = J * g
  twice : J * J = -1
  turn : adjoint J = -J

/-- What the forces make: the real algebra that they generate, as in Paper 5. -/
abbrev made (G : Set (V →ₗ[ℝ] V)) : Subalgebra ℝ (V →ₗ[ℝ] V) := Algebra.adjoin ℝ G

/-- **A mass**: a pairing of the states that the forces do not change and that is linear in the sense of `J`. It is the real part of an invariant
complex bilinear form. -/
structure Mass (G : Set (V →ₗ[ℝ] V)) (J : V →ₗ[ℝ] V) (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop where
  invariant : ∀ g ∈ G, ∀ v w, b (g v) (g w) = b v w
  linear : ∀ v w, b (J v) w = b v (J w)

variable {G : Set (V →ₗ[ℝ] V)} {J : V →ₗ[ℝ] V}

theorem made_back (h : Forces G J) : ∀ a ∈ made G, adjoint a ∈ made G := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem g hg => exact Algebra.subset_adjoin (h.undo g hg).1
  | algebraMap r =>
    have : adjoint (algebraMap ℝ (V →ₗ[ℝ] V) r) = algebraMap ℝ (V →ₗ[ℝ] V) r := by
      symm; rw [eq_adjoint_iff]; intro x y
      simp [Algebra.algebraMap_eq_smul_one, real_inner_smul_left, real_inner_smul_right]
    rw [this]; exact Subalgebra.algebraMap_mem _ r
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy =>
    have : adjoint (x * y) = adjoint y * adjoint x := adjoint_comp x y
    rw [this]; exact mul_mem hy hx

theorem made_along (h : Forces G J) : ∀ a ∈ made G, J * a = a * J := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem g hg => exact (h.along g hg).symm
  | algebraMap r => exact (Algebra.commutes r J).symm
  | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
  | mul x y _ _ hx hy => rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]

/-- An invariant pairing goes with everything that the forces make. -/
theorem goes_with_made (h : Forces G J) {b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (m : Mass G J b) :
    ∀ a ∈ made G, ∀ v w, b (a v) w = b v (adjoint a w) := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem g hg =>
    intro v w
    have h1 : adjoint g (g v) = v := congrArg (fun f : V →ₗ[ℝ] V => f v) (h.undo g hg).2
    conv_rhs => rw [← h1]
    rw [m.invariant _ (h.undo g hg).1]
  | algebraMap r =>
    intro v w
    have : adjoint (algebraMap ℝ (V →ₗ[ℝ] V) r) = algebraMap ℝ (V →ₗ[ℝ] V) r := by
      symm; rw [eq_adjoint_iff]; intro x y
      simp [Algebra.algebraMap_eq_smul_one, real_inner_smul_left, real_inner_smul_right]
    rw [this]; simp [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ hx hy => intro v w; simp only [LinearMap.add_apply, map_add, hx, hy]
  | mul x y _ _ hx hy =>
    intro v w
    have : adjoint (x * y) = adjoint y * adjoint x := adjoint_comp x y
    rw [this]
    change b (x (y v)) w = b v (adjoint y (adjoint x w))
    rw [hx, hy]

/-- **If the forces alone make the quarter turn, they allow no mass.** -/
theorem no_mass_of_the_turn (h : Forces G J) (q : J ∈ made G) {b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (m : Mass G J b) : b = 0 := by
  have h1 : ∀ v w, b v (J w) = 0 := by
    intro v w
    have := goes_with_made h m J q v w
    rw [m.linear, h.turn, LinearMap.neg_apply, map_neg] at this
    linarith
  refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
  have h2 : J (J w) = -w := congrArg (fun f : V →ₗ[ℝ] V => f w) h.twice
  have := h1 v (J w)
  rw [h2, map_neg, neg_eq_zero] at this
  simpa using this

/-- **If the forces allow no mass, they alone make the quarter turn.** -/
theorem turn_of_no_mass (h : Forces G J) (none : ∀ b, Mass G J b → b = 0) : J ∈ made G := by
  refine double_commutant (made G) (made_back h) J fun S hS => ?_
  let D : V →ₗ[ℝ] V := S * J - J * S
  have hD : ∀ a ∈ made G, D * a = a * D := fun a ha => by
    have hJ := made_along h a ha
    have hs := hS a ha
    change (S * J - J * S) * a = a * (S * J - J * S)
    rw [sub_mul, mul_sub, mul_assoc S, hJ, ← mul_assoc S, hs, mul_assoc a, mul_assoc J, hs, ← mul_assoc J, hJ, mul_assoc a]
  have anti : D * J = -(J * D) := by
    change (S * J - J * S) * J = -(J * (S * J - J * S))
    rw [sub_mul, mul_sub, mul_assoc S, h.twice, ← mul_assoc J J, h.twice, ← mul_assoc J S J]
    noncomm_ring
  let b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun v w => ⟪D v, w⟫_ℝ) (fun x y z => by simp [inner_add_left])
    (fun r x y => by simp [real_inner_smul_left]) (fun x y z => by simp [inner_add_right]) (fun r x y => by simp [real_inner_smul_right])
  have hb : Mass G J b := by
    refine ⟨fun g hg v w => ?_, fun v w => ?_⟩
    · change ⟪D (g v), g w⟫_ℝ = ⟪D v, w⟫_ℝ
      have h1 : D (g v) = g (D v) := congrArg (fun f : V →ₗ[ℝ] V => f v) (hD g (Algebra.subset_adjoin hg))
      have h2 : adjoint g (g (D v)) = D v := congrArg (fun f : V →ₗ[ℝ] V => f (D v)) (h.undo g hg).2
      rw [h1, ← adjoint_inner_left, h2]
    · change ⟪D (J v), w⟫_ℝ = ⟪D v, J w⟫_ℝ
      have h1 : D (J v) = -(J (D v)) := congrArg (fun f : V →ₗ[ℝ] V => f v) anti
      rw [h1, ← adjoint_inner_left, h.turn, LinearMap.neg_apply]
  have h0 : D = 0 := LinearMap.ext fun v => by
    have := congrArg (fun f : V →ₗ[ℝ] V →ₗ[ℝ] ℝ => f v (D v)) (none b hb)
    exact inner_self_eq_zero.1 (this : ⟪D v, D v⟫_ℝ = 0)
  exact sub_eq_zero.1 h0

/-- **Matter is a finite system of Paper 5.** The forces allow no mass if and only if the algebra that they generate, with the quarter turn `J`,
satisfies the conditions of Paper 5. -/
theorem matter_is_a_system_of_paper_5 (h : Forces G J) : (∀ b, Mass G J b → b = 0) ↔ PaperFive.QuarterTurn (made G) J :=
  ⟨fun none => ⟨made_back h, turn_of_no_mass h none, h.twice, made_along h⟩, fun q _ m => no_mass_of_the_turn h q.asked m⟩

/-- With Theorem S2 of Paper 5: what the forces protect from mass is described by complex matrices, the forces among them are unitary, and `J` is the
number i. -/
theorem the_forces_are_unitary_matrices (h : Forces G J) (none : ∀ b, Mass G J b → b = 0) :
    ∃ (n : ℕ) (e : V ≃ₗ[ℝ] EuclideanSpace ℂ (Fin n)) (M : made G →ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ), (∀ x, e (J x) = Complex.I • e x) ∧
      (∀ (a : made G) x, e (a.1 x) = WithLp.toLp 2 ((M a).mulVec (e x).ofLp)) ∧
      ∀ g (hg : g ∈ G), (M ⟨g, Algebra.subset_adjoin hg⟩).conjTranspose * M ⟨g, Algebra.subset_adjoin hg⟩ = 1 := by
  obtain ⟨n, e, M, h1, -, h3, -, h5, -⟩ := PaperFive.complex_matrices ((matter_is_a_system_of_paper_5 h).1 none)
  refine ⟨n, e, M, h1, h3, fun g hg => ?_⟩
  rw [← h5, ← map_mul]
  have : (⟨adjoint g, made_back h g (Algebra.subset_adjoin hg)⟩ : made G) * ⟨g, Algebra.subset_adjoin hg⟩ = 1 := Subtype.ext (h.undo g hg).2
  rw [this, map_one]

/-! ## Copies

The mass of a set of identical fermion fields is a symmetric pairing. For two or more copies, on which the forces act alike, this makes no
difference. -/

/-- A mass of `N` copies: a symmetric pairing of their states that the forces do not change and that is linear in the sense of `J`. -/
structure MassOfCopies (G : Set (V →ₗ[ℝ] V)) (J : V →ₗ[ℝ] V) {N : ℕ} (B : (Fin N → V) →ₗ[ℝ] (Fin N → V) →ₗ[ℝ] ℝ) : Prop where
  invariant : ∀ g ∈ G, ∀ v w, B (fun i => g (v i)) (fun i => g (w i)) = B v w
  linear : ∀ v w, B (fun i => J (v i)) w = B v (fun i => J (w i))
  symmetric : ∀ v w, B v w = B w v

omit [FiniteDimensional ℝ V] in
/-- If two or more copies have no mass, there is no invariant pairing at all, symmetric or not. -/
theorem no_pairing_of_no_mass {N : ℕ} (h2 : 2 ≤ N) (none : ∀ B : (Fin N → V) →ₗ[ℝ] (Fin N → V) →ₗ[ℝ] ℝ, MassOfCopies G J B → B = 0) :
    ∀ b, Mass G J b → b = 0 := by
  intro b m
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hne : i₁ ≠ i₀ := by simp [i₀, i₁]
  let B : (Fin N → V) →ₗ[ℝ] (Fin N → V) →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun v w => b (v i₀) (w i₁) + b (w i₀) (v i₁))
    (fun x y z => by simp only [Pi.add_apply, map_add, LinearMap.add_apply]; ring)
    (fun r x y => by simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun x y z => by simp only [Pi.add_apply, map_add, LinearMap.add_apply]; ring)
    (fun r x y => by simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
  have hB : MassOfCopies G J B := by
    refine ⟨fun g hg v w => ?_, fun v w => ?_, fun v w => ?_⟩
    · change b (g (v i₀)) (g (w i₁)) + b (g (w i₀)) (g (v i₁)) = b (v i₀) (w i₁) + b (w i₀) (v i₁)
      rw [m.invariant g hg, m.invariant g hg]
    · change b (J (v i₀)) (w i₁) + b (w i₀) (J (v i₁)) = b (v i₀) (J (w i₁)) + b (J (w i₀)) (v i₁)
      rw [m.linear, m.linear]
    · exact add_comm _ _
  refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
  have h1 : B (Pi.single i₀ v) (Pi.single i₁ w) = 0 := by rw [none B hB]; rfl
  have h3 : B (Pi.single i₀ v) (Pi.single i₁ w) = b v w := by
    change b ((Pi.single i₀ v : Fin N → V) i₀) ((Pi.single i₁ w : Fin N → V) i₁) + b ((Pi.single i₁ w : Fin N → V) i₀) ((Pi.single i₀ v : Fin N → V) i₁) = b v w
    rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm, map_zero, LinearMap.zero_apply, add_zero]
  rw [← h3, h1]; rfl

/-- **Two or more copies without a mass form a finite system of Paper 5.** -/
theorem copies_are_a_system_of_paper_5 (h : Forces G J) {N : ℕ} (h2 : 2 ≤ N)
    (none : ∀ B : (Fin N → V) →ₗ[ℝ] (Fin N → V) →ₗ[ℝ] ℝ, MassOfCopies G J B → B = 0) : PaperFive.QuarterTurn (made G) J :=
  (matter_is_a_system_of_paper_5 h).1 (no_pairing_of_no_mass h2 none)

/-- And if they form such a system, they have no mass. -/
theorem no_mass_of_copies (h : Forces G J) (q : PaperFive.QuarterTurn (made G) J) {N : ℕ}
    {B : (Fin N → V) →ₗ[ℝ] (Fin N → V) →ₗ[ℝ] ℝ} (m : MassOfCopies G J B) : B = 0 := by
  classical
  have zero : ∀ i j v w, B (Pi.single i v) (Pi.single j w) = 0 := by
    intro i j v w
    let b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := (B.comp (LinearMap.single ℝ (fun _ => V) i)).compl₂ (LinearMap.single ℝ (fun _ => V) j)
    have go : ∀ (f : V →ₗ[ℝ] V) (k : Fin N) (x : V), (fun l => f ((Pi.single k x : Fin N → V) l)) = Pi.single k (f x) := fun f k x => by
      funext l
      by_cases hl : l = k
      · subst hl; simp
      · simp [Pi.single_eq_of_ne hl]
    have hb : Mass G J b := by
      refine ⟨fun g hg x y => ?_, fun x y => ?_⟩
      · change B (Pi.single i (g x)) (Pi.single j (g y)) = B (Pi.single i x) (Pi.single j y)
        rw [← go g i x, ← go g j y, m.invariant g hg]
      · change B (Pi.single i (J x)) (Pi.single j y) = B (Pi.single i x) (Pi.single j (J y))
        rw [← go J i x, ← go J j y, m.linear]
    have := no_mass_of_the_turn h q.asked hb
    exact congrArg (fun f : V →ₗ[ℝ] V →ₗ[ℝ] ℝ => f v w) this
  refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
  rw [← Finset.univ_sum_single v, ← Finset.univ_sum_single w]
  simp [zero]

end Paper2
