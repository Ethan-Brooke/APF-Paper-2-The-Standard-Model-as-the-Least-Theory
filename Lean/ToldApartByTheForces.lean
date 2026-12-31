/-
One quarter turn from distinguishability.

An answer that is formed by the forces is a real linear combination `∑ c k • ρ k` of gauge transformations, and its chance
for a state `x` is `⟨x, E x⟩`. Two states are told apart by the forces if some such answer has different chances.

* If two fields are conjugate to each other, the state `x` of the first and its partner `S x` in the second have the same
  chance for every answer. This includes a field that is its own conjugate.
* If two fields are equivalent, the same is true with a linear partner.
* The partner is orthogonal to the state in a pseudoreal field, and for suitable states in a real one.
* For a doublet of SU(2) without charge, no answer that the weak force alone forms tells the two components apart.

So if the forces tell all states apart, no two fields are conjugate or equivalent, and none is its own conjugate. This is
the condition of one quarter turn, together with the statement that the fields of a copy are all different.
-/
import OneQuarterTurn

set_option autoImplicit false

namespace Paper2

section Told

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W] {K : Type}

/-- **A state and its conjugate partner.** Let `S` be antilinear, keep the size of products up to conjugation, and commute
with the gauge transformations. If the chance of an answer formed by the forces is a real number, as it is for every
answer, then it is the same for `x` and for `S x`. -/
theorem same_chance_for_the_partner (ip : V → V → ℂ) (jp : W → W → ℂ) (ρ : K → V → V) (σ : K → W → W) (s : Finset K)
    (c : K → ℝ) (S : V →ₛₗ[starRingEnd ℂ] W) (hS : ∀ k v, S (ρ k v) = σ k (S v))
    (hp : ∀ x y, jp (S x) (S y) = starRingEnd ℂ (ip x y)) (x : V)
    (real : starRingEnd ℂ (ip x (∑ k ∈ s, (c k : ℂ) • ρ k x)) = ip x (∑ k ∈ s, (c k : ℂ) • ρ k x)) :
    jp (S x) (∑ k ∈ s, (c k : ℂ) • σ k (S x)) = ip x (∑ k ∈ s, (c k : ℂ) • ρ k x) := by
  have h : ∑ k ∈ s, (c k : ℂ) • σ k (S x) = S (∑ k ∈ s, (c k : ℂ) • ρ k x) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.map_smulₛₗ, Complex.conj_ofReal, hS]
  rw [h, hp, real]

/-- **A state and its copy.** The same for two equivalent fields. -/
theorem same_chance_for_the_copy (ip : V → V → ℂ) (jp : W → W → ℂ) (ρ : K → V → V) (σ : K → W → W) (s : Finset K)
    (c : K → ℝ) (R : V →ₗ[ℂ] W) (hR : ∀ k v, R (ρ k v) = σ k (R v)) (hp : ∀ x y, jp (R x) (R y) = ip x y) (x : V) :
    jp (R x) (∑ k ∈ s, (c k : ℂ) • σ k (R x)) = ip x (∑ k ∈ s, (c k : ℂ) • ρ k x) := by
  have h : ∑ k ∈ s, (c k : ℂ) • σ k (R x) = R (∑ k ∈ s, (c k : ℂ) • ρ k x) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hR]
  rw [h, hp]

/-- **The partner in a pseudoreal field.** If the partner of the partner is minus the state, the two are orthogonal. -/
theorem partner_is_orthogonal (ip : V → V → ℂ) (S : V →ₛₗ[starRingEnd ℂ] V)
    (hneg : ∀ x y, ip x (-y) = -ip x y) (hsymm : ∀ x y, starRingEnd ℂ (ip x y) = ip y x)
    (hp : ∀ x y, ip (S x) (S y) = starRingEnd ℂ (ip x y)) (h2 : ∀ x, S (S x) = -x) (x : V) : ip x (S x) = 0 := by
  have h := hp x (S x)
  rw [h2, hneg, hsymm] at h
  have h3 : ip (S x) x = 0 := by
    have h4 : (2 : ℂ) * ip (S x) x = 0 := by linear_combination -h
    exact (mul_eq_zero.1 h4).resolve_left two_ne_zero
  rw [← hsymm, h3, map_zero]

/-- **The partner in a real field.** Let `u` and `v` be equal to their partners, orthogonal to each other and of the same
size. Then `u + i v` and its partner `u - i v` are orthogonal. -/
theorem partner_in_a_real_field (ip : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ) (S : V →ₛₗ[starRingEnd ℂ] V) {u v : V}
    (hu : S u = u) (hv : S v = v) (h1 : ip u u = ip v v) (h2 : ip u v = 0) (h3 : ip v u = 0) :
    S (u + Complex.I • v) = u - Complex.I • v ∧ ip (u + Complex.I • v) (S (u + Complex.I • v)) = 0 := by
  have h : S (u + Complex.I • v) = u - Complex.I • v := by
    rw [map_add, LinearMap.map_smulₛₗ, hu, hv, Complex.conj_I, neg_smul, sub_eq_add_neg]
  refine ⟨h, ?_⟩
  rw [h]
  simp only [map_add, map_sub, map_smul, LinearMap.map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    Complex.conj_I, h1, h2, h3]
  linear_combination (ip v v) * Complex.I_mul_I

end Told

/-! ## The weak doublet without charge -/

/-- The matrix with the rows `(a, -conj b)` and `(b, conj a)`. For `|a|^2 + |b|^2 = 1` these are the matrices of SU(2). -/
def weak (a b : ℂ) : Fin 2 → Fin 2 → ℂ
  | 0, 0 => a
  | 0, 1 => -starRingEnd ℂ b
  | 1, 0 => b
  | 1, 1 => starRingEnd ℂ a

/-- Real linear combinations of such matrices have the same form. -/
theorem weak_combination {K : Type} (s : Finset K) (c : K → ℝ) (a b : K → ℂ) (i j : Fin 2) :
    ∑ k ∈ s, (c k : ℂ) * weak (a k) (b k) i j = weak (∑ k ∈ s, (c k : ℂ) * a k) (∑ k ∈ s, (c k : ℂ) * b k) i j := by
  fin_cases i <;> fin_cases j <;> simp [weak, map_sum, map_mul, Finset.sum_neg_distrib]

/-- **An uncharged weak doublet.** An operator that the weak force alone forms and that is its own adjoint is a real
multiple of 1. No answer of this kind tells the two components, or any other two states of the doublet, apart. -/
theorem uncharged_doublet {a b : ℂ} (h : ∀ i j, starRingEnd ℂ (weak a b i j) = weak a b j i) :
    b = 0 ∧ starRingEnd ℂ a = a ∧ ∀ i j, weak a b i j = if i = j then a else 0 := by
  have h0 := h 0 0
  have h1 := h 1 0
  simp only [weak] at h0 h1
  have hb : b = 0 := by
    have h2 : (2 : ℂ) * starRingEnd ℂ b = 0 := by linear_combination h1
    have h3 := (mul_eq_zero.1 h2).resolve_left two_ne_zero
    rwa [map_eq_zero] at h3
  refine ⟨hb, h0, fun i j => ?_⟩
  subst hb
  fin_cases i <;> fin_cases j <;> simp [weak, h0]

/-- **With a charge the two components are told apart.** The phase `i` times the transformation of SU(2) with the rows
`(-i, 0)` and `(0, i)` is the matrix with the rows `(1, 0)` and `(0, -1)`. -/
theorem charged_doublet : ∀ i j, Complex.I * weak (-Complex.I) 0 i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [weak]

/-- **Copies are not told apart by the forces.** If all fields of a theory are different, it consists of one copy at
most. -/
theorem one_copy_only {ι κ : Type} [Nonempty κ] {N : ℕ} {F : κ → Field ι} (h : Function.Injective (copies N F)) :
    N ≤ 1 := by
  by_contra hn
  obtain ⟨a⟩ := ‹Nonempty κ›
  have h1 := @h (⟨0, by omega⟩, a) (⟨1, by omega⟩, a) rfl
  have := congrArg (fun x => x.1.val) h1
  simp at this

end Paper2
