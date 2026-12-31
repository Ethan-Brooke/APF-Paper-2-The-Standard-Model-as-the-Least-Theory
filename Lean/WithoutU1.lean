/-
The least theory without a factor U(1), for every choice of the simple factors: at least 16 components in each
copy, and SU(4) x SU(2) with (4,2) and two fields (4bar,1) has 16. This is part (b) of
Theorem S10.

The proofs were written in a second session of this project and use the names of this package. The first three statements follow the three cases of Theorem S10 in `EveryGaugeGroup`, for an empty set of
charges. What is taken over about the representations of other groups is the same as there.
-/
import EveryGaugeGroup

set_option autoImplicit false

namespace Paper2.WithoutU1

variable {ι : Type} [IsEmpty ι]
section Further
variable {ρ : Type} (T : Rest ρ)

theorem fifteen_has_mass {E : Multiset (Extended ι ρ)} (hb : Balanced (spread T E))
    (hm : NoMassInCopies T E) (hs : sz (spread T E) ≤ 15) {e : Extended ι ρ} (he : e ∈ E)
    (hq : e.field.Is 1 0 1) : False := by
  obtain ⟨E', rfl⟩ := Multiset.exists_cons_of_mem he
  obtain ⟨f1, f2, -, -⟩ := size_eq e.field hq
  rw [show colorDim 1 0 * (1 + 1) = 6 by decide] at f1
  rw [show colorCubic 1 0 * ((1 : ℕ) + 1) = 2 by decide] at f2
  have hc := hb.cubic
  rw [spread_cons, cb_add, cb_copiesOf, f2] at hc
  have hs' := hs
  rw [spread_cons, sz_add, sz_copiesOf, f1] at hs'
  have hpos := T.dim_pos e.rest
  -- the quark doublet is a singlet under the further factors
  have h1 : T.dim e.rest = 1 := by
    have h2 : T.dim e.rest < 3 := by omega
    interval_cases hd : T.dim e.rest
    · rfl
    · have := cubic_five (M := spread T E') (by omega)
      push_cast at hc
      omega
  rw [h1] at hs'
  have hmem : e.field ∈ spread T (e ::ₘ E') := (mem_spread T).2 ⟨e, he, rfl⟩
  -- its conjugate does not occur
  have hp : ∀ g ∈ spread T (e ::ₘ E'), ¬ IsConj e.field g := by
    intro g hg hcj
    obtain ⟨e', he', rfl⟩ := (mem_spread T).1 hg
    have hg' : e'.field.Is 0 1 1 := ⟨by rw [hcj.1, hq.2.1], by rw [hcj.2.1, hq.1], by rw [hcj.2.2.1, hq.2.2]⟩
    have g1 := (size_eq e'.field hg').1.trans (show colorDim 0 1 * (1 + 1) = 6 by decide)
    have hne : e' ≠ e := by
      rintro rfl
      exact absurd (hq.1.symm.trans hg'.1) (by decide)
    have he'' : e' ∈ E' := (Multiset.mem_cons.1 he').resolve_left hne
    obtain ⟨E'', rfl⟩ := Multiset.exists_cons_of_mem he''
    rw [spread_cons, sz_add, sz_copiesOf, g1] at hs'
    have h2 := T.dim_pos e'.rest
    have h3 : T.dim e'.rest = 1 := by omega
    exact hm e he e' he' ⟨hcj, T.one _ _ h3 (by rw [T.dim_conj, h1])⟩
  obtain ⟨u, d, l, S, hM, hu, hd, hl, hS⟩ := with_a_lepton_doublet hb hmem hq hp (by omega)
  -- Even with one extra component, the weak doublet cannot be duplicated.
  have hy : ∀ i, l.y i = 0 := fun i => isEmptyElim i
  -- the doublet without color is a singlet under the further factors
  have hlm : l ∈ spread T (e ::ₘ E') := by rw [hM]; simp
  obtain ⟨k, hk, hkl⟩ := (mem_spread T).1 hlm
  subst hkl
  have hk1 : T.dim k.rest = 1 := by
    let w : Paper2.Field ι → ℕ := fun g => if g.p = 0 ∧ g.q = 0 ∧ g.t = 1 then 1 else 0
    have hw : ((spread T (e ::ₘ E')).map w).sum = 1 := by
      rw [hM]
      rcases at_most_one hS with h | ⟨z, h, hz⟩
      · simp [w, h, hq.1, hu.2.1, hd.2.1, hl.1, hl.2.1, hl.2.2]
      · simp [w, h, hq.1, hu.2.1, hd.2.1, hl.1, hl.2.1, hl.2.2, hz.2.2]
    obtain ⟨E₂, hE₂⟩ := Multiset.exists_cons_of_mem hk
    rw [hE₂, spread_cons, Multiset.map_add, Multiset.sum_add] at hw
    have hw' : ((copiesOf T k).map w).sum = T.dim k.rest := by
      simp [copiesOf, w, hl.1, hl.2.1, hl.2.2]
    have := T.dim_pos k.rest
    omega
  exact hm k hk k hk ⟨⟨by rw [hl.1, hl.2.1], by rw [hl.1, hl.2.1], rfl, fun i => by rw [hy i, neg_zero]⟩,
    T.one _ _ hk1 (by rw [T.dim_conj, hk1])⟩

theorem sixteen_with_rest (hinv : ∀ r, T.conj (T.conj r) = r) {N : ℕ} (hodd : Odd N)
    {E : Multiset (Extended ι ρ)}
    (hboth : ∃ e ∈ E, (e.field.p ≠ 0 ∨ e.field.q ≠ 0) ∧ e.field.t ≠ 0)
    (hb' : Balanced (N • spread T E)) (hm : NoMassInCopies T E) : 16 ≤ sz (spread T E) := by
  have hb := balanced_of_nsmul hodd hb'
  by_contra hn
  obtain ⟨e, he, h1, h2⟩ := hboth
  have hmem : e.field ∈ spread T E := (mem_spread T).2 ⟨e, he, rfl⟩
  rcases the_field_that_feels_both hb.cubic (by omega) hmem h1 h2 with hq | hq
  · exact fifteen_has_mass T hb hm (by omega) he hq
  · refine fifteen_has_mass T (E := E.map (Extended.conj T)) ?_ (noMass_conj T hm hinv) ?_
      (Multiset.mem_map_of_mem _ he) (Is_conj hq)
    · rw [spread_conj]
      exact hb.conj
    · rw [spread_conj, sz_conj]
      omega

end Further

omit [IsEmpty ι] in
theorem sixteen_rest_ge_three {M : Multiset (Paper2.Field ι)} (hc : cb M = 0) {f : Paper2.Field ι} (hf : f ∈ M)
    (h1 : f.p ≠ 0 ∨ f.q ≠ 0) (h2 : 3 ≤ f.t + 1) : 16 ≤ sz M := by
  by_contra hn
  rcases the_field_that_feels_both hc (by omega) hf h1 (by omega) with hq | hq
  · have := hq.2.2
    omega
  · have := hq.2.2
    omega

section LargerGroup
variable {κ ρ : Type} {n : ℕ} (K : Larger κ n) (T : Rest ρ)

theorem sixteen_larger {M : Multiset (FieldOfK κ ρ ι)}
    (hself : ∀ r, T.dim r ≤ 2 → T.conj r = r)
    (hboth : ∃ f ∈ M, f.first ≠ K.trivial ∧ 2 ≤ T.dim f.rest)
    (hc : (M.map (FieldOfK.cubic K T)).sum = 0)
    (hm : ∀ f ∈ M, ∀ g ∈ M, ¬ (g.first = K.conj f.first ∧ g.rest = T.conj f.rest ∧
      ∀ i, g.y i = -f.y i)) : 16 ≤ (M.map (FieldOfK.size K T)).sum := by
  by_contra hn
  obtain ⟨f, hf, h1, h2⟩ := hboth
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hf
  rw [Multiset.map_cons, Multiset.sum_cons] at hc hn
  have h4 := K.four_le
  have h5 := K.least f.first h1
  have hsz : f.size K T = K.dim f.first * T.dim f.rest := rfl
  have h8 : 8 ≤ f.size K T := by
    rw [hsz]
    exact Nat.mul_le_mul (show 4 ≤ _ by omega) h2
  have h7 : K.dim f.first ≤ 7 := by
    have : K.dim f.first * 2 ≤ f.size K T := by
      rw [hsz]
      exact Nat.mul_le_mul_left _ h2
    omega
  have hR := small_contents K T R (by omega)
  have hcu : f.cubic K T = K.cubic f.first * T.dim f.rest := rfl
  have hRc : (R.map (FieldOfK.cubic K T)).sum = -(f.cubic K T) := by omega
  rw [hRc, abs_neg, hcu] at hR
  rcases K.small f.first h1 h7 with ⟨e1, e2⟩ | ⟨-, e1, -, -, e4⟩
  · have habs : |K.cubic f.first * (T.dim f.rest : ℤ)| = T.dim f.rest := by
      rcases e2 with e2 | e2
      · rw [e2, one_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      · rw [e2, neg_one_mul, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
    rw [habs] at hR
    have : (f.size K T : ℤ) ≤ (R.map (FieldOfK.size K T)).sum := by
      rw [hsz, e1, Nat.cast_mul]
      exact hR
    omega
  · have h9 : T.dim f.rest = 2 := by
      rw [hsz, e1] at hn
      omega
    exact hm f hf f hf ⟨e4.symm, (hself _ (by omega)).symm, fun i => isEmptyElim i⟩
end LargerGroup

/-! ## The example with 16 components -/

section Example

variable {κ ρ : Type} (K : Larger κ 4) (T : Rest ρ)

def family (a b : κ) (d s : ρ) : Multiset (FieldOfK κ ρ Empty) :=
  ⟨a, d, Empty.elim⟩ ::ₘ ⟨b, s, Empty.elim⟩ ::ₘ ⟨b, s, Empty.elim⟩ ::ₘ 0

/-- SU(2) index sum in the normalization of the paper, for the indicated dimensions. -/
def indexSum (M : Multiset (FieldOfK κ ρ Empty)) : ℕ :=
  (M.map fun x => K.dim x.first * weakIndex (T.dim x.rest - 1)).sum

theorem attains (a b : κ) (d s : ρ)
    (ha : K.dim a = 4) (hb : K.dim b = 4)
    (ca : K.cubic a = 1) (cb : K.cubic b = -1)
    (ua : a ≠ K.conj a) (ub : b ≠ K.conj b)
    (hd : T.dim d = 2) (hs : T.dim s = 1) :
    let M := family a b d s
    (∃ x ∈ M, x.first ≠ K.trivial ∧ 2 ≤ T.dim x.rest) ∧
    (M.map (FieldOfK.size K T)).sum = 16 ∧
    (M.map (FieldOfK.cubic K T)).sum = 0 ∧
    indexSum K T M = 4 ∧
    (∀ x ∈ M, ∀ y ∈ M, ¬ (y.first = K.conj x.first ∧ y.rest = T.conj x.rest ∧
      ∀ i, y.y i = -x.y i)) := by
  have ha0 : a ≠ K.trivial := by
    intro he
    rw [he, K.dim_trivial] at ha
    contradiction
  have hds : d ≠ T.conj s := by
    intro he
    rw [he, T.dim_conj, hs] at hd
    contradiction
  have hsd : s ≠ T.conj d := by
    intro he
    rw [he, T.dim_conj, hd] at hs
    contradiction
  dsimp only
  refine ⟨⟨⟨a, d, Empty.elim⟩, by simp [family], ha0, hd.ge⟩, ?_, ?_, ?_, ?_⟩
  · simp [family, FieldOfK.size, ha, hb, hd, hs]
  · simp [family, FieldOfK.cubic, ca, cb, hd, hs]
  · simp [family, indexSum, weakIndex, ha, hb, hd, hs]
  · intro x hx y hy
    simp only [family, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp [ua, ub, hds, hsd]

theorem premium (g f : ℝ) (N : ℕ) :
    (18 * g + (N : ℝ) * 16 * f) - (12 * g + (N : ℝ) * 15 * f) =
      6 * g + N * f := by ring

theorem priceTie (g f : ℝ) (N : ℕ) :
    11 * g + (N : ℝ) * 18 * f = 12 * g + (N : ℝ) * 15 * f ↔
      g = 3 * N * f := by constructor <;> intro h <;> linarith

end Example

end Paper2.WithoutU1
