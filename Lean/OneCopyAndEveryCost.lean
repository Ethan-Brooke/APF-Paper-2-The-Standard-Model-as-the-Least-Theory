/-
Two additions to the comparison of the costs.

* For an odd number of copies, three or more, no additivity of the cost is needed to exclude all theories but two. If
  the cost grows with the number of generators and with the number of components, the least theory is the Standard
  Model or the content with 18 components of SU(3) x SU(2).
* For a single copy the least number of components is 14 if the first factor is SU(3) and 12 if it is larger. The second
  bound is attained by one field with 6 components under SU(4) and 2 under SU(2).
-/
import OnlyTheStandardModel
import AsymptoticFreedom

set_option autoImplicit false

namespace Paper2

variable {ι : Type}

/-! ## Every cost that grows with both numbers -/

/-- A function of the number of generators and the number of components that grows with each of them. -/
structure Grows (C : ℕ → ℕ → ℝ) : Prop where
  generators : ∀ {m m' : ℕ} (n : ℕ), m < m' → C m n < C m' n
  components : ∀ (m : ℕ) {n n' : ℕ}, n < n' → C m n < C m n'

theorem Grows.le {C : ℕ → ℕ → ℝ} (h : Grows C) {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') : C m n ≤ C m' n' := by
  have h1 : C m n ≤ C m' n := by
    rcases hm.eq_or_lt with rfl | hm
    · exact le_rfl
    · exact (h.generators n hm).le
  have h2 : C m' n ≤ C m' n' := by
    rcases hn.eq_or_lt with rfl | hn
    · exact le_rfl
    · exact (h.components m' hn).le
  exact h1.trans h2

/-- **Corollary S13, without additivity.** With a factor U(1) the Standard Model has the least cost, and only it. -/
theorem least_for_every_cost {C : ℕ → ℕ → ℝ} (hC : Grows C) {κ : Type} [Fintype κ] [Fintype ι] {N : ℕ}
    (hodd : Odd N) (h3 : 3 ≤ N) {F : κ → Field ι} (h : Meets N F) (hk : 1 ≤ Fintype.card ι) :
    C 12 (N * 15) ≤ C (11 + Fintype.card ι) (N * components F) ∧
      (C (11 + Fintype.card ι) (N * components F) = C 12 (N * 15) ↔
        Fintype.card ι = 1 ∧ OneGeneration (content F)) := by
  obtain ⟨h15, hone⟩ := least_theory hodd h3 h
  have hn : N * 15 ≤ N * components F := Nat.mul_le_mul_left N h15
  refine ⟨hC.le (by omega) hn, fun he => ?_, fun ⟨h1, h2⟩ => by rw [h1, hone.2 h2]⟩
  have hk1 : Fintype.card ι = 1 := by
    by_contra hne
    have a := hC.generators (N * 15) (show 12 < 11 + Fintype.card ι by omega)
    have b := hC.le (le_refl (11 + Fintype.card ι)) hn
    linarith
  refine ⟨hk1, hone.1 ?_⟩
  by_contra hne
  have : N * 15 < N * components F := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have a := hC.components 12 this
  rw [hk1] at he
  linarith

/-- Without a factor U(1) the content with 18 components has the least cost. -/
theorem least_without_a_charge {C : ℕ → ℕ → ℝ} (hC : Grows C) [IsEmpty ι] {κ : Type} [Fintype κ] {N : ℕ}
    (hodd : Odd N) (h3 : 3 ≤ N) {F : κ → Field ι} (h : Meets N F) : C 11 (N * 18) ≤ C 11 (N * components F) :=
  hC.le le_rfl (Nat.mul_le_mul_left N (without_charges hodd h3 h))

/-- A theory with 13 generators or more, and at least 15 components in each copy, costs more than the Standard Model. -/
theorem more_generators_for_every_cost {C : ℕ → ℕ → ℝ} (hC : Grows C) {D N n : ℕ} (hD : 13 ≤ D) (hn : 15 ≤ n) :
    C 12 (N * 15) < C D (N * n) :=
  (hC.generators (N * 15) (show 12 < D by omega)).trans_le (hC.le le_rfl (Nat.mul_le_mul_left N hn))

/-! ## A single copy -/

section Further

variable {ρ : Type} (T : Rest ρ)

/-- No two different fields of a single copy form a mass term. Fields with color are not conjugate to themselves unless
`p = q`, so that for `p ≠ q` two conjugate fields are different. -/
def NoMassInOneCopy (E : Multiset (Extended ι ρ)) : Prop :=
  ∀ e ∈ E, ∀ e' ∈ E, e.field.p ≠ e.field.q → ¬ (IsConj e.field e'.field ∧ e'.rest = T.conj e.rest)

theorem noMassInOneCopy_conj {E : Multiset (Extended ι ρ)} (h : NoMassInOneCopy T E)
    (hinv : ∀ r, T.conj (T.conj r) = r) : NoMassInOneCopy T (E.map (Extended.conj T)) := by
  intro e he e' he' hpq hc
  obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 he
  obtain ⟨g', hg', rfl⟩ := Multiset.mem_map.1 he'
  refine h g hg g' hg' (fun e => hpq e.symm) ⟨⟨hc.1.2.1, hc.1.1, hc.1.2.2.1, fun i => ?_⟩, ?_⟩
  · have := hc.1.2.2.2 i
    simp only [Extended.conj, conj_y, neg_neg] at this
    linarith
  · have := hc.2
    simp only [Extended.conj] at this
    rw [← hinv g'.rest, this, hinv]

theorem fourteen_of_a_quark_doublet {E : Multiset (Extended ι ρ)} (hb : Balanced (spread T E))
    (hm : NoMassInOneCopy T E) {e : Extended ι ρ} (he : e ∈ E) (hq : e.field.Is 1 0 1) : 14 ≤ sz (spread T E) := by
  by_contra hn
  obtain ⟨E', rfl⟩ := Multiset.exists_cons_of_mem he
  obtain ⟨f1, f2, -, -⟩ := size_eq e.field hq
  rw [show colorDim 1 0 * (1 + 1) = 6 by decide] at f1
  rw [show colorCubic 1 0 * ((1 : ℕ) + 1) = 2 by decide] at f2
  have hc := hb.cubic
  rw [spread_cons, cb_add, cb_copiesOf, f2] at hc
  have hs' : sz (spread T (e ::ₘ E')) ≤ 13 := by omega
  rw [spread_cons, sz_add, sz_copiesOf, f1] at hs'
  have hpos := T.dim_pos e.rest
  have h1 : T.dim e.rest = 1 := by
    have h2 : T.dim e.rest < 3 := by omega
    interval_cases hd : T.dim e.rest
    · rfl
    · have := cubic_five (M := spread T E') (by omega)
      push_cast at hc
      omega
  rw [h1] at hs'
  have hmem : e.field ∈ spread T (e ::ₘ E') := (mem_spread T).2 ⟨e, he, rfl⟩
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
    exact hm e he e' he' (by rw [hq.1, hq.2.1]; decide) ⟨hcj, T.one _ _ h3 (by rw [T.dim_conj, h1])⟩
  obtain ⟨u, d, l, S, hM, hu, hd, hl, -⟩ := with_a_lepton_doublet hb hmem hq hp (by omega)
  have u1 := (size_eq u hu).1.trans (show colorDim 0 1 * (0 + 1) = 3 by decide)
  have d1 := (size_eq d hd).1.trans (show colorDim 0 1 * (0 + 1) = 3 by decide)
  have l1 := (size_eq l hl).1.trans (show colorDim 0 0 * (1 + 1) = 2 by decide)
  rw [hM, sz_cons, sz_cons, sz_cons, sz_cons, f1, u1, d1, l1] at hn
  omega

/-- **One copy, first factor SU(3).** With SU(2), factors U(1) and any further factors a single copy has at least 14
components. -/
theorem fourteen_with_rest (hinv : ∀ r, T.conj (T.conj r) = r) {E : Multiset (Extended ι ρ)}
    (hboth : ∃ e ∈ E, (e.field.p ≠ 0 ∨ e.field.q ≠ 0) ∧ e.field.t ≠ 0)
    (hb : Balanced (spread T E)) (hm : NoMassInOneCopy T E) : 14 ≤ sz (spread T E) := by
  by_contra hn
  obtain ⟨e, he, h1, h2⟩ := hboth
  have hmem : e.field ∈ spread T E := (mem_spread T).2 ⟨e, he, rfl⟩
  rcases the_field_that_feels_both hb.cubic (by omega) hmem h1 h2 with hq | hq
  · exact hn (fourteen_of_a_quark_doublet T hb hm he hq)
  · have := fourteen_of_a_quark_doublet T (E := E.map (Extended.conj T)) (by rw [spread_conj]; exact hb.conj)
      (noMassInOneCopy_conj T hm hinv) (Multiset.mem_map_of_mem _ he) (Is_conj hq)
    rw [spread_conj, sz_conj] at this
    exact hn this

end Further

section LargerGroup

variable {κ ρ : Type} {n : ℕ} (K : Larger κ n) (T : Rest ρ)

/-- **One copy, a larger first factor.** Only the cubic anomaly of K is used. -/
theorem twelve_larger {M : Multiset (FieldOfK κ ρ ι)}
    (hboth : ∃ f ∈ M, f.first ≠ K.trivial ∧ 2 ≤ T.dim f.rest)
    (hc : (M.map (FieldOfK.cubic K T)).sum = 0) : 12 ≤ (M.map (FieldOfK.size K T)).sum := by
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
  have h7 : K.dim f.first * 2 ≤ 11 := by
    have : K.dim f.first * 2 ≤ f.size K T := by
      rw [hsz]
      exact Nat.mul_le_mul_left _ h2
    omega
  have hR := small_contents K T R (by omega)
  have hcu : f.cubic K T = K.cubic f.first * T.dim f.rest := rfl
  have hRc : (R.map (FieldOfK.cubic K T)).sum = -(f.cubic K T) := by omega
  rw [hRc, abs_neg, hcu] at hR
  rcases K.small f.first h1 (by omega) with ⟨e1, e2⟩ | ⟨-, e1, -⟩
  · have habs : |K.cubic f.first * (T.dim f.rest : ℤ)| = T.dim f.rest := by
      rcases e2 with e2 | e2
      · rw [e2, one_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      · rw [e2, neg_one_mul, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
    rw [habs] at hR
    have : (f.size K T : ℤ) ≤ (R.map (FieldOfK.size K T)).sum := by
      rw [hsz, e1, Nat.cast_mul]
      exact hR
    omega
  · omega

/-- One field with 6 components under K = SU(4) and 2 under SU(2) has 12 components, no cubic anomaly, and an even
number of doublets. That a single copy of it has no mass term follows in the text: its representation is pseudoreal. -/
theorem six_two {six : κ} {two : ρ} (h6 : K.dim six = 6) (h0 : K.cubic six = 0) (h2 : T.dim two = 2) (y : ι → ℝ) :
    ((({⟨six, two, y⟩} : Multiset (FieldOfK κ ρ ι))).map (FieldOfK.size K T)).sum = 12 ∧
      ((({⟨six, two, y⟩} : Multiset (FieldOfK κ ρ ι))).map (FieldOfK.cubic K T)).sum = 0 ∧
      Even (K.dim six * weakIndex 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [FieldOfK.size, h6, h2]
  · simp [FieldOfK.cubic, h0]
  · rw [h6]; decide

end LargerGroup

/-- The price at which the two contents of a single copy cost the same: 18 generators and 12 components against 11 and
14. -/
theorem one_copy_prices (g f : ℝ) : 18 * g + 12 * f < 11 * g + 14 * f ↔ 7 * g < 2 * f := by
  constructor <;> intro h <;> linarith

end Paper2
