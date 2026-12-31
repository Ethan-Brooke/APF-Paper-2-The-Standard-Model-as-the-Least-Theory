/-
Paper 2, Theorem S10. No gauge group with two simple factors K and L, of which K has complex
representations, allows fewer than 15 components in each of an odd number of copies, three or more.

The proof has three parts.

1. K = SU(3) and L = SU(2), with any further factors (`with_further_factors`).
2. K = SU(3) and a common field with at least 3 components under the other factors
   (`three_for_the_rest`). This covers every other group L, since SU(2) is the only simple group with a
   representation of dimension 2.
3. K has no nontrivial representation of dimension 3 or less (`a_larger_first_factor`).

The representations of the further factors enter through their dimensions and conjugates only. What is
used of them is listed in the structures `Rest` and `Larger`, and is standard.
-/
import LeastTheory

set_option autoImplicit false

namespace Paper2

variable {ι : Type}

/-! ## The representations of the further factors -/

/-- The irreducible representations of a compact connected semisimple group: their dimensions and
conjugates. The only facts used are that conjugate representations have the same dimension, and that
there is a single representation of dimension 1. -/
structure Rest (ρ : Type) where
  dim : ρ → ℕ
  conj : ρ → ρ
  dim_pos : ∀ r, 1 ≤ dim r
  dim_conj : ∀ r, dim (conj r) = dim r
  one : ∀ r s, dim r = 1 → dim s = 1 → r = s

/-- A field under SU(3) x SU(2), the factors U(1) and further factors. -/
structure Extended (ι ρ : Type) where
  field : Field ι
  rest : ρ

section Further

variable {ρ : Type} (T : Rest ρ)

/-- The field counted once for each component of its representation under the further factors. -/
def copiesOf (e : Extended ι ρ) : Multiset (Field ι) := Multiset.replicate (T.dim e.rest) e.field

/-- The same for a content. -/
def spread (E : Multiset (Extended ι ρ)) : Multiset (Field ι) := E.bind (copiesOf T)

/-- The conjugate field. -/
def Extended.conj (e : Extended ι ρ) : Extended ι ρ := ⟨e.field.conj, T.conj e.rest⟩

theorem spread_cons (e : Extended ι ρ) (E : Multiset (Extended ι ρ)) :
    spread T (e ::ₘ E) = copiesOf T e + spread T E := by
  simp [spread]

theorem spread_conj (E : Multiset (Extended ι ρ)) :
    spread T (E.map (Extended.conj T)) = (spread T E).map Field.conj := by
  induction E using Multiset.induction_on with
  | empty => simp [spread]
  | cons e E ih =>
    rw [Multiset.map_cons, spread_cons, spread_cons, ih, Multiset.map_add]
    congr 1
    simp [copiesOf, Extended.conj, T.dim_conj]

theorem mem_spread {E : Multiset (Extended ι ρ)} {f : Field ι} :
    f ∈ spread T E ↔ ∃ e ∈ E, e.field = f := by
  simp only [spread, Multiset.mem_bind, copiesOf, Multiset.mem_replicate]
  constructor
  · rintro ⟨e, he, -, rfl⟩
    exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, he, by have := T.dim_pos e.rest; omega, rfl⟩

theorem sz_add (M M' : Multiset (Field ι)) : sz (M + M') = sz M + sz M' := by simp [sz]
theorem cb_add (M M' : Multiset (Field ι)) : cb (M + M') = cb M + cb M' := by simp [cb]

theorem sz_copiesOf (e : Extended ι ρ) : sz (copiesOf T e) = T.dim e.rest * e.field.size := by
  simp [sz, copiesOf]

theorem cb_copiesOf (e : Extended ι ρ) : cb (copiesOf T e) = T.dim e.rest * e.field.cubic := by
  simp [cb, copiesOf]

/-- No mass term in two copies or more: no field is conjugate to a field of the content, itself
included, under all factors of the group. -/
def NoMassInCopies (E : Multiset (Extended ι ρ)) : Prop :=
  ∀ e ∈ E, ∀ e' ∈ E, ¬ (IsConj e.field e'.field ∧ e'.rest = T.conj e.rest)

theorem noMass_conj {E : Multiset (Extended ι ρ)} (h : NoMassInCopies T E)
    (hinv : ∀ r, T.conj (T.conj r) = r) : NoMassInCopies T (E.map (Extended.conj T)) := by
  intro e he e' he' hc
  obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 he
  obtain ⟨g', hg', rfl⟩ := Multiset.mem_map.1 he'
  refine h g hg g' hg' ⟨⟨hc.1.2.1, hc.1.1, hc.1.2.2.1, fun i => ?_⟩, ?_⟩
  · have := hc.1.2.2.2 i
    simp only [Extended.conj, conj_y, neg_neg] at this
    linarith
  · have := hc.2
    simp only [Extended.conj] at this
    rw [← hinv g'.rest, this, hinv]

/-- If 14 components or fewer contain a quark doublet, some mass term is possible. -/
theorem fourteen_have_a_mass {E : Multiset (Extended ι ρ)} (hb : Balanced (spread T E))
    (hm : NoMassInCopies T E) (hs : sz (spread T E) ≤ 14) {e : Extended ι ρ} (he : e ∈ E)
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
  obtain ⟨u, d, l, S, hM, hu, hd, hl, -⟩ := with_a_lepton_doublet hb hmem hq hp (by omega)
  have u1 := (size_eq u hu).1.trans (show colorDim 0 1 * (0 + 1) = 3 by decide)
  have d1 := (size_eq d hd).1.trans (show colorDim 0 1 * (0 + 1) = 3 by decide)
  have l1 := (size_eq l hl).1.trans (show colorDim 0 0 * (1 + 1) = 2 by decide)
  have hS : S = 0 := by
    apply eq_zero_of_sz
    rw [hM, sz_cons, sz_cons, sz_cons, sz_cons] at hs
    omega
  subst hS
  rw [hM] at hb
  have hy := neutral_doublet hb hq hu hd hl
  -- the doublet without color is a singlet under the further factors
  have hlm : l ∈ spread T (e ::ₘ E') := by rw [hM]; simp
  obtain ⟨k, hk, hkl⟩ := (mem_spread T).1 hlm
  subst hkl
  have hk1 : T.dim k.rest = 1 := by
    let w : Field ι → ℕ := fun g => if g.p = 0 ∧ g.q = 0 then 1 else 0
    have hw : ((spread T (e ::ₘ E')).map w).sum = 1 := by
      rw [hM]
      simp [w, hq.1, hu.2.1, hd.2.1, hl.1, hl.2.1]
    obtain ⟨E₂, hE₂⟩ := Multiset.exists_cons_of_mem hk
    rw [hE₂, spread_cons, Multiset.map_add, Multiset.sum_add] at hw
    have hw' : ((copiesOf T k).map w).sum = T.dim k.rest := by
      simp [copiesOf, w, hl.1, hl.2.1]
    have := T.dim_pos k.rest
    omega
  exact hm k hk k hk ⟨⟨by rw [hl.1, hl.2.1], by rw [hl.1, hl.2.1], rfl, fun i => by rw [hy i, neg_zero]⟩,
    T.one _ _ hk1 (by rw [T.dim_conj, hk1])⟩

/-- If the anomalies of an odd number of copies cancel, those of one copy do, for the anomaly of Witten
modulo 2. -/
theorem balanced_of_nsmul {N : ℕ} (hodd : Odd N) {M : Multiset (Field ι)} (h : Balanced (N • M)) :
    Balanced M := by
  have hN : N ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  have hR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hZ : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have real : ∀ w : Field ι → ℝ, ((N • M).map w).sum = 0 → (M.map w).sum = 0 := by
    intro w hw
    rw [Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul] at hw
    exact (mul_eq_zero.1 hw).resolve_left hR
  refine ⟨?_, ?_, fun i => real _ (h.gluons i), fun i => real _ (h.weak i),
    fun i => real _ (h.gravity i), fun i j k => real _ (h.charges i j k)⟩
  · have := h.cubic
    rw [cb, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hZ
  · have := h.even
    rw [db, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul, Nat.cast_id] at this
    rcases Nat.even_mul.1 this with h1 | h1
    · exact absurd h1 (Nat.not_even_iff_odd.2 hodd)
    · exact h1

/-- **Theorem S10, first part.** Let SU(3) x SU(2), any number of factors U(1) and any further factors act
on an odd number `N` of copies, three or more, of the content `E`. Under the conditions of Theorem S8 each
copy has at least 15 components. Of the anomalies of the further factors nothing is asked. -/
theorem with_further_factors (hinv : ∀ r, T.conj (T.conj r) = r) {N : ℕ} (hodd : Odd N)
    {E : Multiset (Extended ι ρ)}
    (hboth : ∃ e ∈ E, (e.field.p ≠ 0 ∨ e.field.q ≠ 0) ∧ e.field.t ≠ 0)
    (hb' : Balanced (N • spread T E)) (hm : NoMassInCopies T E) : 15 ≤ sz (spread T E) := by
  have hb := balanced_of_nsmul hodd hb'
  by_contra hn
  obtain ⟨e, he, h1, h2⟩ := hboth
  have hmem : e.field ∈ spread T E := (mem_spread T).2 ⟨e, he, rfl⟩
  rcases the_field_that_feels_both hb.cubic (by omega) hmem h1 h2 with hq | hq
  · exact fourteen_have_a_mass T hb hm (by omega) he hq
  · refine fourteen_have_a_mass T (E := E.map (Extended.conj T)) ?_ (noMass_conj T hm hinv) ?_
      (Multiset.mem_map_of_mem _ he) (Is_conj hq)
    · rw [spread_conj]
      exact hb.conj
    · rw [spread_conj, sz_conj]
      omega

end Further

/-! ## A common field with three components or more under the other factors -/

/-- **Theorem S10, second part.** In a content of at most 14 components without cubic anomaly of SU(3), a
field with color has at most 2 components under the other factors of the group. Here `t + 1` is their
number. -/
theorem three_for_the_rest {M : Multiset (Field ι)} (hc : cb M = 0) {f : Field ι} (hf : f ∈ M)
    (h1 : f.p ≠ 0 ∨ f.q ≠ 0) (h2 : 3 ≤ f.t + 1) : 15 ≤ sz M := by
  by_contra hn
  rcases the_field_that_feels_both hc (by omega) hf h1 (by omega) with hq | hq
  · have := hq.2.2
    omega
  · have := hq.2.2
    omega

/-! ## A larger first factor -/

/-- The irreducible representations of a simple group K whose smallest nontrivial representation has
dimension `n`, with `n` at least 4: dimension, cubic anomaly, index, conjugate. The last condition
lists the nontrivial representations of dimension 7 or less. For SU(n) with n = 4, 5, 6, 7 these are the
defining representation and its conjugate, and for SU(4) also the one of dimension 6. All other simple
groups that have complex representations have no nontrivial representation of dimension 7 or less. -/
structure Larger (κ : Type) (n : ℕ) where
  dim : κ → ℕ
  cubic : κ → ℤ
  index : κ → ℕ
  conj : κ → κ
  trivial : κ
  dim_trivial : dim trivial = 1
  cubic_trivial : cubic trivial = 0
  index_trivial : index trivial = 0
  four_le : 4 ≤ n
  least : ∀ r, r ≠ trivial → n ≤ dim r
  small : ∀ r, r ≠ trivial → dim r ≤ 7 →
    (dim r = n ∧ (cubic r = 1 ∨ cubic r = -1)) ∨
      (n = 4 ∧ dim r = 6 ∧ cubic r = 0 ∧ index r = 2 ∧ conj r = r)

/-- A field under K, the factors U(1) and the other factors. -/
structure FieldOfK (κ ρ ι : Type) where
  first : κ
  rest : ρ
  y : ι → ℝ

section LargerGroup

variable {κ ρ : Type} {n : ℕ} (K : Larger κ n) (T : Rest ρ)

/-- Number of components. -/
def FieldOfK.size (f : FieldOfK κ ρ ι) : ℕ := K.dim f.first * T.dim f.rest

/-- Contribution to the cubic anomaly of K. -/
def FieldOfK.cubic (f : FieldOfK κ ρ ι) : ℤ := K.cubic f.first * T.dim f.rest

theorem small_contents (M : Multiset (FieldOfK κ ρ ι)) (h7 : (M.map (FieldOfK.size K T)).sum ≤ 7) :
    n * |(M.map (FieldOfK.cubic K T)).sum| ≤ (M.map (FieldOfK.size K T)).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons f M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons] at h7 ⊢
    rw [Multiset.map_cons, Multiset.sum_cons]
    have h1 := ih (by omega)
    have h2 := T.dim_pos f.rest
    have h3 : (n : ℤ) * |f.cubic K T| ≤ f.size K T := by
      unfold FieldOfK.cubic FieldOfK.size
      by_cases ht : f.first = K.trivial
      · rw [ht, K.cubic_trivial, zero_mul, abs_zero, mul_zero]
        exact Int.natCast_nonneg _
      · have h4 : K.dim f.first ≤ 7 := by
          have : K.dim f.first ≤ f.size K T := Nat.le_mul_of_pos_right _ h2
          omega
        rcases K.small f.first ht h4 with ⟨e1, e2 | e2⟩ | ⟨-, -, e3, -⟩
        · rw [e1, e2]
          push_cast
          rw [one_mul, abs_of_nonneg (by positivity)]
        · rw [e1, e2]
          push_cast
          rw [neg_one_mul, abs_neg, abs_of_nonneg (by positivity)]
        · rw [e3, zero_mul, abs_zero, mul_zero]
          exact Int.natCast_nonneg _
    have h5 := abs_add_le (f.cubic K T) (M.map (FieldOfK.cubic K T)).sum
    have h6 : (0 : ℤ) ≤ n := Int.natCast_nonneg _
    push_cast at h1 h3 ⊢
    nlinarith

/-- **Theorem S10, third part.** If the first factor K is larger than SU(3) and some field feels it and
has at least 2 components under the other factors, each copy has at least 15 components. The conditions
are that the cubic anomaly of K vanishes, and those of K with each charge, and that no mass term is
allowed in two copies or more. Of the other factors it is used that their representations of dimension 2
and less are equivalent to their conjugates. -/
theorem a_larger_first_factor {M : Multiset (FieldOfK κ ρ ι)}
    (hself : ∀ r, T.dim r ≤ 2 → T.conj r = r)
    (hboth : ∃ f ∈ M, f.first ≠ K.trivial ∧ 2 ≤ T.dim f.rest)
    (hc : (M.map (FieldOfK.cubic K T)).sum = 0)
    (hy : ∀ i, (M.map fun f => (K.index f.first * T.dim f.rest : ℝ) * f.y i).sum = 0)
    (hm : ∀ f ∈ M, ∀ g ∈ M, ¬ (g.first = K.conj f.first ∧ g.rest = T.conj f.rest ∧
      ∀ i, g.y i = -f.y i)) : 15 ≤ (M.map (FieldOfK.size K T)).sum := by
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
  rcases K.small f.first h1 h7 with ⟨e1, e2⟩ | ⟨e0, e1, e2, e3, e4⟩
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
    have hR2 : (R.map (FieldOfK.size K T)).sum ≤ 2 := by
      rw [hsz, e1, h9] at hn
      omega
    have htriv : ∀ g ∈ R, g.first = K.trivial := by
      intro g hg
      by_contra hne
      have g1 := K.least g.first hne
      have g2 := T.dim_pos g.rest
      have g3 : K.dim g.first ≤ g.size K T := Nat.le_mul_of_pos_right _ g2
      have g4 : g.size K T ≤ (R.map (FieldOfK.size K T)).sum :=
        Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hg)
      omega
    have hz : ∀ i, f.y i = 0 := by
      intro i
      have h := hy i
      rw [Multiset.map_cons, Multiset.sum_cons] at h
      have h0 : (R.map fun g => (K.index g.first * T.dim g.rest : ℝ) * g.y i).sum = 0 := by
        refine Multiset.sum_eq_zero fun x hx => ?_
        obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hx
        rw [htriv g hg, K.index_trivial, Nat.cast_zero, zero_mul, zero_mul]
      rw [h0, e3, h9, add_zero] at h
      push_cast at h
      linarith
    exact hm f hf f hf ⟨e4.symm, (hself _ (by omega)).symm, fun i => by rw [hz i, neg_zero]⟩

end LargerGroup

/-! ## The cost -/

/-- A theory with 13 generators or more and at least 15 components in each copy costs more than the
Standard Model. -/
theorem more_generators_cost_more {g f : ℝ} (hg : 0 < g) (hf : 0 ≤ f) {D N n : ℕ} (hD : 13 ≤ D)
    (hn : 15 ≤ n) : cost g f 1 (N * 15) < g * D + f * (N * n : ℕ) := by
  have h1 : (13 : ℝ) ≤ D := by exact_mod_cast hD
  have h2 : ((N * 15 : ℕ) : ℝ) ≤ (N * n : ℕ) := by exact_mod_cast Nat.mul_le_mul_left N hn
  have h3 := mul_le_mul_of_nonneg_left h2 hf
  unfold cost
  push_cast at h3 ⊢
  nlinarith

end Paper2
