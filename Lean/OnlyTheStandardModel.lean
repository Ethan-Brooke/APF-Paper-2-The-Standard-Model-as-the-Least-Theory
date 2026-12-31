/-
Theorem S10, the case of equality: whatever the gauge algebra is, a copy with 15 components is one generation of the
Standard Model, and all further simple factors act trivially on it.

The three parts are those of `EveryGaugeGroup`.

1. K = SU(3), L = SU(2) and further factors: `fifteen_with_rest`.
2. K = SU(3) and a common field with 3 components or more under the other factors: at least 16 components,
   `sixteen_rest_ge_three` in the file `WithoutU1`, which also holds with charges.
3. K larger than SU(3): at least 16 components, `sixteen_larger_first_factor`.
-/
import WithoutU1

set_option autoImplicit false

namespace Paper2

variable {ι : Type}

section Further

variable {ρ : Type} (T : Rest ρ)

/-- A field with 2 components or more under the further factors is counted twice or more. -/
theorem dim_le_count [DecidableEq (Field ι)] {E : Multiset (Extended ι ρ)} {e : Extended ι ρ} (he : e ∈ E) :
    T.dim e.rest ≤ (spread T E).count e.field := by
  obtain ⟨E', rfl⟩ := Multiset.exists_cons_of_mem he
  rw [spread_cons, Multiset.count_add]
  have : (copiesOf T e).count e.field = T.dim e.rest := by simp [copiesOf]
  omega

/-- If a field occurs once, it is a singlet under the further factors. -/
theorem singlet_of_weight {E : Multiset (Extended ι ρ)} {k : Extended ι ρ} (hk : k ∈ E) (P : Field ι → Prop)
    [DecidablePred P] (hP : P k.field)
    (h1 : ((spread T E).map fun g => if P g then 1 else 0).sum = 1) : T.dim k.rest = 1 := by
  obtain ⟨E', rfl⟩ := Multiset.exists_cons_of_mem hk
  rw [spread_cons, Multiset.map_add, Multiset.sum_add] at h1
  have h2 : ((copiesOf T k).map fun g => if P g then 1 else 0).sum = T.dim k.rest := by
    simp [copiesOf, hP]
  have := T.dim_pos k.rest
  omega

/-- The five fields of a generation are different. -/
theorem nodup_of_generation {M : Multiset (Field ι)} (h : IsGeneration M) : M.Nodup := by
  obtain ⟨Q, u, d, l, e, v, rfl, hQ, hu, hd, hl, he, hv, hy⟩ := h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have hi : v i ≠ 0 := hi
  have hud : u ≠ d := by
    intro h
    have h1 := (hy i).2.1
    have h2 := (hy i).2.2.1
    rw [h, h2] at h1
    exact hi (by linarith)
  have a1 : Q ≠ u := fun h => by have := hQ.1; rw [h, hu.1] at this; omega
  have a2 : Q ≠ d := fun h => by have := hQ.1; rw [h, hd.1] at this; omega
  have a3 : Q ≠ l := fun h => by have := hQ.1; rw [h, hl.1] at this; omega
  have a4 : Q ≠ e := fun h => by have := hQ.1; rw [h, he.1] at this; omega
  have a5 : u ≠ l := fun h => by have := hu.2.1; rw [h, hl.2.1] at this; omega
  have a6 : u ≠ e := fun h => by have := hu.2.1; rw [h, he.2.1] at this; omega
  have a7 : d ≠ l := fun h => by have := hd.2.1; rw [h, hl.2.1] at this; omega
  have a8 : d ≠ e := fun h => by have := hd.2.1; rw [h, he.2.1] at this; omega
  have a9 : l ≠ e := fun h => by have := hl.2.2; rw [h, he.2.2] at this; omega
  simp only [Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton, Multiset.nodup_singleton, not_or,
    and_true]
  exact ⟨⟨a1, a2, a3, a4⟩, ⟨hud, a5, a6⟩, ⟨a7, a8⟩, a9⟩

/-- At most 15 components with a quark doublet are one generation, counted with the further factors. -/
theorem generation_of_fifteen {E : Multiset (Extended ι ρ)} (hb : Balanced (spread T E))
    (hm : NoMassInCopies T E) (hs : sz (spread T E) ≤ 15) {e : Extended ι ρ} (he : e ∈ E)
    (hq : e.field.Is 1 0 1) : IsGeneration (spread T E) := by
  obtain ⟨E', rfl⟩ := Multiset.exists_cons_of_mem he
  obtain ⟨f1, f2, -, -⟩ := size_eq e.field hq
  rw [show colorDim 1 0 * (1 + 1) = 6 by decide] at f1
  rw [show colorCubic 1 0 * ((1 : ℕ) + 1) = 2 by decide] at f2
  have hc := hb.cubic
  rw [spread_cons, cb_add, cb_copiesOf, f2] at hc
  have hs' := hs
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
    exact hm e he e' he' ⟨hcj, T.one _ _ h3 (by rw [T.dim_conj, h1])⟩
  obtain ⟨u, d, l, S, hM, hu, hd, hl, hS⟩ := with_a_lepton_doublet hb hmem hq hp hs
  -- a field without color and without charge would occur once and form a mass term with its copy
  have alone : ∀ k ∈ spread T (e ::ₘ E'), k.p = 0 → k.q = 0 →
      ((spread T (e ::ₘ E')).map fun g => if g.p = 0 ∧ g.q = 0 ∧ g.t = k.t then 1 else 0).sum = 1 →
      ¬ IsConj k k := by
    intro k hk p0 q0 hw hcj
    obtain ⟨x, hx, rfl⟩ := (mem_spread T).1 hk
    have hx1 := singlet_of_weight T hx (fun g => g.p = 0 ∧ g.q = 0 ∧ g.t = x.field.t) ⟨p0, q0, rfl⟩ hw
    exact hm x hx x hx ⟨hcj, T.one _ _ hx1 (by rw [T.dim_conj, hx1])⟩
  have own : ∀ k ∈ spread T (e ::ₘ E'), ¬ IsConj k k := by
    intro k hk
    have hk' := hk
    rw [hM] at hk'
    simp only [Multiset.mem_cons] at hk'
    rcases at_most_one hS with rfl | ⟨s, rfl, hs0⟩
    · rcases hk' with rfl | rfl | rfl | rfl | h
      · exact fun hc => by have := hc.1; rw [hq.1, hq.2.1] at this; omega
      · exact fun hc => by have := hc.1; rw [hu.1, hu.2.1] at this; omega
      · exact fun hc => by have := hc.1; rw [hd.1, hd.2.1] at this; omega
      · refine alone k hk hl.1 hl.2.1 ?_
        rw [hM]
        simp [hq.1, hu.2.1, hd.2.1, hl.1, hl.2.1]
      · exact absurd h (Multiset.notMem_zero _)
    · rcases hk' with rfl | rfl | rfl | rfl | h
      · exact fun hc => by have := hc.1; rw [hq.1, hq.2.1] at this; omega
      · exact fun hc => by have := hc.1; rw [hu.1, hu.2.1] at this; omega
      · exact fun hc => by have := hc.1; rw [hd.1, hd.2.1] at this; omega
      · refine alone k hk hl.1 hl.2.1 ?_
        rw [hM]
        simp [hq.1, hu.2.1, hd.2.1, hl.1, hl.2.1, hl.2.2, hs0.2.2]
      · rw [Multiset.mem_singleton] at h
        subst h
        refine alone k hk hs0.1 hs0.2.1 ?_
        rw [hM]
        simp [hq.1, hu.2.1, hd.2.1, hl.2.2, hs0.1, hs0.2.1, hs0.2.2]
  have pairs : ∀ f ∈ spread T (e ::ₘ E'), ∀ g ∈ spread T (e ::ₘ E'), f.p ≠ f.q → ¬ IsConj f g := by
    intro f hf g hg hpq hcj
    -- the fields with color are Q, u and d
    have col : ∀ k ∈ spread T (e ::ₘ E'), k.p ≠ k.q → k.Is 1 0 1 ∨ k.Is 0 1 0 := by
      intro k hk hne
      rw [hM] at hk
      simp only [Multiset.mem_cons] at hk
      rcases hk with rfl | rfl | rfl | rfl | h
      · exact Or.inl hq
      · exact Or.inr hu
      · exact Or.inr hd
      · exact absurd (hl.1.trans hl.2.1.symm) hne
      · rcases at_most_one hS with rfl | ⟨s, rfl, hs0⟩
        · exact absurd h (Multiset.notMem_zero _)
        · rw [Multiset.mem_singleton] at h
          subst h
          exact absurd (hs0.1.trans hs0.2.1.symm) hne
    have hpq' : g.p ≠ g.q := by rw [hcj.1, hcj.2.1]; exact fun h => hpq h.symm
    rcases col f hf hpq with a | a <;> rcases col g hg hpq' with b | b
    · have := hcj.1; rw [a.2.1, b.1] at this; omega
    · have := hcj.2.2.1; rw [a.2.2, b.2.2] at this; omega
    · have := hcj.2.2.1; rw [a.2.2, b.2.2] at this; omega
    · have := hcj.1; rw [a.2.1, b.1] at this; omega
  exact is_generation ⟨hb, pairs⟩ own hmem hq hs

/-- **Theorem S10, the case of equality, first part.** Let SU(3) x SU(2), factors U(1) and any further factors act on
an odd number of copies, three or more. A copy with at most 15 components is one generation of the Standard Model
or its conjugate, and every field is a singlet under the further factors. -/
theorem fifteen_with_rest (hinv : ∀ r, T.conj (T.conj r) = r) {N : ℕ} (hodd : Odd N)
    {E : Multiset (Extended ι ρ)}
    (hboth : ∃ e ∈ E, (e.field.p ≠ 0 ∨ e.field.q ≠ 0) ∧ e.field.t ≠ 0)
    (hb' : Balanced (N • spread T E)) (hm : NoMassInCopies T E) (hs : sz (spread T E) ≤ 15) :
    OneGeneration (spread T E) ∧ ∀ e ∈ E, T.dim e.rest = 1 := by
  classical
  have hb := balanced_of_nsmul hodd hb'
  have dims : ∀ {E : Multiset (Extended ι ρ)}, IsGeneration (spread T E) → ∀ e ∈ E, T.dim e.rest = 1 := by
    intro E h e he
    have h1 := dim_le_count T he
    have h2 := Multiset.nodup_iff_count_le_one.1 (nodup_of_generation h) e.field
    have := T.dim_pos e.rest
    omega
  obtain ⟨e, he, h1, h2⟩ := hboth
  have hmem : e.field ∈ spread T E := (mem_spread T).2 ⟨e, he, rfl⟩
  rcases the_field_that_feels_both hb.cubic hs hmem h1 h2 with hq | hq
  · have hg := generation_of_fifteen T hb hm hs he hq
    exact ⟨Or.inl hg, dims hg⟩
  · have hg := generation_of_fifteen T (E := E.map (Extended.conj T)) (by rw [spread_conj]; exact hb.conj)
      (noMass_conj T hm hinv) (by rw [spread_conj, sz_conj]; exact hs) (Multiset.mem_map_of_mem _ he) (Is_conj hq)
    refine ⟨Or.inr (by rw [← spread_conj]; exact hg), fun x hx => ?_⟩
    have := dims hg _ (Multiset.mem_map_of_mem (Extended.conj T) hx)
    rwa [Extended.conj, T.dim_conj] at this

/-- If all fields are singlets under the further factors, the content counted with them is the content itself. -/
theorem spread_of_singlets {E : Multiset (Extended ι ρ)} (h : ∀ e ∈ E, T.dim e.rest = 1) :
    spread T E = E.map Extended.field := by
  induction E using Multiset.induction_on with
  | empty => simp [spread]
  | cons e E ih =>
    rw [spread_cons, Multiset.map_cons, ih fun x hx => h x (Multiset.mem_cons_of_mem hx), copiesOf,
      h e (Multiset.mem_cons_self _ _), Multiset.replicate_one, Multiset.singleton_add]

end Further

section LargerGroup

variable {κ ρ : Type} {n : ℕ} (K : Larger κ n) (T : Rest ρ)

/-- **Theorem S10, the case of equality, third part.** If the first factor K is larger than SU(3), each copy has at
least 16 components, with or without factors U(1). The conditions are those of `a_larger_first_factor`. -/
theorem sixteen_larger_first_factor {M : Multiset (FieldOfK κ ρ ι)}
    (hself : ∀ r, T.dim r ≤ 2 → T.conj r = r)
    (hboth : ∃ f ∈ M, f.first ≠ K.trivial ∧ 2 ≤ T.dim f.rest)
    (hc : (M.map (FieldOfK.cubic K T)).sum = 0)
    (hy : ∀ i, (M.map fun f => (K.index f.first * T.dim f.rest : ℝ) * f.y i).sum = 0)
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
    have hR2 : (R.map (FieldOfK.size K T)).sum ≤ 3 := by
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

end Paper2
