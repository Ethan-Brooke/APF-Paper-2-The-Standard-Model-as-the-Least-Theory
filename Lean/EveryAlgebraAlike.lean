/-
Every gauge algebra: copies that agree only under the simple factors.

The copies have equal representations of all simple factors, while their charges may differ.

* `every_algebra_alike`: there are at least 54 kinds of states.
* `every_algebra_alike_with_masses`: if scalar fields give mass to all quarks, there are at least 61. With 61 there are three copies, the gauge
  algebra is that of the Standard Model, each copy is a generation as a representation of SU(3) x SU(2), and there is one scalar doublet.
* `no_copies`: without any assumption on copies there are at least 25 kinds of states.
-/
import EveryAlgebraMain

set_option autoImplicit false

open scoped Classical

namespace Paper2

/-! ## SU(3) x SU(2): the content with 15 components -/

section Fifteen

variable {ι : Type}

/-- One generation as a representation of SU(3) and SU(2), whatever the charges are, or its conjugate. -/
def LikeAGeneration (M : Multiset (Field ι)) : Prop :=
  ∃ p q, ((p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1)) ∧ ∃ Q u d l e : Field ι, M = Q ::ₘ u ::ₘ d ::ₘ l ::ₘ {e} ∧
    Q.Is p q 1 ∧ u.Is q p 0 ∧ d.Is q p 0 ∧ l.Is 0 0 1 ∧ e.Is 0 0 0

/-- A content without anomaly that SU(3) and SU(2) distinguish from its conjugate and that has 15 components is a generation as a representation. -/
theorem like_a_generation {M : Multiset (Field ι)} (hb : Balanced M) (hh : Handed M) (h15 : sz M = 15) : LikeAGeneration M := by
  obtain ⟨P, hP, hr, hbP, hhP⟩ := what_masses_leave _ M rfl hb
  have h14 := a_single_copy hbP (hhP hh)
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.1 hP
  have hsum : sz (P + R) = sz P + sz R := by simp [sz]
  have no : ∀ f ∈ P, f.p ≠ f.q → ∀ g ∈ P, ¬ IsConj f g := by
    intro f hf hpq g hg hc
    obtain ⟨R', rfl⟩ := Multiset.exists_cons_of_mem hf
    rcases Multiset.mem_cons.1 hg with rfl | h
    · exact hpq hc.1
    · obtain ⟨S, rfl⟩ := Multiset.exists_cons_of_mem h
      exact hr.pair _ _ _ rfl hc
  have back : ∀ g : Field ι, g.conj.conj = g := fun g => by simp [Field.conj]
  -- the content up to conjugation
  have main : ∀ {P : Multiset (Field ι)} {f : Field ι}, Balanced P → f ∈ P → f.Is 1 0 1 → (∀ g ∈ P, ¬ IsConj f g) → sz P ≤ 15 →
      ∃ u d l S, P = f ::ₘ u ::ₘ d ::ₘ l ::ₘ S ∧ u.Is 0 1 0 ∧ d.Is 0 1 0 ∧ l.Is 0 0 1 ∧ sz P = 14 + sz S := by
    intro P f hbQ hf hq hp hs
    obtain ⟨u, d, l, S, rfl, hu, hd, hl, -⟩ := with_a_lepton_doublet hbQ hf hq hp hs
    have f1 := (Paper2.size_eq f hq).1.trans (show colorDim 1 0 * (1 + 1) = 6 by decide)
    have u1 := (Paper2.size_eq u hu).1.trans (show colorDim 0 1 * (0 + 1) = 3 by decide)
    have d1 := (Paper2.size_eq d hd).1.trans (show colorDim 0 1 * (0 + 1) = 3 by decide)
    have l1 := (Paper2.size_eq l hl).1.trans (show colorDim 0 0 * (1 + 1) = 2 by decide)
    exact ⟨u, d, l, S, rfl, hu, hd, hl, by rw [sz_cons, sz_cons, sz_cons, sz_cons]; omega⟩
  have last : ∀ {Q u d l : Field ι} {S : Multiset (Field ι)} {p q : ℕ}, ((p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1)) → P = Q ::ₘ u ::ₘ d ::ₘ l ::ₘ S →
      Q.Is p q 1 → u.Is q p 0 → d.Is q p 0 → l.Is 0 0 1 → sz P = 14 + sz S → LikeAGeneration (P + R) := by
    intro Q u d l S p q hpq hPeq hQ hu hd hl hs
    have h1 : sz (S + R) = 1 := by
      have : sz (S + R) = sz S + sz R := by simp [sz]
      omega
    rcases at_most_one (S := S + R) h1.le with h0 | ⟨e, he, he0⟩
    · rw [h0] at h1
      exact absurd h1 (by simp [sz])
    · refine ⟨p, q, hpq, Q, u, d, l, e, ?_, hQ, hu, hd, hl, he0⟩
      rw [hPeq, ← he]
      simp
  rcases feels_both_or_twenty_seven _ P rfl hbP.cubic (hhP hh) with ⟨f, hf, a, b⟩ | h27
  · rcases the_field_that_feels_both hbP.cubic (by omega) hf a b with hq | hq
    · obtain ⟨u, d, l, S, h, hu, hd, hl, hs⟩ := main hbP hf hq (no f hf (by rw [hq.1, hq.2.1]; decide)) (by omega)
      exact last (Or.inl ⟨rfl, rfl⟩) h hq hu hd hl hs
    · obtain ⟨u, d, l, S, h, hu, hd, hl, hs⟩ := main (P := P.map Field.conj) (f := f.conj) hbP.conj (Multiset.mem_map_of_mem _ hf) (Is_conj hq)
        (fun g hg hc => by
          obtain ⟨g', hg', rfl⟩ := Multiset.mem_map.1 hg
          refine no f hf (by rw [hq.1, hq.2.1]; decide) g' hg' ⟨hc.2.1, hc.1, hc.2.2.1, fun i => ?_⟩
          have := hc.2.2.2 i
          simp only [conj_y] at this
          linarith) (by rw [sz_conj]; omega)
      have h' := congrArg (Multiset.map Field.conj) h
      simp only [Multiset.map_map, Function.comp_def, back, Multiset.map_id', Multiset.map_cons] at h'
      exact last (Or.inr ⟨rfl, rfl⟩) h' hq (Is_conj hu) (Is_conj hd) (Is_conj hl) (by rw [sz_conj] at hs ⊢; exact hs)
  · omega

/-- Without charges and without a scalar field: copies that agree under SU(3) and SU(2) have at least 18 components. -/
theorem eighteen_without_charges [IsEmpty ι] {κ : Type} [Fintype κ] {N : ℕ} (hodd : Odd N) (h3 : 3 ≤ N) {F : Fin N → κ → Field ι} (hal : Alike F)
    (hA : AnomalyFree (together F)) (hm : NoMass (together F)) (o : Fin N) (hh : Handed (content (F o))) : 18 ≤ components (F o) := by
  have hcop : together F = copies N (F o) := by
    funext x
    obtain ⟨h1, h2, h4⟩ := hal x.1 o x.2
    simp only [together, copies]
    cases hx : F x.1 x.2
    cases hy : F o x.2
    rw [hx, hy] at h1 h2 h4
    simp only [Field.mk.injEq]
    exact ⟨h1, h2, h4, funext fun i => isEmptyElim i⟩
  rw [hcop] at hA hm
  have hb' := balanced_of_copies hodd hA
  rcases feels_both_or_twenty_seven _ (content (F o)) rfl hb'.cubic hh with ⟨f, hf, a, b⟩ | h27
  · obtain ⟨x, rfl⟩ := mem_content.1 hf
    exact without_charges hodd h3 ⟨⟨x, a, b⟩, hA, hm⟩
  · rw [← components_eq] at h27
    omega

/-- If there are no fields of the two types, there is nothing to give mass to. -/
theorem matched_of_empty {X : Type} [Fintype X] {F : X → Field ι} (h : ι → ℝ) {p q : ℕ} (h1 : ∀ x, ¬ (F x).Is p q 1) (h2 : ∀ x, ¬ (F x).Is q p 0) :
    Matched F h p q := by
  have e1 : IsEmpty {x // (F x).Is p q 1} := ⟨fun x => h1 x.1 x.2⟩
  have e2 : IsEmpty {x // (F x).Is q p 0} := ⟨fun x => h2 x.1 x.2⟩
  refine ⟨inferInstance, inferInstance, Equiv.equivOfIsEmpty _ _, 0, ?_, fun r => e1.elim r.1⟩
  rw [Matrix.det_isEmpty]
  exact one_ne_zero

end Fifteen

variable {I ι κ : Type} [Fintype I] {A : I → Alg}

/-! ## Fields on which only SU(3) and one SU(2) act -/

/-- Only the factors `i` and `j` act on the field. -/
def OnlyTwo (i j : I) (f : GField A ι) : Prop := ∀ k, k ≠ i → k ≠ j → f.rep k = (A k).one

namespace OnlyTwo

variable {i j : I} (hij : i ≠ j) (hi : A i = Alg.su3) (hj : A j = Alg.su2) {f g : GField A ι} (hf : OnlyTwo i j f)

include hij hi hj hf

omit hi in
theorem rest_color : f.rest i = (asField i j f).t + 1 := by
  rw [GField.rest_only hij hf, Alg.dim_su2 hj]
  rfl

omit hj in
theorem rest_weak : f.rest j = colorDim (asField i j f).p (asField i j f).q := by
  rw [GField.rest_only (Ne.symm hij) fun k h1 h2 => hf k h2 h1, Alg.dim_su3 hi]
  rfl

theorem size_eq : (asField i j f).size = f.comps := by
  rw [f.comps_eq i, rest_color hij hj hf, Alg.dim_su3 hi]
  rfl

theorem cubic_eq : (asField i j f).cubic = f.cubicAt i := by
  rw [GField.cubicAt, rest_color hij hj hf, Alg.cubic_su3 hi, Field.cubic]
  push_cast
  rfl

theorem gluon_eq : (asField i j f).gluon = f.indexAt i := by
  rw [GField.indexAt, rest_color hij hj hf, Alg.index_su3 hi]
  rfl

theorem doublets_eq : (asField i j f).doublets = f.indexAt j := by
  rw [GField.indexAt, rest_weak hij hi hf, Alg.index_su2 hj, mul_comm]
  rfl

omit hij in
omit [Fintype I] in
theorem gconj (hg : OnlyTwo i j g) (h : IsConj (asField i j f) (asField i j g)) : GConj f g := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨funext fun k => ?_, h4⟩
  show g.rep k = (A k).conj (f.rep k)
  by_cases hk : k = i
  · subst hk
    refine Alg.pq_inj hi ?_
    rw [Alg.pq_conj]
    exact Prod.ext h1 h2
  · by_cases hk' : k = j
    · subst hk'
      rw [Alg.conj_su2 hj]
      exact Alg.spin_inj hj h3
    · rw [hf k hk hk', hg k hk hk', Alg.conj_one]

omit hij hf in
/-- A field on which no other factor acts is pseudoreal exactly if its dimension under SU(2) is even. -/
theorem pseudo_iff (hf : OnlyTwo i j f) : f.Pseudo ↔ ¬ Even (asField i j f).t := by
  rw [Nat.not_even_iff_odd]
  show _ ↔ Odd ((A j).spin (f.rep j))
  rw [← Alg.pseudo_su2 hj, GField.Pseudo]
  have others : ∀ k, k ≠ j → ¬ (A k).pseudo (f.rep k) := fun k hk => by
    by_cases hki : k = i
    · subst hki
      exact Alg.not_pseudo_su3 hi _
    · rw [hf k hki hk]
      exact Alg.not_pseudo_one _
  by_cases hp : (A j).pseudo (f.rep j)
  · have : (Finset.univ.filter fun k => (A k).pseudo (f.rep k)) = {j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hk => by_contra fun hne => others k hne hk, fun hk => hk ▸ hp⟩
    rw [this]
    exact ⟨fun _ => hp, fun _ => ⟨0, rfl⟩⟩
  · have : (Finset.univ.filter fun k => (A k).pseudo (f.rep k)) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      by_cases hk : k = j
      · rw [hk]; exact hp
      · exact others k hk
    rw [this]
    exact ⟨fun h => absurd h (by rw [Finset.card_empty]; decide), fun h => absurd h hp⟩

end OnlyTwo

/-! ## Copies whose charges may differ -/

/-- All copies together. -/
def gtogether {N : ℕ} (F : Fin N → κ → GField A ι) : Fin N × κ → GField A ι := fun x => F x.1 x.2

/-- The copies agree as representations of all simple factors. -/
def GAlike {N : ℕ} (F : Fin N → κ → GField A ι) : Prop := ∀ c d a, (F c a).rep = (F d a).rep

/-- The forces allow no mass term: no two different fields are conjugate, and a field that is conjugate to itself is pseudoreal. -/
structure GNoMass {X : Type} (F : X → GField A ι) : Prop where
  pair : ∀ a b, a ≠ b → ¬ GConj (F a) (F b)
  own : ∀ a, GConj (F a) (F a) → (F a).Pseudo

/-- A field without its charges. -/
def bare (f : GField A ι) : GField A ι := ⟨f.rep, fun _ => 0⟩

/-- A scalar field that is a doublet of the factor `j` and trivial under all others. -/
def IsDoublet (j : I) (σ : GField A ι) : Prop := (A j).spin (σ.rep j) = 1 ∧ ∀ k, k ≠ j → σ.rep k = (A k).one

/-- **What masses of all quarks require.** A quark is a field with a complex representation of a simple factor. Let scalar fields give mass to all quarks
at lowest order, and let their vacuum values leave these factors unbroken. The structure is not a definition of such masses. It contains two
consequences, and only these are used.

* Some quark has an invariant coupling to a second field and a scalar field, or its conjugate, that is trivial under the factors for which the quark
  is complex.
* If all quarks are fields (3,2) and antitriplets of a factor SU(3) and a factor SU(2), or the conjugates, and there is only one scalar doublet of this
  SU(2) that is trivial under all other factors, this doublet gives mass to all of them (`Matched`). -/
structure NeededForMasses {X : Type} [Fintype X] (F : X → GField A ι) (S : Multiset (GField A ι)) : Prop where
  some : ∃ x y, ∃ σ ∈ S, (∃ i, (A i).conj ((F x).rep i) ≠ (F x).rep i) ∧ (∀ i, (A i).conj ((F x).rep i) ≠ (F x).rep i → σ.rep i = (A i).one) ∧
    (GCouples (F x) (F y) σ ∨ GCouples (F x) (F y) σ.conj)
  all : ∀ (i j : I) (p q : ℕ) (σ : GField A ι) (R : Multiset (GField A ι)), A i = Alg.su3 → A j = Alg.su2 → ((p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1)) →
    (∀ x, (∃ k, (A k).conj ((F x).rep k) ≠ (F x).rep k) →
      OnlyTwo i j (F x) ∧ ((asField i j (F x)).Is p q 1 ∨ (asField i j (F x)).Is q p 0)) →
    S = σ ::ₘ R → IsDoublet j σ → (∀ τ ∈ R, ¬ IsDoublet j τ) → Matched (fun x => asField i j (F x)) σ.y p q

theorem gscalars_cons (σ : GField A ι) (S : Multiset (GField A ι)) : gscalars (σ ::ₘ S) = greal σ + gscalars S := by simp [gscalars]

omit [Fintype I] in
theorem isDoublet_conj {j : I} (hj : A j = Alg.su2) {σ : GField A ι} (h : IsDoublet j σ.conj) : IsDoublet j σ := by
  refine ⟨?_, fun k hk => ?_⟩
  · have : (A j).spin ((A j).conj (σ.rep j)) = 1 := h.1
    rwa [Alg.conj_su2 hj] at this
  · have : (A k).conj (σ.rep k) = (A k).one := h.2 k hk
    rw [← Alg.conj_conj _ (σ.rep k), this, Alg.conj_one]

/-- A scalar doublet has four real components. -/
theorem real_of_doublet {j : I} (hj : A j = Alg.su2) {σ : GField A ι} (h : IsDoublet j σ) : greal σ = 4 := by
  have hp : σ.Pseudo := by
    have : (Finset.univ.filter fun k => (A k).pseudo (σ.rep k)) = {j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hk
        by_contra hne
        rw [h.2 k hne] at hk
        exact Alg.not_pseudo_one _ hk
      · rintro rfl
        rw [Alg.pseudo_su2 hj, h.1]
        decide
    rw [GField.Pseudo, this]
    exact ⟨0, rfl⟩
  have hr : σ.rest j = 1 := Finset.prod_eq_one fun k hk => by rw [h.2 k (Finset.mem_erase.1 hk).1, Alg.dim_one]
  rw [greal, if_neg fun hc => hc.2 hp, σ.comps_eq j, hr, Alg.dim_su2 hj, h.1]

section Alike

variable [Fintype κ]

theorem gsz_bare (G : κ → GField A ι) : gsz (gcontent fun a => bare (G a)) = gsz (gcontent G) := by
  simp only [gsz, gcontent, Multiset.map_map]
  rfl

theorem handed_bare {G : κ → GField A ι} (h : GHanded (gcontent G)) : GHanded (gcontent fun a => bare (G a)) := by
  obtain ⟨c, h⟩ := h
  have e : ∀ c, classes (gcontent fun a => bare (G a)) c = classes (gcontent G) c := fun c => by
    simp only [classes, gcontent, Multiset.countP_map]
    rfl
  exact ⟨c, by rw [e, e]; exact h⟩

theorem handed_alike {N : ℕ} {F : Fin N → κ → GField A ι} (hal : GAlike F) {o : Fin N} (hh : GHanded (gcontent (F o))) (c : Fin N) :
    GHanded (gcontent (F c)) := by
  have : (fun a => bare (F c a)) = fun a => bare (F o a) := funext fun a => by rw [bare, bare, hal c o a]
  obtain ⟨r, h⟩ := hh
  have e : ∀ (G : κ → GField A ι) r, classes (gcontent G) r = classes (gcontent fun a => bare (G a)) r := fun G r => by
    simp only [classes, gcontent, Multiset.countP_map]
    rfl
  exact ⟨r, by rw [e (F c) r, e (F c) (conjClass r), this, ← e (F o) r, ← e (F o) (conjClass r)]; exact h⟩

theorem gsz_alike {N : ℕ} {F : Fin N → κ → GField A ι} (hal : GAlike F) (c d : Fin N) : gsz (gcontent (F c)) = gsz (gcontent (F d)) := by
  rw [← gsz_bare, ← gsz_bare (F d)]
  exact congrArg (fun G => gsz (gcontent G)) (funext fun a => by rw [bare, bare, hal c d a])

theorem cubic_bare {N : ℕ} (hN : N ≠ 0) {F : Fin N → κ → GField A ι} (hal : GAlike F) (hA : GAnomalyFree (gtogether F)) (o : Fin N) :
    Cubic (gcontent fun a => bare (F o a)) := fun i => by
  have h : ∑ x, (gcopies N (fun a => bare (F o a)) x).cubicAt i = 0 := by
    rw [← hA.cubic i]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [gcopies, gtogether, GField.cubicAt, GField.rest, bare, hal o x.1 x.2]
  rw [sum_gcopies N _ (GField.cubicAt i)] at h
  exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hN)

theorem witten_bare {N : ℕ} (hodd : Odd N) {F : Fin N → κ → GField A ι} (hal : GAlike F) (hA : GAnomalyFree (gtogether F)) (o : Fin N) :
    ∀ i, A i = Alg.su2 → Even ((gcontent fun a => bare (F o a)).map (GField.indexAt i)).sum := fun i hi => by
  have h : ∑ x, (gcopies N (fun a => bare (F o a)) x).indexAt i = ∑ x, (gtogether F x).indexAt i := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [gcopies, gtogether, GField.indexAt, GField.rest, bare, hal o x.1 x.2]
  have := hA.witten i hi
  rw [← h, sum_gcopies N _ (GField.indexAt i)] at this
  rcases Nat.even_mul.1 this with h1 | h1
  · exact absurd h1 (Nat.not_even_iff_odd.2 hodd)
  · exact h1

/-- An odd number of such copies has at least 14 components in each. -/
theorem fourteen_in_each {N : ℕ} (hodd : Odd N) {F : Fin N → κ → GField A ι} (hal : GAlike F) (hA : GAnomalyFree (gtogether F)) (o : Fin N)
    (hh : GHanded (gcontent (F o))) : 14 ≤ gsz (gcontent (F o)) := by
  have hN : N ≠ 0 := by rintro rfl; exact absurd hodd (by decide)
  rw [← gsz_bare]
  exact gfourteen (cubic_bare hN hal hA o) (witten_bare hodd hal hA o) (handed_bare hh)

theorem twelve_in_each {N : ℕ} (hN : N ≠ 0) {F : Fin N → κ → GField A ι} (hal : GAlike F) (hA : GAnomalyFree (gtogether F)) (o : Fin N)
    (hh : GHanded (gcontent (F o))) : 12 ≤ gsz (gcontent (F o)) := by
  rw [← gsz_bare]
  exact gtwelve (cubic_bare hN hal hA o) (handed_bare hh)

/-- A quark that couples to scalar fields with at most three real components needs 18 components in each copy. -/
theorem eighteen_in_each {N : ℕ} (hN : N ≠ 0) {F : Fin N → κ → GField A ι} (hal : GAlike F) (hA : GAnomalyFree (gtogether F)) (o : Fin N)
    (hh : GHanded (gcontent (F o))) {S : Multiset (GField A ι)} (hS : NeededForMasses (gtogether F) S) (h3 : gscalars S ≤ 3) :
    18 ≤ gsz (gcontent (F o)) := by
  obtain ⟨x, y, σ, hσ, hq, -, hc⟩ := hS.some
  rw [← gsz_bare]
  have hle : greal (bare σ) ≤ greal σ := by
    have hsz : (bare σ).comps = σ.comps := rfl
    have hps : (bare σ).Pseudo ↔ σ.Pseudo := Iff.rfl
    unfold greal
    rw [hsz, hps]
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact absurd ⟨⟨by have := ‹GConj σ σ ∧ ¬ σ.Pseudo›.1.1; exact this, fun k => by simp [bare]⟩, ‹GConj σ σ ∧ ¬ σ.Pseudo›.2⟩ h1
    · exact le_rfl
  refine eighteen_of_small (S := {bare σ}) (cubic_bare hN hal hA o) (handed_bare hh)
    ⟨bare (F o x.2), mem_gcontent.2 ⟨x.2, rfl⟩, bare (F o y.2), mem_gcontent.2 ⟨y.2, rfl⟩, bare σ, Multiset.mem_singleton_self _, ?_, ?_⟩ ?_
  · obtain ⟨i, hi⟩ := hq
    refine ⟨i, ?_⟩
    show (A i).conj ((F o x.2).rep i) ≠ (F o x.2).rep i
    rw [hal o x.1 x.2]
    exact hi
  · refine hc.imp (fun h => ⟨fun i => ?_, fun k => by simp [bare]⟩) (fun h => ⟨fun i => ?_, fun k => by simp [bare, GField.conj]⟩)
    · show (A i).couples ((F o x.2).rep i) ((F o y.2).rep i) (σ.rep i)
      rw [hal o x.1 x.2, hal o y.1 y.2]
      exact h.1 i
    · show (A i).couples ((F o x.2).rep i) ((F o y.2).rep i) ((A i).conj (σ.rep i))
      rw [hal o x.1 x.2, hal o y.1 y.2]
      exact h.1 i
  · have h1 := greal_le hσ
    have : gscalars {bare σ} = greal (bare σ) := by simp [gscalars]
    omega

namespace ThreeTwo

variable {i j : I} (h : ThreeTwo A i j)

include h

omit [Fintype κ] in
theorem noMass {X : Type} {F : X → GField A ι} (hm : GNoMass F) : NoMass fun x => asField i j (F x) :=
  ⟨fun a b hab hc => hm.pair a b hab ((h.isConj_iff _ _).1 hc), fun a hc => (h.pseudo_iff _).1 (hm.own a ((h.isConj_iff _ _).1 hc))⟩

/-- Without a factor U(1) the simple factors SU(3) and SU(2) require 18 components in each copy. -/
theorem eighteen_if_no_charges [IsEmpty ι] {N : ℕ} (hodd : Odd N) (h3 : 3 ≤ N) {F : Fin N → κ → GField A ι} (hal : GAlike F)
    (hA : GAnomalyFree (gtogether F)) (hm : GNoMass (gtogether F)) (o : Fin N) (hh : GHanded (gcontent (F o))) : 18 ≤ gsz (gcontent (F o)) := by
  rw [← h.components_eq]
  refine eighteen_without_charges hodd h3 (F := fun c a => asField i j (F c a)) (fun c d a => ?_) (h.anomalyFree hA) (h.noMass hm) o
    (by rw [content_asField]; exact h.handed hh)
  simp only [asField, hal c d a, and_self]

end ThreeTwo

variable [Fintype ι]

/-- **Fifty-four, for every gauge algebra.** Let N copies, at least three, have equal representations of the simple factors, while their charges may
differ. If the anomalies cancel, no mass is allowed and the simple factors distinguish a copy from its conjugate, there are at least 54 kinds of
states. -/
theorem every_algebra_alike {N : ℕ} (h3 : 3 ≤ N) {F : Fin N → κ → GField A ι} (hal : GAlike F) (hA : GAnomalyFree (gtogether F))
    (hm : GNoMass (gtogether F)) (o : Fin N) (hh : GHanded (gcontent (F o))) :
    54 ≤ simpleSize A + Fintype.card ι + N * gsz (gcontent (F o)) := by
  have h12 := twelve_in_each (by omega) hal hA o hh
  have cases := three_cases (cubic_bare (by omega) hal hA o) (handed_bare hh)
  rw [gsz_bare] at cases
  have h11 : simpleSize A = 8 ∧ 27 ≤ gsz (gcontent (F o)) ∨ 11 ≤ simpleSize A := by
    rcases cases with ⟨i, j, h⟩ | h | h
    · exact Or.inr h.size.ge
    · exact Or.inl h
    · exact Or.inr (by omega)
  rcases h11 with ⟨-, h27⟩ | h11
  · have : 3 * 27 ≤ N * gsz (gcontent (F o)) := Nat.mul_le_mul h3 h27
    omega
  rcases Nat.even_or_odd N with he | ho
  · have h4 : 4 ≤ N := by obtain ⟨m, rfl⟩ := he; omega
    have : 4 * 12 ≤ N * gsz (gcontent (F o)) := Nat.mul_le_mul h4 h12
    omega
  · have h14 := fourteen_in_each ho hal hA o hh
    have h42 : 3 * 14 ≤ N * gsz (gcontent (F o)) := Nat.mul_le_mul h3 h14
    rcases cases with ⟨i, j, h⟩ | ⟨-, h27⟩ | h14'
    · by_cases h0 : Fintype.card ι = 0
      · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
        have : 3 * 18 ≤ N * gsz (gcontent (F o)) := Nat.mul_le_mul h3 (h.eighteen_if_no_charges ho h3 hal hA hm o hh)
        omega
      · omega
    · have : 3 * 27 ≤ N * gsz (gcontent (F o)) := Nat.mul_le_mul h3 h27
      omega
    · omega

omit [Fintype ι] in
/-- **Fourteen components are not enough,** whatever the gauge algebra: if three copies have 14 components each and all quarks obtain mass, there are more
than 61 kinds of states. -/
theorem not_fourteen_for_every_algebra {F : Fin 3 → κ → GField A ι} (hal : GAlike F) (hA : GAnomalyFree (gtogether F))
    (hm : GNoMass (gtogether F)) (hh : GHanded (gcontent (F 0))) {S : Multiset (GField A ι)} (hS : NeededForMasses (gtogether F) S)
    (h14 : gsz (gcontent (F 0)) = 14) (small : simpleSize A + gscalars S ≤ 19) (h7 : gscalars S ≤ 7) : False := by
  have h4 : 4 ≤ gscalars S := by
    by_contra h
    have := eighteen_in_each (by decide) hal hA 0 hh hS (by omega)
    omega
  obtain ⟨i, j, p, q, Q, u, d, l, h⟩ := fourteen_shape (cubic_bare (by decide) hal hA 0) (witten_bare (by decide) hal hA 0) (handed_bare hh)
    (by rw [gsz_bare, h14])
  have hij := h.ne
  have hi := h.color
  have hj := h.weak
  have pq0 : p ≠ q := by rcases h.labels with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  -- every field is one of the four types
  have types : ∀ x, OnlyTwo i j (gtogether F x) ∧
      ((asField i j (gtogether F x)).Is p q 1 ∨ (asField i j (gtogether F x)).Is q p 0 ∨ (asField i j (gtogether F x)).Is 0 0 1) := by
    intro x
    have hmem : bare (F 0 x.2) ∈ gcontent fun a => bare (F 0 a) := mem_gcontent.2 ⟨x.2, rfl⟩
    rw [h.eq] at hmem
    have hrep : (gtogether F x).rep = (bare (F 0 x.2)).rep := hal x.1 0 x.2
    have as : ∀ (g : GField A ι) (a b t : ℕ), (A i).pq (g.rep i) = (a, b) → (A j).spin (g.rep j) = t → (gtogether F x).rep = g.rep →
        (asField i j (gtogether F x)).Is a b t := fun g a b t h1 h2 h3 =>
      ⟨by show ((A i).pq ((gtogether F x).rep i)).1 = _; rw [h3, h1], by show ((A i).pq ((gtogether F x).rep i)).2 = _; rw [h3, h1],
        by show (A j).spin ((gtogether F x).rep j) = _; rw [h3, h2]⟩
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
    rcases hmem with hg | hg | hg | hg <;> rw [hg] at hrep
    · exact ⟨fun k h1 h2 => by rw [hrep]; exact h.Q_rest k h1 h2, Or.inl (as Q p q 1 h.Q_color h.Q_weak hrep)⟩
    · exact ⟨fun k h1 h2 => by rw [hrep]; exact h.u_rest k h1,
        Or.inr (Or.inl (as u q p 0 h.u_color (by rw [h.u_rest j (Ne.symm hij), Alg.spin_one]) hrep))⟩
    · exact ⟨fun k h1 h2 => by rw [hrep]; exact h.d_rest k h1,
        Or.inr (Or.inl (as d q p 0 h.d_color (by rw [h.d_rest j (Ne.symm hij), Alg.spin_one]) hrep))⟩
    · exact ⟨fun k h1 h2 => by rw [hrep]; exact h.l_rest k h2,
        Or.inr (Or.inr (as l 0 0 1 (by rw [h.l_rest i hij, Alg.pq_one]) h.l_weak hrep))⟩
  -- the other simple factors are SU(2)
  have hsu2 : ∀ k, k ≠ i → A k = Alg.su2 := by
    intro k hk
    by_cases hkj : k = j
    · rw [hkj]; exact hj
    · refine Alg.su2_of_size ?_
      have three : (A i).size + ((A j).size + (A k).size) ≤ simpleSize A := by
        rw [← Finset.sum_pair (f := fun k => (A k).size) (Ne.symm hkj),
          ← Finset.sum_insert (f := fun k => (A k).size) (by simp [hij, Ne.symm hk])]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have h1 := size_su3 hi
      have h2 := size_su2 hj
      omega
  -- a scalar field that couples to a quark is a doublet
  obtain ⟨x, y, σ, hσ, ⟨k0, hk0⟩, htriv, hc⟩ := hS.some
  have hki : k0 = i := by
    by_contra hne
    exact hk0 (Alg.conj_su2 (hsu2 k0 hne) _)
  subst hki
  have hdoublet : IsDoublet j σ := by
    have key : ∀ τ : GField A ι, τ.rep k0 = (A k0).one → GCouples (gtogether F x) (gtogether F y) τ → IsDoublet j τ := by
      intro τ hτ hcτ
      have h1 : (gtogether F y).rep k0 = (A k0).conj ((gtogether F x).rep k0) := by
        have := hcτ.1 k0
        rw [hτ] at this
        exact Alg.couples_one this
      have e1 : (A k0).pq ((gtogether F y).rep k0) = (((A k0).pq ((gtogether F x).rep k0)).2, ((A k0).pq ((gtogether F x).rep k0)).1) := by
        rw [h1, Alg.pq_conj]
      have hsum : (A j).spin ((gtogether F x).rep j) + (A j).spin ((gtogether F y).rep j) = 1 := by
        obtain ⟨-, tx⟩ := types x
        obtain ⟨-, ty⟩ := types y
        have ex1 := congrArg Prod.fst e1
        have ex2 := congrArg Prod.snd e1
        rcases tx with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases ty with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
          simp only [asField] at a1 a2 a3 b1 b2 b3 ex1 ex2 <;> rw [b1, a2] at ex1 <;> rw [b2, a1] at ex2 <;> rw [a3, b3] <;>
          first
          | rfl
          | exact absurd ex1 pq0
          | exact absurd ex1.symm pq0
          | (exfalso; rcases h.labels with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
          | (exfalso; exact (Alg.complex_su3 hi _).1 hk0 (by rw [a1, a2]))
      obtain ⟨c1, c2, c3⟩ := Alg.couples_su2 hj (hcτ.1 j)
      have c4 : (A j).spin (τ.rep j) ≤ (A j).spin ((gtogether F x).rep j) + (A j).spin ((gtogether F y).rep j) := by
        have : ∀ {a : Alg} (_ : a = Alg.su2) {r s t : a.Rep}, a.couples r s t → a.spin t ≤ a.spin r + a.spin s := by
          intro a ha r s t hc
          subst ha
          exact hc.2.2.2
        exact this hj (hcτ.1 j)
      refine ⟨?_, fun k hk => ?_⟩
      · rcases c1 with ⟨m, hm⟩
        omega
      · by_cases hk' : k = k0
        · rw [hk']; exact hτ
        · have hx := (types x).1 k hk' hk
          have hy := (types y).1 k hk' hk
          have hc := hcτ.1 k
          have hkk := hsu2 k hk'
          have : ∀ {a : Alg} (_ : a = Alg.su2) {r s t : a.Rep}, a.couples r s t → a.spin t ≤ a.spin r + a.spin s := by
            intro a ha r s t hc
            subst ha
            exact hc.2.2.2
          have h0 := this hkk hc
          rw [hx, hy, Alg.spin_one] at h0
          refine Alg.spin_inj hkk ?_
          rw [Alg.spin_one]
          omega
    have h0 := htriv k0 hk0
    rcases hc with hc | hc
    · exact key σ h0 hc
    · exact isDoublet_conj hj (key σ.conj (by show (A k0).conj (σ.rep k0) = _; rw [h0, Alg.conj_one]) hc)
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hσ
  have hR : ∀ τ ∈ R, ¬ IsDoublet j τ := fun τ hτ ht => by
    have h1 := greal_le hτ
    rw [real_of_doublet hj ht] at h1
    rw [gscalars_cons, real_of_doublet hj hdoublet] at h7
    omega
  have hmatch := hS.all k0 j p q σ R hi hj h.labels (fun x hx => ⟨(types x).1, by
    rcases (types x).2 with ht | ht | ht
    · exact Or.inl ht
    · exact Or.inr ht
    · exfalso
      obtain ⟨k, hk⟩ := hx
      by_cases hkk : k = k0
      · subst hkk
        exact (Alg.complex_su3 hi _).1 hk (ht.1.trans ht.2.1.symm)
      · exact hk (Alg.conj_su2 (hsu2 k hkk) _)⟩) rfl hdoublet hR
  -- the case is that of the earlier file
  let F' : Fin 3 → κ → Field ι := fun c a => asField k0 j (F c a)
  have only := fun x => (types x).1
  have hA' : AnomalyFree (together F') := by
    refine ⟨?_, ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k l m => ?_⟩
    · rw [← hA.cubic k0]
      exact Finset.sum_congr rfl fun x _ => OnlyTwo.cubic_eq hij hi hj (only x)
    · have := hA.witten j hj
      rwa [← Finset.sum_congr rfl fun x _ => OnlyTwo.doublets_eq hij hi hj (only x)] at this
    · rw [← hA.mixed k0 k]
      exact Finset.sum_congr rfl fun x _ => by rw [← OnlyTwo.gluon_eq hij hi hj (only x)]; rfl
    · rw [← hA.mixed j k]
      exact Finset.sum_congr rfl fun x _ => by rw [← OnlyTwo.doublets_eq hij hi hj (only x)]; rfl
    · rw [← hA.gravity k]
      exact Finset.sum_congr rfl fun x _ => by rw [← OnlyTwo.size_eq hij hi hj (only x)]; rfl
    · rw [← hA.charges k l m]
      exact Finset.sum_congr rfl fun x _ => by rw [← OnlyTwo.size_eq hij hi hj (only x)]; rfl
  have hm' : NoMass (together F') := by
    refine ⟨fun a b hab hc => hm.pair a b hab (OnlyTwo.gconj hi hj (only a) (only b) hc), fun a hc => ?_⟩
    exact (OnlyTwo.pseudo_iff hi hj (only a)).1 (hm.own a (OnlyTwo.gconj hi hj (only a) (only a) hc))
  have hsize : components (F' 0) = 14 := by
    rw [← h14, components, gsz, gcontent, Multiset.map_map]
    exact Finset.sum_congr rfl fun a _ => OnlyTwo.size_eq hij hi hj (only (0, a))
  have hh' : Handed (content (F' 0)) := by
    obtain ⟨c, hc⟩ := hh
    have hcount : ∀ c : ∀ k, (A k).Rep, (∀ k, k ≠ k0 → k ≠ j → c k = (A k).one) →
        number (content (F' 0)) ((A k0).pq (c k0)).1 ((A k0).pq (c k0)).2 ((A j).spin (c j)) = classes (gcontent (F 0)) c := by
      intro c hcc
      rw [number, classes, content, gcontent, Multiset.countP_map, Multiset.countP_map]
      refine congrArg _ (Multiset.filter_congr fun a _ => ⟨fun ⟨h1, h2, h3⟩ => funext fun k => ?_, fun he => ?_⟩)
      · by_cases hk : k = k0
        · subst hk; exact Alg.pq_inj hi (Prod.ext h1 h2)
        · by_cases hk' : k = j
          · subst hk'; exact Alg.spin_inj hj h3
          · rw [hcc k hk hk']; exact only (0, a) k hk hk'
      · have : (F 0 a).rep = c := he
        exact ⟨by show ((A k0).pq ((F 0 a).rep k0)).1 = _; rw [this], by show ((A k0).pq ((F 0 a).rep k0)).2 = _; rw [this],
          by show (A j).spin ((F 0 a).rep j) = _; rw [this]⟩
    have triv : ∀ k, k ≠ k0 → k ≠ j → c k = (A k).one := by
      -- otherwise neither class occurs
      by_contra hno
      push Not at hno
      obtain ⟨k, h1, h2, h3⟩ := hno
      have zero : ∀ r : ∀ k, (A k).Rep, r k ≠ (A k).one → classes (gcontent (F 0)) r = 0 := fun r hr => by
        rw [classes, Multiset.countP_eq_zero]
        intro f hf he
        obtain ⟨a, rfl⟩ := mem_gcontent.1 hf
        exact hr (by rw [← he]; exact only (0, a) k h1 h2)
      refine hc ?_
      rw [zero c h3, zero (conjClass c) fun h => h3 (by
        have h' : (A k).conj (c k) = (A k).one := h
        rw [← Alg.conj_conj _ (c k), h', Alg.conj_one])]
    refine ⟨((A k0).pq (c k0)).1, ((A k0).pq (c k0)).2, (A j).spin (c j), ?_⟩
    · rw [hcount c triv]
      have h2 := hcount (conjClass c) fun k h1 h2 => by
        show (A k).conj (c k) = _
        rw [triv k h1 h2, Alg.conj_one]
      have e1 : (A k0).pq (conjClass c k0) = (((A k0).pq (c k0)).2, ((A k0).pq (c k0)).1) := Alg.pq_conj _ _
      have e2 : (A j).spin (conjClass c j) = (A j).spin (c j) := by
        show (A j).spin ((A j).conj (c j)) = _
        rw [Alg.conj_su2 hj]
      rw [e1, e2] at h2
      rw [h2]
      exact hc
  have hal' : Alike F' := fun c d a => by
    have := hal c d a
    simp only [F', asField, this, and_self]
  have empty : Matched (together F') σ.y q p := by
    refine matched_of_empty _ (fun x hx => ?_) (fun x hx => ?_)
    · rcases (types x).2 with ht | ht | ht
      · exact pq0 (ht.1.symm.trans hx.1)
      · exact absurd (ht.2.2.symm.trans hx.2.2) (by decide)
      · have h1 := ht.1.symm.trans hx.1
        have h2 := ht.2.1.symm.trans hx.2.1
        exact pq0 (h2.symm.trans h1)
    · rcases (types x).2 with ht | ht | ht
      · exact absurd (ht.2.2.symm.trans hx.2.2) (by decide)
      · exact pq0 (ht.2.1.symm.trans hx.2.1).symm.symm
      · exact absurd (ht.2.2.symm.trans hx.2.2) (by decide)
  rcases h.labels with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact not_fourteen hal' hA' hm' hh' hmatch empty hsize
  · exact not_fourteen hal' hA' hm' hh' empty hmatch hsize

omit [Fintype ι] in
/-- With the simple factors SU(3) and SU(2), copies with 15 components, and scalar fields with four real components that give mass to all quarks: each copy
is a generation as a representation, and there is one scalar doublet. -/
theorem ThreeTwo.fifteen {i j : I} (h : ThreeTwo A i j) {N : ℕ} (hodd : Odd N) {F : Fin N → κ → GField A ι} (hal : GAlike F)
    (hA : GAnomalyFree (gtogether F)) (o : Fin N) (hh : GHanded (gcontent (F o))) (h15 : gsz (gcontent (F o)) = 15)
    {S : Multiset (GField A ι)} (hS : NeededForMasses (gtogether F) S) (h4 : gscalars S = 4) :
    LikeAGeneration (content fun a => asField i j (bare (F o a))) ∧ ∃ σ, S = {σ} ∧ (asField i j σ).Is 0 0 1 := by
  have hal' : Alike fun c a => asField i j (F c a) := fun c d a => by simp only [asField, hal c d a, and_self]
  have hneu : (neutral fun a => asField i j (F o a)) = fun a => asField i j (bare (F o a)) := rfl
  have hb := balanced_neutral hodd (h.anomalyFree hA) hal' o
  rw [hneu] at hb
  have hgen : LikeAGeneration (content fun a => asField i j (bare (F o a))) := by
    refine like_a_generation hb ?_ ?_
    · rw [content_asField]
      exact h.handed (handed_bare hh)
    · rw [← Paper2.components_eq, h.components_eq, gsz_bare, h15]
  refine ⟨hgen, ?_⟩
  obtain ⟨p, q, hpq, Q, u, d, l, e, hM, hQ, hu, hd, hl, he⟩ := hgen
  have pq0 : p ≠ q := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  -- the labels of all fields
  have types : ∀ x, (asField i j (gtogether F x)).Is p q 1 ∨ (asField i j (gtogether F x)).Is q p 0 ∨
      ((asField i j (gtogether F x)).p = 0 ∧ (asField i j (gtogether F x)).q = 0) := by
    intro x
    have hmem : asField i j (bare (F o x.2)) ∈ content fun a => asField i j (bare (F o a)) := mem_content.2 ⟨x.2, rfl⟩
    rw [hM] at hmem
    have e1 : ∀ a b t, (asField i j (gtogether F x)).Is a b t ↔ (asField i j (bare (F o x.2))).Is a b t := fun a b t => by
      simp only [Field.Is, asField, bare, gtogether, hal x.1 o x.2]
    have e2 : (asField i j (gtogether F x)).p = (asField i j (bare (F o x.2))).p ∧ (asField i j (gtogether F x)).q = (asField i j (bare (F o x.2))).q := by
      simp only [asField, bare, gtogether, hal x.1 o x.2, and_self]
    rw [e1, e1, e2.1, e2.2]
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with hg | hg | hg | hg | hg <;> rw [hg]
    exacts [Or.inl hQ, Or.inr (Or.inl hu), Or.inr (Or.inl hd), Or.inr (Or.inr ⟨hl.1, hl.2.1⟩), Or.inr (Or.inr ⟨he.1, he.2.1⟩)]
  obtain ⟨x, y, σ, hσ, ⟨k0, hk0⟩, htriv, hc⟩ := hS.some
  have hki : k0 = i := (h.all k0).resolve_right fun hkj => by
    subst hkj
    exact hk0 (Alg.conj_su2 h.weak _)
  subst hki
  have h0 := htriv k0 hk0
  have odd : ∀ τ : GField A ι, τ.rep k0 = (A k0).one → GCouples (gtogether F x) (gtogether F y) τ → ¬ Even ((A j).spin (τ.rep j)) := by
    intro τ hτ hcτ hev
    have h1 : (gtogether F y).rep k0 = (A k0).conj ((gtogether F x).rep k0) := by
      have := hcτ.1 k0
      rw [hτ] at this
      exact Alg.couples_one this
    have e1 : (A k0).pq ((gtogether F y).rep k0) = (((A k0).pq ((gtogether F x).rep k0)).2, ((A k0).pq ((gtogether F x).rep k0)).1) := by
      rw [h1, Alg.pq_conj]
    have ex1 := congrArg Prod.fst e1
    have ex2 := congrArg Prod.snd e1
    have hx0 := (Alg.complex_su3 h.color _).1 hk0
    obtain ⟨c1, -, -⟩ := Alg.couples_su2 h.weak (hcτ.1 j)
    rcases types x with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2⟩ <;> rcases types y with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2⟩ <;>
      simp only [asField] at a1 a2 b1 b2 ex1 ex2 <;> rw [b1, a2] at ex1 <;> rw [b2, a1] at ex2 <;>
      first
      | exact absurd ex1 pq0
      | exact absurd ex1.symm pq0
      | (rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      | (simp only [asField] at a3 b3
         rw [a3, b3] at c1
         rcases c1 with ⟨m, hm⟩
         rcases hev with ⟨m', hm'⟩
         omega)
  have hne : ¬ Even ((A j).spin (σ.rep j)) := by
    rcases hc with hc | hc
    · exact odd σ h0 hc
    · have := odd σ.conj (by show (A k0).conj (σ.rep k0) = _; rw [h0, Alg.conj_one]) hc
      have e : (A j).spin (σ.conj.rep j) = (A j).spin (σ.rep j) := by
        show (A j).spin ((A j).conj (σ.rep j)) = _
        rw [Alg.conj_su2 h.weak]
      rwa [e] at this
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hσ
  rw [gscalars_cons] at h4
  -- the scalar field is not trivial under SU(2) and has an even dimension, hence at least four real components
  have hreal : greal σ = 2 * σ.comps := by
    rw [greal, if_neg fun hc => hc.2 ((h.pseudo_iff σ).2 hne)]
  have hcomps : σ.comps = (A j).spin (σ.rep j) + 1 := by
    rw [σ.comps_eq k0, h0, Alg.dim_one, one_mul, h.rest_color]
    rfl
  have hs1 : (A j).spin (σ.rep j) = 1 := by
    have : (A j).spin (σ.rep j) ≠ 0 := fun h => hne (by rw [h]; exact ⟨0, rfl⟩)
    omega
  have hR : R = 0 := by
    by_contra hne
    obtain ⟨τ, hτ⟩ := Multiset.exists_mem_of_ne_zero hne
    have h1 := greal_pos τ
    have h2 := greal_le hτ
    omega
  subst hR
  refine ⟨σ, rfl, ?_, ?_, hs1⟩
  · show ((A k0).pq (σ.rep k0)).1 = 0
    rw [h0, Alg.pq_one]
  · show ((A k0).pq (σ.rep k0)).2 = 0
    rw [h0, Alg.pq_one]

/-- **Sixty-one, for every gauge algebra, without equal charges.** Let N copies, at least three, have equal representations of the simple factors, while
their charges may differ. If the anomalies cancel, no mass is allowed, the simple factors distinguish a copy from its conjugate, and scalar fields give
mass to all quarks, there are at least 61 kinds of states. With 61 there are three copies, the simple factors are SU(3) and SU(2), there is one factor
U(1), each copy is a generation as a representation of the simple factors, and there is one scalar doublet. -/
theorem every_algebra_alike_with_masses {N : ℕ} (h3 : 3 ≤ N) {F : Fin N → κ → GField A ι} (hal : GAlike F) (hA : GAnomalyFree (gtogether F))
    (hm : GNoMass (gtogether F)) (o : Fin N) (hh : GHanded (gcontent (F o))) {S : Multiset (GField A ι)} (hS : NeededForMasses (gtogether F) S) :
    61 ≤ simpleSize A + Fintype.card ι + N * gsz (gcontent (F o)) + gscalars S ∧
      (simpleSize A + Fintype.card ι + N * gsz (gcontent (F o)) + gscalars S = 61 → N = 3 ∧ Fintype.card ι = 1 ∧ ∃ i j, ThreeTwo A i j ∧
        LikeAGeneration (content fun a => asField i j (bare (F o a))) ∧ ∃ σ, S = {σ} ∧ (asField i j σ).Is 0 0 1) := by
  have hN : N ≠ 0 := by omega
  have h12 := twelve_in_each hN hal hA o hh
  have cases := three_cases (cubic_bare hN hal hA o) (handed_bare hh)
  rw [gsz_bare] at cases
  have large : gscalars S < 4 → 18 ≤ gsz (gcontent (F o)) := fun h => eighteen_in_each hN hal hA o hh hS (by omega)
  have more : ∀ {n : ℕ}, 61 < n → 61 ≤ n ∧ (n = 61 → N = 3 ∧ Fintype.card ι = 1 ∧ ∃ i j, ThreeTwo A i j ∧
        LikeAGeneration (content fun a => asField i j (bare (F o a))) ∧ ∃ σ, S = {σ} ∧ (asField i j σ).Is 0 0 1) := fun h => ⟨h.le, fun he => by omega⟩
  by_cases h27 : simpleSize A = 8 ∧ 27 ≤ gsz (gcontent (F o))
  · have : 3 * 27 ≤ N * gsz (gcontent (F o)) := Nat.mul_le_mul h3 h27.2
    exact more (by omega)
  have h11 : (∃ i j, ThreeTwo A i j) ∧ simpleSize A = 11 ∨ 14 ≤ simpleSize A := by
    rcases cases with ⟨i, j, h⟩ | h | h
    · exact Or.inl ⟨⟨i, j, h⟩, h.size⟩
    · exact absurd h h27
    · exact Or.inr h
  have h11' : 11 ≤ simpleSize A := by omega
  by_cases h5 : 5 ≤ N
  · have : 5 * 12 ≤ N * gsz (gcontent (F o)) := Nat.mul_le_mul h5 h12
    exact more (by omega)
  by_cases h18 : 18 ≤ gsz (gcontent (F o))
  · have : 3 * 18 ≤ N * gsz (gcontent (F o)) := Nat.mul_le_mul h3 h18
    exact more (by omega)
  have h4 : 4 ≤ gscalars S := by
    by_contra h
    exact h18 (large (by omega))
  by_cases hN4 : N = 4
  · subst hN4
    exact more (by omega)
  obtain rfl : N = 3 := by omega
  have h14 := fourteen_in_each (by decide) hal hA o hh
  -- at least 12 generators
  have hG : 12 ≤ simpleSize A + Fintype.card ι := by
    rcases h11 with ⟨⟨i, j, h⟩, hs⟩ | hs
    · by_contra hlt
      have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by omega)
      exact h18 (h.eighteen_if_no_charges (by decide) le_rfl hal hA hm o hh)
    · omega
  by_cases e14 : gsz (gcontent (F o)) = 14
  · by_contra hcon
    have small : simpleSize A + Fintype.card ι + 3 * gsz (gcontent (F o)) + gscalars S ≤ 61 := by
      by_contra hbig
      exact hcon (more (by omega))
    have hh0 := handed_alike hal hh 0
    have e14' : gsz (gcontent (F 0)) = 14 := by rw [gsz_alike hal 0 o, e14]
    exact not_fourteen_for_every_algebra hal hA hm hh0 hS e14' (by omega) (by omega)
  · by_cases e15 : gsz (gcontent (F o)) = 15
    · refine ⟨by omega, fun he => ?_⟩
      rcases h11 with ⟨⟨i, j, h⟩, hs⟩ | hs
      · obtain ⟨g, hσ⟩ := h.fifteen (by decide) hal hA o hh e15 hS (by omega)
        exact ⟨rfl, by omega, i, j, h, g, hσ⟩
      · omega
    · exact more (by omega)

/-- **The budget.** If records as in Paper 1 show which of at least so many kinds of states are present, the budget is at least 61 ε. -/
theorem every_budget_alike {R : Type} [DecidableEq R] {price : Finset R → ℝ} {C ε : ℝ} (pos : 0 < ε) (md : Paper1.Floor price C ε)
    (none : price ∅ = 0) (B : Finset R) (a1 : price B ≤ C) {K : ℕ} (stands : (Fin K → Bool) → B → Bool) (apart : Function.Injective stands)
    {N : ℕ} (h3 : 3 ≤ N) {F : Fin N → κ → GField A ι} (hal : GAlike F) (hA : GAnomalyFree (gtogether F)) (hm : GNoMass (gtogether F)) (o : Fin N)
    (hh : GHanded (gcontent (F o))) {S : Multiset (GField A ι)} (hS : NeededForMasses (gtogether F) S)
    (hK : simpleSize A + Fintype.card ι + N * gsz (gcontent (F o)) + gscalars S ≤ K) : ε * 61 ≤ C := by
  have h1 := (every_algebra_alike_with_masses h3 hal hA hm o hh hS).1.trans hK
  have h2 := (a_record_for_each_kind pos md none B a1 stands apart).2.1
  have h3 : ε * 61 ≤ ε * K := mul_le_mul_of_nonneg_left (by exact_mod_cast h1) pos.le
  linarith

/-! ## No assumption on copies -/

/-- **Twenty-five.** For any content without anomaly that the simple factors distinguish from its conjugate there are at least 25 kinds of states,
whatever the gauge algebra. With 25 the simple factors are SU(3) and SU(2), there is no factor U(1), and the content is (3,2), two antitriplets and
a doublet, or the conjugate. -/
theorem no_copies {F : κ → GField A ι} (hA : GAnomalyFree F) (hh : GHanded (gcontent F)) :
    25 ≤ simpleSize A + Fintype.card ι + gsz (gcontent F) ∧
      (simpleSize A + Fintype.card ι + gsz (gcontent F) = 25 → Fintype.card ι = 0 ∧ ∃ i j, ThreeTwo A i j ∧
        ∃ p q Q u d l, Fourteen (gcontent F) i j p q Q u d l) := by
  have hsum : ∀ {R : Type} [AddCommMonoid R] (w : GField A ι → R), ((gcontent F).map w).sum = ∑ a, w (F a) := fun w => by
    rw [gcontent, Multiset.map_map]
    rfl
  have hcub : Cubic (gcontent F) := fun i => by rw [hsum]; exact hA.cubic i
  have hwit : ∀ i, A i = Alg.su2 → Even ((gcontent F).map (GField.indexAt i)).sum := fun i hi => by rw [hsum]; exact hA.witten i hi
  have h14 := gfourteen hcub hwit hh
  rcases three_cases hcub hh with ⟨i, j, h⟩ | ⟨h8, h27⟩ | hs
  · have h11 := h.size
    refine ⟨by omega, fun he => ⟨by omega, i, j, h, ?_⟩⟩
    obtain ⟨i', j', p, q, Q, u, d, l, h'⟩ := fourteen_shape hcub hwit hh (by omega)
    have hi' : i' = i := (h.all i').resolve_right fun hj => by
      have h1 := h'.color
      rw [hj, h.weak] at h1
      exact Alg.noConfusion h1
    have hj' : j' = j := (h.all j').resolve_left fun hi => by
      have h1 := h'.weak
      rw [hi, h.color] at h1
      exact Alg.noConfusion h1
    subst hi' hj'
    exact ⟨p, q, Q, u, d, l, h'⟩
  · exact ⟨by omega, fun he => by omega⟩
  · exact ⟨by omega, fun he => by omega⟩

end Alike

end Paper2
