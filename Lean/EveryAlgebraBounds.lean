/-
Every gauge algebra: the bounds of 12 and 15 components.

If a complex representation of a simple factor other than SU(3) distinguishes the content from its conjugate, there are at least 15
components (`fifteen_of_other`). The case of SU(3) is reduced to the contents of SU(3) x SU(2) in the earlier files: the dimension of a
field under all other factors takes the place of its dimension under SU(2).
-/
import EveryAlgebra

set_option autoImplicit false

open scoped Classical

namespace Paper2

namespace Alg

theorem dim_su3 {a : Alg} (h : a = su3) (r : a.Rep) : a.dim r = colorDim (a.pq r).1 (a.pq r).2 := by subst h; rfl

theorem cubic_su3 {a : Alg} (h : a = su3) (r : a.Rep) : a.cubic r = colorCubic (a.pq r).1 (a.pq r).2 := by subst h; rfl

theorem index_su3 {a : Alg} (h : a = su3) (r : a.Rep) : a.index r = colorIndex (a.pq r).1 (a.pq r).2 := by subst h; rfl

theorem pq_inj {a : Alg} (h : a = su3) {r s : a.Rep} (he : a.pq r = a.pq s) : r = s := by subst h; exact he

theorem pq_conj (a : Alg) (r : a.Rep) : a.pq (a.conj r) = ((a.pq r).2, (a.pq r).1) := by cases a <;> rfl

theorem pq_one (a : Alg) : a.pq a.one = (0, 0) := by cases a <;> rfl

theorem complex_su3 {a : Alg} (h : a = su3) (r : a.Rep) : a.conj r ≠ r ↔ (a.pq r).1 ≠ (a.pq r).2 := by
  constructor
  · intro hc he
    refine hc (pq_inj h ?_)
    rw [pq_conj]
    exact Prod.ext he.symm he
  · intro hc he
    have := a.pq_conj r
    rw [he] at this
    exact hc (congrArg Prod.fst this)

theorem index_su2 {a : Alg} (h : a = su2) (r : a.Rep) : a.index r = weakIndex (a.spin r) := by subst h; rfl

theorem dim_su2 {a : Alg} (h : a = su2) (r : a.Rep) : a.dim r = a.spin r + 1 := by subst h; rfl

theorem spin_inj {a : Alg} (h : a = su2) {r s : a.Rep} (he : a.spin r = a.spin s) : r = s := by subst h; exact he

theorem conj_su2 {a : Alg} (h : a = su2) (r : a.Rep) : a.conj r = r := by subst h; rfl

theorem spin_one (a : Alg) : a.spin a.one = 0 := by cases a <;> rfl

theorem dim_two {a : Alg} {r : a.Rep} (h : a.dim r = 2) : a = su2 ∧ a.spin r = 1 := by
  rcases a.dim_cases r with h' | ⟨h1, h2, h3⟩ | h'
  · rw [h', dim_one] at h; omega
  · exact ⟨h1, by omega⟩
  · omega

end Alg

/-- In a product of numbers with the value 2 one factor is 2 and the others are 1. -/
theorem prod_two {I : Type} {s : Finset I} {d : I → ℕ} (h : ∏ j ∈ s, d j = 2) : ∃ j ∈ s, d j = 2 ∧ ∀ k ∈ s, k ≠ j → d k = 1 := by
  obtain ⟨j, hj, h2⟩ : ∃ j ∈ s, d j ≠ 1 := by
    by_contra hno
    push Not at hno
    rw [Finset.prod_eq_one hno] at h
    omega
  have h3 : d j ∣ 2 := by rw [← h]; exact Finset.dvd_prod_of_mem d hj
  have h4 : d j = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).1 h3 with h | h
    · exact absurd h h2
    · exact h
  refine ⟨j, hj, h4, fun k hk hne => ?_⟩
  have h5 : d j * ∏ k ∈ s.erase j, d k = 2 := by rw [Finset.mul_prod_erase _ _ hj, h]
  have h6 : ∏ k ∈ s.erase j, d k = 1 := by rw [h4] at h5; omega
  have h7 : d k ∣ 1 := by rw [← h6]; exact Finset.dvd_prod_of_mem d (Finset.mem_erase.2 ⟨hne, hk⟩)
  exact Nat.dvd_one.1 h7

variable {I ι : Type} [Fintype I] {A : I → Alg}

theorem GField.rest_one {i : I} {f : GField A ι} (h : f.rest i = 1) : ∀ j, j ≠ i → f.rep j = (A j).one := fun j hj => by
  have := (Finset.prod_eq_one_iff_of_one_le' (fun j _ => (A j).one_le_dim (f.rep j))).1 h j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  exact Alg.eq_one_of_dim this

theorem GField.rest_two {i : I} {f : GField A ι} (h : f.rest i = 2) :
    ∃ j, j ≠ i ∧ A j = Alg.su2 ∧ (A j).spin (f.rep j) = 1 ∧ ∀ k, k ≠ i → k ≠ j → f.rep k = (A k).one := by
  obtain ⟨j, hj, h2, h3⟩ := prod_two h
  obtain ⟨h4, h5⟩ := Alg.dim_two h2
  exact ⟨j, (Finset.mem_erase.1 hj).1, h4, h5, fun k hk hkj => Alg.eq_one_of_dim (h3 k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩) hkj)⟩

theorem rest_conj {f g : GField A ι} (h : g.rep = conjClass f.rep) (i : I) : g.rest i = f.rest i := by
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [h]
  exact Alg.dim_conj _ _

theorem comps_conj {f g : GField A ι} (h : g.rep = conjClass f.rep) : g.comps = f.comps := by
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [h]
  exact Alg.dim_conj _ _

theorem cubicAt_conj {f g : GField A ι} (h : g.rep = conjClass f.rep) (i : I) : g.cubicAt i = -f.cubicAt i := by
  rw [GField.cubicAt, GField.cubicAt, rest_conj h, h]
  show (A i).cubic ((A i).conj (f.rep i)) * _ = _
  rw [Alg.cubic_conj]
  ring

/-! ## The shadow of a content for a factor SU(3) -/

/-- A field as seen by the factor `i`: the labels of SU(3), and the dimension under all other factors in place of that under SU(2). -/
noncomputable def shadow (i : I) (f : GField A ι) : Field Empty := ⟨((A i).pq (f.rep i)).1, ((A i).pq (f.rep i)).2, f.rest i - 1, fun e => e.elim⟩

theorem shadow_size {i : I} (h : A i = Alg.su3) (f : GField A ι) : (shadow i f).size = f.comps := by
  rw [f.comps_eq i, Alg.dim_su3 h, Field.size]
  show _ * (f.rest i - 1 + 1) = _
  rw [Nat.sub_add_cancel (f.one_le_rest i)]
  rfl

theorem shadow_cubic {i : I} (h : A i = Alg.su3) (f : GField A ι) : (shadow i f).cubic = f.cubicAt i := by
  rw [GField.cubicAt, Alg.cubic_su3 h, Field.cubic]
  have : (((shadow i f).t : ℤ) + 1) = f.rest i := by
    have := f.one_le_rest i
    show ((f.rest i - 1 : ℕ) : ℤ) + 1 = _
    omega
  rw [this]
  rfl

theorem shadow_sz {i : I} (h : A i = Alg.su3) (M : Multiset (GField A ι)) : sz (M.map (shadow i)) = gsz M := by
  rw [sz, gsz, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun f _ => shadow_size h f)

theorem shadow_cb {i : I} (h : A i = Alg.su3) (M : Multiset (GField A ι)) : cb (M.map (shadow i)) = (M.map (GField.cubicAt i)).sum := by
  rw [cb, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun f _ => shadow_cubic h f)

/-- If every field with a complex representation of SU(3) is trivial under all other factors, the shadow is distinguished from its conjugate. -/
theorem handed_shadow {M : Multiset (GField A ι)} {c : ∀ i, (A i).Rep} {i : I} (hi : A i = Alg.su3)
    (hcomplex : (A i).conj (c i) ≠ c i) (hne : classes M c ≠ classes M (conjClass c)) (hf : ∃ f ∈ M, f.rep = c)
    (hone : ∀ g ∈ M, (A i).conj (g.rep i) ≠ g.rep i → g.rest i = 1) : Handed (M.map (shadow i)) := by
  obtain ⟨f, hfM, hfc⟩ := hf
  have ctriv : ∀ j, j ≠ i → c j = (A j).one := fun j hj => by
    rw [← hfc]
    exact GField.rest_one (hone f hfM (by rw [hfc]; exact hcomplex)) j hj
  -- the number of a class is the number of its shadow
  have count : ∀ d : ∀ i, (A i).Rep, (A i).conj (d i) ≠ d i → (∀ j, j ≠ i → d j = (A j).one) →
      number (M.map (shadow i)) ((A i).pq (d i)).1 ((A i).pq (d i)).2 0 = classes M d := by
    intro d hd htriv
    rw [number, Multiset.countP_map, classes, Multiset.countP_eq_card_filter]
    refine congrArg _ (Multiset.filter_congr fun g hg => ?_)
    constructor
    · rintro ⟨h1, h2, -⟩
      have e : g.rep i = d i := Alg.pq_inj hi (Prod.ext h1 h2)
      have h1 := hone g hg (by rw [e]; exact hd)
      funext j
      by_cases hj : j = i
      · subst hj; exact e
      · rw [GField.rest_one h1 j hj, htriv j hj]
    · intro h
      refine ⟨by show ((A i).pq (g.rep i)).1 = _; rw [h], by show ((A i).pq (g.rep i)).2 = _; rw [h], ?_⟩
      show g.rest i - 1 = 0
      rw [hone g hg (by rw [h]; exact hd)]
  refine ⟨((A i).pq (c i)).1, ((A i).pq (c i)).2, 0, ?_⟩
  rw [count c hcomplex ctriv]
  have h2 := count (conjClass c) (fun h => hcomplex (by
    have : (A i).conj ((A i).conj (c i)) = (A i).conj (c i) := h
    rw [Alg.conj_conj] at this
    exact this.symm)) (fun j hj => by
      show (A j).conj (c j) = _
      rw [ctriv j hj, Alg.conj_one])
  have e : (A i).pq (conjClass c i) = (((A i).pq (c i)).2, ((A i).pq (c i)).1) := Alg.pq_conj _ _
  rw [e] at h2
  rw [h2]
  exact hne

/-- With at most 15 components, some field with a complex representation of SU(3) has a second index. -/
theorem wide_quark {M : Multiset (GField A ι)} (hcub : Cubic M) {c : ∀ i, (A i).Rep} {i : I} (hi : A i = Alg.su3)
    (hcomplex : (A i).conj (c i) ≠ c i) (hne : classes M c ≠ classes M (conjClass c)) (hf : ∃ f ∈ M, f.rep = c) (h15 : gsz M ≤ 15) :
    ∃ Q ∈ M, (A i).conj (Q.rep i) ≠ Q.rep i ∧ 2 ≤ Q.rest i := by
  by_contra hno
  push Not at hno
  have hone : ∀ g ∈ M, (A i).conj (g.rep i) ≠ g.rep i → g.rest i = 1 := fun g hg h => by
    have := hno g hg h
    have := g.one_le_rest i
    omega
  have hh := handed_shadow hi hcomplex hne hf hone
  rcases feels_both_or_twenty_seven _ (M.map (shadow i)) rfl (by rw [shadow_cb hi]; exact hcub i) hh with ⟨f', hf', a, b⟩ | h27
  · obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hf'
    by_cases hpq : (shadow i g).p = (shadow i g).q
    · have h16 := sixteen_of_real _ a b hpq
      rw [shadow_size hi] at h16
      have := gsz_le hg
      omega
    · have := hone g hg ((Alg.complex_su3 hi _).2 hpq)
      exact b (by show g.rest i - 1 = 0; rw [this])
  · rw [shadow_sz hi] at h27
    omega

/-- If SU(3) is the only simple factor, there are at least 27 components. -/
theorem twenty_seven_alone {M : Multiset (GField A ι)} (hcub : Cubic M) {c : ∀ i, (A i).Rep} {i : I} (hi : A i = Alg.su3)
    (hcomplex : (A i).conj (c i) ≠ c i) (hne : classes M c ≠ classes M (conjClass c)) (hf : ∃ f ∈ M, f.rep = c) (alone : ∀ k, k = i) :
    27 ≤ gsz M := by
  have hrest : ∀ g : GField A ι, g.rest i = 1 := fun g => by
    refine Finset.prod_eq_one fun j hj => ?_
    exact absurd (alone j) (Finset.mem_erase.1 hj).1
  rcases feels_both_or_twenty_seven _ (M.map (shadow i)) rfl (by rw [shadow_cb hi]; exact hcub i)
      (handed_shadow hi hcomplex hne hf fun g _ _ => hrest g) with ⟨f', hf', a, b⟩ | h27
  · obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hf'
    exact absurd (by show g.rest i - 1 = 0; rw [hrest]) b
  · rwa [shadow_sz hi] at h27

/-- This field is (3,2), where 2 stands for a doublet of some factor SU(2), or its conjugate. -/
theorem quark_form {M : Multiset (GField A ι)} (hcub : Cubic M) {i : I} (hi : A i = Alg.su3) {Q : GField A ι} {R : Multiset (GField A ι)}
    (hM : M = Q ::ₘ R) (hc : (A i).conj (Q.rep i) ≠ Q.rep i) (h2 : 2 ≤ Q.rest i) (h17 : gsz M ≤ 17) :
    (shadow i Q).Is 1 0 1 ∨ (shadow i Q).Is 0 1 1 := by
  subst hM
  have h := hcub i
  rw [← shadow_cb hi, Multiset.map_cons, cb_cons] at h
  rw [← shadow_sz hi, Multiset.map_cons, sz_cons] at h17
  exact only_quark_doublet _ _ (by show Q.rest i - 1 ≠ 0; omega) ((Alg.complex_su3 hi _).1 hc) h17 h

/-! ## Twelve components -/

/-- **Twelve components, for every gauge algebra.** -/
theorem gtwelve {M : Multiset (GField A ι)} (hcub : Cubic M) (hh : GHanded M) : 12 ≤ gsz M := by
  obtain ⟨c, i, hcomplex, hne, hf⟩ := ghanded_witness hh
  by_contra hlt
  cases hi : A i with
  | su2 => exact hcomplex (Alg.conj_su2 hi _)
  | other S =>
    have := fifteen_of_other hcub hi hcomplex hne hf
    omega
  | su3 =>
    obtain ⟨Q, hQ, hQc, hQ2⟩ := wide_quark hcub hi hcomplex hne hf (by omega)
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hQ
    have hq := quark_form hcub hi rfl hQc hQ2 (by omega)
    have h := hcub i
    rw [← shadow_cb hi, Multiset.map_cons, cb_cons] at h
    rw [← shadow_sz hi, Multiset.map_cons, sz_cons] at hlt
    have h6 : (shadow i Q).size = 6 ∧ ((shadow i Q).cubic = 2 ∨ (shadow i Q).cubic = -2) := by
      rcases hq with hq | hq
      · exact ⟨(size_eq _ hq).1.trans (by decide), Or.inl ((size_eq _ hq).2.1.trans (by decide))⟩
      · exact ⟨(size_eq _ hq).1.trans (by decide), Or.inr ((size_eq _ hq).2.1.trans (by decide))⟩
    have h5 := cubic_five (M := R.map (shadow i)) (by omega)
    rcases h6.2 with h' | h' <;> rw [h'] at h <;> omega

/-! ## Fifteen components for an odd number of copies -/

/-- What an anomaly-free content of an odd number of identical copies satisfies: the conditions on one copy. For the anomaly of Witten only
the factors SU(2) are used. -/
structure GBalanced (M : Multiset (GField A ι)) : Prop where
  cubic : Cubic M
  witten : ∀ i, A i = Alg.su2 → Even (M.map (GField.indexAt i)).sum
  mixed : ∀ i k, (M.map fun f => (f.indexAt i : ℝ) * f.y k).sum = 0
  gravity : ∀ k, (M.map fun f => (f.comps : ℝ) * f.y k).sum = 0

/-- `beside_the_doublet` for both orientations. -/
theorem beside_either {κ : Type} {f : Field κ} {R : Multiset (Field κ)} {p q : ℕ} (hpq : (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1)) (hf : f.Is p q 1)
    (hs : f.size + sz R ≤ 15) (hc : f.cubic + cb R = 0) :
    (∃ g S, R = g ::ₘ S ∧ g.Is q p 1) ∨ (∃ u d S, R = u ::ₘ d ::ₘ S ∧ u.Is q p 0 ∧ d.Is q p 0) := by
  rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases beside_the_doublet f R hf hs hc with ⟨g, S, h, hg, -, -⟩ | ⟨u, d, S, h, hu, hd, -, -⟩
    · exact Or.inl ⟨g, S, h, hg⟩
    · exact Or.inr ⟨u, d, S, h, hu, hd⟩
  · have back : ∀ g : Field κ, g.conj.conj = g := fun g => by simp [Field.conj]
    have back' : ∀ T : Multiset (Field κ), (T.map Field.conj).map Field.conj = T := fun T => by simp [Multiset.map_map, back]
    rcases beside_the_doublet f.conj (R.map Field.conj) (Is_conj hf) (by rw [size_conj, sz_conj]; exact hs)
        (by rw [cubic_conj, cb_conj]; omega) with ⟨g, S, h, hg, -, -⟩ | ⟨u, d, S, h, hu, hd, -, -⟩
    · refine Or.inl ⟨g.conj, S.map Field.conj, ?_, Is_conj hg⟩
      rw [← back' R, h, Multiset.map_cons]
    · refine Or.inr ⟨u.conj, d.conj, S.map Field.conj, ?_, Is_conj hu, Is_conj hd⟩
      rw [← back' R, h, Multiset.map_cons, Multiset.map_cons]

theorem lift_cons {α β : Type} {g : α → β} {R : Multiset α} {b : β} {S : Multiset β} (h : R.map g = b ::ₘ S) :
    ∃ a T, R = a ::ₘ T ∧ g a = b ∧ T.map g = S := by
  obtain ⟨a, ha, h1, h2⟩ := (Multiset.map_eq_cons g R S b).2 h
  exact ⟨a, R.erase a, (Multiset.cons_erase ha).symm, h1, h2⟩

theorem GField.rest_only {f : GField A ι} {i j : I} (hij : i ≠ j) (h : ∀ k, k ≠ i → k ≠ j → f.rep k = (A k).one) :
    f.rest i = (A j).dim (f.rep j) := by
  rw [GField.rest, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩)]
  rw [Finset.prod_eq_one fun k hk => ?_, mul_one]
  have h1 := Finset.mem_erase.1 hk
  rw [h k (Finset.mem_erase.1 h1.2).1 h1.1, Alg.dim_one]

/-- A content of the fields (3,2), two antitriplets and a doublet, or of their conjugates. All further simple factors act trivially on it. -/
structure Fourteen (M : Multiset (GField A ι)) (i j : I) (p q : ℕ) (Q u d l : GField A ι) : Prop where
  ne : i ≠ j
  color : A i = Alg.su3
  weak : A j = Alg.su2
  labels : (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1)
  eq : M = Q ::ₘ u ::ₘ d ::ₘ l ::ₘ 0
  Q_color : (A i).pq (Q.rep i) = (p, q)
  Q_weak : (A j).spin (Q.rep j) = 1
  Q_rest : ∀ k, k ≠ i → k ≠ j → Q.rep k = (A k).one
  u_color : (A i).pq (u.rep i) = (q, p)
  u_rest : ∀ k, k ≠ i → u.rep k = (A k).one
  d_color : (A i).pq (d.rep i) = (q, p)
  d_rest : ∀ k, k ≠ i → d.rep k = (A k).one
  l_weak : (A j).spin (l.rep j) = 1
  l_rest : ∀ k, k ≠ j → l.rep k = (A k).one

/-- **The contents with at most 14 components, for every gauge algebra.** If the cubic anomalies and those of Witten cancel, and the simple factors
distinguish the content from its conjugate, a content with at most 14 components is the one of `Fourteen`. Nothing is assumed of the charges. -/
theorem fourteen_shape {M : Multiset (GField A ι)} (hcub : Cubic M) (hwit : ∀ i, A i = Alg.su2 → Even (M.map (GField.indexAt i)).sum)
    (hh : GHanded M) (hlt : gsz M ≤ 14) : ∃ i j p q Q u d l, Fourteen M i j p q Q u d l := by
  obtain ⟨c, i, hcomplex, hne, hf⟩ := ghanded_witness hh
  cases hi : A i with
  | su2 => exact absurd (Alg.conj_su2 hi _) hcomplex
  | other S =>
    exact absurd (fifteen_of_other hcub hi hcomplex hne hf) (by omega)
  | su3 =>
    obtain ⟨Q, hQ, hQc, hQ2⟩ := wide_quark hcub hi hcomplex hne hf (by omega)
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hQ
    obtain ⟨p, q, hpq, hq⟩ : ∃ p q, ((p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1)) ∧ (shadow i Q).Is p q 1 := by
      rcases quark_form hcub hi rfl hQc hQ2 (by omega) with h | h
      · exact ⟨1, 0, Or.inl ⟨rfl, rfl⟩, h⟩
      · exact ⟨0, 1, Or.inr ⟨rfl, rfl⟩, h⟩
    have dims : colorDim p q = 3 ∧ colorDim q p = 3 ∧ colorIndex p q = 1 ∧ colorIndex q p = 1 := by
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    obtain ⟨v1, v2, v3, v4⟩ := dims
    have hQrest : Q.rest i = 2 := by
      have : Q.rest i - 1 = 1 := hq.2.2
      omega
    have hQ6 : Q.comps = 6 := by
      rw [← shadow_size hi, (size_eq _ hq).1, v1]
    obtain ⟨j, hji, hj, hQj, hQk⟩ := GField.rest_two hQrest
    have hQindex : Q.indexAt j = 3 := by
      have h1 := Q.comps_eq j
      rw [Alg.dim_su2 hj, hQj, hQ6] at h1
      rw [GField.indexAt, Alg.index_su2 hj, hQj, show weakIndex 1 = 1 by decide]
      omega
    have index0 : ∀ (h : GField A ι) (k : I), A k = Alg.su2 → h.rep k = (A k).one → h.indexAt k = 0 := fun h k hk h1 => by
      rw [GField.indexAt, h1, Alg.index_su2 hk, Alg.spin_one, show weakIndex 0 = 0 by decide, zero_mul]
    have hsum := hcub i
    rw [← shadow_cb hi, Multiset.map_cons, cb_cons] at hsum
    have hsz := hlt
    rw [← shadow_sz hi, Multiset.map_cons, sz_cons] at hsz
    -- a rest with at most two components and an odd index for a factor SU(2) is one doublet
    have doublet : ∀ (T : Multiset (GField A ι)) (k : I), A k = Alg.su2 → gsz T ≤ 2 → ¬ Even (T.map (GField.indexAt k)).sum →
        ∃ l, T = l ::ₘ 0 ∧ l.comps = 2 ∧ (A k).spin (l.rep k) = 1 ∧ l.rest k = 1 := by
      intro T k hk h2 hodd
      have : ∃ l ∈ T, l.indexAt k ≠ 0 := by
        by_contra hno
        push Not at hno
        refine hodd ?_
        rw [Multiset.sum_eq_zero fun x hx => by
          obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hx
          exact hno g hg]
        exact ⟨0, rfl⟩
      obtain ⟨l, hl, hl0⟩ := this
      obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem hl
      rw [gsz_cons] at h2
      have h3 := l.comps_eq k
      have h4 := l.one_le_rest k
      have h5 : 2 ≤ (A k).dim (l.rep k) := by
        by_contra hd
        have := (A k).one_le_dim (l.rep k)
        exact hl0 (index0 l k hk (Alg.eq_one_of_dim (by omega)))
      have h6 : (A k).dim (l.rep k) * 1 ≤ l.comps := by rw [h3]; exact Nat.mul_le_mul_left _ h4
      have h7 : 2 * l.rest k ≤ l.comps := by rw [h3]; exact Nat.mul_le_mul_right _ h5
      have hU : U = 0 := gsz_eq_zero (by omega)
      subst hU
      refine ⟨l, rfl, by omega, ?_, by omega⟩
      have := Alg.dim_su2 hk (l.rep k)
      omega
    have hw := hwit j hj
    rw [Multiset.map_cons, Multiset.sum_cons, hQindex] at hw
    rcases beside_either hpq hq (by omega) hsum with ⟨g', S', h', hg'⟩ | ⟨u', d', S', h', hu', hd'⟩
    · -- a second doublet
      obtain ⟨g, T, rfl, rfl, -⟩ := lift_cons h'
      have hgrest : g.rest i = 2 := by
        have : g.rest i - 1 = 1 := hg'.2.2
        have := g.one_le_rest i
        omega
      have hg6 : g.comps = 6 := by rw [← shadow_size hi, (size_eq _ hg').1, v2]
      have hT : gsz T ≤ 2 := by
        rw [gsz_cons, gsz_cons] at hlt
        omega
      obtain ⟨j', hji', hj', hgj, hgk⟩ := GField.rest_two hgrest
      have hgi : g.rep i = (A i).conj (Q.rep i) := Alg.pq_inj hi (by
        rw [Alg.pq_conj]
        exact Prod.ext (hg'.1.trans hq.2.1.symm) (hg'.2.1.trans hq.1.symm))
      by_cases hjj : j' = j
      · -- of the same factor: the two fields are conjugate, and nothing is left that (H) could use
        subst hjj
        have hpair : g.rep = conjClass Q.rep := by
          funext k
          show g.rep k = (A k).conj (Q.rep k)
          by_cases hk : k = i
          · subst hk; exact hgi
          · by_cases hk' : k = j'
            · subst hk'
              rw [Alg.conj_su2 hj]
              exact Alg.spin_inj hj (hgj.trans hQj.symm)
            · rw [hgk k hk hk', hQk k hk hk', Alg.conj_one]
        have := gtwelve (M := T) (fun k => by
          have := hcub k
          rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons] at this
          rw [cubicAt_conj hpair] at this
          linarith) (ghanded_of_pair hpair hh)
        omega
      · -- of two different factors: each needs a further doublet
        have hw' := hwit j' hj'
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons] at hw'
        rw [Multiset.map_cons, Multiset.sum_cons] at hw
        rw [index0 g j hj (hgk j hji (Ne.symm hjj)), zero_add] at hw
        have hgindex : g.indexAt j' = 3 := by
          have h1 := g.comps_eq j'
          rw [Alg.dim_su2 hj', hgj, hg6] at h1
          rw [GField.indexAt, Alg.index_su2 hj', hgj, show weakIndex 1 = 1 by decide]
          omega
        rw [index0 Q j' hj' (hQk j' hji' hjj), zero_add, hgindex] at hw'
        obtain ⟨l, rfl, -, hl1, hl2⟩ := doublet T j hj hT (fun h => by
          rw [Nat.even_add] at hw
          exact absurd (hw.2 h) (by decide))
        obtain ⟨l', hl', -, hl1', -⟩ := doublet _ j' hj' hT (fun h => by
          rw [Nat.even_add] at hw'
          exact absurd (hw'.2 h) (by decide))
        have : l' = l := by
          have := Multiset.mem_singleton.1 (show l' ∈ ({l} : Multiset (GField A ι)) by
            show l' ∈ l ::ₘ 0
            rw [hl']; exact Multiset.mem_cons_self _ _)
          exact this
        subst this
        rw [GField.rest_one hl2 j' hjj, Alg.spin_one] at hl1'
        omega
    · -- two antitriplets and one doublet
      obtain ⟨u, T1, rfl, rfl, h1⟩ := lift_cons h'
      obtain ⟨d, T, rfl, rfl, -⟩ := lift_cons h1
      have one : ∀ g : GField A ι, (shadow i g).Is q p 0 → g.rest i = 1 ∧ g.comps = 3 := fun g hg => by
        have h0 : g.rest i - 1 = 0 := hg.2.2
        have h1 := g.one_le_rest i
        exact ⟨by omega, by rw [← shadow_size hi, (size_eq _ hg).1, v2]⟩
      obtain ⟨u1, u3⟩ := one u hu'
      obtain ⟨d1, d3⟩ := one d hd'
      have hT : gsz T ≤ 2 := by
        rw [gsz_cons, gsz_cons, gsz_cons] at hlt
        omega
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, index0 u j hj (GField.rest_one u1 j hji),
        index0 d j hj (GField.rest_one d1 j hji), zero_add, zero_add] at hw
      obtain ⟨l, rfl, hl2, hl1, hlr⟩ := doublet T j hj hT (fun h => by
        rw [Nat.even_add] at hw
        exact absurd (hw.2 h) (by decide))
      have pair : ∀ g : GField A ι, (shadow i g).Is q p 0 → (A i).pq (g.rep i) = (q, p) := fun g hg => Prod.ext hg.1 hg.2.1
      exact ⟨i, j, p, q, Q, u, d, l, Ne.symm hji, hi, hj, hpq, rfl, Prod.ext hq.1 hq.2.1, hQj, hQk, pair u hu', GField.rest_one u1,
        pair d hd', GField.rest_one d1, hl1, GField.rest_one hlr⟩

/-- At least 14 components, without conditions on the charges. -/
theorem gfourteen {M : Multiset (GField A ι)} (hcub : Cubic M) (hwit : ∀ i, A i = Alg.su2 → Even (M.map (GField.indexAt i)).sum)
    (hh : GHanded M) : 14 ≤ gsz M := by
  by_contra hlt
  obtain ⟨i, j, p, q, Q, u, d, l, h⟩ := fourteen_shape hcub hwit hh (by omega)
  have d3 : colorDim p q = 3 ∧ colorDim q p = 3 := by rcases h.labels with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hQ : Q.comps = 6 := by
    rw [Q.comps_eq i, GField.rest_only h.ne h.Q_rest, Alg.dim_su3 h.color, Alg.dim_su2 h.weak, h.Q_color, h.Q_weak, d3.1]
  have hs : ∀ g : GField A ι, (A i).pq (g.rep i) = (q, p) → 3 ≤ g.comps := fun g hg => by
    rw [g.comps_eq i, Alg.dim_su3 h.color, hg, d3.2]
    have := g.one_le_rest i
    omega
  have hl : 2 ≤ l.comps := by
    rw [l.comps_eq j, Alg.dim_su2 h.weak, h.l_weak]
    have := l.one_le_rest j
    omega
  have := hs u h.u_color
  have := hs d h.d_color
  have e := h.eq
  rw [e, gsz_cons, gsz_cons, gsz_cons, gsz_cons] at hlt
  omega

/-- **Fifteen components, for every gauge algebra.** An odd number of copies, two or more, needs at least 15 components in each copy, if the
anomalies cancel, no mass is allowed, and the simple factors distinguish the content from its conjugate. -/
theorem gfifteen {M : Multiset (GField A ι)} (hb : GBalanced M) (hh : GHanded M) (hm : ∀ f ∈ M, ∀ g ∈ M, ¬ GConj f g) : 15 ≤ gsz M := by
  by_contra hlt
  obtain ⟨i, j, p, q, Q, u, d, l, h⟩ := fourteen_shape hb.cubic hb.witten hh (by omega)
  obtain rfl := h.eq
  have hi := h.color
  have hj := h.weak
  obtain ⟨v1, v2, v3, v4⟩ : colorDim p q = 3 ∧ colorDim q p = 3 ∧ colorIndex p q = 1 ∧ colorIndex q p = 1 := by
    rcases h.labels with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have w1 : weakIndex 1 = 1 := by decide
  have w0 : weakIndex 0 = 0 := by decide
  have one_of : ∀ g : GField A ι, ∀ k, (∀ m, m ≠ k → g.rep m = (A m).one) → g.rest k = 1 := fun g k hg =>
    Finset.prod_eq_one fun m hm => by rw [hg m (Finset.mem_erase.1 hm).1, Alg.dim_one]
  have rQ : Q.rest i = 2 := by rw [GField.rest_only h.ne h.Q_rest, Alg.dim_su2 hj, h.Q_weak]
  have rQ' : Q.rest j = 3 := by
    rw [GField.rest_only (Ne.symm h.ne) fun k h1 h2 => h.Q_rest k h2 h1, Alg.dim_su3 hi, h.Q_color, v1]
  have ru := one_of u i h.u_rest
  have rd := one_of d i h.d_rest
  have rl := one_of l j h.l_rest
  -- the charge of the doublet
  have hy : ∀ k, l.y k = 0 := fun k => by
    have m1 := hb.mixed i k
    have m2 := hb.mixed j k
    have m3 := hb.gravity k
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_zero, Multiset.sum_zero] at m1 m2 m3
    have iQ : Q.indexAt i = 2 := by rw [GField.indexAt, Alg.index_su3 hi, rQ, h.Q_color, v3]
    have iu : u.indexAt i = 1 := by rw [GField.indexAt, Alg.index_su3 hi, ru, h.u_color, v4]
    have id : d.indexAt i = 1 := by rw [GField.indexAt, Alg.index_su3 hi, rd, h.d_color, v4]
    have il : l.indexAt i = 0 := by
      rw [GField.indexAt, Alg.index_su3 hi, h.l_rest i h.ne, Alg.pq_one, show colorIndex 0 0 = 0 by decide, zero_mul]
    have jQ : Q.indexAt j = 3 := by rw [GField.indexAt, Alg.index_su2 hj, rQ', h.Q_weak, w1]
    have ju : u.indexAt j = 0 := by rw [GField.indexAt, Alg.index_su2 hj, h.u_rest j (Ne.symm h.ne), Alg.spin_one, w0, zero_mul]
    have jd : d.indexAt j = 0 := by rw [GField.indexAt, Alg.index_su2 hj, h.d_rest j (Ne.symm h.ne), Alg.spin_one, w0, zero_mul]
    have jl : l.indexAt j = 1 := by rw [GField.indexAt, Alg.index_su2 hj, rl, h.l_weak, w1]
    have cQ : Q.comps = 6 := by rw [Q.comps_eq i, rQ, Alg.dim_su3 hi, h.Q_color, v1]
    have cu : u.comps = 3 := by rw [u.comps_eq i, ru, Alg.dim_su3 hi, h.u_color, v2]
    have cd : d.comps = 3 := by rw [d.comps_eq i, rd, Alg.dim_su3 hi, h.d_color, v2]
    have cl : l.comps = 2 := by rw [l.comps_eq j, rl, Alg.dim_su2 hj, h.l_weak]
    rw [iQ, iu, id, il] at m1
    rw [jQ, ju, jd, jl] at m2
    rw [cQ, cu, cd, cl] at m3
    push_cast at m1 m2 m3
    linarith
  refine hm l (by simp) l (by simp) ⟨?_, fun k => by rw [hy k, neg_zero]⟩
  funext k
  show l.rep k = (A k).conj (l.rep k)
  by_cases hk : k = j
  · subst hk; rw [Alg.conj_su2 hj]
  · rw [h.l_rest k hk, Alg.conj_one]

end Paper2
