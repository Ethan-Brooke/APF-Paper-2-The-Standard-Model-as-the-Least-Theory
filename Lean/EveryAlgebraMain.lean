/-
Every gauge algebra: the main theorems.

* `every_algebra`: at least 57 kinds of states for at least three identical copies, and with 57 the theory is the Standard Model.
* `every_algebra_odd`: 12 + 15 N for an odd number of copies, one copy included.
* `every_price`: with a scalar field that couples to a quark, and for prices g < 3 f and s < 2 f of the three sorts of kinds, the
  Standard Model with one scalar doublet is the only least theory.
* `every_algebra_with_a_scalar` and `every_hot_gas`: the number 61, and the number 106.75 of the degrees of freedom of a hot gas.
* `every_algebra_odd_with_a_scalar`: 16 + 15 N for an odd number of copies, with the charge of the doublet.
* `every_price_without_scalars`: the same comparison for the gauge fields and fermions alone.
* `every_matter`: the forces can change the amount of matter if and only if the simple factors distinguish the content from its conjugate.
* `every_budget` and `every_budget_with_a_scalar`: the statements on a budget, from the assumptions of Papers 1 and 5.

A family of simple factors with a complex representation is SU(3) alone, SU(3) and SU(2), or has at least 14 generators. In the first case there
are at least 27 components. The second case is that of the earlier files, and `asField` translates into it. In the third case the bounds of 12
and 15 components suffice.
-/
import EveryAlgebraScalars

set_option autoImplicit false

open scoped Classical

namespace Paper2

variable {I ι κ : Type} [Fintype I] {A : I → Alg}

/-! ## The gauge algebra of the Standard Model -/

/-- The simple factors are SU(3) and SU(2), and no others. -/
structure ThreeTwo (A : I → Alg) (i j : I) : Prop where
  ne : i ≠ j
  color : A i = Alg.su3
  weak : A j = Alg.su2
  all : ∀ k, k = i ∨ k = j

/-- The number of generators of all simple factors. -/
def simpleSize (A : I → Alg) : ℕ := ∑ k, (A k).size

theorem size_su3 {a : Alg} (h : a = Alg.su3) : a.size = 8 := by subst h; rfl

theorem size_su2 {a : Alg} (h : a = Alg.su2) : a.size = 3 := by subst h; rfl

theorem ThreeTwo.size {i j : I} (h : ThreeTwo A i j) : simpleSize A = 11 := by
  have hu : (Finset.univ : Finset I) = {i, j} := by
    ext k
    simpa using h.all k
  rw [simpleSize, hu, Finset.sum_pair h.ne, size_su3 h.color, size_su2 h.weak]

/-- **Three cases.** If the simple factors distinguish a content without cubic anomaly from its conjugate, they are SU(3) and SU(2), or SU(3)
alone and the content has at least 27 components, or they have at least 14 generators. -/
theorem three_cases {M : Multiset (GField A ι)} (hcub : Cubic M) (hh : GHanded M) :
    (∃ i j, ThreeTwo A i j) ∨ (simpleSize A = 8 ∧ 27 ≤ gsz M) ∨ 14 ≤ simpleSize A := by
  obtain ⟨c, i, hcomplex, hne, hf⟩ := ghanded_witness hh
  have single : ∀ k, (A k).size ≤ simpleSize A := fun k => Finset.single_le_sum (f := fun k => (A k).size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  cases hi : A i with
  | su2 => exact absurd (Alg.conj_su2 hi _) hcomplex
  | other S =>
    right; right
    have h1 := single i
    by_contra hlt
    have h2 := Alg.su3_of_complex hcomplex (by omega)
    rw [hi] at h2
    exact Alg.noConfusion h2
  | su3 =>
    have h8 := size_su3 hi
    by_cases alone : ∀ k, k = i
    · right; left
      refine ⟨?_, twenty_seven_alone hcub hi hcomplex hne hf alone⟩
      have hu : (Finset.univ : Finset I) = {i} := by
        ext k
        simpa using alone k
      rw [simpleSize, hu, Finset.sum_singleton, h8]
    · push Not at alone
      obtain ⟨j, hj⟩ := alone
      have two : (A i).size + (A j).size ≤ simpleSize A := by
        rw [← Finset.sum_pair (f := fun k => (A k).size) (Ne.symm hj)]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      by_cases hj8 : (A j).size < 8
      · have hsu2 := Alg.su2_of_size hj8
        by_cases all : ∀ k, k = i ∨ k = j
        · exact Or.inl ⟨i, j, Ne.symm hj, hi, hsu2, all⟩
        · push Not at all
          obtain ⟨k, hki, hkj⟩ := all
          right; right
          have three : (A i).size + ((A j).size + (A k).size) ≤ simpleSize A := by
            rw [← Finset.sum_pair (f := fun k => (A k).size) (Ne.symm hkj),
              ← Finset.sum_insert (f := fun k => (A k).size) (by simp [Ne.symm hj, Ne.symm hki])]
            exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          have := (A k).three_le_size
          have := size_su2 hsu2
          omega
      · right; right
        omega

/-! ## Translation into the fields of SU(3) x SU(2) -/

/-- A field of SU(3) x SU(2) in the notation of the earlier files. -/
def asField (i j : I) (f : GField A ι) : Field ι := ⟨((A i).pq (f.rep i)).1, ((A i).pq (f.rep i)).2, (A j).spin (f.rep j), f.y⟩

namespace ThreeTwo

variable {i j : I} (h : ThreeTwo A i j)

include h

theorem erase_color : (Finset.univ : Finset I).erase i = {j} := by
  ext k
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
  exact ⟨fun hk => (h.all k).resolve_left hk, fun hk => hk ▸ Ne.symm h.ne⟩

theorem erase_weak : (Finset.univ : Finset I).erase j = {i} := by
  ext k
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
  exact ⟨fun hk => (h.all k).resolve_right hk, fun hk => hk ▸ h.ne⟩

theorem rest_color (f : GField A ι) : f.rest i = (asField i j f).t + 1 := by
  rw [GField.rest, h.erase_color, Finset.prod_singleton, Alg.dim_su2 h.weak]
  rfl

theorem rest_weak (f : GField A ι) : f.rest j = colorDim (asField i j f).p (asField i j f).q := by
  rw [GField.rest, h.erase_weak, Finset.prod_singleton, Alg.dim_su3 h.color]
  rfl

theorem size_eq (f : GField A ι) : (asField i j f).size = f.comps := by
  rw [f.comps_eq i, h.rest_color, Alg.dim_su3 h.color]
  rfl

theorem cubic_eq (f : GField A ι) : (asField i j f).cubic = f.cubicAt i := by
  rw [GField.cubicAt, h.rest_color, Alg.cubic_su3 h.color, Field.cubic]
  push_cast
  rfl

theorem gluon_eq (f : GField A ι) : (asField i j f).gluon = f.indexAt i := by
  rw [GField.indexAt, h.rest_color, Alg.index_su3 h.color]
  rfl

theorem doublets_eq (f : GField A ι) : (asField i j f).doublets = f.indexAt j := by
  rw [GField.indexAt, h.rest_weak, Alg.index_su2 h.weak, mul_comm]
  rfl

omit [Fintype I] in
theorem rep_eq {r r' : ∀ k, (A k).Rep} (h1 : (A i).pq (r i) = (A i).pq (r' i)) (h2 : (A j).spin (r j) = (A j).spin (r' j)) : r = r' := by
  funext k
  rcases h.all k with rfl | rfl
  · exact Alg.pq_inj h.color h1
  · exact Alg.spin_inj h.weak h2

omit [Fintype I] in
theorem spin_conj (r : (A j).Rep) : (A j).spin ((A j).conj r) = (A j).spin r := by rw [Alg.conj_su2 h.weak]

omit [Fintype I] in
theorem conj_eq (f : GField A ι) : asField i j f.conj = (asField i j f).conj := by
  have h1 : (A i).pq ((A i).conj (f.rep i)) = (((A i).pq (f.rep i)).2, ((A i).pq (f.rep i)).1) := Alg.pq_conj _ _
  have h2 := h.spin_conj (f.rep j)
  show Field.mk ((A i).pq ((A i).conj (f.rep i))).1 ((A i).pq ((A i).conj (f.rep i))).2 ((A j).spin ((A j).conj (f.rep j))) (fun k => -f.y k) = _
  rw [h1, h2]
  rfl

omit [Fintype I] in
theorem isConj_iff (f g : GField A ι) : IsConj (asField i j f) (asField i j g) ↔ GConj f g := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h.rep_eq ?_ ?_, h4⟩
    · show _ = (A i).pq ((A i).conj (f.rep i))
      rw [Alg.pq_conj]
      exact Prod.ext h1 h2
    · show _ = (A j).spin ((A j).conj (f.rep j))
      rw [h.spin_conj]
      exact h3
  · rintro ⟨h1, h4⟩
    have e : (A i).pq (g.rep i) = (((A i).pq (f.rep i)).2, ((A i).pq (f.rep i)).1) := by
      rw [h1]
      exact Alg.pq_conj _ _
    refine ⟨congrArg Prod.fst e, congrArg Prod.snd e, ?_, h4⟩
    show (A j).spin (g.rep j) = _
    rw [h1]
    exact h.spin_conj _

theorem number_eq (M : Multiset (GField A ι)) (c : ∀ k, (A k).Rep) :
    number (M.map (asField i j)) ((A i).pq (c i)).1 ((A i).pq (c i)).2 ((A j).spin (c j)) = classes M c := by
  rw [number, Multiset.countP_map, classes, Multiset.countP_eq_card_filter]
  refine congrArg _ (Multiset.filter_congr fun f _ => ⟨fun ⟨h1, h2, h3⟩ => h.rep_eq (Prod.ext h1 h2) h3, fun he => ?_⟩)
  subst he
  exact ⟨rfl, rfl, rfl⟩

theorem handed {M : Multiset (GField A ι)} (hh : GHanded M) : Handed (M.map (asField i j)) := by
  obtain ⟨c, hc⟩ := hh
  refine ⟨((A i).pq (c i)).1, ((A i).pq (c i)).2, (A j).spin (c j), ?_⟩
  rw [h.number_eq]
  have e1 : (A i).pq (conjClass c i) = (((A i).pq (c i)).2, ((A i).pq (c i)).1) := Alg.pq_conj _ _
  have e2 : (A j).spin (conjClass c j) = (A j).spin (c j) := h.spin_conj _
  have := h.number_eq M (conjClass c)
  rw [e1, e2] at this
  rw [this]
  exact hc

theorem pseudo_iff (σ : GField A ι) : σ.Pseudo ↔ ¬ Even (asField i j σ).t := by
  rw [Nat.not_even_iff_odd]
  show _ ↔ Odd ((A j).spin (σ.rep j))
  rw [← Alg.pseudo_su2 h.weak, GField.Pseudo]
  by_cases hj : (A j).pseudo (σ.rep j)
  · have : (Finset.univ.filter fun k => (A k).pseudo (σ.rep k)) = {j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hk => (h.all k).resolve_left fun hki => ?_, fun hk => hk ▸ hj⟩
      subst hki
      exact Alg.not_pseudo_su3 h.color _ hk
    rw [this]
    exact ⟨fun _ => hj, fun _ => ⟨0, rfl⟩⟩
  · have : (Finset.univ.filter fun k => (A k).pseudo (σ.rep k)) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rcases h.all k with rfl | rfl
      · exact Alg.not_pseudo_su3 h.color _
      · exact hj
    rw [this]
    exact ⟨fun h => absurd h (by rw [Finset.card_empty]; decide), fun h => absurd h hj⟩

theorem real_eq (σ : GField A ι) : realComponents (asField i j σ) = greal σ := by
  unfold realComponents greal
  rw [h.isConj_iff, h.size_eq]
  refine if_congr ?_ rfl rfl
  rw [h.pseudo_iff, not_not]

theorem scalars_eq (S : Multiset (GField A ι)) : scalars (S.map (asField i j)) = gscalars S := by
  rw [scalars, gscalars, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun σ _ => h.real_eq σ)

omit [Fintype I] in
theorem couples {f g σ : GField A ι} (hc : GCouples f g σ) : CouplesToScalar (asField i j f) (asField i j g) (asField i j σ) :=
  ⟨Alg.couples_su3 h.color (hc.1 i), (Alg.couples_su2 h.weak (hc.1 j)).1, hc.2⟩

omit [Fintype I] in
theorem quarkMass {M S : Multiset (GField A ι)} (hq : GQuarkMass M S) : QuarkMass (M.map (asField i j)) (S.map (asField i j)) := by
  obtain ⟨f, hf, g, hg, σ, hσ, ⟨k, hk⟩, hc⟩ := hq
  refine ⟨_, Multiset.mem_map_of_mem _ hf, _, Multiset.mem_map_of_mem _ hg, _, Multiset.mem_map_of_mem _ hσ, ?_, ?_⟩
  · have : k = i := (h.all k).resolve_right fun hkj => by
      subst hkj
      exact hk (Alg.conj_su2 h.weak _)
    subst this
    exact (Alg.complex_su3 h.color _).1 hk
  · rcases hc with hc | hc
    · exact Or.inl (h.couples hc)
    · right
      rw [← h.conj_eq]
      exact h.couples hc

end ThreeTwo

/-! ## Theories -/

/-- The fields of one copy, as a multiset. -/
def gcontent [Fintype κ] (F : κ → GField A ι) : Multiset (GField A ι) := Finset.univ.val.map F

/-- `N` identical copies. -/
def gcopies (N : ℕ) (F : κ → GField A ι) : Fin N × κ → GField A ι := fun x => F x.2

/-- No two fields of a copy, and no field with itself, are conjugate. -/
def GOneTurn (F : κ → GField A ι) : Prop := ∀ a b, ¬ GConj (F a) (F b)

/-- The anomalies cancel: for every simple factor the cubic one, for every factor SU(2) that of Witten, and those of the charges with every simple
factor, with gravity and with one another. -/
structure GAnomalyFree {κ : Type} [Fintype κ] (F : κ → GField A ι) : Prop where
  cubic : ∀ i, ∑ a, (F a).cubicAt i = 0
  witten : ∀ i, A i = Alg.su2 → Even (∑ a, (F a).indexAt i)
  mixed : ∀ i k, ∑ a, ((F a).indexAt i : ℝ) * (F a).y k = 0
  gravity : ∀ k, ∑ a, ((F a).comps : ℝ) * (F a).y k = 0
  charges : ∀ k l m, ∑ a, ((F a).comps : ℝ) * ((F a).y k * (F a).y l * (F a).y m) = 0

section Copies

variable [Fintype κ]

omit [Fintype I] in
theorem mem_gcontent {F : κ → GField A ι} {f : GField A ι} : f ∈ gcontent F ↔ ∃ a, F a = f := by simp [gcontent]

omit [Fintype I] in
theorem sum_gcopies {R : Type} [Semiring R] (N : ℕ) (F : κ → GField A ι) (w : GField A ι → R) :
    ∑ x, w (gcopies N F x) = N * ((gcontent F).map w).sum := by
  have h : ((gcontent F).map w).sum = ∑ a, w (F a) := by
    rw [gcontent, Multiset.map_map]
    rfl
  rw [h, Fintype.sum_prod_type]
  simp [gcopies]

theorem cubic_of_gcopies {N : ℕ} (hN : N ≠ 0) {F : κ → GField A ι} (hA : GAnomalyFree (gcopies N F)) : Cubic (gcontent F) := fun i => by
  have := hA.cubic i
  rw [sum_gcopies N F (GField.cubicAt i)] at this
  exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 hN)

theorem balanced_of_gcopies {N : ℕ} (hodd : Odd N) {F : κ → GField A ι} (hA : GAnomalyFree (gcopies N F)) : GBalanced (gcontent F) := by
  have hN : N ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  have real : ∀ w : GField A ι → ℝ, ∑ x, w (gcopies N F x) = 0 → ((gcontent F).map w).sum = 0 := fun w hw => by
    rw [sum_gcopies] at hw
    exact (mul_eq_zero.1 hw).resolve_left (Nat.cast_ne_zero.2 hN)
  refine ⟨cubic_of_gcopies hN hA, fun i hi => ?_, fun i k => real _ (hA.mixed i k), fun k => real _ (hA.gravity k)⟩
  have := hA.witten i hi
  rw [sum_gcopies N F (GField.indexAt i)] at this
  rcases Nat.even_mul.1 this with h1 | h1
  · exact absurd h1 (Nat.not_even_iff_odd.2 hodd)
  · exact h1

/-- An odd number of copies needs 15 components in each. -/
theorem fifteen_in_each {N : ℕ} (hodd : Odd N) {F : κ → GField A ι} (hA : GAnomalyFree (gcopies N F)) (h1 : GOneTurn F)
    (hh : GHanded (gcontent F)) : 15 ≤ gsz (gcontent F) := by
  refine gfifteen (balanced_of_gcopies hodd hA) hh fun f hf g hg => ?_
  obtain ⟨a, rfl⟩ := mem_gcontent.1 hf
  obtain ⟨b, rfl⟩ := mem_gcontent.1 hg
  exact h1 a b

/-- At least three copies have at least 45 components together, and 45 only if there are three copies. -/
theorem forty_five {N : ℕ} (h3 : 3 ≤ N) {F : κ → GField A ι} (hA : GAnomalyFree (gcopies N F)) (h1 : GOneTurn F)
    (hh : GHanded (gcontent F)) : 45 ≤ N * gsz (gcontent F) := by
  rcases Nat.even_or_odd N with he | ho
  · have h4 : 4 ≤ N := by obtain ⟨m, rfl⟩ := he; omega
    have : 4 * 12 ≤ N * gsz (gcontent F) := Nat.mul_le_mul h4 (gtwelve (cubic_of_gcopies (by omega) hA) hh)
    omega
  · exact Nat.mul_le_mul h3 (fifteen_in_each ho hA h1 hh)

omit [Fintype I] in
theorem content_asField (i j : I) (F : κ → GField A ι) : content (fun a => asField i j (F a)) = (gcontent F).map (asField i j) := by
  rw [content, gcontent, Multiset.map_map]
  rfl

namespace ThreeTwo

variable {i j : I} (h : ThreeTwo A i j)

include h

theorem components_eq (F : κ → GField A ι) : components (fun a => asField i j (F a)) = gsz (gcontent F) := by
  rw [Paper2.components_eq, content_asField, sz, gsz, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun f _ => h.size_eq f)

/-- The conditions on the anomalies are those of the earlier files. -/
theorem anomalyFree {X : Type} [Fintype X] {F : X → GField A ι} (hA : GAnomalyFree F) : AnomalyFree fun x => asField i j (F x) where
  color := by
    rw [← hA.cubic i]
    exact Finset.sum_congr rfl fun x _ => h.cubic_eq _
  witten := by
    have := hA.witten j h.weak
    rwa [← Finset.sum_congr rfl fun x _ => h.doublets_eq (F x)] at this
  gluons k := by
    rw [← hA.mixed i k]
    exact Finset.sum_congr rfl fun x _ => by rw [← h.gluon_eq]; rfl
  weak k := by
    rw [← hA.mixed j k]
    exact Finset.sum_congr rfl fun x _ => by rw [← h.doublets_eq]; rfl
  gravity k := by
    rw [← hA.gravity k]
    exact Finset.sum_congr rfl fun x _ => by rw [← h.size_eq]; rfl
  charges k l m := by
    rw [← hA.charges k l m]
    exact Finset.sum_congr rfl fun x _ => by rw [← h.size_eq]; rfl

theorem anomalies {N : ℕ} {F : κ → GField A ι} (hA : GAnomalyFree (gcopies N F)) : AnomalyFree (copies N fun a => asField i j (F a)) :=
  h.anomalyFree hA

omit [Fintype I] [Fintype κ] in
theorem oneTurn {F : κ → GField A ι} (h1 : GOneTurn F) : OneTurn fun a => asField i j (F a) := fun a b hab => h1 a b ((h.isConj_iff _ _).1 hab)

end ThreeTwo

variable [Fintype ι]

/-- **The Standard Model.** Three copies, the simple factors SU(3) and SU(2), one factor U(1), and one generation in each copy. -/
def IsStandardModel (N : ℕ) (F : κ → GField A ι) : Prop :=
  N = 3 ∧ Fintype.card ι = 1 ∧ ∃ i j, ThreeTwo A i j ∧ OneGeneration (content fun a => asField i j (F a))

/-- The Standard Model with one complex scalar doublet. -/
def IsStandardModelWithDoublet (N : ℕ) (F : κ → GField A ι) (S : Multiset (GField A ι)) : Prop :=
  N = 3 ∧ Fintype.card ι = 1 ∧ ∃ i j, ThreeTwo A i j ∧ OneGeneration (content fun a => asField i j (F a)) ∧ ∃ σ, S = {σ} ∧ (asField i j σ).Is 0 0 1

/-- **Fifty-seven, for every gauge algebra.** Let N be any number of identical copies, at least three. If the anomalies cancel, no mass is allowed and
the simple factors distinguish the content from its conjugate, there are at least 57 kinds of states. With 57 the theory is the Standard Model. -/
theorem every_algebra {N : ℕ} (h3 : 3 ≤ N) {F : κ → GField A ι} (hA : GAnomalyFree (gcopies N F)) (h1 : GOneTurn F)
    (hh : GHanded (gcontent F)) :
    57 ≤ simpleSize A + Fintype.card ι + N * gsz (gcontent F) ∧
      (simpleSize A + Fintype.card ι + N * gsz (gcontent F) = 57 → IsStandardModel N F) := by
  have h45 := forty_five h3 hA h1 hh
  rcases three_cases (cubic_of_gcopies (by omega) hA) hh with ⟨i, j, h⟩ | ⟨h8, h27⟩ | h14
  · obtain ⟨a, b⟩ := at_least_three h3 (h.anomalies hA) (h.oneTurn h1) (by rw [content_asField]; exact h.handed hh)
    rw [h.components_eq] at a b
    rw [h.size]
    exact ⟨a, fun he => ⟨(b he).1, (b he).2.1, i, j, h, (b he).2.2⟩⟩
  · have : 3 * 27 ≤ N * gsz (gcontent F) := Nat.mul_le_mul h3 h27
    exact ⟨by omega, fun he => by omega⟩
  · exact ⟨by omega, fun he => by omega⟩

/-- **An odd number of copies, one copy included.** There are at least 12 + 15 N kinds of states. With this number the gauge algebra is that of the
Standard Model and each copy is one generation. -/
theorem every_algebra_odd {N : ℕ} (hodd : Odd N) {F : κ → GField A ι} (hA : GAnomalyFree (gcopies N F)) (h1 : GOneTurn F)
    (hh : GHanded (gcontent F)) :
    12 + 15 * N ≤ simpleSize A + Fintype.card ι + N * gsz (gcontent F) ∧
      (simpleSize A + Fintype.card ι + N * gsz (gcontent F) = 12 + 15 * N →
        Fintype.card ι = 1 ∧ ∃ i j, ThreeTwo A i j ∧ OneGeneration (content fun a => asField i j (F a))) := by
  have hN : 1 ≤ N := by obtain ⟨m, rfl⟩ := hodd; omega
  have h15 : N * 15 ≤ N * gsz (gcontent F) := Nat.mul_le_mul_left N (fifteen_in_each hodd hA h1 hh)
  rcases three_cases (cubic_of_gcopies (by omega) hA) hh with ⟨i, j, h⟩ | ⟨h8, h27⟩ | h14
  · obtain ⟨a, b⟩ := least_kinds hodd (h.anomalies hA) (h.oneTurn h1) (by rw [content_asField]; exact h.handed hh)
    rw [h.components_eq] at a b
    rw [h.size]
    exact ⟨a, fun he => ⟨(b.1 he).1, i, j, h, (b.1 he).2⟩⟩
  · have : N * 27 ≤ N * gsz (gcontent F) := Nat.mul_le_mul_left N h27
    exact ⟨by omega, fun he => by omega⟩
  · exact ⟨by omega, fun he => by omega⟩

/-- **Any prices, for every gauge algebra.** A generator has the price g, a component of a fermion field the price f, and a real component of a scalar
field the price s, with g < 3 f and s < 2 f. For at least three identical copies, and with a scalar field that couples to a quark, the price is at
least 12 g + 45 f + 4 s. With this price the theory is the Standard Model with one scalar doublet. -/
theorem every_price {g f s : ℝ} (hg : 0 < g) (hf : 0 < f) (hs : 0 < s) (hgf : g < 3 * f) (hsf : s < 2 * f)
    {N : ℕ} (h3 : 3 ≤ N) {F : κ → GField A ι} (hA : GAnomalyFree (gcopies N F)) (h1 : GOneTurn F) (hh : GHanded (gcontent F))
    {S : Multiset (GField A ι)} (hq : GQuarkMass (gcontent F) S) :
    12 * g + 45 * f + 4 * s ≤ g * (simpleSize A + Fintype.card ι) + f * (N * gsz (gcontent F)) + s * gscalars S ∧
      (g * (simpleSize A + Fintype.card ι) + f * (N * gsz (gcontent F)) + s * gscalars S = 12 * g + 45 * f + 4 * s →
        IsStandardModelWithDoublet N F S) := by
  have h45 := forty_five h3 hA h1 hh
  have hcub := cubic_of_gcopies (by omega) hA
  have pos : 1 ≤ gscalars S := by
    obtain ⟨-, -, -, -, σ, hσ, -⟩ := hq
    exact (greal_pos σ).trans (greal_le hσ)
  have hι : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  -- a bound from lower bounds of the three numbers
  have bound : ∀ (d m r : ℕ), d ≤ simpleSize A → m ≤ N * gsz (gcontent F) → r ≤ gscalars S →
      g * d + f * m + s * r ≤ g * (simpleSize A + Fintype.card ι) + f * (N * gsz (gcontent F)) + s * gscalars S := fun d m r h1 h2 h3 => by
    have h1' : (d : ℝ) ≤ simpleSize A := by exact_mod_cast h1
    have h2' : (m : ℝ) ≤ N * gsz (gcontent F) := by exact_mod_cast h2
    have h3' : (r : ℝ) ≤ gscalars S := by exact_mod_cast h3
    have := mul_le_mul_of_nonneg_left (show (d : ℝ) ≤ simpleSize A + Fintype.card ι by linarith) hg.le
    have := mul_le_mul_of_nonneg_left h2' hf.le
    have := mul_le_mul_of_nonneg_left h3' hs.le
    linarith
  have strict : 12 * g + 45 * f + 4 * s < g * (simpleSize A + Fintype.card ι) + f * (N * gsz (gcontent F)) + s * gscalars S →
      12 * g + 45 * f + 4 * s ≤ g * (simpleSize A + Fintype.card ι) + f * (N * gsz (gcontent F)) + s * gscalars S ∧
      (g * (simpleSize A + Fintype.card ι) + f * (N * gsz (gcontent F)) + s * gscalars S = 12 * g + 45 * f + 4 * s →
        IsStandardModelWithDoublet N F S) := fun h => ⟨h.le, fun he => absurd he h.ne'⟩
  rcases three_cases hcub hh with ⟨i, j, h⟩ | ⟨h8, h27⟩ | h14
  · obtain ⟨a, b⟩ := least_price hg hf hs hgf hsf h3 (h.anomalies hA) (h.oneTurn h1) (by rw [content_asField]; exact h.handed hh)
      (S := S.map (asField i j)) (by rw [content_asField]; exact h.quarkMass hq)
    rw [h.components_eq, h.scalars_eq] at a b
    rw [h.size]
    push_cast
    refine ⟨a, fun he => ?_⟩
    obtain ⟨c1, c2, c3, τ, c4, c5⟩ := b he
    obtain ⟨σ, rfl, rfl⟩ := Multiset.map_eq_singleton.1 c4
    exact ⟨c1, c2, i, j, h, c3, σ, rfl, c5⟩
  · have := bound 8 81 1 h8.ge (Nat.mul_le_mul h3 h27) pos
    push_cast at this
    exact strict (by linarith)
  · by_cases h4 : 4 ≤ gscalars S
    · have := bound 14 45 4 h14 h45 h4
      push_cast at this
      exact strict (by linarith)
    · have := bound 14 54 1 h14 (Nat.mul_le_mul h3 (eighteen_of_small hcub hh hq (by omega))) pos
      push_cast at this
      exact strict (by linarith)

/-- **Sixty-one, for every gauge algebra.** All prices are equal to 1. -/
theorem every_algebra_with_a_scalar {N : ℕ} (h3 : 3 ≤ N) {F : κ → GField A ι} (hA : GAnomalyFree (gcopies N F)) (h1 : GOneTurn F)
    (hh : GHanded (gcontent F)) {S : Multiset (GField A ι)} (hq : GQuarkMass (gcontent F) S) :
    61 ≤ simpleSize A + Fintype.card ι + N * gsz (gcontent F) + gscalars S ∧
      (simpleSize A + Fintype.card ι + N * gsz (gcontent F) + gscalars S = 61 → IsStandardModelWithDoublet N F S) := by
  obtain ⟨a, b⟩ := every_price (g := 1) (f := 1) (s := 1) one_pos one_pos one_pos (by norm_num) (by norm_num) h3 hA h1 hh hq
  have e : (1 : ℝ) * (simpleSize A + Fintype.card ι) + 1 * (N * gsz (gcontent F)) + 1 * gscalars S
      = ((simpleSize A + Fintype.card ι + N * gsz (gcontent F) + gscalars S : ℕ) : ℝ) := by push_cast; ring
  rw [e] at a b
  refine ⟨?_, fun h => b (by rw [h]; norm_num)⟩
  have : ((61 : ℕ) : ℝ) ≤ ((simpleSize A + Fintype.card ι + N * gsz (gcontent F) + gscalars S : ℕ) : ℝ) := by
    refine le_trans (le_of_eq ?_) a
    norm_num
  exact_mod_cast this

/-- **A hot gas, for every gauge algebra.** A gauge field counts 2, a component of a fermion field 2 * 7/8, and a real scalar component 1. For at least
three identical copies the least number of degrees of freedom is 106.75, and only the Standard Model with one scalar doublet has it. -/
theorem every_hot_gas {N : ℕ} (h3 : 3 ≤ N) {F : κ → GField A ι} (hA : GAnomalyFree (gcopies N F)) (h1 : GOneTurn F)
    (hh : GHanded (gcontent F)) {S : Multiset (GField A ι)} (hq : GQuarkMass (gcontent F) S) :
    106.75 ≤ 2 * ((simpleSize A : ℝ) + Fintype.card ι) + 7 / 8 * 2 * (N * gsz (gcontent F)) + gscalars S ∧
      (2 * ((simpleSize A : ℝ) + Fintype.card ι) + 7 / 8 * 2 * (N * gsz (gcontent F)) + gscalars S = 106.75 → IsStandardModelWithDoublet N F S) := by
  obtain ⟨a, b⟩ := every_price (g := 2) (f := 7 / 8 * 2) (s := 1) (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num) h3 hA h1 hh hq
  rw [one_mul] at a b
  exact ⟨by refine le_trans (le_of_eq ?_) a; norm_num, fun h => b (by rw [h]; norm_num)⟩

/-- **An odd number of copies with a scalar field.** For three or more there are at least 16 + 15 N kinds of states. With this number the theory is the
Standard Model with N generations and one scalar doublet, whose charge is 3 or -3 times that of the quark doublet. -/
theorem every_algebra_odd_with_a_scalar {N : ℕ} (hodd : Odd N) (h3 : 3 ≤ N) {F : κ → GField A ι} (hA : GAnomalyFree (gcopies N F)) (h1 : GOneTurn F)
    (hh : GHanded (gcontent F)) {S : Multiset (GField A ι)} (hq : GQuarkMass (gcontent F) S) :
    16 + 15 * N ≤ simpleSize A + Fintype.card ι + N * gsz (gcontent F) + gscalars S ∧
      (simpleSize A + Fintype.card ι + N * gsz (gcontent F) + gscalars S = 16 + 15 * N → Fintype.card ι = 1 ∧ ∃ i j, ThreeTwo A i j ∧
        OneGeneration (content fun a => asField i j (F a)) ∧ ∃ σ, S = {σ} ∧ (asField i j σ).Is 0 0 1 ∧
          ∃ a, ((asField i j (F a)).Is 1 0 1 ∨ (asField i j (F a)).Is 0 1 1) ∧ ((∀ k, σ.y k = 3 * (F a).y k) ∨ ∀ k, σ.y k = -3 * (F a).y k)) := by
  have hcub := cubic_of_gcopies (by omega) hA
  have h15 : N * 15 ≤ N * gsz (gcontent F) := Nat.mul_le_mul_left N (fifteen_in_each hodd hA h1 hh)
  have pos : 1 ≤ gscalars S := by
    obtain ⟨-, -, -, -, σ, hσ, -⟩ := hq
    exact (greal_pos σ).trans (greal_le hσ)
  rcases three_cases hcub hh with ⟨i, j, h⟩ | ⟨h8, h27⟩ | h14
  · obtain ⟨a, b⟩ := least_kinds_with_quark_masses hodd h3 (h.anomalies hA) (h.oneTurn h1) (by rw [content_asField]; exact h.handed hh)
      (S := S.map (asField i j)) (by rw [content_asField]; exact h.quarkMass hq)
    rw [h.components_eq, h.scalars_eq] at a b
    rw [h.size]
    refine ⟨a, fun he => ?_⟩
    obtain ⟨c1, c2, τ, c3, c4, Q, hQ, c5, c6⟩ := b he
    obtain ⟨σ, rfl, rfl⟩ := Multiset.map_eq_singleton.1 c3
    obtain ⟨a, rfl⟩ := mem_content.1 hQ
    exact ⟨c1, i, j, h, c2, σ, rfl, c4, a, c5, c6⟩
  · have : N * 27 ≤ N * gsz (gcontent F) := Nat.mul_le_mul_left N h27
    exact ⟨by omega, fun he => by omega⟩
  · by_cases h4 : 4 ≤ gscalars S
    · exact ⟨by omega, fun he => by omega⟩
    · have : N * 18 ≤ N * gsz (gcontent F) := Nat.mul_le_mul_left N (eighteen_of_small hcub hh hq (by omega))
      exact ⟨by omega, fun he => by omega⟩

/-- **Prices without scalar fields.** With g < 3 f the price of the gauge fields and the fermions is at least 12 g + 45 f, and only the Standard Model has
this price. For the hot gas this is 102.75. -/
theorem every_price_without_scalars {g f : ℝ} (hg : 0 < g) (hf : 0 < f) (hgf : g < 3 * f) {N : ℕ} (h3 : 3 ≤ N) {F : κ → GField A ι}
    (hA : GAnomalyFree (gcopies N F)) (h1 : GOneTurn F) (hh : GHanded (gcontent F)) :
    12 * g + 45 * f ≤ g * (simpleSize A + Fintype.card ι) + f * (N * gsz (gcontent F)) ∧
      (g * (simpleSize A + Fintype.card ι) + f * (N * gsz (gcontent F)) = 12 * g + 45 * f → IsStandardModel N F) := by
  have h45 := forty_five h3 hA h1 hh
  have bound : ∀ (d m : ℕ), d ≤ simpleSize A + Fintype.card ι → m ≤ N * gsz (gcontent F) →
      g * d + f * m ≤ g * (simpleSize A + Fintype.card ι) + f * (N * gsz (gcontent F)) := fun d m h1 h2 => by
    have h1' : (d : ℝ) ≤ simpleSize A + Fintype.card ι := by exact_mod_cast h1
    have h2' : (m : ℝ) ≤ N * gsz (gcontent F) := by exact_mod_cast h2
    have := mul_le_mul_of_nonneg_left h1' hg.le
    have := mul_le_mul_of_nonneg_left h2' hf.le
    linarith
  have strict : 12 * g + 45 * f < g * (simpleSize A + Fintype.card ι) + f * (N * gsz (gcontent F)) →
      12 * g + 45 * f ≤ g * (simpleSize A + Fintype.card ι) + f * (N * gsz (gcontent F)) ∧
      (g * (simpleSize A + Fintype.card ι) + f * (N * gsz (gcontent F)) = 12 * g + 45 * f → IsStandardModel N F) :=
    fun h => ⟨h.le, fun he => absurd he h.ne'⟩
  by_cases h12 : 12 ≤ simpleSize A + Fintype.card ι
  · refine ⟨by have := bound 12 45 h12 h45; push_cast at this; linarith, fun he => (every_algebra h3 hA h1 hh).2 ?_⟩
    have e1 : simpleSize A + Fintype.card ι = 12 := by
      by_contra hne
      have := bound 13 45 (by omega) h45
      push_cast at this
      linarith
    have e2 : N * gsz (gcontent F) = 45 := by
      by_contra hne
      have := bound 12 46 h12 (by omega)
      push_cast at this
      linarith
    omega
  · rcases three_cases (cubic_of_gcopies (by omega) hA) hh with ⟨i, j, h⟩ | ⟨h8, h27⟩ | h14
    · have hs := h.size
      have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by omega)
      have h48 : 48 ≤ N * gsz (gcontent F) := by
        rcases Nat.even_or_odd N with he | ho
        · have h4 : 4 ≤ N := by obtain ⟨m, rfl⟩ := he; omega
          exact Nat.mul_le_mul h4 (gtwelve (cubic_of_gcopies (by omega) hA) hh)
        · have h18 := one_generation_without_charges ho (h.anomalies hA) (h.oneTurn h1) (by rw [content_asField]; exact h.handed hh)
          rw [h.components_eq] at h18
          have : 3 * 18 ≤ N * gsz (gcontent F) := Nat.mul_le_mul h3 h18
          omega
      have := bound 11 48 (by omega) h48
      push_cast at this
      exact strict (by linarith)
    · have := bound 8 81 (by omega) (Nat.mul_le_mul h3 h27)
      push_cast at this
      exact strict (by linarith)
    · omega

end Copies

/-! ## Matter -/

/-- A matter number: opposite for conjugate representations of the simple factors. -/
def GMatterNumber (X : (∀ i, (A i).Rep) → ℤ) : Prop := ∀ c, X (conjClass c) = -X c

/-- The change of `X` in a configuration of the factor `i` with winding number 1. -/
noncomputable def byFactor (X : (∀ i, (A i).Rep) → ℤ) (i : I) (M : Multiset (GField A ι)) : ℤ := (M.map fun f => X f.rep * f.indexAt i).sum

/-- **The forces can change the amount of matter:** some matter number is changed by some simple factor. -/
def GMatterChanges (M : Multiset (GField A ι)) : Prop := ∃ X, GMatterNumber X ∧ ∃ i, byFactor X i M ≠ 0

theorem indexAt_conj {f g : GField A ι} (h : g.rep = conjClass f.rep) (i : I) : g.indexAt i = f.indexAt i := by
  rw [GField.indexAt, GField.indexAt, rest_conj h, h]
  show (A i).index ((A i).conj (f.rep i)) * _ = _
  rw [Alg.index_conj]

/-- **Matter and handedness, for every gauge algebra.** The simple factors distinguish the content from its conjugate if and only if some matter number
is changed by one of them. -/
theorem every_matter (M : Multiset (GField A ι)) : GHanded M ↔ GMatterChanges M := by
  constructor
  · intro hh
    obtain ⟨c, i, hcomplex, hne, -⟩ := ghanded_witness hh
    have hcc : c ≠ conjClass c := fun h => hcomplex (congrFun h i).symm
    refine ⟨fun r => (if r = c then 1 else 0) - (if r = conjClass c then 1 else 0), fun r => ?_, i, ?_⟩
    · have e1 : (if conjClass r = c then (1 : ℤ) else 0) = if r = conjClass c then 1 else 0 :=
        if_congr ⟨fun h => by rw [← h, conjClass_conjClass], fun h => by rw [h, conjClass_conjClass]⟩ rfl rfl
      have e2 : (if conjClass r = conjClass c then (1 : ℤ) else 0) = if r = c then 1 else 0 :=
        if_congr ⟨fun h => by rw [← conjClass_conjClass r, h, conjClass_conjClass], fun h => by rw [h]⟩ rfl rfl
      show (if conjClass r = c then (1 : ℤ) else 0) - (if conjClass r = conjClass c then 1 else 0) = -((if r = c then 1 else 0) - (if r = conjClass c then 1 else 0))
      rw [e1, e2]
      ring
    · let w : GField A ι := ⟨c, fun _ => 0⟩
      have key : ∀ S : Multiset (GField A ι), byFactor (fun r => (if r = c then 1 else 0) - (if r = conjClass c then 1 else 0)) i S =
          ((classes S c : ℤ) - classes S (conjClass c)) * w.indexAt i := by
        intro S
        induction S using Multiset.induction_on with
        | empty => simp [byFactor, classes]
        | cons f S ih =>
          have hs : byFactor (fun r => (if r = c then 1 else 0) - (if r = conjClass c then 1 else 0)) i (f ::ₘ S) =
              ((if f.rep = c then (1 : ℤ) else 0) - (if f.rep = conjClass c then 1 else 0)) * f.indexAt i +
                byFactor (fun r => (if r = c then 1 else 0) - (if r = conjClass c then 1 else 0)) i S := by
            simp [byFactor]
          rw [hs, ih, classes_cons, classes_cons]
          by_cases a : f.rep = c
          · have b : ¬ f.rep = conjClass c := fun h => hcc (a.symm.trans h)
            have ga : f.indexAt i = w.indexAt i := by
              rw [GField.indexAt, GField.indexAt, GField.rest, GField.rest, a]
            rw [if_pos a, if_neg b, if_pos a, if_neg b, ga]
            push_cast
            ring
          · by_cases b : f.rep = conjClass c
            · have gb : f.indexAt i = w.indexAt i := indexAt_conj (f := w) b i
              rw [if_neg a, if_pos b, if_neg a, if_pos b, gb]
              push_cast
              ring
            · rw [if_neg a, if_neg b, if_neg a, if_neg b]
              push_cast
              ring
      rw [key]
      refine mul_ne_zero (sub_ne_zero.2 fun h => hne (by exact_mod_cast h)) ?_
      have h1 : 0 < (A i).index (c i) := Alg.index_pos fun h => hcomplex (by rw [h]; exact Alg.conj_one _)
      have h2 : 0 < w.rest i := w.one_le_rest i
      have : 0 < w.indexAt i := Nat.mul_pos h1 h2
      exact_mod_cast this.ne'
  · rintro ⟨X, hX, i, h⟩
    by_contra hh
    refine h ?_
    -- the classes occur as often as their conjugates
    have hc : ∀ c, classes M c = classes M (conjClass c) := fun c => by
      by_contra hne
      exact hh ⟨c, hne⟩
    have inv : (M.map GField.rep).map conjClass = M.map GField.rep := by
      refine Multiset.ext.2 fun c => ?_
      have cnt : ∀ c, (M.map GField.rep).count c = classes M c := fun c => by
        rw [Multiset.count_map, classes, Multiset.countP_eq_card_filter]
        exact congrArg _ (Multiset.filter_congr fun f _ => eq_comm)
      have h2 : ((M.map GField.rep).map conjClass).count (conjClass (conjClass c)) = (M.map GField.rep).count (conjClass c) :=
        Multiset.count_map_eq_count' conjClass _ (fun a b hab => by
          have := congrArg conjClass hab
          rwa [conjClass_conjClass, conjClass_conjClass] at this) _
      rw [conjClass_conjClass] at h2
      rw [h2, cnt, cnt, ← hc]
    let φ : (∀ i, (A i).Rep) → ℤ := fun c => X c * (GField.indexAt i (⟨c, fun _ => 0⟩ : GField A ι))
    have hφ : ∀ c, φ (conjClass c) = -φ c := fun c => by
      show X (conjClass c) * _ = -(X c * _)
      rw [hX, indexAt_conj (f := (⟨c, fun _ => 0⟩ : GField A ι)) (g := ⟨conjClass c, fun _ => 0⟩) rfl i]
      ring
    have h1 : byFactor X i M = ((M.map GField.rep).map φ).sum := by
      rw [byFactor, Multiset.map_map]
      rfl
    have h2 : ((M.map GField.rep).map φ).sum = -((M.map GField.rep).map φ).sum := by
      conv_lhs => rw [← inv, Multiset.map_map]
      rw [← Multiset.sum_map_neg]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun c _ => hφ c)
    rw [h1]
    omega

/-! ## From Papers 1 and 5 -/

/-- **What Paper 2 starts from, for every gauge algebra.** The same as `StartingPoint`, with the simple factors left open. -/
structure EveryStartingPoint {R : Type} [DecidableEq R] (price : Finset R → ℝ) (C ε : ℝ) [Fintype ι] [Fintype κ] (N K : ℕ)
    (F : κ → GField A ι) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (G : Set (V →ₗ[ℝ] V))
    (J : V →ₗ[ℝ] V) : Prop where
  /-- Paper 1: a record costs something -/
  positive : 0 < ε
  /-- Paper 1: nothing costs nothing -/
  nothing : price ∅ = 0
  /-- Paper 1: each further record costs at least `ε` -/
  floor : Paper1.Floor price C ε
  /-- Paper 1: records on the budget distinguish which kinds are present -/
  distinguished : ∃ B : Finset R, price B ≤ C ∧ ∃ stands : (Fin K → Bool) → B → Bool, Function.Injective stands
  /-- the generators and the components of the fields are among the kinds -/
  kinds : simpleSize A + Fintype.card ι + N * gsz (gcontent F) ≤ K
  /-- Paper 5: the forces are reversible operations of a finite system with the quarter turn `J` -/
  forces : Forces G J
  /-- the fields considered have no mass that the forces allow -/
  protected_fields : ∀ B : (Fin N → V) →ₗ[ℝ] (Fin N → V) →ₗ[ℝ] ℝ, MassOfCopies G J B → B = 0
  /-- conjugate fields have an invariant pairing -/
  pairing : ∀ a b, GConj (F a) (F b) → ∃ m, Mass G J m ∧ m ≠ 0
  /-- the theory of fields: the anomalies cancel -/
  anomalies : GAnomalyFree (gcopies N F)

section Budget

variable {R : Type} [DecidableEq R] {price : Finset R → ℝ} {C ε : ℝ} [Fintype ι] [Fintype κ] {N K : ℕ} {F : κ → GField A ι}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : Set (V →ₗ[ℝ] V)} {J : V →ₗ[ℝ] V}

theorem EveryStartingPoint.one_turn (s : EveryStartingPoint price C ε N K F G J) (h2 : 2 ≤ N) : GOneTurn F := by
  intro a b hab
  obtain ⟨m, hm, h0⟩ := s.pairing a b hab
  exact h0 (no_mass_of_the_turn s.forces (copies_are_a_system_of_paper_5 s.forces h2 s.protected_fields).asked hm)

theorem EveryStartingPoint.budget (s : EveryStartingPoint price C ε N K F G J) : ε * K ≤ C := by
  obtain ⟨B, hB, stands, apart⟩ := s.distinguished
  exact (a_record_for_each_kind s.positive s.floor s.nothing B hB stands apart).2.1.trans hB

/-- **From Papers 1 and 5, for every gauge algebra.** With at least three copies, forces that can change the amount of matter need a budget of 57 ε.
With less than 58 ε the theory is the Standard Model and has no further kinds. -/
theorem every_budget (s : EveryStartingPoint price C ε N K F G J) (h3 : 3 ≤ N) (change : GMatterChanges (gcontent F)) :
    ε * 57 ≤ C ∧ (C < ε * 58 → IsStandardModel N F ∧ K = 57) := by
  obtain ⟨a, b⟩ := every_algebra h3 s.anomalies (s.one_turn (by omega)) ((every_matter _).2 change)
  have hk := s.kinds
  have lower : ε * 57 ≤ ε * K := mul_le_mul_of_nonneg_left (by exact_mod_cast a.trans hk) s.positive.le
  refine ⟨lower.trans s.budget, fun hlt => ?_⟩
  have hK : K < 58 := by
    have : ε * K < ε * 58 := s.budget.trans_lt hlt
    exact_mod_cast lt_of_mul_lt_mul_left this s.positive.le
  exact ⟨b (by omega), by omega⟩

/-- **Below this budget the amount of matter cannot change,** whatever the gauge algebra. -/
theorem every_budget_below (s : EveryStartingPoint price C ε N K F G J) (h3 : 3 ≤ N) (small : C < ε * 57) :
    ∀ X, GMatterNumber X → ∀ i, byFactor X i (gcontent F) = 0 := by
  intro X hX i
  by_contra h
  exact absurd (every_budget s h3 ⟨X, hX, i, h⟩).1 (not_le.2 small)

/-- The same with a scalar field that couples to a quark: 61 ε. -/
theorem every_budget_with_a_scalar (s : EveryStartingPoint price C ε N K F G J) (h3 : 3 ≤ N) (change : GMatterChanges (gcontent F))
    {S : Multiset (GField A ι)} (hK : simpleSize A + Fintype.card ι + N * gsz (gcontent F) + gscalars S ≤ K) (mass : GQuarkMass (gcontent F) S) :
    ε * 61 ≤ C ∧ (C < ε * 62 → IsStandardModelWithDoublet N F S ∧ K = 61) := by
  obtain ⟨a, b⟩ := every_algebra_with_a_scalar h3 s.anomalies (s.one_turn (by omega)) ((every_matter _).2 change) mass
  have lower : ε * 61 ≤ ε * K := mul_le_mul_of_nonneg_left (by exact_mod_cast a.trans hK) s.positive.le
  refine ⟨lower.trans s.budget, fun hlt => ?_⟩
  have hK' : K < 62 := by
    have : ε * K < ε * 62 := s.budget.trans_lt hlt
    exact_mod_cast lt_of_mul_lt_mul_left this s.positive.le
  exact ⟨b (by omega), by omega⟩

end Budget

end Paper2
