/-
Three additions.

* Theorem S9, the case of equality. Without a factor U(1) the content with 18 components is unique up to conjugation: a
  triplet of SU(3) that is a triplet of SU(2), and three antitriplets.
* A finite budget. If each generator and each component of a fermion field takes a record of its own, and every record
  costs at least ε, the features need a budget of (12 + 15 N) ε, and below (13 + 15 N) ε only the Standard Model has
  them. The prices of the records need not be equal and need not add.
* Mass terms of the fields without color. If only the colored fields are protected, 14 components are enough.
-/
import OnlyTheStandardModel

set_option autoImplicit false

namespace Paper2

variable {ι : Type}

/-! ## Eighteen components -/

/-- As `small_cases`, for fields with at most 18 components. -/
theorem small_cases_eighteen (P : ℕ → ℕ → ℕ → Prop)
    (H : ∀ (p q : Fin 5) (t : Fin 18), colorDim p q * (t + 1) ≤ 18 → P p q t)
    (f : Field ι) (h : f.size ≤ 18) : P f.p f.q f.t := by
  have h1 := one_le_colorDim f.p f.q
  have h2 : colorDim f.p f.q ≤ f.size := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h3 := le_colorDim f.p f.q
  have h4 : f.t + 1 ≤ f.size := Nat.le_mul_of_pos_left _ h1
  have h5 : f.p + f.q < 5 := by
    by_contra hc
    rw [not_lt] at hc
    have : 6 * 7 / 2 ≤ (f.p + f.q + 1) * (f.p + f.q + 2) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    omega
  obtain ⟨p1, p2, p3⟩ : f.p < 5 ∧ f.q < 5 ∧ f.t < 18 := by omega
  exact H ⟨_, p1⟩ ⟨_, p2⟩ ⟨_, p3⟩ h

/-- The content (3,3) + 3 (3bar,1). -/
def IsEighteen (M : Multiset (Field ι)) : Prop :=
  ∃ f a b c : Field ι, M = f ::ₘ a ::ₘ b ::ₘ c ::ₘ 0 ∧ f.Is 1 0 2 ∧ a.Is 0 1 0 ∧ b.Is 0 1 0 ∧ c.Is 0 1 0

/-- A field that lowers the anomaly and has at most 3 components is an antitriplet. -/
theorem antitriplet_of_three {S : Multiset (Field ι)} (hs : sz S ≤ 3) (hc : cb S = -1) :
    ∃ c : Field ι, S = c ::ₘ 0 ∧ c.Is 0 1 0 := by
  obtain ⟨c, T, rfl, hneg⟩ := exists_cubic_neg (M := S) (by omega)
  rw [sz_cons] at hs
  rw [cb_cons] at hc
  rcases lowering c (by omega) hneg with k | k | ⟨k1, k2⟩ | ⟨k1, k2⟩
  · obtain ⟨c1, -, -, -⟩ := size_eq c k
    rw [show colorDim 0 1 * (0 + 1) = 3 by decide] at c1
    have hT : T = 0 := eq_zero_of_sz (by omega)
    subst hT
    exact ⟨c, rfl, k⟩
  · obtain ⟨c1, -, -, -⟩ := size_eq c k
    rw [show colorDim 0 1 * (1 + 1) = 6 by decide] at c1
    omega
  · omega
  · omega

/-- Three antitriplets beside (3,3). -/
theorem beside_the_triplet {f : Field ι} {R : Multiset (Field ι)} (hf : f.Is 1 0 2) (hs : sz R ≤ 9)
    (hc : f.cubic + cb R = 0) (he : Even (f.doublets + db R))
    (hpair : ∀ g ∈ R, ¬ (g.p = f.q ∧ g.q = f.p ∧ g.t = f.t)) : IsEighteen (f ::ₘ R) := by
  obtain ⟨-, f2, f3, -⟩ := size_eq f hf
  rw [show colorCubic 1 0 * ((2 : ℕ) + 1) = 3 by decide] at f2
  rw [show colorDim 1 0 * weakIndex 2 = 12 by decide] at f3
  have odd_case : ∀ {g c : Field ι}, g.Is 0 1 1 → c.Is 0 1 0 → R = g ::ₘ c ::ₘ 0 → False := by
    intro g c hg hcc hR
    obtain ⟨-, -, g3, -⟩ := size_eq g hg
    obtain ⟨-, -, c3, -⟩ := size_eq c hcc
    rw [show colorDim 0 1 * weakIndex 1 = 3 by decide] at g3
    rw [show colorDim 0 1 * weakIndex 0 = 0 by decide] at c3
    rw [hR, db_cons, db_cons, db_zero, f3, g3, c3] at he
    exact absurd he (by decide)
  obtain ⟨g, S, rfl, hneg⟩ := exists_cubic_neg (M := R) (by omega)
  rw [sz_cons] at hs
  rw [cb_cons] at hc
  rcases lowering g (by omega) hneg with k | k | ⟨k1, k2⟩ | ⟨k1, k2⟩
  · obtain ⟨g1, g2, -, -⟩ := size_eq g k
    rw [show colorDim 0 1 * (0 + 1) = 3 by decide] at g1
    rw [show colorCubic 0 1 * ((0 : ℕ) + 1) = -1 by decide] at g2
    obtain ⟨b, T, rfl, hb⟩ := exists_cubic_neg (M := S) (by omega)
    rw [sz_cons] at hs
    rw [cb_cons] at hc
    rcases lowering b (by omega) hb with m | m | ⟨m1, m2⟩ | ⟨m1, m2⟩
    · obtain ⟨b1, b2, -, -⟩ := size_eq b m
      rw [show colorDim 0 1 * (0 + 1) = 3 by decide] at b1
      rw [show colorCubic 0 1 * ((0 : ℕ) + 1) = -1 by decide] at b2
      obtain ⟨c, rfl, hcc⟩ := antitriplet_of_three (S := T) (by omega) (by omega)
      exact ⟨f, g, b, c, rfl, hf, k, m, hcc⟩
    · obtain ⟨b1, -, -, -⟩ := size_eq b m
      rw [show colorDim 0 1 * (1 + 1) = 6 by decide] at b1
      have hT : T = 0 := eq_zero_of_sz (by omega)
      subst hT
      exact (odd_case m k (Multiset.cons_swap g b 0)).elim
    · omega
    · have := cubic_five (M := T) (by omega)
      omega
  · obtain ⟨g1, g2, -, -⟩ := size_eq g k
    rw [show colorDim 0 1 * (1 + 1) = 6 by decide] at g1
    rw [show colorCubic 0 1 * ((1 : ℕ) + 1) = -2 by decide] at g2
    obtain ⟨c, rfl, hcc⟩ := antitriplet_of_three (S := S) (by omega) (by omega)
    exact (odd_case k hcc rfl).elim
  · exfalso
    have key := small_cases (fun p q t => colorDim p q * (t + 1) = 9 → colorCubic p q * (t + 1) = -3 →
      p = 0 ∧ q = 1 ∧ t = 2) (by decide) g (by omega) k1 k2
    exact hpair g (by simp) ⟨by rw [key.1, hf.2.1], by rw [key.2.1, hf.1], by rw [key.2.2, hf.2.2]⟩
  · have := cubic_five (M := S) (by omega)
    omega

/-- A content of at most 18 components with a common field that is, up to conjugation, not a quark doublet. -/
theorem common_field_eighteen (f : Field ι) (R : Multiset (Field ι)) (ht : f.t ≠ 0) (hpq : f.p ≠ f.q)
    (hs : f.size + sz R ≤ 18) (hc : f.cubic + cb R = 0) :
    (f.Is 1 0 1 ∨ f.Is 0 1 1) ∨ (f.Is 1 0 2 ∨ f.Is 0 1 2) := by
  have key := small_cases_eighteen (fun p q t => t ≠ 0 → p ≠ q →
    (((p = 1 ∧ q = 0 ∧ t = 1) ∨ (p = 0 ∧ q = 1 ∧ t = 1)) ∨ ((p = 1 ∧ q = 0 ∧ t = 2) ∨ (p = 0 ∧ q = 1 ∧ t = 2))) ∨
    (12 ≤ colorDim p q * (t + 1) ∧ colorCubic p q * (t + 1) ≠ 7 ∧ colorCubic p q * (t + 1) ≠ -7 ∧
      (4 ≤ colorCubic p q * (t + 1) ∨ colorCubic p q * (t + 1) ≤ -4))) (by decide) f (by omega) ht hpq
  change _ ∨ (12 ≤ f.size ∧ f.cubic ≠ 7 ∧ f.cubic ≠ -7 ∧ (4 ≤ f.cubic ∨ f.cubic ≤ -4)) at key
  rcases key with h | ⟨h1, h2, h3, h4⟩
  · exact h
  · have := cubic_eight (M := R) (by omega)
    omega

/-- With a quark doublet there are more than 18 components. -/
theorem no_quark_doublet_eighteen {M : Multiset (Field ι)} (hc : cb M = 0) (he : Even (db M))
    (hown : ∀ f ∈ M, f.p ≠ f.q) (hpair : ∀ f ∈ M, ∀ g ∈ M, ¬ (g.p = f.q ∧ g.q = f.p ∧ g.t = f.t))
    {f : Field ι} (hf : f ∈ M) (hq : f.Is 1 0 1) : 19 ≤ sz M := by
  by_contra hn
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hf
  obtain ⟨f1, f2, f3, -⟩ := size_eq f hq
  rw [show colorDim 1 0 * (1 + 1) = 6 by decide] at f1
  rw [show colorCubic 1 0 * ((1 : ℕ) + 1) = 2 by decide] at f2
  rw [show colorDim 1 0 * weakIndex 1 = 3 by decide] at f3
  rw [cb_cons] at hc
  rw [db_cons, f3, Nat.even_add] at he
  rw [sz_cons] at hn
  have hR : ¬ Even (db R) := fun h => absurd (he.2 h) (by decide)
  obtain ⟨g, hg, hodd⟩ : ∃ g ∈ R, ¬ Even g.doublets := by
    by_contra hno
    refine hR (even_db fun g hg => ?_)
    by_contra h
    exact hno ⟨g, hg, h⟩
  have hgM : g ∈ f ::ₘ R := Multiset.mem_cons_of_mem hg
  obtain ⟨S, rfl⟩ := Multiset.exists_cons_of_mem hg
  rw [cb_cons] at hc
  rw [sz_cons] at hn
  have key := small_cases (fun p q t => colorDim p q * (t + 1) ≤ 12 → p ≠ q →
    ¬ Even (colorDim p q * weakIndex t) → (p = 1 ∧ q = 0 ∧ t = 1) ∨ (p = 0 ∧ q = 1 ∧ t = 1))
    (by decide) g (by omega) (by
      have : g.size ≤ 12 := by omega
      exact this) (hown g hgM) hodd
  rcases key with k | k
  · obtain ⟨g1, g2, -, -⟩ := size_eq g k
    rw [show colorDim 1 0 * (1 + 1) = 6 by decide] at g1
    rw [show colorCubic 1 0 * ((1 : ℕ) + 1) = 2 by decide] at g2
    have := cubic_eight (M := S) (by omega)
    omega
  · exact hpair f hf g hgM ⟨by rw [k.1, hq.2.1], by rw [k.2.1, hq.1], by rw [k.2.2, hq.2.2]⟩

/-- **Theorem S9, the case of equality.** Without a factor U(1) a copy with 18 components is (3,3) + 3 (3bar,1) or its
conjugate. -/
theorem only_eighteen [IsEmpty ι] {κ : Type} [Fintype κ] {N : ℕ} (hodd : Odd N) (h3 : 3 ≤ N)
    {F : κ → Field ι} (h : Meets N F) :
    components F = 18 ↔ IsEighteen (content F) ∨ IsEighteen ((content F).map Field.conj) := by
  have count : ∀ {M : Multiset (Field ι)}, IsEighteen M → sz M = 18 := by
    rintro M ⟨f, a, b, c, rfl, hf, ha, hb, hc⟩
    rw [sz_cons, sz_cons, sz_cons, sz_cons, sz_zero, (size_eq f hf).1, (size_eq a ha).1, (size_eq b hb).1,
      (size_eq c hc).1]
    decide
  constructor
  · intro hn
    have hg := good_of_meets hodd h
    have hown := not_self_conj (by omega) h
    rw [components_eq] at hn
    have own : ∀ f ∈ content F, f.p ≠ f.q := fun f hf e => hown f hf ⟨e, e.symm, rfl, fun i => isEmptyElim i⟩
    have pair : ∀ f ∈ content F, ∀ g ∈ content F, ¬ (g.p = f.q ∧ g.q = f.p ∧ g.t = f.t) :=
      fun f hf g hg' e => hg.pairs f hf g hg' (own f hf) ⟨e.1, e.2.1, e.2.2, fun i => isEmptyElim i⟩
    have own' : ∀ f ∈ (content F).map Field.conj, f.p ≠ f.q := by
      intro f hf
      obtain ⟨g, hg', rfl⟩ := Multiset.mem_map.1 hf
      exact fun e => own g hg' e.symm
    have pair' : ∀ f ∈ (content F).map Field.conj, ∀ g ∈ (content F).map Field.conj,
        ¬ (g.p = f.q ∧ g.q = f.p ∧ g.t = f.t) := by
      intro f hf g hg' e
      obtain ⟨f', hf', rfl⟩ := Multiset.mem_map.1 hf
      obtain ⟨g', hg'', rfl⟩ := Multiset.mem_map.1 hg'
      exact pair f' hf' g' hg'' ⟨e.2.1, e.1, e.2.2⟩
    have main : ∀ {M : Multiset (Field ι)} {f : Field ι}, cb M = 0 → Even (db M) →
        (∀ f ∈ M, ∀ g ∈ M, ¬ (g.p = f.q ∧ g.q = f.p ∧ g.t = f.t)) → sz M = 18 → f ∈ M → f.Is 1 0 2 →
        IsEighteen M := by
      intro M f hc he hp hs hf hq
      obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hf
      have f1 := (size_eq f hq).1.trans (show colorDim 1 0 * (2 + 1) = 9 by decide)
      rw [sz_cons] at hs
      rw [cb_cons] at hc
      rw [db_cons] at he
      exact beside_the_triplet hq (by omega) hc he fun g hg => hp f hf g (Multiset.mem_cons_of_mem hg)
    obtain ⟨a, h1, h2⟩ := h.both
    have ha : F a ∈ content F := mem_content.2 ⟨a, rfl⟩
    have hq : ((F a).Is 1 0 1 ∨ (F a).Is 0 1 1) ∨ ((F a).Is 1 0 2 ∨ (F a).Is 0 1 2) := by
      obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem ha
      have hc := hg.cubic
      rw [hR, cb_cons] at hc
      have hn' := hn
      rw [hR, sz_cons] at hn'
      exact common_field_eighteen (F a) R h2 (own _ ha) (by omega) hc
    rcases hq with (hq | hq) | (hq | hq)
    · have := no_quark_doublet_eighteen hg.cubic hg.even own pair ha hq
      omega
    · have := no_quark_doublet_eighteen hg.conj.cubic hg.conj.even own' pair' (Multiset.mem_map_of_mem _ ha)
        (Is_conj hq)
      rw [sz_conj] at this
      omega
    · exact Or.inl (main hg.cubic hg.even pair hn ha hq)
    · exact Or.inr (main hg.conj.cubic hg.conj.even pair' (by rw [sz_conj]; exact hn) (Multiset.mem_map_of_mem _ ha)
        (Is_conj hq))
  · rintro (h1 | h1)
    · rw [components_eq]
      exact count h1
    · rw [components_eq, ← sz_conj]
      exact count h1

/-! ## A finite budget -/

/-- The assumptions of Paper 1 on the price of a set of records: holding nothing costs nothing, and every further record
that fits the budget `C` costs at least `ε`. Prices need not be equal and need not add. -/
structure Priced {R : Type} [DecidableEq R] (price : Finset R → ℝ) (C ε : ℝ) : Prop where
  positive : 0 < ε
  nothing : price ∅ = 0
  floor : ∀ (A : Finset R) (r : R), r ∉ A → price (insert r A) ≤ C → price A + ε ≤ price (insert r A)

/-- A set of records costs at least `ε` for each of them. -/
theorem Priced.number_le {R : Type} [DecidableEq R] {price : Finset R → ℝ} {C ε : ℝ} (h : Priced price C ε)
    (A : Finset R) : price A ≤ C → ε * A.card ≤ price A := by
  induction A using Finset.induction_on with
  | empty => intro _; simp [h.nothing]
  | insert r A hr ih =>
    intro hA
    have h1 := h.floor A r hr hA
    have h2 := ih (by have := h.positive; linarith)
    rw [Finset.card_insert_of_notMem hr]
    push_cast
    linarith

/-- **A finite budget, SU(3) x SU(2) with factors U(1).** Let every generator and every component of the fermion fields
take a record of its own. The features need a budget of (12 + 15 N) ε, and if the budget is smaller than (13 + 15 N) ε,
the theory is the Standard Model. -/
theorem finite_budget {R : Type} [DecidableEq R] {price : Finset R → ℝ} {C ε : ℝ} (hp : Priced price C ε)
    {κ : Type} [Fintype κ] [Fintype ι] {N : ℕ} (hodd : Odd N) (h3 : 3 ≤ N) {F : κ → Field ι} (h : Meets N F)
    {A : Finset R} (hA : A.card = 11 + Fintype.card ι + N * components F) (hC : price A ≤ C) :
    ε * (12 + 15 * N) ≤ C ∧ (C < ε * (13 + 15 * N) → Fintype.card ι = 1 ∧ OneGeneration (content F)) := by
  have hprice := (hp.number_le A hC).trans hC
  obtain ⟨h15, hone⟩ := least_theory hodd h3 h
  have lower : ∀ m : ℕ, m ≤ A.card → ε * m ≤ C := fun m hm =>
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hm) hp.positive.le).trans hprice
  have hn : N * 15 ≤ N * components F := Nat.mul_le_mul_left N h15
  by_cases hk : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hk
    have h18 : N * 18 ≤ N * components F := Nat.mul_le_mul_left N (without_charges hodd h3 h)
    have := lower (13 + 15 * N) (by omega)
    push_cast at this
    have hpos := hp.positive
    exact ⟨by linarith, fun hlt => absurd this (not_le.2 hlt)⟩
  · have h12 := lower (12 + 15 * N) (by omega)
    push_cast at h12
    refine ⟨h12, fun hlt => ?_⟩
    have few : A.card < 13 + 15 * N := by
      by_contra hge
      have := lower (13 + 15 * N) (not_lt.1 hge)
      push_cast at this
      exact absurd this (not_le.2 hlt)
    refine ⟨by omega, hone.1 ?_⟩
    by_contra hne
    have : N * 16 ≤ N * components F := Nat.mul_le_mul_left N (by omega)
    omega

/-- **A finite budget, all other gauge algebras.** With 13 generators or more and at least 15 components in each copy the
budget is at least (13 + 15 N) ε. -/
theorem finite_budget_other {R : Type} [DecidableEq R] {price : Finset R → ℝ} {C ε : ℝ} (hp : Priced price C ε)
    {D N n : ℕ} (hD : 13 ≤ D) (hn : 15 ≤ n) {A : Finset R} (hA : A.card = D + N * n) (hC : price A ≤ C) :
    ε * (13 + 15 * N) ≤ C := by
  have hprice := (hp.number_le A hC).trans hC
  have h1 : N * 15 ≤ N * n := Nat.mul_le_mul_left N hn
  have h2 : 13 + 15 * N ≤ A.card := by omega
  have := (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 h2) hp.positive.le).trans hprice
  push_cast at this
  exact this

/-- The budget (12 + 15 N) ε is sufficient: with the price `ε` for each record the Standard Model fits. -/
theorem budget_is_attained {R : Type} [DecidableEq R] {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    Priced (fun A : Finset R => ε * A.card) (ε * (12 + 15 * N)) ε ∧
      ∀ A : Finset R, A.card = 12 + N * 15 → ε * A.card ≤ ε * (12 + 15 * N) := by
  refine ⟨⟨hε, by simp, fun A r hr _ => ?_⟩, fun A hA => ?_⟩
  · rw [Finset.card_insert_of_notMem hr]
    push_cast
    linarith
  · rw [hA]
    push_cast
    linarith

/-! ## Mass terms of the fields without color -/

/-- If mass terms are excluded only for the fields whose representation of SU(3) is not real, 14 components are
necessary for an odd number of copies. -/
theorem fourteen_with_protected_quarks {κ : Type} [Fintype κ] {N : ℕ} (hodd : Odd N) {F : κ → Field ι}
    (hboth : FeelsBoth F) (hA : AnomalyFree (copies N F))
    (hm : ∀ a b, (F a).p ≠ (F a).q → ¬ IsConj (F a) (F b)) : 14 ≤ components F := by
  by_contra hn
  have hg : Good (content F) := by
    refine ⟨balanced_of_copies hodd hA, ?_⟩
    intro f hf g hg hpq hc
    obtain ⟨a, rfl⟩ := mem_content.1 hf
    obtain ⟨b, rfl⟩ := mem_content.1 hg
    exact hm a b hpq hc
  rw [components_eq] at hn
  obtain ⟨a, h1, h2⟩ := hboth
  have ha : F a ∈ content F := mem_content.2 ⟨a, rfl⟩
  have main : ∀ {M : Multiset (Field ι)} {f : Field ι}, Good M → f ∈ M → f.Is 1 0 1 → sz M ≤ 15 →
      14 ≤ sz M := by
    intro M f hg hf hq hs
    obtain ⟨u, d, l, S, rfl, hu, hd, hl, -⟩ := with_a_lepton_doublet hg.toBalanced hf hq
      (fun g hg' => hg.pairs f hf g hg' (by rw [hq.1, hq.2.1]; decide)) hs
    have f1 := (size_eq f hq).1.trans (show colorDim 1 0 * (1 + 1) = 6 by decide)
    have u1 := (size_eq u hu).1.trans (show colorDim 0 1 * (0 + 1) = 3 by decide)
    have d1 := (size_eq d hd).1.trans (show colorDim 0 1 * (0 + 1) = 3 by decide)
    have l1 := (size_eq l hl).1.trans (show colorDim 0 0 * (1 + 1) = 2 by decide)
    rw [sz_cons, sz_cons, sz_cons, sz_cons]
    omega
  rcases the_field_that_feels_both hg.cubic (by omega) ha h1 h2 with hq | hq
  · exact hn (main hg ha hq (by omega))
  · have := main hg.conj (Multiset.mem_map_of_mem Field.conj ha) (Is_conj hq) (by rw [sz_conj]; omega)
    rw [sz_conj] at this
    exact hn this

/-- The quarks and a doublet without color and without charge meet these conditions for every number of copies. -/
theorem protected_quarks_and_a_doublet (N : ℕ) :
    FeelsBoth (quarksAndADoublet (ι := ι)) ∧ AnomalyFree (copies N (quarksAndADoublet (ι := ι))) ∧
      (∀ a b, (quarksAndADoublet (ι := ι) a).p ≠ (quarksAndADoublet (ι := ι) a).q →
        ¬ IsConj (quarksAndADoublet (ι := ι) a) (quarksAndADoublet b)) ∧
      components (quarksAndADoublet (ι := ι)) = 14 := by
  refine ⟨⟨0, Or.inl one_ne_zero, one_ne_zero⟩, neutral_anomalies ?_ ?_ ?_, ?_, components_quarksAndADoublet⟩
  · rintro ⟨-, a⟩ i
    fin_cases a <;> rfl
  · rw [sum_copies', Fin.sum_univ_four]
    have : (quarksAndADoublet (ι := ι) 0).cubic + (quarksAndADoublet (ι := ι) 1).cubic
        + (quarksAndADoublet (ι := ι) 2).cubic + (quarksAndADoublet (ι := ι) 3).cubic = 0 := by
      change colorCubic 1 0 * ((1 : ℕ) + 1) + colorCubic 0 1 * ((0 : ℕ) + 1)
        + colorCubic 0 1 * ((0 : ℕ) + 1) + colorCubic 0 0 * ((1 : ℕ) + 1) = 0
      decide
    rw [this, mul_zero]
  · rw [sum_copies', Fin.sum_univ_four]
    refine Even.mul_left ?_ _
    change Even (colorDim 1 0 * weakIndex 1 + colorDim 0 1 * weakIndex 0 + colorDim 0 1 * weakIndex 0
      + colorDim 0 0 * weakIndex 1)
    decide
  · rintro a b hpq ⟨h1, h2, h3, -⟩
    fin_cases a <;> fin_cases b <;>
      first
        | exact hpq rfl
        | exact absurd h1 one_ne_zero
        | exact absurd h1 zero_ne_one
        | exact absurd h2 one_ne_zero
        | exact absurd h2 zero_ne_one
        | exact absurd h3 (Nat.succ_ne_zero _)
        | exact absurd h3 (Nat.succ_ne_zero _).symm

/-! ## A larger group that stays asymptotically free -/

/-- (4,2) + 2 (4bar,1) of SU(4) x SU(2), with the index 4 for either factor: at five copies both couplings are
asymptotically free at one loop. The coefficients are (44 - 4 N)/3 and (22 - 4 N)/3. -/
theorem sixteen_is_free : 0 < (44 - 4 * 5 : ℤ) ∧ 0 < (22 - 4 * 5 : ℤ) ∧ ¬ 0 < (22 - 4 * 7 : ℤ) := by decide

end Paper2
