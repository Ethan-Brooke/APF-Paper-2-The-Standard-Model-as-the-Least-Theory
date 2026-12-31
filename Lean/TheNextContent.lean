/-
The next content after a generation, and the budget with a scalar doublet.

* With 16 components, one more than the least number, there is one family of contents for SU(3) x SU(2) with factors U(1):
  a generation with a right-handed neutrino that carries a charge. The charges are combinations of the hypercharge and of
  baryon number minus lepton number.
* Below (12 + 16 N) ε the budget admits only the content of the Standard Model.
* If the quarks obtain their masses from scalar fields, the least number of kinds of states is 16 + 15 N, for three copies
  61, and only the Standard Model with one doublet attains it.
-/
import EighteenAndABudget

set_option autoImplicit false

namespace Paper2

variable {ι : Type}

/-! ## The fields beside a quark doublet, with at most 16 components -/

/-- With at most 4 components and no cubic anomaly nothing has color. -/
theorem colorless_of_four {M : Multiset (Field ι)} (h : sz M ≤ 4) (hc : cb M = 0) :
    ∀ g ∈ M, g.p = 0 ∧ g.q = 0 := by
  intro g hg
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hg
  rw [sz_cons] at h
  rw [cb_cons] at hc
  have key := small_cases (fun p q t => colorDim p q * (t + 1) ≤ 4 → (p = 0 ∧ q = 0) ∨
    (colorDim p q * (t + 1) = 3 ∧ colorCubic p q * (t + 1) ≠ 0)) (by decide) g (by omega) (by
      have : g.size ≤ 4 := by omega
      exact this)
  change _ ∨ (g.size = 3 ∧ g.cubic ≠ 0) at key
  rcases key with h1 | ⟨h1, h2⟩
  · exact h1
  · have := cubic_five (M := R) (by omega)
    omega

/-- As `lowering`, with at most 10 components. -/
theorem lowering_ten (g : Field ι) (h : g.size ≤ 10) (hc : g.cubic < 0) :
    (g.p = 0 ∧ g.q = 1 ∧ g.t = 0) ∨ (g.p = 0 ∧ g.q = 1 ∧ g.t = 1) ∨
      (g.size = 9 ∧ g.cubic = -3) ∨ (g.size = 6 ∧ g.cubic = -7) ∨ (g.size = 10 ∧ g.cubic = -27) := by
  have := small_cases (fun p q t => colorDim p q * (t + 1) ≤ 10 → colorCubic p q * (t + 1) < 0 →
    (p = 0 ∧ q = 1 ∧ t = 0) ∨ (p = 0 ∧ q = 1 ∧ t = 1) ∨
      (colorDim p q * (t + 1) = 9 ∧ colorCubic p q * (t + 1) = -3) ∨
      (colorDim p q * (t + 1) = 6 ∧ colorCubic p q * (t + 1) = -7) ∨
      (colorDim p q * (t + 1) = 10 ∧ colorCubic p q * (t + 1) = -27)) (by decide) g (by omega) h hc
  exact this

/-- As `beside_the_doublet`, with at most 16 components. -/
theorem beside_the_doublet_sixteen (f : Field ι) (R : Multiset (Field ι)) (hf : f.p = 1 ∧ f.q = 0 ∧ f.t = 1)
    (hs : f.size + sz R ≤ 16) (hc : f.cubic + cb R = 0) :
    (∃ g S, R = g ::ₘ S ∧ (g.p = 0 ∧ g.q = 1 ∧ g.t = 1) ∧ sz S ≤ 4 ∧ cb S = 0) ∨
    (∃ u d S, R = u ::ₘ d ::ₘ S ∧ (u.p = 0 ∧ u.q = 1 ∧ u.t = 0) ∧ (d.p = 0 ∧ d.q = 1 ∧ d.t = 0) ∧
      sz S ≤ 4 ∧ cb S = 0) := by
  obtain ⟨f1, f2, -, -⟩ := size_eq f hf
  have a1 : colorDim 0 1 * (0 + 1) = 3 := by decide
  have a2 : colorCubic 0 1 * ((0 : ℕ) + 1) = -1 := by decide
  have b1 : colorDim 0 1 * (1 + 1) = 6 := by decide
  have b2 : colorCubic 0 1 * ((1 : ℕ) + 1) = -2 := by decide
  rw [show colorDim 1 0 * (1 + 1) = 6 by decide] at f1
  rw [show colorCubic 1 0 * ((1 : ℕ) + 1) = 2 by decide] at f2
  obtain ⟨g, S, rfl, hg⟩ := exists_cubic_neg (M := R) (by omega)
  rw [sz_cons] at hs
  rw [cb_cons] at hc
  rcases lowering_ten g (by omega) hg with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨g1, g2, -, -⟩ := size_eq g h
    rw [a1] at g1
    rw [a2] at g2
    obtain ⟨d, T, rfl, hd⟩ := exists_cubic_neg (M := S) (by omega)
    rw [sz_cons] at hs
    rw [cb_cons] at hc
    rcases lowering_ten d (by omega) hd with k | k | ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
    · obtain ⟨d1, d2, -, -⟩ := size_eq d k
      rw [a1] at d1
      rw [a2] at d2
      exact Or.inr ⟨g, d, T, rfl, h, k, by omega, by omega⟩
    · obtain ⟨d1, d2, -, -⟩ := size_eq d k
      rw [b1] at d1
      rw [b2] at d2
      have := cubic_five (M := T) (by omega)
      omega
    · omega
    · have := cubic_five (M := T) (by omega)
      omega
    · omega
  · obtain ⟨g1, g2, -, -⟩ := size_eq g h
    rw [b1] at g1
    rw [b2] at g2
    exact Or.inl ⟨g, S, rfl, h, by omega, by omega⟩
  · have := cubic_five (M := S) (by omega)
    omega
  · have := cubic_five (M := S) (by omega)
    omega
  · have := cubic_five (M := S) (by omega)
    omega

/-- As `with_a_lepton_doublet`, with at most 16 components. The remaining fields have no color. -/
theorem with_a_lepton_doublet_sixteen {M : Multiset (Field ι)} (h : Balanced M) {f : Field ι} (hf : f ∈ M)
    (hq : f.Is 1 0 1) (hp : ∀ g ∈ M, ¬ IsConj f g) (hs : sz M ≤ 16) :
    ∃ u d l S, M = f ::ₘ u ::ₘ d ::ₘ l ::ₘ S ∧ u.Is 0 1 0 ∧ d.Is 0 1 0 ∧ l.Is 0 0 1 ∧
      (∀ g ∈ S, g.p = 0 ∧ g.q = 0) ∧ Even (db S) := by
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hf
  have hc := h.cubic
  rw [cb_cons] at hc
  rw [sz_cons] at hs
  rcases beside_the_doublet_sixteen f R hq hs hc with ⟨g, S, rfl, hg, hS, hcS⟩ | ⟨u, d, S, rfl, hu, hd, hS, hcS⟩
  · exfalso
    refine hp g (by simp)
      ⟨by rw [hg.1, hq.2.1], by rw [hg.2.1, hq.1], by rw [hg.2.2, hq.2.2], fun i => ?_⟩
    have := h.gluons i
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
      sum_gluon_colorless (colorless_of_four hS hcS), (size_eq f hq).2.2.2, (size_eq g hg).2.2.2,
      show colorIndex 1 0 * (1 + 1) = 2 by decide, show colorIndex 0 1 * (1 + 1) = 2 by decide] at this
    push_cast at this
    linarith
  · have he := h.even
    rw [db_cons, db_cons, db_cons, (size_eq f hq).2.2.1, (size_eq u hu).2.2.1, (size_eq d hd).2.2.1,
      show colorDim 1 0 * weakIndex 1 = 3 by decide, show colorDim 0 1 * weakIndex 0 = 0 by decide] at he
    have hcl := colorless_of_four hS hcS
    by_cases hl : ∃ l ∈ S, ¬ Even l.doublets
    · obtain ⟨l, hl, hodd⟩ := hl
      obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hl
      have hl0 := hcl l hl
      rw [sz_cons] at hS
      have key := small_cases (fun p q t => p = 0 → q = 0 → colorDim p q * (t + 1) ≤ 4 →
        ¬ Even (colorDim p q * weakIndex t) → t = 1) (by decide) l (by omega) hl0.1 hl0.2 (by
          have : l.size ≤ 4 := by omega
          exact this) hodd
      have hl' : l.Is 0 0 1 := ⟨hl0.1, hl0.2, key⟩
      refine ⟨u, d, l, T, rfl, hu, hd, hl', fun g hg => hcl g (Multiset.mem_cons_of_mem hg), ?_⟩
      rw [db_cons, (size_eq l hl').2.2.1, show colorDim 0 0 * weakIndex 1 = 1 by decide] at he
      rw [Nat.even_iff] at he ⊢
      omega
    · have : Even (db S) := even_db fun g hg => by
        by_contra hn
        exact hl ⟨g, hg, hn⟩
      exfalso
      rw [zero_add, zero_add, Nat.even_add] at he
      exact absurd (he.2 this) (by decide)

/-- Two components without color that contain an even number of doublets are two singlets. -/
theorem two_singlets {S : Multiset (Field ι)} (h : sz S = 2) (hcl : ∀ g ∈ S, g.p = 0 ∧ g.q = 0) (he : Even (db S)) :
    ∃ a b : Field ι, S = a ::ₘ b ::ₘ 0 ∧ a.Is 0 0 0 ∧ b.Is 0 0 0 := by
  have hne : S ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [sz_cons] at h
  have ha0 := hcl a ha
  have key := small_cases (fun p q t => p = 0 → q = 0 → colorDim p q * (t + 1) ≤ 2 → t = 0 ∨ t = 1) (by decide) a
    (by omega) ha0.1 ha0.2 (by
      have : a.size ≤ 2 := by omega
      exact this)
  rcases key with k | k
  · have a1 := (size_eq a ⟨ha0.1, ha0.2, k⟩).1.trans (show colorDim 0 0 * (0 + 1) = 1 by decide)
    rcases at_most_one (S := T) (by omega) with rfl | ⟨b, rfl, hb⟩
    · rw [sz_zero] at h
      omega
    · exact ⟨a, b, rfl, ⟨ha0.1, ha0.2, k⟩, hb⟩
  · obtain ⟨a1, -, a3, -⟩ := size_eq a ⟨ha0.1, ha0.2, k⟩
    rw [show colorDim 0 0 * (1 + 1) = 2 by decide] at a1
    rw [show colorDim 0 0 * weakIndex 1 = 1 by decide] at a3
    have hT : T = 0 := eq_zero_of_sz (by omega)
    subst hT
    rw [db_cons, a3, db_zero] at he
    exact absurd he (by decide)

/-! ## The charges -/

/-- Two vectors whose products with a third, not zero, agree in the symmetrized form are equal up to the sign. -/
theorem equal_up_to_sign {v w s : ι → ℝ} (hv : v ≠ 0)
    (h : ∀ i j k, v i * (w j * w k - s j * s k) + v j * (w i * w k - s i * s k) + v k * (w i * w j - s i * s j) = 0) :
    (∀ i, s i = w i) ∨ (∀ i, s i = -w i) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hv
  have ha : v a ≠ 0 := ha
  have h1 : (s a - w a) * (s a + w a) = 0 := by
    have := h a a a
    have h2 : v a * ((s a - w a) * (s a + w a)) = 0 := by linear_combination -this / 3
    exact (mul_eq_zero.1 h2).resolve_left ha
  have hsq : w a * w a - s a * s a = 0 := by linear_combination -h1
  have hlin : ∀ k, w a * w k - s a * s k = 0 := by
    intro k
    have := h a a k
    rw [hsq] at this
    have h2 : v a * (w a * w k - s a * s k) = 0 := by linear_combination this / 2
    exact (mul_eq_zero.1 h2).resolve_left ha
  have hall : ∀ j k, w j * w k - s j * s k = 0 := by
    intro j k
    have := h a j k
    rw [hlin k, hlin j] at this
    have h2 : v a * (w j * w k - s j * s k) = 0 := by linear_combination this
    exact (mul_eq_zero.1 h2).resolve_left ha
  by_cases hw : ∃ b, w b ≠ 0
  · obtain ⟨b, hb⟩ := hw
    have h3 : (s b - w b) * (s b + w b) = 0 := by linear_combination -(hall b b)
    rcases mul_eq_zero.1 h3 with h4 | h4
    · left
      intro k
      have h5 : s b = w b := by linarith
      have := hall b k
      rw [h5] at this
      have h6 : w b * (s k - w k) = 0 := by linear_combination -this
      have := (mul_eq_zero.1 h6).resolve_left hb
      linarith
    · right
      intro k
      have h5 : s b = -w b := by linarith
      have := hall b k
      rw [h5] at this
      have h6 : w b * (s k + w k) = 0 := by linear_combination this
      have := (mul_eq_zero.1 h6).resolve_left hb
      linarith
  · left
    intro k
    have hwk : w k = 0 := by
      by_contra hne
      exact hw ⟨k, hne⟩
    have := hall k k
    rw [hwk] at this
    have h6 : s k * s k = 0 := by linear_combination -this
    rw [hwk]
    exact mul_self_eq_zero.1 h6

/-- A generation with a further singlet `n`, the conjugate of a right-handed neutrino. In the order Q, u, d, L, e, n the
charges are v, w - v, -w - v, -3 v, 3 v + w, 3 v - w. For w = -3 v this is a generation with a neutral singlet, and for
w = 0 the charge is a multiple of baryon number minus lepton number. -/
def IsNext (M : Multiset (Field ι)) : Prop :=
  ∃ (Q u d l e n : Field ι) (v w : ι → ℝ), M = Q ::ₘ u ::ₘ d ::ₘ l ::ₘ e ::ₘ n ::ₘ 0 ∧
    Q.Is 1 0 1 ∧ u.Is 0 1 0 ∧ d.Is 0 1 0 ∧ l.Is 0 0 1 ∧ e.Is 0 0 0 ∧ n.Is 0 0 0 ∧ v ≠ 0 ∧ w ≠ (fun i => 3 * v i) ∧
    w ≠ (fun i => -3 * v i) ∧
    ∀ i, Q.y i = v i ∧ u.y i = w i - v i ∧ d.y i = -w i - v i ∧ l.y i = -3 * v i ∧ e.y i = 3 * v i + w i ∧
      n.y i = 3 * v i - w i

theorem is_next {M : Multiset (Field ι)} (h : Good M) (hown : ∀ f ∈ M, ¬ IsConj f f)
    {f : Field ι} (hf : f ∈ M) (hq : f.Is 1 0 1) (hs : sz M = 16) : IsNext M := by
  obtain ⟨u, d, l, S, rfl, hu, hd, hl, hcl, hev⟩ := with_a_lepton_doublet_sixteen h.toBalanced hf hq
    (fun g hg => h.pairs f hf g hg (by rw [hq.1, hq.2.1]; decide)) hs.le
  obtain ⟨f1, -, f3, f4⟩ := size_eq f hq
  obtain ⟨u1, -, u3, u4⟩ := size_eq u hu
  obtain ⟨d1, -, d3, d4⟩ := size_eq d hd
  obtain ⟨l1, -, l3, l4⟩ := size_eq l hl
  rw [show colorDim 1 0 * (1 + 1) = 6 by decide] at f1
  rw [show colorDim 1 0 * weakIndex 1 = 3 by decide] at f3
  rw [show colorIndex 1 0 * (1 + 1) = 2 by decide] at f4
  rw [show colorDim 0 1 * (0 + 1) = 3 by decide] at u1 d1
  rw [show colorDim 0 1 * weakIndex 0 = 0 by decide] at u3 d3
  rw [show colorIndex 0 1 * (0 + 1) = 1 by decide] at u4 d4
  rw [show colorDim 0 0 * (1 + 1) = 2 by decide] at l1
  rw [show colorDim 0 0 * weakIndex 1 = 1 by decide] at l3
  rw [show colorIndex 0 0 * (1 + 1) = 0 by decide] at l4
  rw [sz_cons, sz_cons, sz_cons, sz_cons, f1, u1, d1, l1] at hs
  obtain ⟨e, n, rfl, he, hn⟩ := two_singlets (S := S) (by omega) hcl hev
  obtain ⟨e1, -, e3, e4⟩ := size_eq e he
  obtain ⟨n1, -, n3, n4⟩ := size_eq n hn
  rw [show colorDim 0 0 * (0 + 1) = 1 by decide] at e1 n1
  rw [show colorDim 0 0 * weakIndex 0 = 0 by decide] at e3 n3
  rw [show colorIndex 0 0 * (0 + 1) = 0 by decide] at e4 n4
  have own0 : ∀ g ∈ f ::ₘ u ::ₘ d ::ₘ l ::ₘ e ::ₘ n ::ₘ (0 : Multiset (Field ι)), g.p = 0 → g.q = 0 →
      ¬ ∀ i, g.y i = 0 := fun g hg h1 h2 hz =>
    hown g hg ⟨by rw [h1, h2], by rw [h1, h2], rfl, fun i => by rw [hz i, neg_zero]⟩
  have h1 := h.gluons
  have h2 := h.weak
  have h3 := h.gravity
  have h4 := h.charges
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_zero, Multiset.sum_zero,
    f1, f3, f4, u1, u3, u4, d1, d3, d4, l1, l3, l4, e1, e3, e4, n1, n3, n4] at h1 h2 h3 h4
  push_cast at h1 h2 h3 h4
  have yl : ∀ i, l.y i = -3 * f.y i := fun i => by linarith [h2 i]
  have yd : ∀ i, d.y i = -2 * f.y i - u.y i := fun i => by linarith [h1 i]
  have yn : ∀ i, n.y i = 6 * f.y i - e.y i := fun i => by linarith [h3 i, yl i, yd i]
  have hv : f.y ≠ 0 := fun hz => own0 l (by simp) hl.1 hl.2.1 fun i => by rw [yl i, hz]; simp
  have hsign := equal_up_to_sign (v := f.y) (w := fun i => u.y i + f.y i) (s := fun i => e.y i - 3 * f.y i) hv (by
    intro i j k
    have := h4 i j k
    rw [yl i, yl j, yl k, yd i, yd j, yd k, yn i, yn j, yn k] at this
    linear_combination -this / 6)
  rcases hsign with hs1 | hs1
  · refine ⟨f, u, d, l, e, n, f.y, fun i => u.y i + f.y i, rfl, hq, hu, hd, hl, he, hn, hv, fun hw => ?_, fun hw => ?_,
      fun i => ⟨rfl, by ring, by rw [yd i]; ring, yl i, by have := hs1 i; linarith,
        by have := hs1 i; rw [yn i]; linarith⟩⟩
    · refine own0 n (by simp) hn.1 hn.2.1 fun i => ?_
      have a := congrFun hw i
      have b := hs1 i
      rw [yn i]
      linarith
    · refine own0 e (by simp) he.1 he.2.1 fun i => ?_
      have a := congrFun hw i
      have b := hs1 i
      linarith
  · refine ⟨f, u, d, l, n, e, f.y, fun i => u.y i + f.y i, by rw [Multiset.cons_swap e n], hq, hu, hd, hl, hn, he, hv,
      fun hw => ?_, fun hw => ?_, fun i => ⟨rfl, by ring, by rw [yd i]; ring, yl i,
        by have := hs1 i; rw [yn i]; linarith, by have := hs1 i; linarith⟩⟩
    · refine own0 e (by simp) he.1 he.2.1 fun i => ?_
      have a := congrFun hw i
      have b := hs1 i
      linarith
    · refine own0 n (by simp) hn.1 hn.2.1 fun i => ?_
      have a := congrFun hw i
      have b := hs1 i
      rw [yn i]
      linarith

/-- **The content with 16 components.** For an odd number of copies, three or more, a content with 16 components of
SU(3) x SU(2) and factors U(1) is a generation with a right-handed neutrino that carries a charge, or its conjugate. -/
theorem only_sixteen {κ : Type} [Fintype κ] {N : ℕ} (hodd : Odd N) (h3 : 3 ≤ N) {F : κ → Field ι} (h : Meets N F)
    (hs : components F = 16) : IsNext (content F) ∨ IsNext ((content F).map Field.conj) := by
  have hg := good_of_meets hodd h
  have hown := not_self_conj (by omega) h
  rw [components_eq] at hs
  obtain ⟨a, h1, h2⟩ := h.both
  have ha : F a ∈ content F := mem_content.2 ⟨a, rfl⟩
  have hpq : (F a).p ≠ (F a).q := by
    intro hpq
    have h16 := sixteen_of_real (F a) h1 h2 hpq
    obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem ha
    have hs' := hs
    rw [hR, sz_cons] at hs'
    have hR0 : R = 0 := eq_zero_of_sz (by omega)
    subst hR0
    have key := small_cases (fun p q t => (p ≠ 0 ∨ q ≠ 0) → colorDim p q * (t + 1) = 16 →
      colorIndex p q * (t + 1) ≠ 0) (by decide) (F a) (by omega) h1 (by
        have : (F a).size = 16 := by omega
        exact this)
    refine hown _ ha ⟨hpq, hpq.symm, rfl, fun i => ?_⟩
    have := hg.gluons i
    rw [hR, Multiset.map_cons, Multiset.sum_cons, Multiset.map_zero, Multiset.sum_zero, add_zero] at this
    have h0 : (F a).y i = 0 := (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 key)
    rw [h0, neg_zero]
  have hq : (F a).Is 1 0 1 ∨ (F a).Is 0 1 1 := by
    obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem ha
    have hc := hg.cubic
    have hs' := hs
    rw [hR, cb_cons] at hc
    rw [hR, sz_cons] at hs'
    exact only_quark_doublet (F a) R h2 hpq (by omega) hc
  rcases hq with hq | hq
  · exact Or.inl (is_next hg hown ha hq hs)
  · exact Or.inr (is_next hg.conj (not_isConj_self_conj hown) (Multiset.mem_map_of_mem _ ha) (Is_conj hq)
      (by rw [sz_conj]; exact hs))

/-! ## The example -/

/-- A generation with a right-handed neutrino. -/
def withNeutrino (v w : ι → ℝ) : Fin 6 → Field ι :=
  ![⟨1, 0, 1, fun i => v i⟩, ⟨0, 1, 0, fun i => w i - v i⟩, ⟨0, 1, 0, fun i => -w i - v i⟩,
    ⟨0, 0, 1, fun i => -3 * v i⟩, ⟨0, 0, 0, fun i => 3 * v i + w i⟩, ⟨0, 0, 0, fun i => 3 * v i - w i⟩]

theorem withNeutrino_meets {v w : ι → ℝ} (hv : v ≠ 0) (h1 : w ≠ fun i => 3 * v i) (h2 : w ≠ fun i => -3 * v i) (N : ℕ) :
    Meets N (withNeutrino v w) ∧ components (withNeutrino v w) = 16 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hv
  have ha : v a ≠ 0 := ha
  obtain ⟨b, hb⟩ := Function.ne_iff.1 h1
  obtain ⟨c, hc⟩ := Function.ne_iff.1 h2
  have q0 : (withNeutrino v w 0).Is 1 0 1 := ⟨rfl, rfl, rfl⟩
  have q1 : (withNeutrino v w 1).Is 0 1 0 := ⟨rfl, rfl, rfl⟩
  have q2 : (withNeutrino v w 2).Is 0 1 0 := ⟨rfl, rfl, rfl⟩
  have q3 : (withNeutrino v w 3).Is 0 0 1 := ⟨rfl, rfl, rfl⟩
  have q4 : (withNeutrino v w 4).Is 0 0 0 := ⟨rfl, rfl, rfl⟩
  have q5 : (withNeutrino v w 5).Is 0 0 0 := ⟨rfl, rfl, rfl⟩
  have y0 : ∀ i, (withNeutrino v w 0).y i = v i := fun _ => rfl
  have y1 : ∀ i, (withNeutrino v w 1).y i = w i - v i := fun _ => rfl
  have y2 : ∀ i, (withNeutrino v w 2).y i = -w i - v i := fun _ => rfl
  have y3 : ∀ i, (withNeutrino v w 3).y i = -3 * v i := fun _ => rfl
  have y4 : ∀ i, (withNeutrino v w 4).y i = 3 * v i + w i := fun _ => rfl
  have y5 : ∀ i, (withNeutrino v w 5).y i = 3 * v i - w i := fun _ => rfl
  obtain ⟨z0, b0, d0, g0⟩ := size_eq _ q0
  obtain ⟨z1, b1, d1, g1⟩ := size_eq _ q1
  obtain ⟨z2, b2, d2, g2⟩ := size_eq _ q2
  obtain ⟨z3, b3, d3, g3⟩ := size_eq _ q3
  obtain ⟨z4, b4, d4, g4⟩ := size_eq _ q4
  obtain ⟨z5, b5, d5, g5⟩ := size_eq _ q5
  rw [show colorDim 1 0 * (1 + 1) = 6 by decide] at z0
  rw [show colorDim 0 1 * (0 + 1) = 3 by decide] at z1 z2
  rw [show colorDim 0 0 * (1 + 1) = 2 by decide] at z3
  rw [show colorDim 0 0 * (0 + 1) = 1 by decide] at z4 z5
  rw [show colorDim 1 0 * weakIndex 1 = 3 by decide] at d0
  rw [show colorDim 0 1 * weakIndex 0 = 0 by decide] at d1 d2
  rw [show colorDim 0 0 * weakIndex 1 = 1 by decide] at d3
  rw [show colorDim 0 0 * weakIndex 0 = 0 by decide] at d4 d5
  rw [show colorIndex 1 0 * (1 + 1) = 2 by decide] at g0
  rw [show colorIndex 0 1 * (0 + 1) = 1 by decide] at g1 g2
  rw [show colorIndex 0 0 * (1 + 1) = 0 by decide] at g3
  rw [show colorIndex 0 0 * (0 + 1) = 0 by decide] at g4 g5
  have e_not : ¬ ∀ i, 3 * v i + w i = -(3 * v i + w i) := fun h => hc (by
    have h5 := h c
    have h6 : w c = -3 * v c := by linarith
    exact h6)
  have n_not : ¬ ∀ i, 3 * v i - w i = -(3 * v i - w i) := fun h => hb (by
    have h5 := h b
    have h6 : w b = 3 * v b := by linarith
    exact h6)
  have key : ∀ i j : Fin 6, ¬ IsConj (withNeutrino v w i) (withNeutrino v w j) := by
    intro i j hij
    obtain ⟨e1, e2, e3, e4⟩ := hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd e1 (by change ¬ (1 : ℕ) = 0; decide)
        | exact absurd e1 (by change ¬ (0 : ℕ) = 1; decide)
        | exact absurd e2 (by change ¬ (1 : ℕ) = 0; decide)
        | exact absurd e2 (by change ¬ (0 : ℕ) = 1; decide)
        | exact absurd e3 (by change ¬ (1 : ℕ) = 0; decide)
        | exact absurd e3 (by change ¬ (0 : ℕ) = 1; decide)
        | exact e_not e4
        | exact n_not e4
        | (have h5 : -3 * v a = -(-3 * v a) := e4 a
           exact ha (by linarith))
        | (have h5 : 3 * v a + w a = -(3 * v a - w a) := e4 a
           exact ha (by linarith))
        | (have h5 : 3 * v a - w a = -(3 * v a + w a) := e4 a
           exact ha (by linarith))
  refine ⟨⟨⟨0, Or.inl one_ne_zero, one_ne_zero⟩, ⟨?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j k => ?_⟩,
    ⟨fun x y _ => key _ _, fun x hx => absurd hx (key _ _)⟩⟩, ?_⟩
  · rw [sum_copies', Fin.sum_univ_six, b0, b1, b2, b3, b4, b5]
    have : colorCubic 1 0 * ((1 : ℕ) + 1) + colorCubic 0 1 * ((0 : ℕ) + 1) + colorCubic 0 1 * ((0 : ℕ) + 1)
        + colorCubic 0 0 * ((1 : ℕ) + 1) + colorCubic 0 0 * ((0 : ℕ) + 1) + colorCubic 0 0 * ((0 : ℕ) + 1) = 0 := by
      decide
    rw [this, mul_zero]
  · rw [sum_copies', Fin.sum_univ_six, d0, d1, d2, d3, d4, d5]
    exact Even.mul_left (by decide) _
  · rw [sum_copies' N (withNeutrino v w) fun f => (f.gluon : ℝ) * f.y i, Fin.sum_univ_six, g0, g1, g2, g3, g4, g5, y0,
      y1, y2, y3, y4, y5]
    push_cast
    ring
  · rw [sum_copies' N (withNeutrino v w) fun f => (f.doublets : ℝ) * f.y i, Fin.sum_univ_six, d0, d1, d2, d3, d4, d5,
      y0, y1, y2, y3, y4, y5]
    push_cast
    ring
  · rw [sum_copies' N (withNeutrino v w) fun f => (f.size : ℝ) * f.y i, Fin.sum_univ_six, z0, z1, z2, z3, z4, z5, y0,
      y1, y2, y3, y4, y5]
    push_cast
    ring
  · rw [sum_copies' N (withNeutrino v w) fun f => (f.size : ℝ) * (f.y i * f.y j * f.y k), Fin.sum_univ_six, z0, z1, z2,
      z3, z4, z5]
    simp only [y0, y1, y2, y3, y4, y5]
    push_cast
    ring
  · rw [components, Fin.sum_univ_six, z0, z1, z2, z3, z4, z5]

/-! ## Numbers of kinds -/

/-- **A larger budget.** With fewer than 12 + 16 N kinds of states the content is a generation in each copy, for
SU(3) x SU(2) with factors U(1). -/
theorem below_the_next {κ : Type} [Fintype κ] [Fintype ι] {N : ℕ} (hodd : Odd N) (h3 : 3 ≤ N) {F : κ → Field ι}
    (h : Meets N F) (hn : 11 + Fintype.card ι + N * components F < 12 + 16 * N) :
    1 ≤ Fintype.card ι ∧ OneGeneration (content F) := by
  obtain ⟨h15, hone⟩ := least_theory hodd h3 h
  by_cases hk : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hk
    have h18 : N * 18 ≤ N * components F := Nat.mul_le_mul_left N (without_charges hodd h3 h)
    omega
  · refine ⟨by omega, hone.1 ?_⟩
    by_contra hne
    have : N * 16 ≤ N * components F := Nat.mul_le_mul_left N (by omega)
    omega

/-- **With a scalar field.** Let `s` be the number of real components of the scalar fields. If `s` is at least 4, there are
at least 16 + 15 N kinds of states, with equality only for one factor U(1), one generation in each copy, and `s = 4`. -/
theorem with_a_scalar {κ : Type} [Fintype κ] [Fintype ι] {N s : ℕ} (hodd : Odd N) (h3 : 3 ≤ N) {F : κ → Field ι}
    (h : Meets N F) (hs : 4 ≤ s) :
    16 + 15 * N ≤ 11 + Fintype.card ι + N * components F + s ∧
      (11 + Fintype.card ι + N * components F + s = 16 + 15 * N ↔
        Fintype.card ι = 1 ∧ OneGeneration (content F) ∧ s = 4) := by
  obtain ⟨h15, hone⟩ := least_theory hodd h3 h
  have hn : N * 15 ≤ N * components F := Nat.mul_le_mul_left N h15
  by_cases hk : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hk
    have h18 : N * 18 ≤ N * components F := Nat.mul_le_mul_left N (without_charges hodd h3 h)
    exact ⟨by omega, ⟨fun he => by omega, fun he => by omega⟩⟩
  · refine ⟨by omega, ⟨fun he => ?_, fun ⟨a, b, c⟩ => ?_⟩⟩
    · have h1 : components F = 15 := by
        by_contra hne
        have : N * 16 ≤ N * components F := Nat.mul_le_mul_left N (by omega)
        omega
      rw [h1] at he
      exact ⟨by omega, hone.1 h1, by omega⟩
    · rw [hone.2 b]
      omega

/-- The numbers for three copies: the Standard Model with a doublet, and the next content with one and with two factors
U(1). -/
theorem numbers_for_three : 12 + 3 * 15 + 4 = 61 ∧ 12 + 3 * 16 = 60 ∧ 13 + 3 * 16 = 61 ∧ 16 + 15 * 3 = 61 := by decide

end Paper2
