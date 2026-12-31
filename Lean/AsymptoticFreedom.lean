/-
Theorem S14. If the couplings of SU(3) and SU(2) are both required to vanish at short distances (asymptotic freedom),
three identical copies without a factor U(1) need at least 24 components each, and for five copies or more there is no
such content at all. One generation of the Standard Model meets the requirement for up to five copies.

The first coefficients of the beta functions, for N copies of left-handed fermions, are

  SU(3): 11 - (N/3) (sum of the indices under SU(3)),    SU(2): 22/3 - (N/3) (sum of the indices under SU(2)),

with the index 1 for the triplet and for the doublet, as in `colorIndex` and `weakIndex`. The coupling vanishes at
short distances if the coefficient is positive.
-/
import EachConditionIsNeeded

set_option autoImplicit false

namespace Paper2

variable {ι : Type}

/-- Sum of the indices under SU(3), each counted with the dimension under SU(2). -/
def gl (M : Multiset (Field ι)) : ℕ := (M.map Field.gluon).sum

theorem gl_cons (f : Field ι) (M : Multiset (Field ι)) : gl (f ::ₘ M) = f.gluon + gl M := by simp [gl]

/-- Both coefficients are positive for `N` copies of the content. -/
def Free (N : ℕ) (M : Multiset (Field ι)) : Prop := N * gl M < 33 ∧ N * db M < 22

/-- `Free` in terms of the coefficients. -/
theorem free_iff (N : ℕ) (M : Multiset (Field ι)) :
    Free N M ↔ (0 : ℚ) < 11 - N / 3 * gl M ∧ (0 : ℚ) < 22 / 3 - N / 3 * db M := by
  unfold Free
  rw [← Nat.cast_lt (α := ℚ), ← Nat.cast_lt (α := ℚ) (n := 22)]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ## Fields with a small index -/

/-- The index is at most 10 only for labels whose sum is at most 2. -/
theorem small_index {p q : ℕ} (h : colorIndex p q ≤ 10) : p < 3 ∧ q < 3 := by
  by_contra hn
  have hs : 3 ≤ p + q := by omega
  have h1 := le_colorDim p q
  have h2 : 10 ≤ (p + q + 1) * (p + q + 2) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    nlinarith
  have h3 : 16 ≤ p ^ 2 + q ^ 2 + p * q + 3 * p + 3 * q := by
    rcases Nat.lt_or_ge p 3 with a | a
    · rcases Nat.lt_or_ge q 3 with b | b
      · exact absurd ⟨a, b⟩ hn
      · nlinarith [Nat.zero_le p]
    · nlinarith [Nat.zero_le q]
  have h4 : 11 ≤ colorIndex p q := by
    unfold colorIndex
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    nlinarith
  omega

/-- What is used of a field with `p ≠ q` whose index is at most 10. -/
theorem index_cases (P : ℕ → ℕ → Prop) (h : ∀ p < 3, ∀ q < 3, p ≠ q → P p q) {p q : ℕ} (hpq : p ≠ q)
    (hi : colorIndex p q ≤ 10) : P p q := by
  obtain ⟨a, b⟩ := small_index hi
  exact h p a q b hpq

theorem colorIndex_le_gluon (f : Field ι) : colorIndex f.p f.q ≤ f.gluon :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem one_le_gluon {f : Field ι} (hpq : f.p ≠ f.q) (hi : f.gluon ≤ 10) : 1 ≤ f.gluon :=
  (index_cases (fun p q => 1 ≤ colorIndex p q) (by decide) hpq
    ((colorIndex_le_gluon f).trans hi)).trans (colorIndex_le_gluon f)

theorem gluon_le_of_mem {f : Field ι} {M : Multiset (Field ι)} (h : f ∈ M) : f.gluon ≤ gl M :=
  Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ h)

theorem doublets_le_of_mem {f : Field ι} {M : Multiset (Field ι)} (h : f ∈ M) : f.doublets ≤ db M :=
  Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ h)

/-- A field that feels SU(2), with small indices, is a triplet or a sextet with two components. -/
theorem weak_fields {f : Field ι} (hpq : f.p ≠ f.q) (ht : f.t ≠ 0) (hg : f.gluon ≤ 10) (hd : f.doublets ≤ 7) :
    f.t = 1 ∧ ((f.p = 1 ∧ f.q = 0) ∨ (f.p = 0 ∧ f.q = 1) ∨ (f.p = 2 ∧ f.q = 0) ∨ (f.p = 0 ∧ f.q = 2)) := by
  have h3 : 3 ≤ colorDim f.p f.q :=
    index_cases (fun p q => 3 ≤ colorDim p q) (by decide) hpq ((colorIndex_le_gluon f).trans hg)
  have ht1 : f.t = 1 := by
    by_contra hne
    have h2 : 2 ≤ f.t := by omega
    have h4 : 4 ≤ weakIndex f.t := by
      unfold weakIndex
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have : 2 * 3 ≤ f.t * (f.t + 1) := Nat.mul_le_mul h2 (by omega)
      nlinarith
    have : 3 * 4 ≤ f.doublets := Nat.mul_le_mul h3 h4
    omega
  refine ⟨ht1, ?_⟩
  have h5 : colorIndex f.p f.q * 2 ≤ 10 := by
    have : f.gluon = colorIndex f.p f.q * (f.t + 1) := rfl
    rw [ht1] at this
    omega
  exact index_cases (fun p q => colorIndex p q * 2 ≤ 10 →
    (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) ∨ (p = 2 ∧ q = 0) ∨ (p = 0 ∧ q = 2))
    (by intro p hp q hq; interval_cases p <;> interval_cases q <;> decide) hpq (by omega) h5

/-! ## Contents of singlets of SU(2) -/

theorem abs_cubic_le {S : Multiset (Field ι)} (h0 : ∀ g ∈ S, g.t = 0) (hpq : ∀ g ∈ S, g.p ≠ g.q)
    (h : gl S ≤ 4) : |cb S| ≤ gl S := by
  induction S using Multiset.induction_on with
  | empty => simp [gl]
  | cons f S ih =>
    rw [gl_cons] at h
    rw [cb_cons, gl_cons]
    have h1 := ih (fun g hg => h0 g (Multiset.mem_cons_of_mem hg)) (fun g hg => hpq g (Multiset.mem_cons_of_mem hg))
      (by omega)
    have t0 := h0 f (Multiset.mem_cons_self _ _)
    have hf : |f.cubic| ≤ f.gluon := by
      have a : f.gluon = colorIndex f.p f.q := by change _ * (f.t + 1) = _; rw [t0, zero_add, mul_one]
      have b : f.cubic = colorCubic f.p f.q := by
        change colorCubic f.p f.q * ((f.t : ℤ) + 1) = _
        rw [t0, Nat.cast_zero, zero_add, mul_one]
      rw [a, b]
      exact index_cases (fun p q => colorIndex p q ≤ 4 → |colorCubic p q| ≤ colorIndex p q) (by decide)
        (hpq f (Multiset.mem_cons_self _ _)) (by omega) (by omega)
    have := abs_add_le f.cubic (cb S)
    push_cast
    omega

theorem three_cubic_le {S : Multiset (Field ι)} (h0 : ∀ g ∈ S, g.t = 0) (hpq : ∀ g ∈ S, g.p ≠ g.q)
    (h : ∀ g ∈ S, g.gluon ≤ 4) : 0 ≤ (sz S : ℤ) + 3 * cb S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons f S ih =>
    rw [cb_cons, sz_cons]
    have h1 := ih (fun g hg => h0 g (Multiset.mem_cons_of_mem hg)) (fun g hg => hpq g (Multiset.mem_cons_of_mem hg))
      (fun g hg => h g (Multiset.mem_cons_of_mem hg))
    have t0 := h0 f (Multiset.mem_cons_self _ _)
    have hg := h f (Multiset.mem_cons_self _ _)
    have hf : 0 ≤ (f.size : ℤ) + 3 * f.cubic := by
      have a : f.gluon = colorIndex f.p f.q := by change _ * (f.t + 1) = _; rw [t0, zero_add, mul_one]
      have b : f.cubic = colorCubic f.p f.q := by
        change colorCubic f.p f.q * ((f.t : ℤ) + 1) = _
        rw [t0, Nat.cast_zero, zero_add, mul_one]
      have c : f.size = colorDim f.p f.q := by change _ * (f.t + 1) = _; rw [t0, zero_add, mul_one]
      rw [b, c]
      exact index_cases (fun p q => colorIndex p q ≤ 4 → 0 ≤ (colorDim p q : ℤ) + 3 * colorCubic p q) (by decide)
        (hpq f (Multiset.mem_cons_self _ _)) (by omega) (by omega)
    push_cast
    omega

/-- Four antitriplets are the least content of singlets of SU(2) with the anomaly -4 and an index of at most 6. -/
theorem twelve_for_four {S : Multiset (Field ι)} (h0 : ∀ g ∈ S, g.t = 0) (hpq : ∀ g ∈ S, g.p ≠ g.q)
    (h : gl S ≤ 6) (hc : cb S = -4) : 12 ≤ sz S := by
  by_cases hs : ∀ g ∈ S, g.gluon ≤ 4
  · have := three_cubic_le h0 hpq hs
    omega
  · exfalso
    obtain ⟨g, hg⟩ := not_forall.1 hs
    obtain ⟨hg, hgl⟩ := Classical.not_imp.1 hg
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hg
    rw [gl_cons] at h
    rw [cb_cons] at hc
    have h1 := abs_cubic_le (S := R) (fun x hx => h0 x (Multiset.mem_cons_of_mem hx))
      (fun x hx => hpq x (Multiset.mem_cons_of_mem hx)) (by omega)
    have t0 := h0 g hg
    have a : g.gluon = colorIndex g.p g.q := by change _ * (g.t + 1) = _; rw [t0, zero_add, mul_one]
    have b : g.cubic = colorCubic g.p g.q := by
      change colorCubic g.p g.q * ((g.t : ℤ) + 1) = _
      rw [t0, Nat.cast_zero, zero_add, mul_one]
    have h7 : g.gluon = 5 ∧ (g.cubic = 7 ∨ g.cubic = -7) := by
      rw [a, b]
      exact index_cases (fun p q => ¬ colorIndex p q ≤ 4 → colorIndex p q ≤ 6 →
        colorIndex p q = 5 ∧ (colorCubic p q = 7 ∨ colorCubic p q = -7))
        (by intro p hp q hq; interval_cases p <;> interval_cases q <;> decide) (hpq g hg) (by omega)
        (by omega) (by omega)
    have h2 := abs_le.1 h1
    omega

/-! ## The theorem -/

/-- The conditions for three copies, for a content that contains a quark doublet. -/
theorem free_with_a_quark_doublet {M : Multiset (Field ι)} (hc : cb M = 0) (he : Even (db M))
    (hown : ∀ f ∈ M, f.p ≠ f.q) (hpair : ∀ f ∈ M, ∀ g ∈ M, ¬ (g.p = f.q ∧ g.q = f.p ∧ g.t = f.t))
    (hg : gl M ≤ 10) (hd : db M ≤ 7) {f : Field ι} (hf : f ∈ M) (hq : f.Is 1 0 1) : 24 ≤ sz M ∧ db M = 6 := by
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hf
  obtain ⟨f1, f2, f3, f4⟩ := size_eq f hq
  rw [show colorDim 1 0 * (1 + 1) = 6 by decide] at f1
  rw [show colorCubic 1 0 * ((1 : ℕ) + 1) = 2 by decide] at f2
  rw [show colorDim 1 0 * weakIndex 1 = 3 by decide] at f3
  rw [show colorIndex 1 0 * (1 + 1) = 2 by decide] at f4
  rw [cb_cons, f2] at hc
  rw [gl_cons, f4] at hg
  rw [db_cons, f3] at hd he ⊢
  rw [sz_cons, f1]
  have hR : ¬ Even (db R) := fun h => by
    have := (Nat.even_add.1 he).2 h
    exact absurd this (by decide)
  obtain ⟨g, hgR, hodd⟩ : ∃ g ∈ R, ¬ Even g.doublets := by
    by_contra hno
    refine hR (even_db fun g hg => ?_)
    by_contra h
    exact hno ⟨g, hg, h⟩
  have hgM : g ∈ f ::ₘ R := Multiset.mem_cons_of_mem hgR
  obtain ⟨S, rfl⟩ := Multiset.exists_cons_of_mem hgR
  rw [cb_cons] at hc
  rw [gl_cons] at hg
  rw [db_cons] at hd ⊢
  rw [sz_cons]
  have ht : g.t ≠ 0 := by
    intro h
    apply hodd
    have : g.doublets = colorDim g.p g.q * weakIndex g.t := rfl
    rw [this, h]
    exact ⟨0, by simp [weakIndex]⟩
  obtain ⟨gt, gc⟩ := weak_fields (hown g hgM) ht (by omega) (by omega)
  have hgq : g.Is 1 0 1 := by
    rcases gc with k | k | k | k
    · exact ⟨k.1, k.2, gt⟩
    · exact absurd ⟨by rw [k.1, hq.2.1], by rw [k.2, hq.1], by rw [gt, hq.2.2]⟩ (hpair f hf g hgM)
    · have := (size_eq g (p := 2) (q := 0) (t := 1) ⟨k.1, k.2, gt⟩).2.2.1.trans (by decide : _ = 6)
      rw [this] at hodd
      exact absurd (by decide) hodd
    · have := (size_eq g (p := 0) (q := 2) (t := 1) ⟨k.1, k.2, gt⟩).2.2.1.trans (by decide : _ = 6)
      rw [this] at hodd
      exact absurd (by decide) hodd
  obtain ⟨g1, g2, g3, g4⟩ := size_eq g hgq
  rw [show colorDim 1 0 * (1 + 1) = 6 by decide] at g1
  rw [show colorCubic 1 0 * ((1 : ℕ) + 1) = 2 by decide] at g2
  rw [show colorDim 1 0 * weakIndex 1 = 3 by decide] at g3
  rw [show colorIndex 1 0 * (1 + 1) = 2 by decide] at g4
  have hSM : ∀ x ∈ S, x ∈ f ::ₘ g ::ₘ S := fun x hx => Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx)
  have hS0 : ∀ x ∈ S, x.t = 0 := by
    intro x hx
    by_contra hxt
    have e1 := gluon_le_of_mem hx
    have e2 := doublets_le_of_mem hx
    obtain ⟨xt, xc⟩ := weak_fields (hown x (hSM x hx)) hxt (by omega) (by omega)
    have : 3 ≤ x.doublets := by
      have hdx : x.doublets = colorDim x.p x.q * weakIndex x.t := rfl
      rw [hdx, xt]
      rcases xc with k | k | k | k <;> rw [k.1, k.2] <;> decide
    omega
  have hdS : db S = 0 := by
    refine Multiset.sum_eq_zero fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    change colorDim x.p x.q * weakIndex x.t = 0
    rw [hS0 x hx]
    simp [weakIndex]
  have := twelve_for_four hS0 (fun x hx => hown x (hSM x hx)) (by omega) (by omega)
  omega

/-- The same for a content in which some field feels both groups. -/
theorem free_content {M : Multiset (Field ι)} (hc : cb M = 0) (he : Even (db M))
    (hown : ∀ f ∈ M, f.p ≠ f.q) (hpair : ∀ f ∈ M, ∀ g ∈ M, ¬ (g.p = f.q ∧ g.q = f.p ∧ g.t = f.t))
    (hg : gl M ≤ 10) (hd : db M ≤ 7) {f : Field ι} (hf : f ∈ M) (ht : f.t ≠ 0) : 24 ≤ sz M ∧ db M = 6 := by
  obtain ⟨ft, fc⟩ := weak_fields (hown f hf) ht ((gluon_le_of_mem hf).trans hg) ((doublets_le_of_mem hf).trans hd)
  -- a sextet leaves no index for a field that could cancel its anomaly
  have six : ∀ {p q : ℕ}, f.Is p q 1 → colorIndex p q * (1 + 1) = 10 → colorCubic p q * ((1 : ℕ) + 1) ≠ 0 → False := by
    intro p q hi h10 hne
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hf
    obtain ⟨-, k2, -, k4⟩ := size_eq f hi
    rw [gl_cons, k4, h10] at hg
    have hR : R = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
      have a := gluon_le_of_mem hx
      have b := one_le_gluon (hown x (Multiset.mem_cons_of_mem hx)) (by omega)
      omega
    subst hR
    rw [cb_cons, cb_zero, add_zero, k2] at hc
    exact hne hc
  rcases fc with k | k | k | k
  · exact free_with_a_quark_doublet hc he hown hpair hg hd hf ⟨k.1, k.2, ft⟩
  · have hgl : gl (M.map Field.conj) = gl M := by
      simp [gl, Multiset.map_map, gluon_conj]
    have := free_with_a_quark_doublet (M := M.map Field.conj) (by rw [cb_conj, hc, neg_zero]) (by rw [db_conj]; exact he)
      (fun f hf => by
        obtain ⟨g, hg', rfl⟩ := Multiset.mem_map.1 hf
        exact fun e => hown g hg' e.symm)
      (fun f hf g hg' e => by
        obtain ⟨f', hf', rfl⟩ := Multiset.mem_map.1 hf
        obtain ⟨g', hg'', rfl⟩ := Multiset.mem_map.1 hg'
        exact hpair f' hf' g' hg'' ⟨e.2.1, e.1, e.2.2⟩)
      (by rw [hgl]; exact hg) (by rw [db_conj]; exact hd)
      (Multiset.mem_map_of_mem _ hf) (Is_conj ⟨k.1, k.2, ft⟩)
    rwa [sz_conj, db_conj] at this
  · exact (six ⟨k.1, k.2, ft⟩ (by decide) (by decide)).elim
  · exact (six ⟨k.1, k.2, ft⟩ (by decide) (by decide)).elim

/-- For a theory without a factor U(1), an odd number of copies, three or more: what the fields satisfy. -/
theorem uncharged [IsEmpty ι] {κ : Type} [Fintype κ] {N : ℕ} (hodd : Odd N) (h3 : 3 ≤ N) {F : κ → Field ι}
    (h : Meets N F) : (∀ f ∈ content F, f.p ≠ f.q) ∧
      ∀ f ∈ content F, ∀ g ∈ content F, ¬ (g.p = f.q ∧ g.q = f.p ∧ g.t = f.t) := by
  have hg := good_of_meets hodd h
  have hown := not_self_conj (by omega) h
  have own : ∀ f ∈ content F, f.p ≠ f.q := fun f hf e => hown f hf ⟨e, e.symm, rfl, fun i => isEmptyElim i⟩
  exact ⟨own, fun f hf g hg' e => hg.pairs f hf g hg' (own f hf) ⟨e.1, e.2.1, e.2.2, fun i => isEmptyElim i⟩⟩

/-- **Theorem S14, three copies.** Without a factor U(1), and with both couplings asymptotically free, each of three
copies has at least 24 components. -/
theorem free_three [IsEmpty ι] {κ : Type} [Fintype κ] {F : κ → Field ι} (h : Meets 3 F)
    (hf : Free 3 (content F)) : 24 ≤ components F := by
  have hg := good_of_meets (by decide) h
  obtain ⟨own, pair⟩ := uncharged (by decide) le_rfl h
  obtain ⟨a, -, h2⟩ := h.both
  rw [components_eq]
  exact (free_content hg.cubic hg.even own pair (by have := hf.1; omega) (by have := hf.2; omega)
    (mem_content.2 ⟨a, rfl⟩) h2).1

/-- **Theorem S14, five copies or more.** Without a factor U(1) the couplings cannot both be asymptotically free. -/
theorem free_five [IsEmpty ι] {κ : Type} [Fintype κ] {N : ℕ} (hodd : Odd N) (h5 : 5 ≤ N) {F : κ → Field ι}
    (h : Meets N F) : ¬ Free N (content F) := by
  intro hf
  have hg := good_of_meets hodd h
  obtain ⟨own, pair⟩ := uncharged hodd (by omega) h
  obtain ⟨a, -, h2⟩ := h.both
  have e1 : 5 * gl (content F) < 33 := (Nat.mul_le_mul_right _ h5).trans_lt hf.1
  have e2 : 5 * db (content F) < 22 := (Nat.mul_le_mul_right _ h5).trans_lt hf.2
  have := (free_content hg.cubic hg.even own pair (by omega) (by omega) (mem_content.2 ⟨a, rfl⟩) h2).2
  omega

/-! ## The bound is attained, and the Standard Model meets the requirement -/

/-- Two quark doublets and four antitriplets. -/
def freeContent : Fin 6 → Field ι :=
  ![⟨1, 0, 1, fun _ => 0⟩, ⟨1, 0, 1, fun _ => 0⟩, ⟨0, 1, 0, fun _ => 0⟩, ⟨0, 1, 0, fun _ => 0⟩,
    ⟨0, 1, 0, fun _ => 0⟩, ⟨0, 1, 0, fun _ => 0⟩]

theorem sums_freeContent : components (freeContent (ι := Empty)) = 24 ∧ gl (content (freeContent (ι := Empty))) = 8 ∧
    db (content (freeContent (ι := Empty))) = 6 ∧ ∑ a, (freeContent (ι := Empty) a).cubic = 0 ∧
    ∑ a, (freeContent (ι := Empty) a).doublets = 6 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- It meets all conditions and has both couplings asymptotically free for three copies. -/
theorem freeContent_meets : Meets 3 (freeContent (ι := Empty)) ∧ Free 3 (content (freeContent (ι := Empty))) := by
  have key : ∀ a b : Fin 6, ¬ IsConj (freeContent (ι := Empty) a) (freeContent b) := by
    intro a b hc
    obtain ⟨h1, h2, h3, -⟩ := hc
    revert h1 h2 h3
    revert a b
    decide
  refine ⟨⟨⟨0, by decide⟩, neutral_anomalies (fun _ i => i.elim) ?_ ?_, ⟨fun x y _ => key _ _,
    fun x hx => absurd hx (key _ _)⟩⟩, ?_, ?_⟩
  · rw [sum_copies', sums_freeContent.2.2.2.1, mul_zero]
  · rw [sum_copies', sums_freeContent.2.2.2.2]
    decide
  · rw [sums_freeContent.2.1]; decide
  · rw [sums_freeContent.2.2.1]; decide

/-- One generation of the Standard Model has the indices 4 and 4, so that the couplings of SU(3) and SU(2) are
asymptotically free for up to five copies. -/
theorem generation_free (v : ι → ℝ) {N : ℕ} (hN : N ≤ 5) : Free N (content (generation v)) := by
  have a : gl (content (generation v)) = 4 := by
    rw [content_generation]
    simp only [gl_cons]
    change colorIndex 1 0 * (1 + 1) + (colorIndex 0 1 * (0 + 1) + (colorIndex 0 1 * (0 + 1) +
      (colorIndex 0 0 * (1 + 1) + gl {generation v 4}))) = 4
    have : gl ({generation v 4} : Multiset (Field ι)) = colorIndex 0 0 * (0 + 1) := by
      rw [gl, Multiset.map_singleton, Multiset.sum_singleton]; rfl
    rw [this]
    decide
  have b : db (content (generation v)) = 4 := by
    rw [content_generation]
    simp only [db_cons]
    change colorDim 1 0 * weakIndex 1 + (colorDim 0 1 * weakIndex 0 + (colorDim 0 1 * weakIndex 0 +
      (colorDim 0 0 * weakIndex 1 + db {generation v 4}))) = 4
    have : db ({generation v 4} : Multiset (Field ι)) = colorDim 0 0 * weakIndex 0 := by
      rw [db, Multiset.map_singleton, Multiset.sum_singleton]; rfl
    rw [this]
    decide
  unfold Free
  rw [a, b]
  omega

/-- **The prices.** For three copies with asymptotic freedom, and without a factor U(1), the cost is larger than that of
the Standard Model as long as a generator costs less than 27 components. -/
theorem free_cost [IsEmpty ι] {κ : Type} [Fintype κ] {F : κ → Field ι} (h : Meets 3 F)
    (hf : Free 3 (content F)) {g f : ℝ} (h0 : 0 ≤ f) (hg : g < 27 * f) :
    cost g f 1 (3 * 15) < cost g f 0 (3 * components F) := by
  have h24 : (24 : ℝ) ≤ components F := by exact_mod_cast free_three h hf
  have := mul_le_mul_of_nonneg_left h24 h0
  unfold cost
  push_cast
  nlinarith

end Paper2
