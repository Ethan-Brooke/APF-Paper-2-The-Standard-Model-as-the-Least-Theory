/-
One quarter turn without an assumption on the forces.

A theory may contain any fields, also fields whose masses the symmetry allows. If every mass that is allowed is present, a
remainder is left without mass. It is obtained by omitting pairs of conjugate fields, and fields that are conjugate to
themselves and have an even label `t` (real representations). What is left contains a pseudoreal field at most once.

* The remainder has no anomaly if the theory has none, and it is distinguished from its conjugate by the simple factors if
  the theory is.
* If the remainder consists of two or more identical copies, no two of its fields are conjugate and none is conjugate to
  itself. This is the condition of one quarter turn, and it is proved here and not assumed.
* For an odd number of copies, three or more, only the Standard Model has the least number of kinds. The simple factors
  have to distinguish the content from its conjugate, and nothing else is required of the forces.
* For a single copy the remainder can have 14 components, and one uncharged doublet is the only exception.
-/
import OneQuarterTurn

set_option autoImplicit false

namespace Paper2

variable {ι : Type}

/-! ## Fields with a mass of their own carry no anomaly -/

theorem six_divides (s : ℕ) : ∃ k, s * (s + 1) * (2 * s + 1) = 6 * k := by
  induction s with
  | zero => exact ⟨0, rfl⟩
  | succ s ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + (s + 1) ^ 2, by linear_combination hk⟩

/-- A real representation of SU(2) contains an even number of doublets, counted by the index. -/
theorem weakIndex_even {t : ℕ} (h : Even t) : Even (weakIndex t) := by
  obtain ⟨s, rfl⟩ := h
  obtain ⟨k, hk⟩ := six_divides s
  have h1 : (s + s) * (s + s + 1) * (s + s + 2) = 6 * (4 * k) := by linear_combination 4 * hk
  rw [weakIndex, h1, Nat.mul_div_cancel_left _ (by norm_num : 0 < 6)]
  exact ⟨2 * k, by ring⟩

theorem eq_conj_of_isConj {f g : Field ι} (h : IsConj f g) : g = f.conj := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases g
  simp only [Field.conj, Field.mk.injEq]
  exact ⟨h1, h2, h3, funext h4⟩

/-- Two fields that can form a mass term contribute nothing to the anomalies. -/
theorem balanced_of_pair {f g : Field ι} {M : Multiset (Field ι)} (h : IsConj f g) (hb : Balanced (f ::ₘ g ::ₘ M)) :
    Balanced M := by
  have hg := eq_conj_of_isConj h
  subst hg
  refine ⟨?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j k => ?_⟩
  · have := hb.cubic
    rw [cb_cons, cb_cons, cubic_conj, add_neg_cancel_left] at this
    exact this
  · have := hb.even
    rw [db_cons, db_cons, doublets_conj, ← add_assoc, Nat.even_add] at this
    exact this.1 ⟨_, rfl⟩
  · have := hb.gluons i
    simp only [Multiset.map_cons, Multiset.sum_cons, gluon_conj, conj_y] at this
    linear_combination this
  · have := hb.weak i
    simp only [Multiset.map_cons, Multiset.sum_cons, doublets_conj, conj_y] at this
    linear_combination this
  · have := hb.gravity i
    simp only [Multiset.map_cons, Multiset.sum_cons, size_conj, conj_y] at this
    linear_combination this
  · have := hb.charges i j k
    simp only [Multiset.map_cons, Multiset.sum_cons, size_conj, conj_y] at this
    linear_combination this

/-- A field that can form a mass term with itself contributes nothing to the anomalies. -/
theorem balanced_of_real {f : Field ι} {M : Multiset (Field ι)} (h : IsConj f f) (ht : Even f.t)
    (hb : Balanced (f ::ₘ M)) : Balanced M := by
  have hy : ∀ i, f.y i = 0 := fun i => by
    have := h.2.2.2 i
    linarith
  refine ⟨?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j k => ?_⟩
  · have := hb.cubic
    rw [cb_cons, cubic_self h.1, zero_add] at this
    exact this
  · have := hb.even
    rw [db_cons, Nat.even_add] at this
    exact this.1 ((weakIndex_even ht).mul_left _)
  · have := hb.gluons i
    simp only [Multiset.map_cons, Multiset.sum_cons, hy] at this
    linear_combination this
  · have := hb.weak i
    simp only [Multiset.map_cons, Multiset.sum_cons, hy] at this
    linear_combination this
  · have := hb.gravity i
    simp only [Multiset.map_cons, Multiset.sum_cons, hy] at this
    linear_combination this
  · have := hb.charges i j k
    simp only [Multiset.map_cons, Multiset.sum_cons, hy] at this
    linear_combination this

/-! ## The remainder -/

/-- Nothing is left that could obtain a mass: no two fields are conjugate to each other, and a field that is conjugate to
itself is pseudoreal. -/
structure Remainder (P : Multiset (Field ι)) : Prop where
  pair : ∀ f g R, P = f ::ₘ g ::ₘ R → ¬ IsConj f g
  own : ∀ f ∈ P, IsConj f f → ¬ Even f.t

/-- **What the masses leave.** Every content without anomaly contains a remainder without anomaly. If the simple factors
distinguish the content from its conjugate, they do the same for the remainder. -/
theorem what_masses_leave : ∀ (n : ℕ) (M : Multiset (Field ι)), Multiset.card M = n → Balanced M →
    ∃ P ≤ M, Remainder P ∧ Balanced P ∧ (Handed M → Handed P) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M hM hb
    by_cases hp : ∃ f g R, M = f ::ₘ g ::ₘ R ∧ IsConj f g
    · obtain ⟨f, g, R, rfl, hc⟩ := hp
      rw [Multiset.card_cons, Multiset.card_cons] at hM
      obtain ⟨P, hP, h1, h2, h3⟩ := ih _ (by omega) R rfl (balanced_of_pair hc hb)
      exact ⟨P, hP.trans ((Multiset.le_cons_self _ _).trans (Multiset.le_cons_self _ _)), h1, h2,
        fun h => h3 (handed_of_pair hc.1 hc.2.1 hc.2.2.1 h)⟩
    by_cases hs : ∃ f ∈ M, IsConj f f ∧ Even f.t
    · obtain ⟨f, hf, hc, ht⟩ := hs
      obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hf
      rw [Multiset.card_cons] at hM
      obtain ⟨P, hP, h1, h2, h3⟩ := ih _ (by omega) R rfl (balanced_of_real hc ht hb)
      exact ⟨P, hP.trans (Multiset.le_cons_self _ _), h1, h2, fun h => h3 (handed_of_self hc.1 h)⟩
    · exact ⟨M, le_rfl, ⟨fun f g R h hc => hp ⟨f, g, R, h, hc⟩, fun f hf hc ht => hs ⟨f, hf, hc, ht⟩⟩, hb, id⟩

/-- **Copies make the quarter turn.** If the remainder consists of two or more identical copies, no two of its fields are
conjugate to each other and none is conjugate to itself. -/
theorem copies_make_the_turn {N : ℕ} (h2 : 2 ≤ N) {C : Multiset (Field ι)} (h : Remainder (N • C)) :
    ∀ f ∈ C, ∀ g ∈ C, ¬ IsConj f g := by
  intro f hf g hg
  obtain ⟨A, hA⟩ := Multiset.exists_cons_of_mem hf
  obtain ⟨B, hB⟩ := Multiset.exists_cons_of_mem hg
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h2
  refine h.pair f g (A + B + m • C) ?_
  have h1 : (2 + m) • C = C + C + m • C := by rw [add_nsmul, two_nsmul]
  rw [h1]
  nth_rewrite 1 [hA]
  nth_rewrite 1 [hB]
  rw [Multiset.cons_add, Multiset.add_cons, Multiset.cons_add, Multiset.cons_add]

/-- **Three generations without an assumption on the quarter turn.** Let the remainder consist of an odd number of
identical copies, three or more, without anomaly, and let the simple factors distinguish it from its conjugate. Then there
are at least 12 + 15 N kinds of states, and only the Standard Model with N generations has this number. -/
theorem generations {κ : Type} [Fintype κ] [Fintype ι] {N : ℕ} (hodd : Odd N) (h2 : 2 ≤ N) {F : κ → Field ι}
    (hA : AnomalyFree (copies N F)) (hr : Remainder (N • content F)) (hh : Handed (content F)) :
    12 + 15 * N ≤ 11 + Fintype.card ι + N * components F ∧
      (11 + Fintype.card ι + N * components F = 12 + 15 * N ↔ Fintype.card ι = 1 ∧ OneGeneration (content F)) :=
  least_kinds hodd hA (fun a b => copies_make_the_turn h2 hr _ (mem_content.2 ⟨a, rfl⟩) _ (mem_content.2 ⟨b, rfl⟩)) hh

/-! ## A single copy -/

/-- **A single copy.** Without a further condition the remainder has at least 14 components, so that with SU(3) x SU(2)
there are at least 11 + 14 = 25 kinds. -/
theorem a_single_copy {M : Multiset (Field ι)} (hb : Balanced M) (hh : Handed M) : 14 ≤ sz M := by
  obtain ⟨P, hP, hr, hbP, hhP⟩ := what_masses_leave _ M rfl hb
  have hle : sz P ≤ sz M := by
    obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.1 hP
    simp [sz]
  refine le_trans ?_ hle
  by_contra hn
  have no : ∀ f ∈ P, f.p ≠ f.q → ∀ g ∈ P, ¬ IsConj f g := by
    intro f hf hpq g hg hc
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hf
    rcases Multiset.mem_cons.1 hg with rfl | h
    · exact hpq hc.1
    · obtain ⟨S, rfl⟩ := Multiset.exists_cons_of_mem h
      exact hr.pair _ _ _ rfl hc
  have main : ∀ {Q : Multiset (Field ι)} {f : Field ι}, Balanced Q → f ∈ Q → f.Is 1 0 1 →
      (∀ g ∈ Q, ¬ IsConj f g) → sz Q ≤ 15 → 14 ≤ sz Q := by
    intro Q f hbQ hf hq hp hs
    obtain ⟨u, d, l, S, rfl, hu, hd, hl, -⟩ := with_a_lepton_doublet hbQ hf hq hp hs
    have f1 := (size_eq f hq).1.trans (show colorDim 1 0 * (1 + 1) = 6 by decide)
    have u1 := (size_eq u hu).1.trans (show colorDim 0 1 * (0 + 1) = 3 by decide)
    have d1 := (size_eq d hd).1.trans (show colorDim 0 1 * (0 + 1) = 3 by decide)
    have l1 := (size_eq l hl).1.trans (show colorDim 0 0 * (1 + 1) = 2 by decide)
    rw [sz_cons, sz_cons, sz_cons, sz_cons]
    omega
  rcases feels_both_or_twenty_seven _ P rfl hbP.cubic (hhP hh) with ⟨f, hf, a, b⟩ | h27
  · rcases the_field_that_feels_both hbP.cubic (by omega) hf a b with hq | hq
    · exact hn (main hbP hf hq (no f hf (by rw [hq.1, hq.2.1]; decide)) (by omega))
    · have := main (Q := P.map Field.conj) (f := f.conj) hbP.conj (Multiset.mem_map_of_mem _ hf) (Is_conj hq)
        (fun g hg hc => by
          obtain ⟨g', hg', rfl⟩ := Multiset.mem_map.1 hg
          refine no f hf (by rw [hq.1, hq.2.1]; decide) g' hg' ⟨hc.2.1, hc.1, hc.2.2.1, fun i => ?_⟩
          have := hc.2.2.2 i
          simp only [conj_y] at this
          linarith) (by rw [sz_conj]; omega)
      rw [sz_conj] at this
      exact hn this
  · omega

/-- The single exception: (3,2), two antitriplets and an uncharged doublet. -/
def theException : Multiset (Field ι) :=
  ⟨1, 0, 1, 0⟩ ::ₘ ⟨0, 1, 0, 0⟩ ::ₘ ⟨0, 1, 0, 0⟩ ::ₘ ⟨0, 0, 1, 0⟩ ::ₘ 0

/-- It has no anomaly and 14 components, the simple factors distinguish it from its conjugate, and no mass is allowed.
Its last field is conjugate to itself. -/
theorem the_exception : Balanced (theException (ι := ι)) ∧ sz (theException (ι := ι)) = 14 ∧
    Handed (theException (ι := ι)) ∧ Remainder (theException (ι := ι)) ∧
    IsConj (⟨0, 0, 1, 0⟩ : Field ι) ⟨0, 0, 1, 0⟩ := by
  have hself : IsConj (⟨0, 0, 1, 0⟩ : Field ι) ⟨0, 0, 1, 0⟩ := ⟨rfl, rfl, rfl, fun i => by simp⟩
  refine ⟨⟨?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j k => ?_⟩, ?_, ⟨1, 0, 1, ?_⟩, ⟨?_, ?_⟩, hself⟩
  · simp only [theException, cb_cons, cb_zero, Field.cubic]
    decide
  · simp only [theException, db_cons, db_zero, Field.doublets]
    decide
  · simp [theException]
  · simp [theException]
  · simp [theException]
  · simp [theException]
  · simp only [theException, sz_cons, sz_zero, Field.size]
    decide
  · simp only [theException, number_cons]
    simp [number]
  · intro f g R h hc
    have hf : f ∈ theException (ι := ι) := by rw [h]; simp
    have hg : g ∈ theException (ι := ι) := by rw [h]; simp
    have h1 : number (theException (ι := ι)) 0 0 1 = 1 := by
      simp only [theException, number_cons]
      simp [number]
    rw [h, number_cons, number_cons] at h1
    have h2 : f.p = 0 ∧ f.q = 0 ∧ f.t = 1 ∧ g.p = 0 ∧ g.q = 0 ∧ g.t = 1 := by
      obtain ⟨c1, c2, c3, -⟩ := hc
      simp only [theException, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hf hg
      rcases hf with rfl | rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl | rfl <;> simp_all
    rw [if_pos ⟨h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2⟩, if_pos ⟨h2.1, h2.2.1, h2.2.2.1⟩] at h1
    omega
  · intro f hf hc ht
    simp only [theException, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hf
    obtain ⟨c1, -, -, -⟩ := hc
    rcases hf with rfl | rfl | rfl | rfl
    · simp at c1
    · simp at c1
    · simp at c1
    · exact absurd ht (show ¬ Even 1 by decide)

/-! ## The force carriers -/

/-- **Why no such condition holds for the force carriers.** Their representation is real: the gauge transformations are
real matrices, and an answer that the forces form is a real symmetric matrix. It has the same chance for a state and for
its complex conjugate, for instance for the two charged bosons of the weak force with the same handedness. -/
theorem force_carriers {n : ℕ} (E : Fin n → Fin n → ℝ) (hE : ∀ i j, E i j = E j i) (x : Fin n → ℂ) :
    ∑ i, ∑ j, starRingEnd ℂ (x i) * (E i j : ℂ) * x j = ∑ i, ∑ j, x i * (E i j : ℂ) * starRingEnd ℂ (x j) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hE j i]
  ring

end Paper2
