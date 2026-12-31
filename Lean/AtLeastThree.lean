/-
At least three copies, and any prices of the kinds.

* The main theorems were stated for an odd number of copies. Here the number N of identical copies is only required to be at least
  three. The least number of kinds is 57, and 61 with a scalar field that couples to a quark. Both are attained only for N = 3, by
  the Standard Model. An even number of copies needs at least 12 components in each copy, which is too many for four copies.
* The kinds need not count alike. Let a generator of the gauge algebra have the price g, a component of a fermion field the price f
  and a real component of a scalar field the price s. If g < 3 f and s < 2 f, the Standard Model is the least theory again, and
  only it.
* A hot gas of free particles is such a count, with g = 2, f = 7/4 and s = 1. The least number of its degrees of freedom is 106.75.
* For copies that agree only under SU(3) and SU(2) the numbers are 54 and 61 as before, for every number of copies from three on.
-/
import ChargesThatDiffer

set_option autoImplicit false

namespace Paper2

variable {ι κ : Type}

theorem number_conj (M : Multiset (Field ι)) (p q t : ℕ) : number (M.map Field.conj) p q t = number M q p t := by
  induction M using Multiset.induction_on with
  | empty => rfl
  | cons g M ih =>
    rw [Multiset.map_cons, number_cons, number_cons, ih]
    congr 1
    refine if_congr ?_ rfl rfl
    simp only [Field.conj]
    tauto

/-! ## Twelve components -/

/-- A content without cubic anomaly that SU(3) and SU(2) distinguish from its conjugate has at least 12 components. -/
theorem twelve_at_least {M : Multiset (Field ι)} (hc : cb M = 0) (hh : Handed M) : 12 ≤ sz M := by
  by_contra hn
  rcases feels_both_or_twenty_seven _ M rfl hc hh with ⟨f, hf, a, b⟩ | h27
  · have hle := size_le_of_mem hf
    have hpq : f.p ≠ f.q := fun h => by
      have := sixteen_of_real f a b h
      omega
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hf
    rw [cb_cons] at hc
    rw [sz_cons] at hn
    have hq := only_quark_doublet f R b hpq (by omega) hc
    have h6 : f.size = 6 ∧ (f.cubic = 2 ∨ f.cubic = -2) := by
      rcases hq with h | h
      · exact ⟨(size_eq f h).1.trans (by decide), Or.inl ((size_eq f h).2.1.trans (by decide))⟩
      · exact ⟨(size_eq f h).1.trans (by decide), Or.inr ((size_eq f h).2.1.trans (by decide))⟩
    have h5 := cubic_five (M := R) (by omega)
    rcases h6.2 with h | h <;> rw [h] at hc <;> omega
  · omega

/-- With at most 13 components and no two conjugate fields the fields with color are (3,2) and antitriplets, or their conjugates. -/
theorem quarks_of_thirteen {M : Multiset (Field ι)} (hc : cb M = 0) (hh : Handed M) (h13 : sz M ≤ 13) : Quarks M := by
  have main : ∀ {Q : Multiset (Field ι)} {f : Field ι}, cb Q = 0 → Handed Q → sz Q ≤ 13 → f ∈ Q → f.Is 1 0 1 →
      ∀ g ∈ Q, (g.p = 0 ∧ g.q = 0) ∨ g.Is 1 0 1 ∨ g.Is 0 1 0 := by
    intro Q f hcQ hhQ hs hf hq
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hf
    have h6 : f.size = 6 := (size_eq f hq).1.trans (by decide)
    rw [cb_cons] at hcQ
    rw [sz_cons] at hs
    rcases beside_the_doublet f R hq (by omega) hcQ with ⟨g, S, rfl, hg, -, hcS⟩ | ⟨u, d, S, rfl, hu, hd, -, hcS⟩
    · exfalso
      have hS := handed_of_pair (f := f) (g := g) (by rw [hg.1, hq.2.1]) (by rw [hg.2.1, hq.1]) (by rw [hg.2.2, hq.2.2]) hhQ
      have g6 : g.size = 6 := (size_eq g hg).1.trans (by decide)
      have := twelve_at_least hcS hS
      rw [sz_cons] at hs
      omega
    · have u3 : u.size = 3 := (size_eq u hu).1.trans (by decide)
      have d3 : d.size = 3 := (size_eq d hd).1.trans (by decide)
      rw [sz_cons, sz_cons] at hs
      intro g hg
      simp only [Multiset.mem_cons] at hg
      rcases hg with rfl | rfl | rfl | hg
      · exact Or.inr (Or.inl hq)
      · exact Or.inr (Or.inr hu)
      · exact Or.inr (Or.inr hd)
      · rcases at_most_one (S := S) (by omega) with rfl | ⟨e, rfl, he⟩
        · simp at hg
        · rw [Multiset.mem_singleton.1 hg]
          exact Or.inl ⟨he.1, he.2.1⟩
  rcases feels_both_or_twenty_seven _ M rfl hc hh with ⟨f, hf, a, b⟩ | h27
  · rcases the_field_that_feels_both hc (by omega) hf a b with hq | hq
    · exact Or.inl (main hc hh h13 hf hq)
    · refine quarks_of_conj (main (f := f.conj) (by rw [cb_conj, hc, neg_zero]) ?_ (by rw [sz_conj]; exact h13) (Multiset.mem_map_of_mem _ hf) (Is_conj hq))
      obtain ⟨p, q, t, h⟩ := hh
      exact ⟨q, p, t, by rw [number_conj, number_conj]; exact h⟩
  · omega

section
variable [Fintype κ] [Fintype ι]

omit [Fintype ι] in
/-- Every number of copies: the cubic anomaly of one copy vanishes. -/
theorem cubic_of_copies {N : ℕ} (hN : N ≠ 0) {F : κ → Field ι} (hA : AnomalyFree (copies N F)) : cb (content F) = 0 := by
  have := hA.color
  rw [sum_copies] at this
  exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 hN)

/-! ## At least three identical copies -/

/-- **Fifty-seven for at least three copies.** Let N be any number of identical copies, at least three. If the anomalies cancel, no mass
is allowed and the simple factors distinguish the content from its conjugate, there are at least 57 kinds of states. With 57 there are
exactly three copies, and the theory is the Standard Model. -/
theorem at_least_three {N : ℕ} (h3 : 3 ≤ N) {F : κ → Field ι} (hA : AnomalyFree (copies N F)) (h1 : OneTurn F) (hh : Handed (content F)) :
    57 ≤ 11 + Fintype.card ι + N * components F ∧
      (11 + Fintype.card ι + N * components F = 57 → N = 3 ∧ Fintype.card ι = 1 ∧ OneGeneration (content F)) := by
  rcases Nat.even_or_odd N with he | ho
  · have h12 := twelve_at_least (cubic_of_copies (by omega) hA) hh
    rw [← components_eq] at h12
    have h4 : 4 ≤ N := by obtain ⟨m, rfl⟩ := he; omega
    have : 4 * 12 ≤ N * components F := Nat.mul_le_mul h4 h12
    exact ⟨by omega, fun h => by omega⟩
  · obtain ⟨a, b⟩ := least_kinds ho hA h1 hh
    refine ⟨by omega, fun h => ?_⟩
    have hN : N = 3 := by omega
    exact ⟨hN, b.1 (by omega)⟩

/-- **Any prices.** A generator of the gauge algebra has the price g, a component of a fermion field the price f, and a real component of a
scalar field the price s, with g < 3 f and s < 2 f. For at least three identical copies, and with a scalar field that couples to a quark,
the price is at least 12 g + 45 f + 4 s. It has this value only for three copies, for the Standard Model with one scalar doublet. -/
theorem least_price {g f s : ℝ} (hg : 0 < g) (hf : 0 < f) (hs : 0 < s) (hgf : g < 3 * f) (hsf : s < 2 * f)
    {N : ℕ} (h3 : 3 ≤ N) {F : κ → Field ι} (hA : AnomalyFree (copies N F)) (h1 : OneTurn F) (hh : Handed (content F))
    {S : Multiset (Field ι)} (hq : QuarkMass (content F) S) :
    12 * g + 45 * f + 4 * s ≤ g * (11 + Fintype.card ι) + f * (N * components F) + s * scalars S ∧
      (g * (11 + Fintype.card ι) + f * (N * components F) + s * scalars S = 12 * g + 45 * f + 4 * s →
        N = 3 ∧ Fintype.card ι = 1 ∧ OneGeneration (content F) ∧ ∃ σ, S = {σ} ∧ σ.Is 0 0 1) := by
  have pos : 1 ≤ scalars S := by
    obtain ⟨-, -, -, -, σ, hσ, -⟩ := hq
    exact (realComponents_pos σ).trans (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hσ))
  have pos' : (1 : ℝ) ≤ scalars S := by exact_mod_cast pos
  have hι : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  -- a bound from lower bounds of the three numbers
  have bound : ∀ (d m r : ℕ), d ≤ Fintype.card ι → m ≤ N * components F → r ≤ scalars S →
      g * (11 + d) + f * m + s * r ≤ g * (11 + Fintype.card ι) + f * (N * components F) + s * scalars S := fun d m r h1 h2 h3 => by
    have h1' : (d : ℝ) ≤ Fintype.card ι := by exact_mod_cast h1
    have h2' : (m : ℝ) ≤ N * components F := by exact_mod_cast h2
    have h3' : (r : ℝ) ≤ scalars S := by exact_mod_cast h3
    have := mul_le_mul_of_nonneg_left h1' hg.le
    have := mul_le_mul_of_nonneg_left h2' hf.le
    have := mul_le_mul_of_nonneg_left h3' hs.le
    linarith
  have strict : 12 * g + 45 * f + 4 * s < g * (11 + Fintype.card ι) + f * (N * components F) + s * scalars S →
      12 * g + 45 * f + 4 * s ≤ g * (11 + Fintype.card ι) + f * (N * components F) + s * scalars S ∧
      (g * (11 + Fintype.card ι) + f * (N * components F) + s * scalars S = 12 * g + 45 * f + 4 * s →
        N = 3 ∧ Fintype.card ι = 1 ∧ OneGeneration (content F) ∧ ∃ σ, S = {σ} ∧ σ.Is 0 0 1) := fun h => ⟨h.le, fun he => absurd he h.ne'⟩
  rcases Nat.even_or_odd N with he | ho
  · have hc := cubic_of_copies (by omega) hA
    have h12 := twelve_at_least hc hh
    have h4 : 4 ≤ N := by obtain ⟨m, rfl⟩ := he; omega
    by_cases h13 : sz (content F) ≤ 13
    · have hs4 := four_are_needed (quarks_of_thirteen hc hh h13) hq
      rw [← components_eq] at h12
      have := bound 0 48 4 (Nat.zero_le _) (Nat.mul_le_mul h4 h12) hs4
      push_cast at this
      exact strict (by linarith)
    · rw [← components_eq] at h13
      have := bound 0 56 1 (Nat.zero_le _) (Nat.mul_le_mul h4 (show 14 ≤ components F by omega)) pos
      push_cast at this
      exact strict (by linarith)
  · obtain ⟨h15, hone⟩ := one_generation ho hA h1 hh
    by_cases h18 : 18 ≤ components F
    · have := bound 0 54 1 (Nat.zero_le _) (Nat.mul_le_mul h3 h18) pos
      push_cast at this
      exact strict (by linarith)
    have hι1 : 1 ≤ Fintype.card ι := by
      by_contra h0
      have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by omega)
      exact h18 (one_generation_without_charges ho hA h1 hh)
    by_cases h17 : components F = 17
    · have := bound 1 51 1 hι1 (Nat.mul_le_mul h3 h17.ge) pos
      push_cast at this
      exact strict (by linarith)
    · have hquarks : Quarks (content F) := by
        by_cases h16 : components F = 15
        · exact quarks_of_generation (hone.1 h16)
        · have hb := balanced_of_copies ho hA
          have hboth : FeelsBoth F := by
            rcases feels_both_or_twenty_seven _ (content F) rfl hb.cubic hh with ⟨f, hf, a, b⟩ | h27
            · obtain ⟨x, rfl⟩ := mem_content.1 hf
              exact ⟨x, a, b⟩
            · rw [← components_eq] at h27
              omega
          exact quarks_of_next (only_sixteen ho h3 ⟨hboth, hA, ⟨fun a b _ => h1 a.2 b.2, fun a h => absurd h (h1 a.2 a.2)⟩⟩ (by omega))
      have h4 := four_are_needed hquarks hq
      have hm : 45 ≤ N * components F := Nat.mul_le_mul h3 h15
      refine ⟨by have := bound 1 45 4 hι1 hm h4; push_cast at this; linarith, fun he => ?_⟩
      have e1 : Fintype.card ι = 1 := by
        by_contra hne
        have := bound 2 45 4 (by omega) hm h4
        push_cast at this
        linarith
      have e2 : N * components F = 45 := by
        by_contra hne
        have := bound 1 46 4 hι1 (by omega) h4
        push_cast at this
        linarith
      have e3 : scalars S = 4 := by
        by_contra hne
        have := bound 1 45 5 hι1 hm (by omega)
        push_cast at this
        linarith
      have hN : N = 3 := by
        by_contra hne
        have : 4 * 15 ≤ N * components F := Nat.mul_le_mul (by omega) h15
        omega
      subst hN
      obtain ⟨c1, c2, σ, c3, c4, -⟩ := (least_kinds_with_quark_masses ho le_rfl hA h1 hh hq).2 (by omega)
      exact ⟨rfl, c1, c2, σ, c3, c4⟩

/-- **Sixty-one for at least three copies.** All prices are equal to 1. -/
theorem at_least_three_with_a_scalar {N : ℕ} (h3 : 3 ≤ N) {F : κ → Field ι} (hA : AnomalyFree (copies N F)) (h1 : OneTurn F)
    (hh : Handed (content F)) {S : Multiset (Field ι)} (hq : QuarkMass (content F) S) :
    61 ≤ 11 + Fintype.card ι + N * components F + scalars S ∧
      (11 + Fintype.card ι + N * components F + scalars S = 61 →
        N = 3 ∧ Fintype.card ι = 1 ∧ OneGeneration (content F) ∧ ∃ σ, S = {σ} ∧ σ.Is 0 0 1) := by
  obtain ⟨a, b⟩ := least_price (g := 1) (f := 1) (s := 1) one_pos one_pos one_pos (by norm_num) (by norm_num) h3 hA h1 hh hq
  have e : (1 : ℝ) * (11 + Fintype.card ι) + 1 * (N * components F) + 1 * scalars S
      = ((11 + Fintype.card ι + N * components F + scalars S : ℕ) : ℝ) := by push_cast; ring
  rw [e] at a b
  refine ⟨?_, fun h => b (by rw [h]; norm_num)⟩
  have : ((61 : ℕ) : ℝ) ≤ ((11 + Fintype.card ι + N * components F + scalars S : ℕ) : ℝ) := by
    refine le_trans (le_of_eq ?_) a
    norm_num
  exact_mod_cast this

/-- **A hot gas.** In a gas of free particles at a high temperature a gauge field counts 2 for its two helicities, a component of a
fermion field 2 * 7/8, and a real scalar component 1. For at least three identical copies the least number of degrees of freedom is
106.75, and only the Standard Model with one scalar doublet has it. -/
theorem least_degrees_of_freedom {N : ℕ} (h3 : 3 ≤ N) {F : κ → Field ι} (hA : AnomalyFree (copies N F)) (h1 : OneTurn F)
    (hh : Handed (content F)) {S : Multiset (Field ι)} (hq : QuarkMass (content F) S) :
    106.75 ≤ 2 * (11 + (Fintype.card ι : ℝ)) + 7 / 8 * 2 * (N * components F) + scalars S ∧
      (2 * (11 + (Fintype.card ι : ℝ)) + 7 / 8 * 2 * (N * components F) + scalars S = 106.75 →
        N = 3 ∧ Fintype.card ι = 1 ∧ OneGeneration (content F) ∧ ∃ σ, S = {σ} ∧ σ.Is 0 0 1) := by
  obtain ⟨a, b⟩ := least_price (g := 2) (f := 7 / 8 * 2) (s := 1) (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num) h3 hA h1 hh hq
  rw [one_mul] at a b
  exact ⟨by refine le_trans (le_of_eq ?_) a; norm_num, fun h => b (by rw [h]; norm_num)⟩

/-! ## The budget -/

/-- **From Papers 1 and 5.** With at least three copies, forces that can change the amount of matter need a budget of 57 ε. With less than
58 ε there are exactly three copies, and the theory is the Standard Model. -/
theorem at_least_three_from_the_starting_point {R : Type} [DecidableEq R] {price : Finset R → ℝ} {C ε : ℝ} {N K : ℕ} {F : κ → Field ι}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : Set (V →ₗ[ℝ] V)} {J : V →ₗ[ℝ] V}
    (s : StartingPoint price C ε N K F G J) (h3 : 3 ≤ N) (change : MatterChanges (content F)) :
    ε * 57 ≤ C ∧ (C < ε * 58 → N = 3 ∧ Fintype.card ι = 1 ∧ OneGeneration (content F) ∧ K = 57) := by
  obtain ⟨a, b⟩ := at_least_three h3 s.anomalies (s.one_turn (by omega)) ((handed_iff_matter_changes _).2 change)
  have hk := s.kinds
  have lower : ε * 57 ≤ ε * K := mul_le_mul_of_nonneg_left (by exact_mod_cast a.trans hk) s.positive.le
  refine ⟨lower.trans s.budget, fun hlt => ?_⟩
  have hK : K < 58 := by
    have : ε * K < ε * 58 := s.budget.trans_lt hlt
    exact_mod_cast lt_of_mul_lt_mul_left this s.positive.le
  obtain ⟨c1, c2, c3⟩ := b (by omega)
  exact ⟨c1, c2, c3, by omega⟩

/-- The same with a scalar field that couples to a quark: 61 ε. -/
theorem sixty_one_from_the_starting_point {R : Type} [DecidableEq R] {price : Finset R → ℝ} {C ε : ℝ} {N K : ℕ} {F : κ → Field ι}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : Set (V →ₗ[ℝ] V)} {J : V →ₗ[ℝ] V}
    (s : StartingPoint price C ε N K F G J) (h3 : 3 ≤ N) (change : MatterChanges (content F)) {S : Multiset (Field ι)}
    (hK : 11 + Fintype.card ι + N * components F + scalars S ≤ K) (mass : QuarkMass (content F) S) :
    ε * 61 ≤ C ∧ (C < ε * 62 → N = 3 ∧ Fintype.card ι = 1 ∧ OneGeneration (content F) ∧ (∃ σ, S = {σ} ∧ σ.Is 0 0 1) ∧ K = 61) := by
  obtain ⟨a, b⟩ := at_least_three_with_a_scalar h3 s.anomalies (s.one_turn (by omega)) ((handed_iff_matter_changes _).2 change) mass
  have lower : ε * 61 ≤ ε * K := mul_le_mul_of_nonneg_left (by exact_mod_cast a.trans hK) s.positive.le
  refine ⟨lower.trans s.budget, fun hlt => ?_⟩
  have hK' : K < 62 := by
    have : ε * K < ε * 62 := s.budget.trans_lt hlt
    exact_mod_cast lt_of_mul_lt_mul_left this s.positive.le
  obtain ⟨c1, c2, c3, c4⟩ := b (by omega)
  exact ⟨c1, c2, c3, c4, by omega⟩

/-! ## Copies that agree only under the simple factors -/

omit [Fintype ι] in
theorem cubic_of_alike {N : ℕ} (hN : N ≠ 0) {F : Fin N → κ → Field ι} (hA : AnomalyFree (together F)) (hal : Alike F) (o : Fin N) :
    cb (content (neutral (F o))) = 0 := by
  have h : ∑ x, (copies N (neutral (F o)) x).cubic = 0 := by
    rw [← hA.color]
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨h1, h2, h3⟩ := hal o x.1 x.2
    simp only [copies, neutral, together, Field.cubic, h1, h2, h3]
  rw [sum_copies] at h
  exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hN)

omit [Fintype ι] in
theorem twelve_of_alike {N : ℕ} (hN : N ≠ 0) {F : Fin N → κ → Field ι} (hA : AnomalyFree (together F)) (hal : Alike F) (o : Fin N)
    (hh : Handed (content (F o))) : 12 ≤ components (F o) := by
  rw [← components_neutral, components_eq]
  exact twelve_at_least (cubic_of_alike hN hA hal o) (handed_neutral hh)

/-- **Fifty-four for at least three copies** that agree under SU(3) and SU(2). -/
theorem at_least_three_alike {N : ℕ} (h3 : 3 ≤ N) {F : Fin N → κ → Field ι} (hal : Alike F) (hA : AnomalyFree (together F))
    (hm : NoMass (together F)) (o : Fin N) (hh : Handed (content (F o))) :
    54 ≤ 11 + Fintype.card ι + N * components (F o) := by
  rcases Nat.even_or_odd N with he | ho
  · have h4 : 4 ≤ N := by obtain ⟨m, rfl⟩ := he; omega
    have : 4 * 12 ≤ N * components (F o) := Nat.mul_le_mul h4 (twelve_of_alike (by omega) hA hal o hh)
    omega
  · have := (least_kinds_of_alike_copies ho h3 hal hA hm o hh).2
    omega

/-- **Sixty-one for at least three copies** that agree under SU(3) and SU(2), if scalar fields give mass to all quarks. With 61 there are
exactly three copies. -/
theorem at_least_three_alike_with_masses {N : ℕ} (h3 : 3 ≤ N) {F : Fin N → κ → Field ι} (hal : Alike F) (hA : AnomalyFree (together F))
    (hm : NoMass (together F)) (o : Fin N) (hh : Handed (content (F o))) {S : Multiset (Field ι)} (hS : AllQuarksMassive (together F) S) :
    61 ≤ 11 + Fintype.card ι + N * components (F o) + scalars S ∧
      (11 + Fintype.card ι + N * components (F o) + scalars S = 61 → N = 3 ∧ Fintype.card ι = 1 ∧ components (F o) = 15) := by
  have h4s : 4 ≤ scalars S := by
    obtain ⟨σ, hσ, h1⟩ := hS.1
    rw [← four_of_doublet h1]
    exact Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hσ)
  have h12 := twelve_of_alike (by omega) hA hal o hh
  by_cases h5 : 5 ≤ N
  · have : 5 * 12 ≤ N * components (F o) := Nat.mul_le_mul h5 h12
    exact ⟨by omega, fun h => by omega⟩
  by_cases h4 : N = 4
  · subst h4
    exact ⟨by omega, fun h => by omega⟩
  have hN : N = 3 := by omega
  subst hN
  have hs : ∀ i j, components (F i) = components (F j) := fun i j => by
    refine Finset.sum_congr rfl fun a _ => ?_
    obtain ⟨x, y, z⟩ := hal i j a
    simp only [Field.size, x, y, z]
  have hh0 : Handed (content (F 0)) := by
    obtain ⟨p, q, t, h⟩ := hh
    have e : ∀ p q t, number (content (F 0)) p q t = number (content (F o)) p q t := fun p q t => by
      simp only [number, content, Multiset.countP_map]
      congr 1
      refine Multiset.filter_congr fun a _ => ?_
      obtain ⟨x, y, z⟩ := hal 0 o a
      rw [x, y, z]
    exact ⟨p, q, t, by rw [e, e]; exact h⟩
  obtain ⟨a, b⟩ := sixty_one_without_equal_charges hal hA hm hh0 hS
  rw [hs 0 o] at a b
  exact ⟨a, fun h => ⟨rfl, (b h).1, (b h).2.1⟩⟩
end

/-! ## The charges of three generations -/

/-- Three generations whose charges may differ: (3,2), two antitriplets, the doublet without color and the singlet of each copy. -/
def threeGenerations (Q : Fin 3 → ι → ℝ) (a : Fin 3 → Bool → ι → ℝ) (L e : Fin 3 → ι → ℝ) (c : Fin 3) : Fin 5 → Field ι :=
  ![⟨1, 0, 1, Q c⟩, ⟨0, 1, 0, a c true⟩, ⟨0, 1, 0, a c false⟩, ⟨0, 0, 1, L c⟩, ⟨0, 0, 0, e c⟩]

/-- **The charges are those of the Standard Model up to differences of flavors.** Let one scalar doublet of the charge h give mass to all
quarks and to the three charged leptons. Then the charges are the hypercharges with 3 v = h, changed by numbers `y c` for the quarks of the
three copies that add to zero, and by `x`, `-x` and 0 for the leptons. -/
theorem the_charges {Q : Fin 3 → ι → ℝ} {a : Fin 3 → Bool → ι → ℝ} {L e : Fin 3 → ι → ℝ}
    (hA : AnomalyFree (together (threeGenerations Q a L e))) (hm : NoMass (together (threeGenerations Q a L e))) {h : ι → ℝ}
    (π : Equiv.Perm (Fin 3 × Bool)) (quarks : ∀ r i, Q r.1 i + a (π r).1 (π r).2 i + (if r.2 then h i else -h i) = 0)
    (ρ : Equiv.Perm (Fin 3)) (leptons : ∀ c i, L c i + e (ρ c) i - h i = 0) :
    (∃ i, h i ≠ 0) ∧ (∀ i, ∑ c, Q c i = h i) ∧ (∀ i, ∑ c, (L c i + h i) = 0) ∧
      ∃ b d, b ≠ d ∧ (∀ i, L b i + h i = -(L d i + h i)) ∧ ∀ c, c ≠ b → c ≠ d → ∀ i, L c i = -h i := by
  have hsumA : ∀ g : (ι → ℝ) → ℝ, ∑ c, (g (a c true) + g (a c false)) = ∑ c, (g (fun i => -Q c i - h i) + g (fun i => -Q c i + h i)) := fun g => by
    have h1 : ∑ c, (g (a c true) + g (a c false)) = ∑ r : Fin 3 × Bool, g (a r.1 r.2) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun c _ => by simp
    have h2 : ∑ c, (g (fun i => -Q c i - h i) + g (fun i => -Q c i + h i)) = ∑ r : Fin 3 × Bool, g (fun i => -Q r.1 i - (if r.2 then h i else -h i)) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun c _ => by simp
    rw [h1, h2, ← Equiv.sum_comp π (fun r => g (a r.1 r.2))]
    refine Finset.sum_congr rfl fun r _ => congrArg g (funext fun i => ?_)
    linarith [quarks r i]
  have hsumE : ∀ g : (ι → ℝ) → ℝ, ∑ c, g (e c) = ∑ c, g (fun i => h i - L c i) := fun g => by
    rw [← Equiv.sum_comp ρ (fun c => g (e c))]
    refine Finset.sum_congr rfl fun c _ => congrArg g (funext fun i => ?_)
    linarith [leptons c i]
  have key : ∀ w : Field ι → ℝ, ∑ x, w (together (threeGenerations Q a L e) x) =
      ∑ c, (w ⟨1, 0, 1, Q c⟩ + w ⟨0, 1, 0, a c true⟩ + w ⟨0, 1, 0, a c false⟩ + w ⟨0, 0, 1, L c⟩ + w ⟨0, 0, 0, e c⟩) := fun w => by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fin.sum_univ_five]
    rfl
  have hw : ∀ i, 3 * ∑ c, Q c i + ∑ c, L c i = 0 := fun i => by
    have := hA.weak i
    rw [key (fun f => (f.doublets : ℝ) * f.y i)] at this
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [← this]
    refine Finset.sum_congr rfl fun c _ => ?_
    norm_num [Field.doublets, colorDim, weakIndex]
  have hgr : ∀ i, 6 * ∑ c, Q c i + 3 * ∑ c, (a c true i + a c false i) + 2 * ∑ c, L c i + ∑ c, e c i = 0 := fun i => by
    have := hA.gravity i
    rw [key (fun f => (f.size : ℝ) * f.y i)] at this
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [← this]
    refine Finset.sum_congr rfl fun c _ => ?_
    norm_num [Field.size, colorDim]
    ring
  have hcu : ∀ i j k, 6 * ∑ c, Q c i * Q c j * Q c k + 3 * ∑ c, (a c true i * a c true j * a c true k + a c false i * a c false j * a c false k)
      + 2 * ∑ c, L c i * L c j * L c k + ∑ c, e c i * e c j * e c k = 0 := fun i j k => by
    have := hA.charges i j k
    rw [key (fun f => (f.size : ℝ) * (f.y i * f.y j * f.y k))] at this
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [← this]
    refine Finset.sum_congr rfl fun c _ => ?_
    norm_num [Field.size, colorDim]
    ring
  have hQ : ∀ i, ∑ c, Q c i = h i := fun i => by
    have h1 := hw i
    have h2 := hgr i
    rw [hsumA (fun y => y i), hsumE (fun y => y i)] at h2
    simp only [Fin.sum_univ_three] at h1 h2 ⊢
    linarith
  have hx : ∀ i, ∑ c, (L c i + h i) = 0 := fun i => by
    have h1 := hw i
    have h2 := hQ i
    simp only [Fin.sum_univ_three] at h1 h2 ⊢
    linarith
  have hx3 : ∀ i j k, ∑ c, (L c i + h i) * (L c j + h j) * (L c k + h k) = 0 := fun i j k => by
    have h1 := hcu i j k
    rw [hsumA (fun y => y i * y j * y k), hsumE (fun y => y i * y j * y k)] at h1
    have qi := hQ i
    have qj := hQ j
    have qk := hQ k
    have li := hx i
    have lj := hx j
    have lk := hx k
    simp only [Fin.sum_univ_three] at h1 qi qj qk li lj lk ⊢
    linear_combination h1 + 6 * h j * h k * qi + 6 * h i * h k * qj + 6 * h i * h j * qk + 2 * h j * h k * li + 2 * h i * h k * lj + 2 * h i * h j * lk
  obtain ⟨b, d, hbd, hop⟩ := two_are_opposite (l := fun c i => L c i + h i) hx hx3
  refine ⟨?_, hQ, hx, d, b, hbd.symm, hop, fun c hc1 hc2 i => ?_⟩
  · by_contra h0
    push Not at h0
    refine hm.pair (b, 3) (d, 3) (fun hh => hbd (Prod.mk.inj hh).1) ⟨rfl, rfl, rfl, fun i => ?_⟩
    have h5 : L d i + h i = -(L b i + h i) := hop i
    rw [h0 i, add_zero, add_zero] at h5
    exact h5
  · have h1 := hx i
    have h2 : L d i + h i = -(L b i + h i) := hop i
    have : ∑ c, (L c i + h i) = (L b i + h i) + (L d i + h i) + (L c i + h i) := by
      have hu : (Finset.univ : Finset (Fin 3)) = {b, d, c} := by
        ext z
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        omega
      rw [hu, Finset.sum_insert (by simp [hbd, Ne.symm hc2]), Finset.sum_insert (by simp [Ne.symm hc1]), Finset.sum_singleton]
      ring
    rw [this] at h1
    linarith

end Paper2
