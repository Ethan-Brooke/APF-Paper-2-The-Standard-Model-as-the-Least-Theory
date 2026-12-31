/-
The number 61: the least theory whose forces can change the amount of matter and whose quarks obtain mass.

The forces allow no mass of the fields that are counted. If a field with a complex representation of SU(3) obtains mass, a scalar field has
to supply it, by a coupling to this field and a second one. Of such a coupling only the following is used: the centers of SU(3) and SU(2)
and the charges act trivially on an invariant. The scalar field may have any representation, and there may be any number of scalar fields.

Then there are at least 16 + 15 N kinds of states, for three copies 61. Only the Standard Model with one complex scalar doublet has this number.
-/
import FromPapers1And5

set_option autoImplicit false

namespace Paper2

open Classical in
/-- The number of real components of a scalar field: that of the components if the representation is real, and twice this number otherwise. -/
noncomputable def realComponents {ι : Type} (σ : Field ι) : ℕ := if IsConj σ σ ∧ Even σ.t then σ.size else 2 * σ.size

/-- The number of real components of all scalar fields. -/
noncomputable def scalars {ι : Type} (S : Multiset (Field ι)) : ℕ := (S.map realComponents).sum

/-- What an invariant coupling of three fields requires: the center of SU(3), the center of SU(2) and the charges act trivially on it. -/
def CouplesToScalar {ι : Type} (f g σ : Field ι) : Prop :=
  (3 : ℤ) ∣ ((f.p : ℤ) - f.q) + ((g.p : ℤ) - g.q) + ((σ.p : ℤ) - σ.q) ∧ Even (f.t + g.t + σ.t) ∧ ∀ i, f.y i + g.y i + σ.y i = 0

/-- **A quark obtains mass.** A field of the content with a complex representation of SU(3), a second field of the content and a scalar field
or its conjugate have an invariant coupling. -/
def QuarkMass {ι : Type} (M S : Multiset (Field ι)) : Prop :=
  ∃ f ∈ M, ∃ g ∈ M, ∃ σ ∈ S, f.p ≠ f.q ∧ (CouplesToScalar f g σ ∨ CouplesToScalar f g σ.conj)

variable {ι : Type}

theorem realComponents_pos (σ : Field ι) : 1 ≤ realComponents σ := by
  have := one_le_size σ
  unfold realComponents
  split_ifs <;> omega

/-- A scalar field with at most three real components has no color and an odd dimension under SU(2). -/
theorem small_scalar {σ : Field ι} (h : realComponents σ ≤ 3) : σ.p = 0 ∧ σ.q = 0 ∧ Even σ.t := by
  have hs := one_le_size σ
  have hd := le_colorDim σ.p σ.q
  have hsize : σ.size = colorDim σ.p σ.q * (σ.t + 1) := rfl
  unfold realComponents at h
  split_ifs at h with hr
  · obtain ⟨⟨hpq, -⟩, ht⟩ := hr
    have h1 : colorDim σ.p σ.q ≤ 3 := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (hsize ▸ h)
    have h2 : σ.p + σ.q < 2 := by
      by_contra hc
      have : 3 * 4 / 2 ≤ (σ.p + σ.q + 1) * (σ.p + σ.q + 2) / 2 := Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
      omega
    exact ⟨by omega, by omega, ht⟩
  · have hle : σ.size ≤ 1 := by omega
    have h1 : colorDim σ.p σ.q ≤ 1 := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (hsize ▸ hle)
    have h2 : σ.p + σ.q < 1 := by
      by_contra hc
      have : 2 * 3 / 2 ≤ (σ.p + σ.q + 1) * (σ.p + σ.q + 2) / 2 := Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
      omega
    have h3 : σ.t + 1 ≤ 1 := by
      have := one_le_colorDim σ.p σ.q
      calc σ.t + 1 ≤ colorDim σ.p σ.q * (σ.t + 1) := Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ 1 := hsize ▸ hle
    exact ⟨by omega, by omega, by rw [show σ.t = 0 by omega]; exact Even.zero⟩

/-- A scalar field with four real components is without color. If its dimension under SU(2) is even, it is a complex doublet. -/
theorem four_components {σ : Field ι} (h : realComponents σ = 4) (ht : ¬ Even σ.t) : σ.Is 0 0 1 := by
  have hsize : σ.size = colorDim σ.p σ.q * (σ.t + 1) := rfl
  have hd := le_colorDim σ.p σ.q
  unfold realComponents at h
  rw [if_neg fun hr => ht hr.2] at h
  have h2 : colorDim σ.p σ.q * (σ.t + 1) = 2 := by omega
  have t1 : 1 ≤ σ.t := by
    by_contra hc
    exact ht (by rw [show σ.t = 0 by omega]; exact Even.zero)
  have c1 := one_le_colorDim σ.p σ.q
  have h3 : colorDim σ.p σ.q = 1 := by nlinarith
  have h4 : σ.p + σ.q < 1 := by
    by_contra hc
    have : 2 * 3 / 2 ≤ (σ.p + σ.q + 1) * (σ.p + σ.q + 2) / 2 := Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    omega
  rw [h3] at h2
  exact ⟨by omega, by omega, by omega⟩

/-- The fields with color are quark doublets and antitriplets without weak isospin, or the conjugates of these. -/
def Quarks (M : Multiset (Field ι)) : Prop :=
  (∀ f ∈ M, (f.p = 0 ∧ f.q = 0) ∨ f.Is 1 0 1 ∨ f.Is 0 1 0) ∨ ∀ f ∈ M, (f.p = 0 ∧ f.q = 0) ∨ f.Is 0 1 1 ∨ f.Is 1 0 0

theorem quarks_of_conj {M : Multiset (Field ι)} (h : ∀ f ∈ M.map Field.conj, (f.p = 0 ∧ f.q = 0) ∨ f.Is 1 0 1 ∨ f.Is 0 1 0) : Quarks M := by
  refine Or.inr fun f hf => ?_
  rcases h f.conj (Multiset.mem_map_of_mem _ hf) with h | h | h
  · exact Or.inl ⟨h.2, h.1⟩
  · exact Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)
  · exact Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2⟩)

theorem quarks_of_generation {M : Multiset (Field ι)} (h : OneGeneration M) : Quarks M := by
  have key : ∀ M : Multiset (Field ι), IsGeneration M → ∀ f ∈ M, (f.p = 0 ∧ f.q = 0) ∨ f.Is 1 0 1 ∨ f.Is 0 1 0 := by
    rintro _ ⟨Q, u, d, l, e, v, rfl, hQ, hu, hd, hl, he, -⟩ f hf
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl hQ)
    · exact Or.inr (Or.inr hu)
    · exact Or.inr (Or.inr hd)
    · exact Or.inl ⟨hl.1, hl.2.1⟩
    · exact Or.inl ⟨he.1, he.2.1⟩
  rcases h with h | h
  · exact Or.inl (key _ h)
  · exact quarks_of_conj (key _ h)

theorem quarks_of_next {M : Multiset (Field ι)} (h : IsNext M ∨ IsNext (M.map Field.conj)) : Quarks M := by
  have key : ∀ M : Multiset (Field ι), IsNext M → ∀ f ∈ M, (f.p = 0 ∧ f.q = 0) ∨ f.Is 1 0 1 ∨ f.Is 0 1 0 := by
    rintro _ ⟨Q, u, d, l, e, n, v, w, rfl, hQ, hu, hd, hl, he, hn, -⟩ f hf
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl hQ)
    · exact Or.inr (Or.inr hu)
    · exact Or.inr (Or.inr hd)
    · exact Or.inl ⟨hl.1, hl.2.1⟩
    · exact Or.inl ⟨he.1, he.2.1⟩
    · exact Or.inl ⟨hn.1, hn.2.1⟩
  rcases h with h | h
  · exact Or.inl (key _ h)
  · exact quarks_of_conj (key _ h)

/-- The second field in a coupling of a quark with a scalar field without color is the other kind of quark, so that the scalar field has an
even dimension under SU(2). -/
theorem not_even {M : Multiset (Field ι)} (hM : Quarks M) {f g σ : Field ι} (hf : f ∈ M) (hg : g ∈ M) (hpq : f.p ≠ f.q) (h0 : σ.p = 0 ∧ σ.q = 0)
    (h : CouplesToScalar f g σ) : ¬ Even σ.t := by
  obtain ⟨h3, h2, -⟩ := h
  rw [h0.1, h0.2] at h3
  intro he
  have hfg : Even (f.t + g.t) := (Nat.even_add.1 h2).2 he
  rcases hM with hM | hM <;>
  · rcases hM f hf with a | a | a
    · exact hpq (a.1.trans a.2.symm)
    all_goals
      rcases hM g hg with b | b | b
      all_goals
        obtain ⟨a1, a2, a3⟩ := a
        first
          | (obtain ⟨b1, b2⟩ := b; rw [a1, a2, b1, b2] at h3; revert h3; decide)
          | (obtain ⟨b1, b2, b3⟩ := b; rw [a1, a2, b1, b2] at h3; rw [a3, b3] at hfg; revert h3 hfg; decide)

/-- **A quark mass needs four scalar components.** -/
theorem four_are_needed {M S : Multiset (Field ι)} (hM : Quarks M) (h : QuarkMass M S) : 4 ≤ scalars S := by
  obtain ⟨f, hf, g, hg, σ, hσ, hpq, hc⟩ := h
  have hle : realComponents σ ≤ scalars S := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hσ)
  by_contra hn
  obtain ⟨h1, h2, h3⟩ := small_scalar (σ := σ) (by omega)
  rcases hc with hc | hc
  · exact not_even hM hf hg hpq ⟨h1, h2⟩ hc h3
  · exact not_even hM hf hg hpq (σ := σ.conj) ⟨h2, h1⟩ hc h3

/-- **The charge of the scalar field.** In a generation a scalar field without color that gives mass to a quark has the charge 3 or -3 times that of
the quark doublet. -/
theorem charge_of_the_doublet {M : Multiset (Field ι)} (hM : OneGeneration M) {f g σ : Field ι} (hf : f ∈ M) (hg : g ∈ M) (hpq : f.p ≠ f.q)
    (h0 : σ.p = 0 ∧ σ.q = 0) (h : CouplesToScalar f g σ) :
    ∃ Q ∈ M, (Q.Is 1 0 1 ∨ Q.Is 0 1 1) ∧ ((∀ i, σ.y i = 3 * Q.y i) ∨ ∀ i, σ.y i = -3 * Q.y i) := by
  have key : ∀ (M : Multiset (Field ι)), IsGeneration M → ∀ f ∈ M, ∀ g ∈ M, ∀ σ : Field ι, f.p ≠ f.q → σ.p = 0 ∧ σ.q = 0 → CouplesToScalar f g σ →
      ∃ Q ∈ M, Q.Is 1 0 1 ∧ ((∀ i, σ.y i = 3 * Q.y i) ∨ ∀ i, σ.y i = -3 * Q.y i) := by
    rintro _ ⟨Q, u, d, l, e, v, rfl, hQ, hu, hd, hl, he, -, hy⟩ f hf g hg σ hpq h0 ⟨h3, -, hc⟩
    refine ⟨Q, by simp, hQ, ?_⟩
    rw [h0.1, h0.2] at h3
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hf hg
    have bad : ∀ {a b c d : ℕ}, f.p = a → f.q = b → g.p = c → g.q = d →
        ¬ (3 : ℤ) ∣ ((a : ℤ) - b) + ((c : ℤ) - d) + (((0 : ℕ) : ℤ) - (0 : ℕ)) → False := fun h1 h2 h3' h4 hn => by
      rw [h1, h2, h3', h4] at h3
      exact hn h3
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd (hl.1.trans hl.2.1.symm) hpq
      | exact absurd (he.1.trans he.2.1.symm) hpq
      | (left; intro i; have := hc i; have := hy i; linarith)
      | (right; intro i; have := hc i; have := hy i; linarith)
      | exact (bad hQ.1 hQ.2.1 hQ.1 hQ.2.1 (by decide)).elim
      | exact (bad hQ.1 hQ.2.1 hl.1 hl.2.1 (by decide)).elim
      | exact (bad hQ.1 hQ.2.1 he.1 he.2.1 (by decide)).elim
      | exact (bad hu.1 hu.2.1 hu.1 hu.2.1 (by decide)).elim
      | exact (bad hu.1 hu.2.1 hd.1 hd.2.1 (by decide)).elim
      | exact (bad hu.1 hu.2.1 hl.1 hl.2.1 (by decide)).elim
      | exact (bad hu.1 hu.2.1 he.1 he.2.1 (by decide)).elim
      | exact (bad hd.1 hd.2.1 hu.1 hu.2.1 (by decide)).elim
      | exact (bad hd.1 hd.2.1 hd.1 hd.2.1 (by decide)).elim
      | exact (bad hd.1 hd.2.1 hl.1 hl.2.1 (by decide)).elim
      | exact (bad hd.1 hd.2.1 he.1 he.2.1 (by decide)).elim
  rcases hM with hM | hM
  · obtain ⟨Q, hQ, h1, h2⟩ := key M hM f hf g hg σ hpq h0 h
    exact ⟨Q, hQ, Or.inl h1, h2⟩
  · obtain ⟨h3, h2, hc⟩ := h
    have h' : CouplesToScalar f.conj g.conj σ.conj := by
      refine ⟨?_, h2, fun i => ?_⟩
      · obtain ⟨k, hk⟩ := h3
        refine ⟨-k, ?_⟩
        change ((f.q : ℤ) - f.p) + ((g.q : ℤ) - g.p) + ((σ.q : ℤ) - σ.p) = 3 * -k
        linarith
      · change -f.y i + -g.y i + -σ.y i = 0
        linarith [hc i]
    obtain ⟨Q', hQ', h1, h4⟩ := key _ hM _ (Multiset.mem_map_of_mem _ hf) _ (Multiset.mem_map_of_mem _ hg) σ.conj (fun h => hpq h.symm) ⟨h0.2, h0.1⟩ h'
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hQ'
    refine ⟨Q, hQ, Or.inr ⟨h1.2.1, h1.1, h1.2.2⟩, h4.imp (fun h i => ?_) (fun h i => ?_)⟩
    · have : -σ.y i = 3 * -Q.y i := h i
      linarith
    · have : -σ.y i = -3 * -Q.y i := h i
      linarith

/-- **The numbers with a scalar field.** -/
theorem least_kinds_with_quark_masses {κ : Type} [Fintype κ] [Fintype ι] {N : ℕ} (hodd : Odd N) (h3 : 3 ≤ N) {F : κ → Field ι}
    (hA : AnomalyFree (copies N F)) (h1 : OneTurn F) (hh : Handed (content F)) {S : Multiset (Field ι)} (hq : QuarkMass (content F) S) :
    16 + 15 * N ≤ 11 + Fintype.card ι + N * components F + scalars S ∧
      (11 + Fintype.card ι + N * components F + scalars S = 16 + 15 * N → Fintype.card ι = 1 ∧ OneGeneration (content F) ∧ ∃ σ, S = {σ} ∧ σ.Is 0 0 1 ∧ ∃ Q ∈ content F, (Q.Is 1 0 1 ∨ Q.Is 0 1 1) ∧ ((∀ i, σ.y i = 3 * Q.y i) ∨ ∀ i, σ.y i = -3 * Q.y i)) := by
  obtain ⟨hk, hk'⟩ := least_kinds hodd hA h1 hh
  have pos : 1 ≤ scalars S := by
    obtain ⟨-, -, -, -, σ, hσ, -⟩ := hq
    exact (realComponents_pos σ).trans (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hσ))
  by_cases big : 16 + 15 * N ≤ 11 + Fintype.card ι + N * components F
  · exact ⟨by omega, fun he => by omega⟩
  obtain ⟨h15, hone⟩ := one_generation hodd hA h1 hh
  have hn17 : components F < 17 := by
    by_contra hc
    have : N * 17 ≤ N * components F := Nat.mul_le_mul_left N (by omega)
    omega
  have hquarks : Quarks (content F) := by
    by_cases h16 : components F = 15
    · exact quarks_of_generation (hone.1 h16)
    · have hb := balanced_of_copies hodd hA
      have hboth : FeelsBoth F := by
        rcases feels_both_or_twenty_seven _ (content F) rfl hb.cubic hh with ⟨f, hf, a, b⟩ | h27
        · obtain ⟨x, rfl⟩ := mem_content.1 hf
          exact ⟨x, a, b⟩
        · rw [← components_eq] at h27
          omega
      exact quarks_of_next (only_sixteen hodd h3 ⟨hboth, hA, ⟨fun a b _ => h1 a.2 b.2, fun a h => absurd h (h1 a.2 a.2)⟩⟩ (by omega))
  have h4 := four_are_needed hquarks hq
  refine ⟨by omega, fun he => ?_⟩
  have hs : scalars S = 4 := by omega
  obtain ⟨c1, c2⟩ := hk'.1 (by omega)
  refine ⟨c1, c2, ?_⟩
  obtain ⟨f, hf, g, hg, σ, hσ, hpq, hc⟩ := hq
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hσ
  have hsum : scalars (σ ::ₘ R) = realComponents σ + scalars R := by simp [scalars]
  have hσ4 : 4 ≤ realComponents σ := by
    have := four_are_needed (S := {σ}) hquarks ⟨f, hf, g, hg, σ, Multiset.mem_singleton_self σ, hpq, hc⟩
    simpa [scalars] using this
  have hR : R = 0 := by
    by_contra hne
    obtain ⟨τ, hτ⟩ := Multiset.exists_mem_of_ne_zero hne
    have : realComponents τ ≤ scalars R := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ hτ)
    have := realComponents_pos τ
    omega
  subst hR
  have h4' : realComponents σ = 4 := by
    have : scalars (0 : Multiset (Field ι)) = 0 := by simp [scalars]
    omega
  -- a field without color, since four real components are too few for a color
  have hcol : σ.p = 0 ∧ σ.q = 0 := by
    have hsize : σ.size = colorDim σ.p σ.q * (σ.t + 1) := rfl
    have hd := le_colorDim σ.p σ.q
    have hle : colorDim σ.p σ.q ≤ 4 ∧ (¬ (IsConj σ σ ∧ Even σ.t) → colorDim σ.p σ.q ≤ 2) := by
      have hc := Nat.le_mul_of_pos_right (colorDim σ.p σ.q) (Nat.succ_pos σ.t)
      rw [Nat.succ_eq_add_one, ← hsize] at hc
      unfold realComponents at h4'
      split_ifs at h4' with hr
      · exact ⟨by omega, fun h => absurd hr h⟩
      · exact ⟨by omega, fun _ => by omega⟩
    have h2 : σ.p + σ.q < 2 := by
      by_contra hc
      have : 3 * 4 / 2 ≤ (σ.p + σ.q + 1) * (σ.p + σ.q + 2) / 2 := Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
      omega
    by_cases hr : IsConj σ σ ∧ Even σ.t
    · have := hr.1.1
      omega
    · have h5 := hle.2 hr
      by_contra hne
      have : 2 * 3 / 2 ≤ (σ.p + σ.q + 1) * (σ.p + σ.q + 2) / 2 := Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
      omega
  refine ⟨σ, rfl, four_components h4' ?_, ?_⟩
  · rcases hc with hc | hc
    · exact not_even hquarks hf hg hpq hcol hc
    · exact not_even hquarks hf hg hpq (σ := σ.conj) ⟨hcol.2, hcol.1⟩ hc
  · rcases hc with hc | hc
    · exact charge_of_the_doublet c2 hf hg hpq hcol hc
    · obtain ⟨Q, hQ, h1, h2⟩ := charge_of_the_doublet c2 hf hg hpq (σ := σ.conj) ⟨hcol.2, hcol.1⟩ hc
      refine ⟨Q, hQ, h1, h2.symm.imp (fun h i => ?_) (fun h i => ?_)⟩
      · have : -σ.y i = -3 * Q.y i := h i
        linarith
      · have : -σ.y i = 3 * Q.y i := h i
        linarith

/-- **The number 61 from the starting point.** From Papers 1 and 5, for an odd number N of copies: if the forces can change the amount of matter
and a scalar field gives mass to a quark, the budget is at least (16 + 15 N) ε, for three copies 61 ε. If it is smaller than (17 + 15 N) ε,
the theory is the Standard Model with N generations and one complex scalar doublet, and has no further kinds. -/
theorem the_number_sixty_one {R : Type} [DecidableEq R] {price : Finset R → ℝ} {C ε : ℝ} {κ : Type} [Fintype ι] [Fintype κ] {N K : ℕ} {F : κ → Field ι}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : Set (V →ₗ[ℝ] V)} {J : V →ₗ[ℝ] V}
    (s : StartingPoint price C ε N K F G J) (hodd : Odd N) (h2 : 2 ≤ N) (change : MatterChanges (content F))
    {S : Multiset (Field ι)} (hK : 11 + Fintype.card ι + N * components F + scalars S ≤ K) (mass : QuarkMass (content F) S) :
    ε * (16 + 15 * N) ≤ C ∧ (C < ε * (17 + 15 * N) →
      Fintype.card ι = 1 ∧ OneGeneration (content F) ∧ (∃ σ, S = {σ} ∧ σ.Is 0 0 1 ∧ ∃ Q ∈ content F, (Q.Is 1 0 1 ∨ Q.Is 0 1 1) ∧ ((∀ i, σ.y i = 3 * Q.y i) ∨ ∀ i, σ.y i = -3 * Q.y i)) ∧ K = 16 + 15 * N) := by
  have h3 : 3 ≤ N := by obtain ⟨m, rfl⟩ := hodd; omega
  have pos := s.positive
  obtain ⟨a, b⟩ := least_kinds_with_quark_masses hodd h3 s.anomalies (s.one_turn h2) ((handed_iff_matter_changes _).2 change) mass
  have lower : ε * (16 + 15 * N) ≤ ε * K := mul_le_mul_of_nonneg_left (by exact_mod_cast a.trans hK) pos.le
  refine ⟨lower.trans s.budget, fun hlt => ?_⟩
  have hK' : K < 17 + 15 * N := by
    have : ε * K < ε * (17 + 15 * N) := s.budget.trans_lt hlt
    exact_mod_cast lt_of_mul_lt_mul_left this pos.le
  obtain ⟨c1, c2, c3⟩ := b (by omega)
  exact ⟨c1, c2, c3, by omega⟩

/-- The scalar doublet of the Standard Model, with the charge 3 where Q has the charge 1. -/
def higgs : Field (Fin 1) := ⟨0, 0, 1, fun _ => 3⟩

/-- **It is attained.** The Standard Model with N generations and the scalar doublet satisfies all conditions with the budget (16 + 15 N) ε. -/
theorem the_number_is_attained {ε : ℝ} (pos : 0 < ε) (N : ℕ) :
    StartingPoint (fun A : Finset (Fin (16 + 15 * N)) => ε * A.card) (ε * (16 + 15 * N)) ε N (16 + 15 * N) (generation fun _ : Fin 1 => (1 : ℝ))
      standardForces theNumberI ∧ MatterChanges (content (generation fun _ : Fin 1 => (1 : ℝ))) ∧
      QuarkMass (content (generation fun _ : Fin 1 => (1 : ℝ))) {higgs} ∧
      11 + Fintype.card (Fin 1) + N * components (generation fun _ : Fin 1 => (1 : ℝ)) + scalars {higgs} = 16 + 15 * N := by
  obtain ⟨h, change⟩ := the_standard_model_meets_it pos N
  have hh : scalars {higgs} = 4 := by
    have : ¬ (IsConj higgs higgs ∧ Even higgs.t) := fun h => absurd h.2 (by decide)
    simp only [scalars, Multiset.map_singleton, Multiset.sum_singleton, realComponents, if_neg this]
    decide
  refine ⟨⟨pos, by simp, fun A r hr _ => ?_, ⟨Finset.univ, by simp, _, one_record_each_is_enough _⟩, ?_, h.forces, h.protected_fields, h.pairing,
    h.anomalies⟩, change, ⟨_, mem_content.2 ⟨0, rfl⟩, _, mem_content.2 ⟨1, rfl⟩, higgs, Multiset.mem_singleton_self _, by decide, Or.inl ⟨by decide, by decide, fun i => (by norm_num : (1 : ℝ) + -4 * 1 + 3 = 0)⟩⟩, ?_⟩
  · rw [Finset.card_insert_of_notMem hr]; push_cast; linarith
  · rw [components_generation]; simp; omega
  · rw [components_generation, hh]; simp; omega

/-- For three copies: 57 kinds without a scalar field and 61 with it. -/
theorem fifty_seven_and_sixty_one : 12 + 15 * 3 = 57 ∧ 16 + 15 * 3 = 61 := by decide

end Paper2
