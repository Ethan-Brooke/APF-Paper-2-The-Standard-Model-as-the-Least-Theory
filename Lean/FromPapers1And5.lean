/-
The starting point of Paper 2, taken from Papers 1 and 5, and what follows from it.

From Paper 1: the records that are held have a price, a finite budget and a least cost (`Paper1.Floor`), and records with two values
distinguish which kinds of particles are present.
From Paper 5: the states of the particles form a finite system with a quarter turn `J`, and the forces are reversible operations on it. What
they allow no mass is again a finite system of Paper 5 with the forces alone for its operations (`PaperFive.QuarterTurn`).
From the theory of fields: the anomalies cancel, and fields with conjugate labels have an invariant pairing.
Left open: the number of copies, which is odd and at least 2.

Nothing is said about whether the forces treat the two hands alike. The result is that a budget for fewer than 12 + 15 N records leaves
only theories whose forces cannot change the amount of matter, and that the least theory whose forces can is the Standard Model with N
generations.
-/
import FromPaper1
import AGenerationIsSuchASystem
import MatterIsNotConserved

set_option autoImplicit false

namespace Paper2

/-- **What Paper 2 starts from.** `K` is the number of kinds of particle states in the theory, `F` the fields of one copy, `V` the space of their
states. -/
structure StartingPoint {R : Type} [DecidableEq R] (price : Finset R → ℝ) (C ε : ℝ) {ι κ : Type} [Fintype ι] [Fintype κ] (N K : ℕ)
    (F : κ → Field ι) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (G : Set (V →ₗ[ℝ] V))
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
  kinds : 11 + Fintype.card ι + N * components F ≤ K
  /-- Paper 5: the forces are reversible operations of a finite system with the quarter turn `J` -/
  forces : Forces G J
  /-- the fields considered have no mass that the forces allow -/
  protected_fields : ∀ B : (Fin N → V) →ₗ[ℝ] (Fin N → V) →ₗ[ℝ] ℝ, MassOfCopies G J B → B = 0
  /-- fields with conjugate labels have an invariant pairing -/
  pairing : ∀ a b, IsConj (F a) (F b) → ∃ m, Mass G J m ∧ m ≠ 0
  /-- the theory of fields: the anomalies cancel -/
  anomalies : AnomalyFree (copies N F)

section

variable {R : Type} [DecidableEq R] {price : Finset R → ℝ} {C ε : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ] {N K : ℕ} {F : κ → Field ι}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : Set (V →ₗ[ℝ] V)} {J : V →ₗ[ℝ] V}

/-- The forces alone make the quarter turn of Paper 5. This is derived. -/
theorem StartingPoint.quarter_turn (s : StartingPoint price C ε N K F G J) (h2 : 2 ≤ N) : PaperFive.QuarterTurn (made G) J :=
  copies_are_a_system_of_paper_5 s.forces h2 s.protected_fields

/-- No two fields of a copy are conjugate to each other, and none is to itself. This is derived. -/
theorem StartingPoint.one_turn (s : StartingPoint price C ε N K F G J) (h2 : 2 ≤ N) : OneTurn F := by
  intro a b hab
  obtain ⟨m, hm, h0⟩ := s.pairing a b hab
  exact h0 (no_mass_of_the_turn s.forces (s.quarter_turn h2).asked hm)

/-- Each kind takes a record of its own, and the budget pays for all of them. This is derived. -/
theorem StartingPoint.budget (s : StartingPoint price C ε N K F G J) : ε * K ≤ C := by
  obtain ⟨B, hB, stands, apart⟩ := s.distinguished
  exact (a_record_for_each_kind s.positive s.floor s.nothing B hB stands apart).2.1.trans hB

/-- **The least theory whose forces can change the amount of matter.** From the starting point, for an odd number N of copies, two or more, and
without an assumption on the hands: if the forces can change the amount of matter, the budget is at least (12 + 15 N) ε. If it is smaller
than (13 + 15 N) ε, the theory is the Standard Model with N generations and has no further kinds. -/
theorem the_least_theory_that_can_change_matter (s : StartingPoint price C ε N K F G J) (hodd : Odd N) (h2 : 2 ≤ N)
    (change : MatterChanges (content F)) :
    ε * (12 + 15 * N) ≤ C ∧ (C < ε * (13 + 15 * N) → Fintype.card ι = 1 ∧ OneGeneration (content F) ∧ K = 12 + 15 * N) := by
  have hb := s.budget
  have pos := s.positive
  obtain ⟨h1, h3⟩ := least_kinds hodd s.anomalies (s.one_turn h2) ((handed_iff_matter_changes _).2 change)
  have hk := s.kinds
  have lower : ε * (12 + 15 * N) ≤ ε * K := mul_le_mul_of_nonneg_left (by exact_mod_cast h1.trans hk) pos.le
  refine ⟨lower.trans hb, fun hlt => ?_⟩
  have hK : K < 13 + 15 * N := by
    have : ε * K < ε * (13 + 15 * N) := hb.trans_lt hlt
    exact_mod_cast lt_of_mul_lt_mul_left this pos.le
  have h4 := h3.1 (by omega)
  exact ⟨h4.1, h4.2, by omega⟩

/-- **Below this budget the amount of matter cannot change.** With a budget for fewer than 12 + 15 N records no gauge field of a simple factor
changes the number of particles of any kind minus that of their antiparticles. -/
theorem below_this_budget_matter_is_conserved (s : StartingPoint price C ε N K F G J) (hodd : Odd N) (h2 : 2 ≤ N) (small : C < ε * (12 + 15 * N)) :
    ∀ X, MatterNumber X → byColor X (content F) = 0 ∧ byWeak X (content F) = 0 := by
  intro X hX
  by_contra h
  refine absurd (the_least_theory_that_can_change_matter s hodd h2 ⟨X, hX, ?_⟩).1 (not_le.2 small)
  by_contra h'
  rw [not_or, not_not, not_not] at h'
  exact h h'

end

/-- **The starting point is met by the Standard Model,** with the least budget: N generations, 12 + 15 N kinds, one record for each, and the gauge
transformations of a generation for the forces. And its forces change the amount of matter. -/
theorem the_standard_model_meets_it {ε : ℝ} (pos : 0 < ε) (N : ℕ) :
    StartingPoint (fun A : Finset (Fin (12 + 15 * N)) => ε * A.card) (ε * (12 + 15 * N)) ε N (12 + 15 * N) (generation fun _ : Fin 1 => (1 : ℝ))
      standardForces theNumberI ∧ MatterChanges (content (generation fun _ : Fin 1 => (1 : ℝ))) := by
  have hv : (fun _ : Fin 1 => (1 : ℝ)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  refine ⟨⟨pos, by simp, fun A r hr _ => ?_, ⟨Finset.univ, ?_, _, one_record_each_is_enough _⟩, ?_, standard_forces,
    fun B m => no_mass_for_the_generations m, fun a b hab => ?_, generation_anomalies _ N⟩, ?_⟩
  · rw [Finset.card_insert_of_notMem hr]; push_cast; linarith
  · simp
  · rw [components_generation]; simp; omega
  · exact absurd hab ((generation_is_handed hv).1 a b)
  · exact (handed_iff_matter_changes _).1 (generation_is_handed hv).2

end Paper2
