/-
How the least number of kinds depends on the number of copies.

For every number N of identical copies, one or more, and for every gauge algebra, a theory whose cubic anomalies cancel and whose simple factors distinguish
the content from its conjugate has at least 11 + 12 N kinds of states (`every_algebra_from_the_cubic_anomaly`). For a positive even N this number is attained by the quarks of
SU(3) x SU(2) alone, without leptons and without a factor U(1) (`even_is_attained`). For an odd N this content has an odd number of
doublets of SU(2), and the least number is 12 + 15 N if all anomalies cancel and no field is conjugate to itself or to another (`every_algebra_odd` in the file
EveryAlgebraMain). The proof from the cubic anomaly alone was proposed in a check of these files by a second session.
-/
import EveryAlgebraExamples
import EachConditionIsNeeded

set_option autoImplicit false

open scoped Classical

namespace Paper2

section Bound

variable {I ι κ : Type} [Fintype I] {A : I → Alg} [Fintype κ] [Fintype ι]

/-- **A bound for every number of copies.** Let the cubic anomalies of N identical copies cancel for every simple factor, and let the simple factors distinguish
the content of one copy from its conjugate. Then there are at least 11 + 12 N kinds of states, for any gauge algebra. No other condition on the anomalies is used. -/
theorem every_algebra_from_the_cubic_anomaly {N : ℕ} (h : 1 ≤ N) {F : κ → GField A ι} (a1 : ∀ i, ∑ x, (gcopies N F x).cubicAt i = 0)
    (hh : GHanded (gcontent F)) : 11 + 12 * N ≤ simpleSize A + Fintype.card ι + N * gsz (gcontent F) := by
  have hc : Cubic (gcontent F) := fun i => by
    have z := a1 i
    rw [sum_gcopies N F (GField.cubicAt i)] at z
    exact (mul_eq_zero.1 z).resolve_left (Nat.cast_ne_zero.2 (by omega))
  have h12 : N * 12 ≤ N * gsz (gcontent F) := Nat.mul_le_mul_left N (gtwelve hc hh)
  rcases three_cases hc hh with ⟨i, j, h3⟩ | ⟨h8, h27⟩ | h14
  · have := h3.size
    omega
  · have : N * 27 ≤ N * gsz (gcontent F) := Nat.mul_le_mul_left N h27
    omega
  · omega

/-- The same bound for a theory in which all anomalies cancel. -/
theorem every_algebra_any {N : ℕ} (h : 1 ≤ N) {F : κ → GField A ι} (hA : GAnomalyFree (gcopies N F)) (hh : GHanded (gcontent F)) :
    11 + 12 * N ≤ simpleSize A + Fintype.card ι + N * gsz (gcontent F) :=
  every_algebra_from_the_cubic_anomaly h hA.cubic hh

end Bound

/-- The quarks of SU(3) x SU(2) without charges, in the general setting. -/
def quarksAlone (a : Fin 3) : GField standard Empty := ofField (quarksOnly a)

theorem quarksAlone_handed : GHanded (gcontent quarksAlone) := by
  let f : Field Empty := quarksOnly 0
  let c : ∀ k, (standard k).Rep := (ofField f).rep
  refine ⟨c, ?_⟩
  have h1 := standard_threeTwo.number_eq (gcontent quarksAlone) c
  have h2 := standard_threeTwo.number_eq (gcontent quarksAlone) (conjClass c)
  rw [← h1, ← h2]
  have e : (gcontent quarksAlone).map (asField true false) = content (quarksOnly (ι := Empty)) := (content_asField true false quarksAlone).symm
  rw [e]
  show number (content quarksOnly) 1 0 1 ≠ number (content quarksOnly) 0 1 1
  decide

/-- **The bound is attained for every even number of copies.** The quarks of SU(3) x SU(2) alone have no anomaly and no allowed mass if the number of copies
is even, and the simple factors distinguish them from their conjugates. There are exactly 11 + 12 N kinds of states. -/
theorem even_is_attained {N : ℕ} (hN : Even N) : GAnomalyFree (gcopies N quarksAlone) ∧ GOneTurn quarksAlone ∧ GHanded (gcontent quarksAlone) ∧
    simpleSize standard + Fintype.card Empty + N * gsz (gcontent quarksAlone) = 11 + 12 * N := by
  refine ⟨standard_threeTwo.anomalyFree_of (quarksOnly_meets hN).anomalies, fun a b hab => ?_, quarksAlone_handed, ?_⟩
  · exact quarksOnly_not_conj a b ((standard_threeTwo.isConj_iff (quarksAlone a) (quarksAlone b)).2 hab)
  · have h1 : gsz (gcontent quarksAlone) = 12 := by
      rw [← standard_threeTwo.components_eq]
      exact components_quarksOnly
    rw [h1, standard_threeTwo.size, Fintype.card_empty]
    omega

end Paper2
