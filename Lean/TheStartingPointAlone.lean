/-
The starting point alone does not lead to the Standard Model.

Five fields with charges and without color or weak isospin satisfy the anomaly conditions, no two of them are conjugate, and their forces
change no matter number. For N copies there are 12 + 5 N kinds of states. What leads to the Standard Model is therefore the question for which
theories the forces can change the amount of matter.
-/
import MatterIsNotConserved

set_option autoImplicit false

namespace Paper2

/-- Five fields with the charges 1, 5, -7, -8, 9. -/
def fiveSinglets : Fin 5 → Field (Fin 1) := fun a => ⟨0, 0, 0, fun _ => ![1, 5, -7, -8, 9] a⟩

theorem five_singlets :
    (∀ N, AnomalyFree (copies N fiveSinglets)) ∧ OneTurn fiveSinglets ∧ ¬ MatterChanges (content fiveSinglets) ∧ components fiveSinglets = 5 := by
  have hc : ∀ a, (fiveSinglets a).cubic = 0 := fun a => (by decide : colorCubic 0 0 * ((0 : ℕ) + 1 : ℤ) = 0)
  have hd : ∀ a, (fiveSinglets a).doublets = 0 := fun a => (by decide : colorDim 0 0 * weakIndex 0 = 0)
  have hg : ∀ a, (fiveSinglets a).gluon = 0 := fun a => (by decide : colorIndex 0 0 * (0 + 1) = 0)
  have hs : ∀ a, (fiveSinglets a).size = 1 := fun a => (by decide : colorDim 0 0 * (0 + 1) = 1)
  refine ⟨fun N => ⟨?_, ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i j k => ?_⟩, fun a b h => ?_, ?_, ?_⟩
  · rw [sum_copies' N fiveSinglets Field.cubic]; simp [hc]
  · rw [sum_copies' N fiveSinglets Field.doublets]; simp [hd]
  · rw [sum_copies' N fiveSinglets fun f => (f.gluon : ℝ) * f.y i]; simp [hg]
  · rw [sum_copies' N fiveSinglets fun f => (f.doublets : ℝ) * f.y i]; simp [hd]
  · rw [sum_copies' N fiveSinglets fun f => (f.size : ℝ) * f.y i]
    simp only [hs, Nat.cast_one, one_mul, Fin.sum_univ_five]
    change (N : ℝ) * (1 + 5 + -7 + -8 + 9) = 0
    norm_num
  · rw [sum_copies' N fiveSinglets fun f => (f.size : ℝ) * (f.y i * f.y j * f.y k)]
    simp only [hs, Nat.cast_one, one_mul, Fin.sum_univ_five]
    change (N : ℝ) * (1 * 1 * 1 + 5 * 5 * 5 + -7 * -7 * -7 + -8 * -8 * -8 + 9 * 9 * 9) = 0
    norm_num
  · have := h.2.2.2 0
    revert this
    fin_cases a <;> fin_cases b <;> norm_num [fiveSinglets, Matrix.cons_val]
  · rw [← handed_iff_matter_changes]
    rintro ⟨p, q, t, hne⟩
    refine hne ?_
    unfold number
    refine Multiset.countP_congr rfl fun f hf => ?_
    obtain ⟨a, rfl⟩ := mem_content.1 hf
    change ((0 = p ∧ 0 = q ∧ 0 = t) = (0 = q ∧ 0 = p ∧ 0 = t))
    exact propext (by tauto)
  · simp [components, hs]

end Paper2
