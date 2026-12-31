/-
The hand of the smallest thing that moves in three directions.

A uniform motion with two amplitudes at each point has, for long waves, the velocity `s(l) . sigma` along `l` (Paper 50,
Proposition S64 and Theorem S65). If every spin component belongs to a direction, all three Pauli matrices occur.

* No matrix except 0 anticommutes with all three of them. Hence such a mover has no complex linear mass, it is not unitarily
  equivalent to its mirror image, and two movers of the same hand have no complex linear mass in common.
* An antilinear map with this property exists. It is the mass that joins a mover to its own conjugate, which has the opposite hand.
* Two movers of opposite hands have a mass in common, and it is a multiple of 1 between them.
* In two directions there is a mass for a single mover, and it is equivalent to its mirror image.
-/
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Paper2

open Matrix

def sx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def sy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def sw : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- **One hand.** A matrix that anticommutes with the three Pauli matrices is 0. Read as a mass of one mover, as a common
mass of two movers with the same hand, or as a change of basis to the mirror image, there is none. -/
theorem nothing_anticommutes {m : Matrix (Fin 2) (Fin 2) ℂ} (h1 : m * sx = -(sx * m)) (h2 : m * sy = -(sy * m))
    (h3 : m * sw = -(sw * m)) : m = 0 := by
  have a := congrFun (congrFun h1 0) 0
  have b := congrFun (congrFun h1 0) 1
  have c := congrFun (congrFun h2 0) 0
  have d := congrFun (congrFun h3 0) 0
  have e := congrFun (congrFun h3 1) 1
  simp only [sx, sy, sw, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at a b c d e
  have m00 : m 0 0 = 0 := by linear_combination d / 2
  have m11 : m 1 1 = 0 := by linear_combination -e / 2
  have m01 : m 0 1 = 0 := by
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination a / 2 - Complex.I / 2 * c + (m 0 1 / 2 - m 1 0 / 2) * hI
  have m10 : m 1 0 = 0 := by linear_combination a - m01
  ext i j
  fin_cases i <;> fin_cases j <;> simp [m00, m01, m10, m11]

/-- **Opposite hands.** A matrix that commutes with the three Pauli matrices is a multiple of 1. This is the common mass of
two movers with opposite hands. -/
theorem opposite_hands {m : Matrix (Fin 2) (Fin 2) ℂ} (h1 : m * sx = sx * m) (h3 : m * sw = sw * m) :
    m = m 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have a := congrFun (congrFun h1 0) 1
  have b := congrFun (congrFun h3 0) 1
  have c := congrFun (congrFun h3 1) 0
  simp only [sx, sw, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at a b c
  have m01 : m 0 1 = 0 := by linear_combination -b / 2
  have m10 : m 1 0 = 0 := by linear_combination c / 2
  have m11 : m 1 1 = m 0 0 := by linear_combination -a
  ext i j
  fin_cases i <;> fin_cases j <;> simp [m01, m10, m11]

/-- **Two directions.** The third Pauli matrix anticommutes with the two others. A mover in two directions has a mass, and
no hand. -/
theorem two_directions : sw * sx = -(sx * sw) ∧ sw * sy = -(sy * sw) ∧ sw * sw = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sx, sy, sw, Matrix.mul_apply, Fin.sum_univ_two]

/-- The product of the three is the number `i`, and with the mirror image `-i`. -/
theorem three_directions_make_i : sx * sy * sw = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    (-sx) * (-sy) * (-sw) = -(Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sx, sy, sw, Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugation, followed by i times the second Pauli matrix. -/
def conjugateMover (v : Fin 2 → ℂ) : Fin 2 → ℂ := ![(starRingEnd ℂ) (v 1), -(starRingEnd ℂ) (v 0)]

/-- **The antilinear mass.** This map is antilinear, is not 0 and anticommutes with the three Pauli matrices. So a mover can have a mass
with its own conjugate. (Found by the second session of this project that examined the lemma.) -/
theorem the_antilinear_mass : (∀ (c : ℂ) v, conjugateMover (c • v) = (starRingEnd ℂ) c • conjugateMover v) ∧ conjugateMover ![0, 1] ≠ 0 ∧
    ∀ v, conjugateMover (sx *ᵥ v) = -(sx *ᵥ conjugateMover v) ∧ conjugateMover (sy *ᵥ v) = -(sy *ᵥ conjugateMover v) ∧
      conjugateMover (sw *ᵥ v) = -(sw *ᵥ conjugateMover v) := by
  refine ⟨fun c v => ?_, fun h => ?_, fun v => ⟨?_, ?_, ?_⟩⟩
  · ext i; fin_cases i <;> simp [conjugateMover]
  · have := congrFun h 0
    simp [conjugateMover] at this
  all_goals
    ext i
    fin_cases i <;> simp [conjugateMover, sx, sy, sw, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

end Paper2
