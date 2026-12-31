import MathLibrary.AffineProjectiveGeometry.ProjectiveCoordinateChanges
import Mathlib.Tactic.NormNum

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveCoordinateChangeExercise

open ProjectiveCoordinateChanges
open scoped Matrix

noncomputable section

attribute [local simp] Matrix.cons_val_two

/-- The exercise's change matrix, bundled with the stated inverse. -/
def exerciseS : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
  ⟨!![1, 0, 1; 0, 2, 0; 0, 0, 1], !![1, 0, -1; 0, 1/2, 0; 0, 0, 1], by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three], by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]⟩

/-- The inverse matrix has the entries computed in the solution. -/
theorem exerciseS_inv : (exerciseS⁻¹).val = (!![1, 0, -1; 0, 1/2, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) := rfl

/-- The two given homogeneous representatives. -/
def exerciseColumn : Fin 3 → ℝ := ![1, 1, 1]

def exerciseRow : Fin 3 → ℝ := ![2, -1, -1]

/-- The original point and line are incident. -/
theorem exercise_original_incidence : exerciseRow ⬝ᵥ exerciseColumn = 0 := by
  norm_num [exerciseRow, exerciseColumn, dotProduct, Fin.sum_univ_three]

/-- The same point and line have the two stated coordinate representatives in the new basis. -/
theorem exercise_new_coordinates :
    (exerciseS⁻¹).val *ᵥ exerciseColumn = ![0, 1/2, 1] ∧ exerciseRow ᵥ* exerciseS.val = ![2, -2, 1] := by
  constructor
  · funext i
    fin_cases i <;> norm_num [exerciseS, exerciseColumn, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · funext i
    fin_cases i <;> norm_num [exerciseS, exerciseRow, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

/-- Holding the basis fixed, the image point and line have the two stated representatives. -/
theorem exercise_moved_coordinates :
    exerciseS.val *ᵥ exerciseColumn = ![2, 2, 1] ∧ exerciseRow ᵥ* (exerciseS⁻¹).val = ![2, -1/2, -3] := by
  constructor
  · funext i
    fin_cases i <;> norm_num [exerciseS, exerciseColumn, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · funext i
    fin_cases i <;> norm_num [exerciseS, exerciseRow, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

/-- Math Workspace anchor: h-6127d6e3e6ebb8f2. Both coordinate calculations preserve incidence. -/
theorem exercise_new_and_moved_incidence :
    (exerciseRow ᵥ* exerciseS.val) ⬝ᵥ ((exerciseS⁻¹).val *ᵥ exerciseColumn) = 0 ∧
      (exerciseRow ᵥ* (exerciseS⁻¹).val) ⬝ᵥ (exerciseS.val *ᵥ exerciseColumn) = 0 := by
  rw [changeBasis_pairing, move_pairing, exercise_original_incidence]
  exact ⟨rfl, rfl⟩

/-- Mixing the row in the new basis with the moved column gives one. -/
theorem exercise_mixed_pairing :
    (exerciseRow ᵥ* exerciseS.val) ⬝ᵥ (exerciseS.val *ᵥ exerciseColumn) = 1 := by
  rw [exercise_new_coordinates.2, exercise_moved_coordinates.1]
  norm_num [dotProduct, Fin.sum_univ_three]

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveCoordinateChangeExercise
