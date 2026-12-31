import MathLibrary.AffineProjectiveGeometry.ProjectiveIncidenceTables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveIncidenceTableExamples

open Module ProjectiveCoordinateChanges ProjectivePlaneDuality ProjectiveIncidenceTables
open scoped Matrix

noncomputable section

attribute [local simp] Matrix.cons_val_two

abbrev Coordinates := Fin 3 → ℝ

private theorem coordinates_finrank : finrank ℝ Coordinates = 3 := by
  norm_num [Coordinates, Module.finrank_pi]

private theorem column_ne_zero {v : Coordinates} (i : Fin 3) (h : v i ≠ 0) : v ≠ 0 :=
  fun he => h (congrFun he i)

/-- The projective line represented by a nonzero coordinate row. -/
def coordinateLine (a : Coordinates) (ha : a ≠ 0) : Line Coordinates :=
  functionalLine coordinates_finrank (functionalFromRow a) (functionalFromRow_ne_zero ha)

/-- A row vanishes at a representative exactly when the corresponding point and line are incident. -/
theorem mk_incident_coordinateLine_iff {v a : Coordinates} (hv : v ≠ 0) (ha : a ≠ 0) :
    Incident (Projectivization.mk ℝ v hv) (coordinateLine a ha) ↔ a ⬝ᵥ v = 0 := by
  rw [coordinateLine, mk_incident_functionalLine_iff, functionalFromRow_apply]

section Shear

/-- The shear matrix given in example 4.8. -/
def shear : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
  ⟨!![1, 1, 0; 0, 1, 0; 0, 0, 1], !![1, -1, 0; 0, 1, 0; 0, 0, 1], by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three], by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]⟩

/-- The given point column transforms to `(1,1,1)`. -/
theorem shear_column : shear.val *ᵥ ![0, 1, 1] = ![1, 1, 1] := by
  funext i
  fin_cases i <;> norm_num [shear, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The transformed equation is `x-y=0`. -/
theorem shear_row : (![1, 0, 0] : Coordinates) ᵥ* (shear⁻¹).val = ![1, -1, 0] := by
  funext i
  fin_cases i <;> norm_num [shear, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

/-- Multiplying the coefficient column by the forward matrix keeps the old row. -/
theorem shear_wrong_row : shear.val *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
  funext i
  fin_cases i <;> norm_num [shear, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The actual linear automorphism inducing the shear. -/
def shearLinear : Coordinates ≃ₗ[ℝ] Coordinates := (Matrix.GeneralLinearGroup.toLin shear).toLinearEquiv

private theorem shearLinear_inverse (v : Coordinates) : shearLinear.symm v = (shear⁻¹).val *ᵥ v := by
  apply shearLinear.injective
  rw [LinearEquiv.apply_symm_apply]
  change v = shear.val *ᵥ (shear⁻¹).val *ᵥ v
  rw [Matrix.mulVec_mulVec, shear.mul_inv, Matrix.one_mulVec]

/-- The given representative and its image define the stated projective points. -/
theorem shear_point_image : Projectivization.map shearLinear.toLinearMap shearLinear.injective
    (Projectivization.mk ℝ ![0, 1, 1] (column_ne_zero 1 (by norm_num))) =
      Projectivization.mk ℝ ![1, 1, 1] (column_ne_zero 0 (by norm_num)) := by
  rw [Projectivization.map_mk]
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
  exact ⟨1, by rw [one_smul]; exact shear_column.symm⟩

/-- Math Workspace anchor: h-031e34cd86bd9921. The actual image line of the shear is `x-y=0`. -/
theorem shear_line_image : (coordinateLine ![1, -1, 0] (column_ne_zero 0 (by norm_num))).val =
    (coordinateLine ![1, 0, 0] (column_ne_zero 0 (by norm_num))).val.map shearLinear.toLinearMap := by
  change (functionalFromRow (![1, -1, 0] : Coordinates)).ker = (functionalFromRow ![1, 0, 0]).ker.map shearLinear.toLinearMap
  rw [← movedEquation_ker]
  congr 1
  apply LinearMap.ext
  intro v
  rw [functionalFromRow_apply, movedEquation, LinearMap.comp_apply]
  change ![1, -1, 0] ⬝ᵥ v = functionalFromRow ![1, 0, 0] (shearLinear.symm v)
  rw [shearLinear_inverse, functionalFromRow_apply, Matrix.dotProduct_mulVec, shear_row]

/-- The transformed point is on the image line and fails the equation from the forward coefficient rule. -/
theorem shear_incidence :
    Incident (Projectivization.mk ℝ ![1, 1, 1] (column_ne_zero 0 (by norm_num)))
      (coordinateLine ![1, -1, 0] (column_ne_zero 0 (by norm_num))) ∧
    ¬ Incident (Projectivization.mk ℝ ![1, 1, 1] (column_ne_zero 0 (by norm_num)))
      (coordinateLine ![1, 0, 0] (column_ne_zero 0 (by norm_num))) := by
  simp only [mk_incident_coordinateLine_iff]
  norm_num [dotProduct, Fin.sum_univ_three]

end Shear

section TablesExercise

/-- The three stated point columns of exercise 4.3. -/
def exerciseColumns : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 1; 0, 1, 1; 0, 0, 1]

/-- The two stated equation rows. -/
def exerciseRows : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0]

/-- The actual original table of incidence values. -/
theorem exercise_original_table : exerciseRows * exerciseColumns = !![1, 0, 1; 0, 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [exerciseRows, exerciseColumns, Matrix.mul_apply, Fin.sum_univ_three]

/-- The actual dual table is the computed transpose table. -/
theorem exercise_dual_table : exerciseColumns.transpose * exerciseRows.transpose = !![1, 0; 0, 1; 1, 1] := by
  rw [← Matrix.transpose_mul, exercise_original_table]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.transpose_apply]

/-- Replacing the first equation by the sum gives the stated new row. -/
def modifiedRows : Matrix (Fin 2) (Fin 3) ℝ := !![1, 1, 0; 0, 1, 0]

/-- Only the first row is changed, to the sum of the original rows. -/
theorem modifiedRows_eq_add : modifiedRows 0 = exerciseRows 0 + exerciseRows 1 ∧ modifiedRows 1 = exerciseRows 1 := by
  constructor
  · funext j
    fin_cases j <;> norm_num [modifiedRows, exerciseRows, Pi.add_apply]
  · rfl

/-- The entry at the first line and second point changes from zero to one. -/
theorem exercise_changed_entry : (exerciseRows * exerciseColumns) 0 1 = 0 ∧
    (modifiedRows * exerciseColumns) 0 1 = 1 := by
  rw [exercise_original_table]
  norm_num [modifiedRows, exerciseColumns, Matrix.mul_apply, Fin.sum_univ_three]

private def originalFirst : Line Coordinates := coordinateLine ![1, 0, 0] (column_ne_zero 0 (by norm_num))
private def sharedSecond : Line Coordinates := coordinateLine ![0, 1, 0] (column_ne_zero 1 (by norm_num))
private def modifiedFirst : Line Coordinates := coordinateLine ![1, 1, 0] (column_ne_zero 0 (by norm_num))

/-- The second point is on the old first line and fails the modified first equation. -/
theorem exercise_changed_incidence :
    Incident (Projectivization.mk ℝ ![0, 1, 0] (column_ne_zero 1 (by norm_num))) originalFirst ∧
    ¬ Incident (Projectivization.mk ℝ ![0, 1, 0] (column_ne_zero 1 (by norm_num))) modifiedFirst := by
  simp only [originalFirst, modifiedFirst, mk_incident_coordinateLine_iff]
  norm_num [dotProduct, Fin.sum_univ_three]

/-- The old and new common point of the two lines. -/
def commonAxisPoint : Projectivization ℝ Coordinates :=
  Projectivization.mk ℝ ![0, 0, 1] (column_ne_zero 2 (by norm_num))

private theorem mk_eq_axis_iff {v : Coordinates} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv = commonAxisPoint ↔ v 0 = 0 ∧ v 1 = 0 := by
  unfold commonAxisPoint
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨k, rfl⟩
    simp
  · rintro ⟨h₀, h₁⟩
    refine ⟨v 2, funext fun i => ?_⟩
    fin_cases i <;> simp [h₀, h₁, smul_eq_mul]

/-- The original two lines have exactly the stated common point. -/
theorem exercise_original_common_point (P : Projectivization ℝ Coordinates) :
    Incident P originalFirst ∧ Incident P sharedSecond ↔ P = commonAxisPoint := by
  induction P using Projectivization.ind with
  | h v hv =>
    rw [mk_eq_axis_iff hv]
    simp [originalFirst, sharedSecond, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]

/-- Math Workspace anchor: h-5dc15790defcb615. The modified lines have the same common point. -/
theorem exercise_modified_common_point (P : Projectivization ℝ Coordinates) :
    Incident P modifiedFirst ∧ Incident P sharedSecond ↔ P = commonAxisPoint := by
  induction P using Projectivization.ind with
  | h v hv =>
    rw [mk_eq_axis_iff hv]
    simp only [modifiedFirst, sharedSecond, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]
    change ((1 : ℝ) * v 0 + 1 * v 1 + 0 * v 2 = 0 ∧ (0 : ℝ) * v 0 + 1 * v 1 + 0 * v 2 = 0) ↔ _
    simp only [one_mul, zero_mul, zero_add, add_zero]
    constructor
    · rintro ⟨h₀, h₁⟩
      exact ⟨by linarith only [h₀, h₁], h₁⟩
    · rintro ⟨h₀, h₁⟩
      exact ⟨by linarith only [h₀, h₁], h₁⟩

end TablesExercise

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveIncidenceTableExamples
