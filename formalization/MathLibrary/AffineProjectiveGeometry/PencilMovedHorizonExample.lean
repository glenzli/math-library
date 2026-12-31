import MathLibrary.AffineProjectiveGeometry.PencilSectionExample
import MathLibrary.AffineProjectiveGeometry.ProjectiveDualMotion

namespace MathLibrary.AffineProjectiveGeometry.PencilMovedHorizonExample

open Module ProjectivePlaneDuality ProjectiveCoordinateChanges ProjectiveIncidenceTables
open ProjectiveDualMotion PencilParameterSpaces PencilCrossRatioDefinition PencilSectionExample
open ProjectiveDualTransversal (embedPoint lineCrossRatio)
open ProjectiveIncidenceTableExamples (coordinateLine mk_incident_coordinateLine_iff)
open scoped Matrix

noncomputable section

private abbrev PlaneCoords := Fin 3 → ℝ
private abbrev RowCoords := Fin 2 → ℝ

attribute [local simp] Matrix.cons_val_two

/-- The matrix in the example sends `(x,y,z)` to `(x,y,z+x)`. -/
def horizonMatrix : Matrix.GeneralLinearGroup (Fin 3) ℝ :=
  ⟨!![1, 0, 0; 0, 1, 0; 1, 0, 1], !![1, 0, 0; 0, 1, 0; -1, 0, 1], by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three], by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]⟩

/-- The actual ambient linear equivalence represented by that matrix. -/
def horizonMotion : PlaneCoords ≃ₗ[ℝ] PlaneCoords := (Matrix.GeneralLinearGroup.toLin horizonMatrix).toLinearEquiv

/-- The forward motion is the stated shear in the third coordinate. -/
theorem horizonMotion_apply (v : PlaneCoords) : horizonMotion v = ![v 0, v 1, v 2 + v 0] := by
  change horizonMatrix.val *ᵥ v = _
  funext i
  fin_cases i <;> simp [horizonMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_comm]

/-- In the inverse motion the old third coordinate is `z'-x'`. -/
theorem horizonMotion_inverse (v : PlaneCoords) : horizonMotion.symm v = ![v 0, v 1, v 2 - v 0] := by
  apply horizonMotion.injective
  rw [LinearEquiv.apply_symm_apply, horizonMotion_apply]
  funext i
  fin_cases i <;> simp

/-- The center of the moved pencil is still `[0:1:1]`. -/
theorem horizonCenter_fixed : projectivizeEquiv horizonMotion exampleCenter = exampleCenter := by
  simp only [exampleCenter, projectivizeEquiv_mk]
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
  refine ⟨1, ?_⟩
  rw [one_smul, horizonMotion_apply]
  funext i
  fin_cases i <;> norm_num

/-- A general coefficient row changes from `(a,b,-b)` to `(a+b,b,-b)`. -/
theorem horizonEquation (a b : ℝ) :
    movedEquation horizonMotion (functionalFromRow (![a, b, -b] : PlaneCoords)) = functionalFromRow ![a + b, b, -b] := by
  apply LinearMap.ext
  intro v
  rw [movedEquation, LinearMap.comp_apply]
  change functionalFromRow (![a, b, -b] : PlaneCoords) (horizonMotion.symm v) = _
  rw [horizonMotion_inverse, functionalFromRow_apply, functionalFromRow_apply]
  simp [dotProduct, Fin.sum_univ_three]
  ring

private theorem row_ne_zero {v : PlaneCoords} (i : Fin 3) (h : v i ≠ 0) : v ≠ 0 :=
  fun he => h (congrFun he i)

private theorem finiteRow_ne (t : ℝ) : (![1 + t, t, -t] : PlaneCoords) ≠ 0 := by
  intro he
  have h0 : 1 + t = 0 := congrFun he 0
  have h1 : t = 0 := congrFun he 1
  linarith only [h0, h1]

/-- The moved finite line has equation `(1+t)x'+t(y'-z')=0`. -/
def movedFiniteLine (t : ℝ) : Line PlaneCoords := coordinateLine ![1 + t, t, -t] (finiteRow_ne t)

/-- The line from the old infinity is moved to `x'+y'-z'=0`. -/
def movedInfinityLine : Line PlaneCoords := coordinateLine ![1, 1, -1] (row_ne_zero 0 (by norm_num))

/-- Every finite member has the stated actual image line. -/
theorem horizon_finite_image (t : ℝ) : lineMotion horizonMotion (finiteJoin t) = movedFiniteLine t := by
  apply Subtype.ext
  change (functionalFromRow (![1, t, -t] : PlaneCoords)).ker.map horizonMotion.toLinearMap =
    (functionalFromRow (![1 + t, t, -t] : PlaneCoords)).ker
  rw [← movedEquation_ker, horizonEquation]

/-- The equation of the moved infinity member is the one stated in the answer. -/
theorem horizon_infinity_image : lineMotion horizonMotion infinityJoin = movedInfinityLine := by
  apply Subtype.ext
  change (functionalFromRow (![0, 1, -1] : PlaneCoords)).ker.map horizonMotion.toLinearMap =
    (functionalFromRow (![1, 1, -1] : PlaneCoords)).ker
  rw [← movedEquation_ker, horizonEquation, zero_add]

/-- The target's horizontal infinity is on exactly the member with parameter `-1`. -/
theorem horizon_horizontal_finite (t : ℝ) : Incident baseInfinity (lineMotion horizonMotion (finiteJoin t)) ↔ t = -1 := by
  rw [horizon_finite_image]
  simp [baseInfinity, movedFiniteLine, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]
  constructor <;> intro h <;> linarith only [h]

/-- The moved infinity member misses the target's horizontal infinity. -/
theorem horizon_horizontal_infinity : ¬ Incident baseInfinity (lineMotion horizonMotion infinityJoin) := by
  rw [horizon_infinity_image]
  norm_num [baseInfinity, movedInfinityLine, mk_incident_coordinateLine_iff, dotProduct, Fin.sum_univ_three]

private def coefficientShear : RowCoords ≃ₗ[ℝ] RowCoords where
  toFun u := ![u 0 + u 1, u 1]
  invFun u := ![u 0 - u 1, u 1]
  left_inv u := by funext i; fin_cases i <;> simp
  right_inv u := by funext i; fin_cases i <;> simp
  map_add' u v := by
    funext i
    fin_cases i
    · simp
      ring
    · simp
  map_smul' r u := by
    funext i
    fin_cases i <;> simp [smul_eq_mul, mul_add]

/-- The moved coefficient basis is the image of the old two-dimensional coefficient basis. -/
def movedPencilParameters : RowCoords ≃ₗ[ℝ] pencilSpace.val := coefficientShear.trans pencilParameterEquiv

/-- The new parameters `(a,b)` are coordinates in the actual basis `x'`, `x'+y'-z'`. -/
theorem movedPencilParameters_apply (u : RowCoords) :
    (movedPencilParameters u).val = functionalFromRow (![u 0 + u 1, u 1, -u 1] : PlaneCoords) := by
  rw [movedPencilParameters, LinearEquiv.trans_apply, pencilParameter_value]
  rfl

private def fixedPencilMotion : pencilSpace.val ≃ₗ[ℝ] pencilSpace.val :=
  pencilParameterEquiv.symm.trans movedPencilParameters

private def fixedPencilProjectivity : Projectivization ℝ pencilSpace.val ≃ Projectivization ℝ pencilSpace.val :=
  projectivizeEquiv (W := pencilSpace.val) (U := pencilSpace.val) fixedPencilMotion

private theorem fixedPencilMotion_value (f : pencilSpace.val) : (fixedPencilMotion f).val = movedEquation horizonMotion f.val := by
  obtain ⟨u, rfl⟩ := pencilParameterEquiv.surjective f
  rw [fixedPencilMotion, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, movedPencilParameters_apply, pencilParameter_value]
  exact (horizonEquation (u 0) (u 1)).symm

/-- The two coordinate unit vectors give exactly the two stated covectors. -/
theorem movedPencil_basis_vectors :
    (movedPencilParameters ![1, 0]).val = functionalFromRow (![1, 0, 0] : PlaneCoords) ∧
      (movedPencilParameters ![0, 1]).val = functionalFromRow (![1, 1, -1] : PlaneCoords) := by
  norm_num [movedPencilParameters_apply]

private theorem pencilReps_ne (i : Fin 4) : pencilReps i ≠ 0 := by
  intro he
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  fin_cases i <;> norm_num [pencilReps, Matrix.cons_val_succ] at *

/-- The image retains the ordered coefficient pairs in the moved basis. -/
def movedCoefficientPoints (i : Fin 4) : Projectivization ℝ pencilSpace.val :=
  Projectivization.mk ℝ (movedPencilParameters (pencilReps i)) (movedPencilParameters.map_ne_zero_iff.mpr (pencilReps_ne i))

/-- The listed coefficient points are the actual images under the restricted dual motion. -/
theorem movedCoefficientPoints_image (i : Fin 4) :
    fixedPencilProjectivity (exampleCoefficientPoints i) = movedCoefficientPoints i := by
  change fixedPencilProjectivity
    (Projectivization.mk ℝ (pencilParameterEquiv (pencilReps i)) _) = _
  rw [fixedPencilProjectivity, projectivizeEquiv_mk, movedCoefficientPoints]
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
  exact ⟨1, by rw [one_smul, fixedPencilMotion, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]⟩

/-- In the ambient dual plane each listed image is the actual inverse-dual transport. -/
theorem movedCoefficientPoints_dual_image (i : Fin 4) :
    embedPoint pencilSpace (movedCoefficientPoints i) =
      projectivizeEquiv horizonMotion.symm.dualMap (embedPoint pencilSpace (exampleCoefficientPoints i)) := by
  rw [← movedCoefficientPoints_image]
  generalize exampleCoefficientPoints i = f
  induction f using Projectivization.ind with
  | h f hf =>
    simp only [fixedPencilProjectivity, projectivizeEquiv_mk, embedPoint, Projectivization.map_mk]
    apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
    exact ⟨1, by rw [one_smul]; exact (fixedPencilMotion_value f).symm⟩

/-- The four image lines are pairwise distinct. -/
theorem movedCoefficientPoints_injective : Function.Injective movedCoefficientPoints := by
  intro i j h
  apply exampleCoefficients_injective
  apply fixedPencilProjectivity.injective
  simpa only [movedCoefficientPoints_image] using h

/-- Math Workspace anchor: h-cf71a4dd3ee83b98. Computing the four determinants in the moved basis
gives cross ratio two. -/
theorem movedPencil_crossRatio :
    lineCrossRatio (Basis.ofEquivFun movedPencilParameters.symm) movedCoefficientPoints movedCoefficientPoints_injective = 2 := by
  let b := Basis.ofEquivFun movedPencilParameters.symm
  have h := @lineCrossRatio_representatives pencilSpace.val inferInstance inferInstance b
    (fun i => movedPencilParameters (pencilReps i))
    (fun i => movedPencilParameters.map_ne_zero_iff.mpr (pencilReps_ne i)) movedCoefficientPoints_injective
  refine h.trans ?_
  simp only [b, lineBracket, Basis.equivFun_ofEquivFun, LinearEquiv.symm_apply_apply]
  change ProjectiveCrossRatio.crossRatioOfVectors ![1, 0] ![1, 1] ![1, 2] ![0, 1] = 2
  norm_num [ProjectiveCrossRatio.crossRatioOfVectors, ProjectiveCrossRatio.bracket]

end

end MathLibrary.AffineProjectiveGeometry.PencilMovedHorizonExample
