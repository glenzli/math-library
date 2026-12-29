import MathLibrary.GeometricMeasureTheory.GramJacobian.RectangularGramCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix
local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The rectangular matrix of the given parametrization in standard
orthonormal coordinates.

Math Workspace anchor: h-e703d96158efc5c9
-/
def skewPlaneMatrix : Matrix (Fin 3) (Fin 2) ℝ := !![1, 2; 2, -1; 1, 1]

/-- The actual Euclidean parametrization of the skew plane.

Math Workspace anchor: h-e703d96158efc5c9
-/
noncomputable def skewPlaneParametrization : 𝔼[2] →L[ℝ] 𝔼[3] :=
  (Matrix.toLpLin 2 2 skewPlaneMatrix).toContinuousLinearMap

/-- The entries of the parametrization are exactly the three stated functions
of the original two coordinates.

Math Workspace anchor: h-e703d96158efc5c9
-/
theorem skewPlaneParametrization_apply (x : 𝔼[2]) :
    skewPlaneParametrization x =
      WithLp.toLp 2 ![x 0 + 2*x 1, 2*x 0 - x 1, x 0 + x 1] := by
  change Matrix.toLpLin 2 2 skewPlaneMatrix x = _
  rw [Matrix.toLpLin_apply]
  apply congrArg (WithLp.toLp 2)
  funext i
  fin_cases i <;> simp [skewPlaneMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- As a linear parametrization, its derivative at every point is the same
map.

Math Workspace anchor: h-e703d96158efc5c9
-/
theorem skewPlane_fderiv (x : 𝔼[2]) :
    fderiv ℝ skewPlaneParametrization x = skewPlaneParametrization :=
  skewPlaneParametrization.hasFDerivAt.fderiv

private theorem skewPlane_toMatrix :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis skewPlaneParametrization.toLinearMap = skewPlaneMatrix := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let c := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change LinearMap.toMatrix b c (Matrix.toLin b c skewPlaneMatrix) = _
  rw [LinearMap.toMatrix_toLin]

/-- The columns are the actual images of the two standard basis vectors.

Math Workspace anchor: h-e703d96158efc5c9
-/
noncomputable def skewPlaneColumn (i : Fin 2) : 𝔼[3] :=
  skewPlaneParametrization (EuclideanSpace.basisFun (Fin 2) ℝ i)

/-- The two given vectors occur as the actual derivative columns.

Math Workspace anchor: h-e703d96158efc5c9
-/
theorem skewPlane_columns :
    skewPlaneColumn 0 = WithLp.toLp 2 ![(1 : ℝ), 2, 1] ∧
    skewPlaneColumn 1 = WithLp.toLp 2 ![(2 : ℝ), -1, 1] := by
  constructor <;> simp [skewPlaneColumn, EuclideanSpace.basisFun_apply,
    skewPlaneParametrization_apply]

/-- The exact transpose product for the derivative matrix.

Math Workspace anchor: h-e703d96158efc5c9
-/
theorem skewPlane_gram_matrix :
    skewPlaneMatrix.transpose * skewPlaneMatrix = !![6, 1; 1, 6] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [skewPlaneMatrix, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]

/-- The original column inner products give the same `2`-by-`2` matrix.

Math Workspace anchor: h-e703d96158efc5c9
-/
theorem skewPlane_columnGram : Matrix.gram ℝ skewPlaneColumn = (!![6, 1; 1, 6] : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [← skewPlane_gram_matrix]
  have h := gram_image_orthonormalBasis_eq_transpose_mul (EuclideanSpace.basisFun (Fin 2) ℝ)
    (EuclideanSpace.basisFun (Fin 3) ℝ) skewPlaneParametrization.toLinearMap
  simpa only [skewPlane_toMatrix] using h

/-- Both columns have squared norm six and their inner product equals one.

Math Workspace anchor: h-e703d96158efc5c9
-/
theorem skewPlane_column_norms_inner :
    ‖skewPlaneColumn 0‖^2 = 6 ∧ ‖skewPlaneColumn 1‖^2 = 6 ∧
      ⟪skewPlaneColumn 0, skewPlaneColumn 1⟫_ℝ = 1 := by
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) skewPlane_columnGram
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) skewPlane_columnGram
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) skewPlane_columnGram
  exact ⟨by simpa [real_inner_self_eq_norm_sq] using h00,
    by simpa [real_inner_self_eq_norm_sq] using h11, by simpa using h01⟩

/-- The Gram determinant is thirty-five and the rectangular Jacobian is its
positive square root.

Math Workspace anchor: h-e703d96158efc5c9
-/
theorem skewPlane_gram_det_jacobian :
    (skewPlaneMatrix.transpose * skewPlaneMatrix).det = 35 ∧
      rectangular_gram_jacobian skewPlaneParametrization = Real.sqrt 35 := by
  have hDet : (skewPlaneMatrix.transpose * skewPlaneMatrix).det = 35 := by
    rw [skewPlane_gram_matrix, Matrix.det_fin_two]
    norm_num
  refine ⟨hDet, ?_⟩
  simp only [rectangular_gram_jacobian, skewPlane_toMatrix, hDet]

theorem skewPlane_injective : Function.Injective skewPlaneParametrization := by
  apply (rectangular_gram_jacobian_pos_iff _).1
  rw [skewPlane_gram_det_jacobian.2]
  positivity

/-- The nonzero Gram determinant gives two linearly independent columns.

Math Workspace anchor: h-e703d96158efc5c9
-/
theorem skewPlane_columns_linearlyIndependent : LinearIndependent ℝ skewPlaneColumn :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent.map'
    skewPlaneParametrization.toLinearMap (LinearMap.ker_eq_bot.2 skewPlane_injective)

/-- The uncorrected product of column lengths is six. The true multiplier is
that product times the sine of the actual angle, which is strictly below one.

Math Workspace anchor: h-e703d96158efc5c9
-/
theorem skewPlane_sine_correction :
    ‖skewPlaneColumn 0‖ * ‖skewPlaneColumn 1‖ = 6 ∧
      Real.sin (InnerProductGeometry.angle (skewPlaneColumn 0) (skewPlaneColumn 1)) = Real.sqrt 35 / 6 ∧
      rectangular_gram_jacobian skewPlaneParametrization =
        ‖skewPlaneColumn 0‖ * ‖skewPlaneColumn 1‖ *
          Real.sin (InnerProductGeometry.angle (skewPlaneColumn 0) (skewPlaneColumn 1)) ∧
      Real.sin (InnerProductGeometry.angle (skewPlaneColumn 0) (skewPlaneColumn 1)) < 1 := by
  obtain ⟨h0, h1, hInner⟩ := skewPlane_column_norms_inner
  have hLength0 : ‖skewPlaneColumn 0‖ = Real.sqrt 6 := by
    rw [← h0, Real.sqrt_sq (norm_nonneg _)]
  have hLength1 : ‖skewPlaneColumn 1‖ = Real.sqrt 6 := by
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  have hProduct : ‖skewPlaneColumn 0‖ * ‖skewPlaneColumn 1‖ = 6 := by
    rw [hLength0, hLength1, ← sq, Real.sq_sqrt (by norm_num)]
  have hAngle := InnerProductGeometry.sin_angle_mul_norm_mul_norm (skewPlaneColumn 0) (skewPlaneColumn 1)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h0, h1, hInner] at hAngle
  norm_num only [show (6 : ℝ)*6-1*1 = 35 by norm_num] at hAngle
  have hValue : Real.sin (InnerProductGeometry.angle (skewPlaneColumn 0) (skewPlaneColumn 1)) = Real.sqrt 35 / 6 :=
    (eq_div_iff (by norm_num : (6 : ℝ) ≠ 0)).2 (by simpa only [hProduct] using hAngle)
  have hSmall : Real.sqrt 35 < 6 := by
    have hSq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 35)
    nlinarith [Real.sqrt_nonneg 35]
  exact ⟨hProduct, hValue, by rw [skewPlane_gram_det_jacobian.2, mul_comm]; exact hAngle.symm,
    hValue ▸ (div_lt_one (by norm_num : (0 : ℝ) < 6)).2 hSmall⟩

/-- The true Euclidean parameter rectangle is the inverse image of the closed
coordinate rectangle under the standard coordinates.

Math Workspace anchor: h-e703d96158efc5c9
-/
def skewPlaneParameterRectangle : Set 𝔼[2] :=
  WithLp.ofLp ⁻¹' Icc (0 : Fin 2 → ℝ) ![2, 3]

/-- Membership in the true parameter rectangle is precisely membership in both
stated closed coordinate intervals.

Math Workspace anchor: h-e703d96158efc5c9
-/
theorem mem_skewPlaneParameterRectangle {x : 𝔼[2]} :
    x ∈ skewPlaneParameterRectangle ↔ x 0 ∈ Icc 0 2 ∧ x 1 ∈ Icc 0 3 := by
  simp only [skewPlaneParameterRectangle, mem_preimage, mem_Icc, Pi.le_def, Pi.zero_apply, Fin.forall_fin_two]
  simp [and_assoc, and_left_comm]

/-- Lebesgue area of the closed parameter rectangle in the true Euclidean plane.

Math Workspace anchor: h-e703d96158efc5c9
-/
theorem skewPlaneParameterRectangle_volume : volume skewPlaneParameterRectangle = 6 := by
  rw [skewPlaneParameterRectangle, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (show MeasurableSet (Icc (0 : Fin 2 → ℝ) ![2,3]) from measurableSet_Icc).nullMeasurableSet,
    Real.volume_Icc_pi]
  norm_num [Fin.prod_univ_two]

end MathLibrary.GeometricMeasureTheory
