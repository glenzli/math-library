import MathLibrary.GeometricMeasureTheory.LipschitzCurveArea.CurveAreaLineCoordinates
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Set WithLp
open scoped ENNReal Matrix

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

noncomputable section

/-- The two row gradients of the oblique linear map in Cartesian orthonormal coordinates. -/
def obliqueCoareaMatrix : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 2; 0, 2, -1]

/-- The actual linear map from Euclidean three-space to Euclidean two-space. -/
def obliqueCoareaMap : 𝔼[3] →L[ℝ] 𝔼[2] :=
  obliqueCoareaMatrix.toEuclideanLin.toContinuousLinearMap

theorem oblique_coarea_map_apply (x : 𝔼[3]) :
    obliqueCoareaMap x = toLp 2 ![x 0 + 2 * x 2, 2 * x 1 - x 2] := by
  apply PiLp.ext
  intro i
  change (obliqueCoareaMatrix *ᵥ ofLp x) i = ![x 0 + 2 * x 2, 2 * x 1 - x 2] i
  fin_cases i <;>
    simp [obliqueCoareaMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

theorem oblique_coarea_derivative_matrix (x : 𝔼[3]) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fderiv ℝ obliqueCoareaMap x).toLinearMap = obliqueCoareaMatrix := by
  rw [obliqueCoareaMap.fderiv]
  change LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis obliqueCoareaMatrix.toEuclideanLin = _
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

/-- The row Gram matrix records the interaction of the two gradients.

Math Workspace anchor: h-952da587e5e03df6
-/
theorem oblique_coarea_row_gram :
    obliqueCoareaMatrix * obliqueCoareaMatrix.transpose = !![5, -2; -2, 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [obliqueCoareaMatrix, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]

/-- The ratio from volume to level-set length uses the row Gram determinant. -/
def obliqueCoareaJacobian (x : 𝔼[3]) : ℝ :=
  let D := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ obliqueCoareaMap x).toLinearMap
  Real.sqrt (D * D.transpose).det

/-- Math Workspace anchor: h-952da587e5e03df6
-/
theorem oblique_coarea_jacobian_eq (x : 𝔼[3]) : obliqueCoareaJacobian x = Real.sqrt 21 := by
  unfold obliqueCoareaJacobian
  rw [oblique_coarea_derivative_matrix]
  change Real.sqrt (obliqueCoareaMatrix * obliqueCoareaMatrix.transpose).det = _
  rw [oblique_coarea_row_gram, Matrix.det_fin_two]
  norm_num

theorem oblique_coarea_row_norm_product :
    ‖(toLp 2 (obliqueCoareaMatrix 0) : 𝔼[3])‖ *
      ‖(toLp 2 (obliqueCoareaMatrix 1) : 𝔼[3])‖ = 5 := by
  have h (i : Fin 2) : ‖(toLp 2 (obliqueCoareaMatrix i) : 𝔼[3])‖ = Real.sqrt 5 := by
    rw [EuclideanSpace.norm_eq]
    fin_cases i <;>
      norm_num [obliqueCoareaMatrix, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [h, h, ← sq]
  exact Real.sq_sqrt (by norm_num)

theorem oblique_coarea_jacobian_lt_row_norm_product (x : 𝔼[3]) :
    obliqueCoareaJacobian x <
      ‖(toLp 2 (obliqueCoareaMatrix 0) : 𝔼[3])‖ *
        ‖(toLp 2 (obliqueCoareaMatrix 1) : 𝔼[3])‖ := by
  rw [oblique_coarea_jacobian_eq, oblique_coarea_row_norm_product]
  exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

private def obliqueCoordinatesMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 2; 0, 2, -1; 0, 0, 1]

private def obliqueInverseCoordinatesMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, -2; 0, 1 / 2, 1 / 2; 0, 0, 1]

private theorem oblique_coordinates_matrix_apply (x : 𝔼[3]) :
    obliqueCoordinatesMatrix.toEuclideanLin x =
      toLp 2 ![x 0 + 2 * x 2, 2 * x 1 - x 2, x 2] := by
  apply PiLp.ext
  intro i
  change (obliqueCoordinatesMatrix *ᵥ ofLp x) i =
    ![x 0 + 2 * x 2, 2 * x 1 - x 2, x 2] i
  fin_cases i <;>
    simp [obliqueCoordinatesMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

private theorem oblique_inverse_coordinates_matrix_apply (w : 𝔼[3]) :
    obliqueInverseCoordinatesMatrix.toEuclideanLin w =
      toLp 2 ![w 0 - 2 * w 2, (w 1 + w 2) / 2, w 2] := by
  apply PiLp.ext
  intro i
  change (obliqueInverseCoordinatesMatrix *ᵥ ofLp w) i =
    ![w 0 - 2 * w 2, (w 1 + w 2) / 2, w 2] i
  fin_cases i <;>
    simp [obliqueInverseCoordinatesMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Global coordinate change recording the two outputs and the original third coordinate. -/
def obliqueCoareaCoordinates : 𝔼[3] ≃L[ℝ] 𝔼[3] :=
  ({ obliqueCoordinatesMatrix.toEuclideanLin with
    invFun := obliqueInverseCoordinatesMatrix.toEuclideanLin
    left_inv := by
      intro x
      change obliqueInverseCoordinatesMatrix.toEuclideanLin (obliqueCoordinatesMatrix.toEuclideanLin x) = x
      rw [oblique_coordinates_matrix_apply, oblique_inverse_coordinates_matrix_apply]
      apply PiLp.ext
      intro i
      fin_cases i <;> simp
    right_inv := by
      intro w
      change obliqueCoordinatesMatrix.toEuclideanLin (obliqueInverseCoordinatesMatrix.toEuclideanLin w) = w
      rw [oblique_inverse_coordinates_matrix_apply, oblique_coordinates_matrix_apply]
      apply PiLp.ext
      intro i
      fin_cases i <;> simp
      ring
    } : 𝔼[3] ≃ₗ[ℝ] 𝔼[3]).toContinuousLinearEquiv

theorem oblique_coarea_coordinates_apply (x : 𝔼[3]) :
    obliqueCoareaCoordinates x = toLp 2 ![obliqueCoareaMap x 0, obliqueCoareaMap x 1, x 2] := by
  change obliqueCoordinatesMatrix.toEuclideanLin x = _
  rw [oblique_coordinates_matrix_apply, oblique_coarea_map_apply]
  simp

theorem oblique_coarea_coordinates_symm_apply (w : 𝔼[3]) :
    obliqueCoareaCoordinates.symm w = toLp 2 ![w 0 - 2 * w 2, (w 1 + w 2) / 2, w 2] :=
  oblique_inverse_coordinates_matrix_apply w

/-- The inverse of the actual three-coordinate change has determinant one half.

Math Workspace anchor: h-952da587e5e03df6
-/
theorem oblique_coarea_inverse_det :
    LinearMap.det (obliqueCoareaCoordinates.symm : 𝔼[3] →ₗ[ℝ] 𝔼[3]) = 1 / 2 := by
  change LinearMap.det obliqueInverseCoordinatesMatrix.toEuclideanLin = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin, Matrix.det_fin_three]
  norm_num [obliqueInverseCoordinatesMatrix, Matrix.cons_val_two]

/-- Lebesgue volume of every set is scaled by one half under the inverse coordinates. -/
theorem oblique_coarea_inverse_volume (S : Set 𝔼[3]) :
    volume (obliqueCoareaCoordinates.symm '' S) = ENNReal.ofReal (1 / 2) * volume S := by
  change volume ((obliqueCoareaCoordinates.symm : 𝔼[3] →ₗ[ℝ] 𝔼[3]) '' S) = _
  rw [Measure.addHaar_image_linearMap, oblique_coarea_inverse_det, abs_of_nonneg (by norm_num)]

/-- The fiber parametrization holds the actual two-dimensional output fixed and varies the third coordinate. -/
def obliqueCoareaFiber (t : 𝔼[2]) (z : ℝ) : 𝔼[3] :=
  obliqueCoareaCoordinates.symm (toLp 2 ![t 0, t 1, z])

theorem oblique_coarea_fiber_apply (t : 𝔼[2]) (z : ℝ) :
    obliqueCoareaFiber t z = toLp 2 ![t 0 - 2 * z, (t 1 + z) / 2, z] := by
  rw [obliqueCoareaFiber, oblique_coarea_coordinates_symm_apply]
  simp

theorem oblique_coarea_fiber_output (t : 𝔼[2]) (z : ℝ) :
    obliqueCoareaMap (obliqueCoareaFiber t z) = t := by
  rw [oblique_coarea_fiber_apply, oblique_coarea_map_apply]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp
  ring

theorem oblique_coarea_fiber_range (t : 𝔼[2]) :
    range (obliqueCoareaFiber t) = obliqueCoareaMap ⁻¹' {t} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact mem_singleton_iff.mpr (oblique_coarea_fiber_output t z)
  · intro hx
    have h := mem_singleton_iff.mp hx
    refine ⟨x 2, ?_⟩
    unfold obliqueCoareaFiber
    apply obliqueCoareaCoordinates.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, oblique_coarea_coordinates_apply, h]

/-- The tangent velocity in every fiber when parameterized by the original third coordinate. -/
def obliqueCoareaFiberDirection : 𝔼[3] := toLp 2 ![-2, 1 / 2, 1]

private theorem oblique_coarea_fiber_affine (t : 𝔼[2]) (z : ℝ) :
    obliqueCoareaFiber t z = obliqueCoareaFiber t 0 + z • obliqueCoareaFiberDirection := by
  rw [oblique_coarea_fiber_apply, oblique_coarea_fiber_apply]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [obliqueCoareaFiberDirection] <;> ring

theorem oblique_coarea_fiber_hasDerivAt (t : 𝔼[2]) (z : ℝ) :
    HasDerivAt (obliqueCoareaFiber t) obliqueCoareaFiberDirection z := by
  have h := ((hasDerivAt_id' (x := z)).smul_const obliqueCoareaFiberDirection).const_add
    (obliqueCoareaFiber t 0)
  have hf : (fun u : ℝ => obliqueCoareaFiber t 0 + u • obliqueCoareaFiberDirection) =
      obliqueCoareaFiber t := funext fun u => (oblique_coarea_fiber_affine t u).symm
  rwa [one_smul, hf] at h

/-- Math Workspace anchor: h-952da587e5e03df6
-/
theorem oblique_coarea_fiber_direction_norm : ‖obliqueCoareaFiberDirection‖ = Real.sqrt 21 / 2 := by
  rw [EuclideanSpace.norm_eq]
  have he : (∑ i : Fin 3, ‖obliqueCoareaFiberDirection i‖ ^ 2) = 21 / 4 := by
    norm_num [obliqueCoareaFiberDirection, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [he, Real.sqrt_div (by norm_num : 0 ≤ (21 : ℝ))]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- The exact one-dimensional Hausdorff volume of each parametrized fiber subset. -/
theorem oblique_coarea_fiber_length (t : 𝔼[2]) (S : Set ℝ) :
    normalizedHausdorffMeasure 1 (obliqueCoareaFiber t '' S) =
      ENNReal.ofReal (Real.sqrt 21 / 2) * volume S := by
  have hImage : obliqueCoareaFiber t '' S =
      (IsometryEquiv.addLeft (obliqueCoareaFiber t 0)) ''
        ((fun z : ℝ => z • obliqueCoareaFiberDirection) '' S) := by
    rw [image_image]
    exact image_congr (fun z _ => oblique_coarea_fiber_affine t z)
  rw [normalizedHausdorffMeasure_one_eq_hausdorffMeasure, hImage, IsometryEquiv.hausdorffMeasure_image,
    hausdorffMeasure_smul_right_image, hausdorffMeasure_real]
  change (↑‖obliqueCoareaFiberDirection‖₊ : ℝ≥0∞) * volume S = _
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, oblique_coarea_fiber_direction_norm]

/-- The fiber speed equals the row Gram Jacobian times the inverse volume multiplier.

Math Workspace anchor: h-952da587e5e03df6
-/
theorem oblique_coarea_fiber_speed_eq_jacobian_mul_inverse_det (t : 𝔼[2]) (z : ℝ) :
    ‖deriv (obliqueCoareaFiber t) z‖ = obliqueCoareaJacobian (obliqueCoareaFiber t z) *
      |LinearMap.det (obliqueCoareaCoordinates.symm : 𝔼[3] →ₗ[ℝ] 𝔼[3])| := by
  rw [(oblique_coarea_fiber_hasDerivAt t z).deriv, oblique_coarea_fiber_direction_norm,
    oblique_coarea_jacobian_eq, oblique_coarea_inverse_det, abs_of_nonneg (by norm_num)]
  ring

end

end MathLibrary.GeometricMeasureTheory
