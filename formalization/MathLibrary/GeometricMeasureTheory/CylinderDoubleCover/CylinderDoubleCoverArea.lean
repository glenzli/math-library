import MathLibrary.Analysis.Area.CylinderHausdorffArea
import MathLibrary.GeometricMeasureTheory.LinearHausdorffArea.NormalizedLinearArea

open MathLibrary.Analysis MathLibrary.Analysis.CylinderParameterization
open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Matrix Real

namespace MathLibrary.GeometricMeasureTheory

private abbrev CylinderPlane := EuclideanSpace ℝ (Fin 2)
private abbrev CylinderSpace := EuclideanSpace ℝ (Fin 3)

/-- The ordinary angle and height coordinates on the Euclidean parameter plane. -/
noncomputable def cylinderAngleCoordinates : CylinderPlane →L[ℝ] (ℝ × ℝ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).prod (EuclideanSpace.proj (𝕜 := ℝ) 1)

/-- The original angle-height parameterization on the actual Euclidean plane. -/
noncomputable def cylinderEuclidean (R : ℝ) (p : CylinderPlane) : CylinderSpace :=
  cylinder R (cylinderAngleCoordinates p)

/-- In the standard orthonormal coordinates the true derivative has the two
specified angular and height columns.

Math Workspace anchor: h-8312246327385328
-/
theorem cylinderEuclidean_derivative_matrix (R : ℝ) (p : CylinderPlane) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (fderiv ℝ (cylinderEuclidean R) p).toLinearMap =
      !![-(R * Real.sin (p 0)), 0; R * Real.cos (p 0), 0; 0, 1] := by
  have hD := (((hasStrictFDerivAt_cylinder R (cylinderAngleCoordinates p)).hasFDerivAt).comp p
    cylinderAngleCoordinates.hasFDerivAt).fderiv
  have hCoords : cylinderAngleCoordinates p = (p 0,p 1) := rfl
  change fderiv ℝ (cylinderEuclidean R) p =
    (differential R (cylinderAngleCoordinates p).1).comp cylinderAngleCoordinates at hD
  rw [hD,hCoords]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
      cylinderAngleCoordinates,differential_apply,point]

/-- The Euclidean Gram Jacobian of the genuine derivative is the radius.

Math Workspace anchor: h-8312246327385328
-/
theorem cylinderEuclidean_jacobian_eq_radius {R : ℝ} (hR : 0 ≤ R) (p : CylinderPlane) :
    rectangular_gram_jacobian (fderiv ℝ (cylinderEuclidean R) p) = R := by
  let M : Matrix (Fin 3) (Fin 2) ℝ := !![-(R * Real.sin (p 0)), 0; R * Real.cos (p 0), 0; 0, 1]
  have hGram : M.transpose * M = !![R^2, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply,Fin.sum_univ_three]
    · change (-(R * Real.sin (p 0))) * (-(R * Real.sin (p 0))) +
        (R * Real.cos (p 0)) * (R * Real.cos (p 0)) + 0*0 = R^2
      calc
        _ = R^2 * (Real.sin (p 0)^2 + Real.cos (p 0)^2) := by ring
        _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]
    · change (-(R * Real.sin (p 0))) * 0 + (R * Real.cos (p 0)) * 0 + 0*1 = 0
      norm_num
    · change 0 * (-(R * Real.sin (p 0))) + 0 * (R * Real.cos (p 0)) + 1*0 = 0
      norm_num
    · change (0 : ℝ)*0 + 0*0 + 1*1 = 1
      norm_num
  rw [rectangular_gram_jacobian,cylinderEuclidean_derivative_matrix]
  change Real.sqrt (M.transpose * M).det = R
  rw [hGram, Matrix.det_fin_two]
  simpa using Real.sqrt_sq hR

private theorem cylinderAngleCoordinates_measurePreserving :
    MeasurePreserving cylinderAngleCoordinates (volume : Measure CylinderPlane) (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).comp
    (PiLp.volume_preserving_ofLp (Fin 2))

/-- Integrating the actual derivative's Gram Jacobian on the two open turns
and the open height interval gives exactly (4pi RH).

Math Workspace anchor: h-8312246327385328
-/
theorem cylinderEuclidean_double_integral {R H : ℝ} (hR : 0 < R) (hH : 0 < H) :
    (∫ p in cylinderAngleCoordinates ⁻¹' doubleDomain H,
      rectangular_gram_jacobian (fderiv ℝ (cylinderEuclidean R) p)) = 4 * Real.pi * R * H := by
  have hD : MeasurableSet (doubleDomain H) := measurableSet_Ioo.prod measurableSet_Ioo
  simp_rw [cylinderEuclidean_jacobian_eq_radius hR.le]
  rw [setIntegral_const, measureReal_def,
    cylinderAngleCoordinates_measurePreserving.measure_preimage hD.nullMeasurableSet, doubleDomain,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero, sub_zero,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * Real.pi),
    ENNReal.toReal_ofReal hH.le]
  change (4 * Real.pi * H) * R = _
  ring

/-- The actual vertical seam has zero two-dimensional cube-normalized measure.

Math Workspace anchor: h-8312246327385328
-/
theorem normalizedHausdorffMeasure_cylinder_seam (R H : ℝ) :
    normalizedHausdorffMeasure 2 (seam R H) = 0 := by
  rw [normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure]
  exact seam_area_zero R H

/-- The true lateral image has normalized Hausdorff area exactly (2pi RH).

Math Workspace anchor: h-8312246327385328
-/
theorem normalizedHausdorffMeasure_cylinder_lateral {R H : ℝ} (hR : 0 < R) (hH : 0 < H) :
    normalizedHausdorffMeasure 2 (lateralSurface R H) = ENNReal.ofReal (2 * Real.pi * R * H) := by
  rw [normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure]
  exact CylinderHausdorffArea.lateral_area hR hH

/-- One open turn is injective and covers exactly the complement of the seam.
This piece has the same area as the original lateral image.

Math Workspace anchor: h-8312246327385328
-/
theorem cylinder_single_turn_image_and_area {R H : ℝ} (hR : 0 < R) (hH : 0 < H) :
    InjOn (cylinder R) (angleDomain H) ∧
      cylinder R '' angleDomain H = lateralSurface R H \ seam R H ∧
      normalizedHausdorffMeasure 2 (cylinder R '' angleDomain H) =
        ENNReal.ofReal (2 * Real.pi * R * H) := by
  have hDisjoint : Disjoint (cylinder R '' angleDomain H) (seam R H) := by
    refine disjoint_left.2 ?_
    rintro q ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩ hSeam
    have hFiber := encard_fiber_at_seam hR.ne' hSeam
    have hNe : (u,v) ≠ (u+2*Real.pi,v) := fun h => by
      have hAngle := congrArg Prod.fst h
      dsimp at hAngle
      linarith only [hAngle,Real.pi_pos]
    rw [fiber_off_seam hR.ne' hu hv, encard_pair hNe] at hFiber
    norm_num at hFiber
  have hPiece : cylinder R '' angleDomain H = lateralSurface R H \ seam R H := by
    rw [lateral_eq_union]
    ext q
    constructor
    · intro hq
      exact ⟨Or.inl hq,disjoint_left.1 hDisjoint hq⟩
    · rintro ⟨hq | hq,hOff⟩
      · exact hq
      · exact (hOff hq).elim
  let ν : Measure CylinderSpace := normalizedHausdorffMeasure 2
  have hArea : ν (lateralSurface R H) = ν (cylinder R '' angleDomain H) := by
    rw [lateral_eq_union]
    apply le_antisymm _ (measure_mono subset_union_left)
    calc
      _ ≤ ν (cylinder R '' angleDomain H) + ν (seam R H) := measure_union_le _ _
      _ = _ := by
        change ν (cylinder R '' angleDomain H) + normalizedHausdorffMeasure 2 (seam R H) = _
        rw [normalizedHausdorffMeasure_cylinder_seam,add_zero]
  exact ⟨injOn_single_turn hR.ne',hPiece,hArea.symm.trans (normalizedHausdorffMeasure_cylinder_lateral hR hH)⟩

/-- The true source fibers have exactly two points off the seam, almost
everywhere for normalized Hausdorff area on the actual lateral image.

Math Workspace anchor: h-8312246327385328
-/
theorem normalized_cylinder_double_fiber_ae {R H : ℝ} (hR : 0 < R) :
    ∀ᵐ q ∂(normalizedHausdorffMeasure 2 : Measure CylinderSpace).restrict (lateralSurface R H),
      (parameterFiber R H q).encard = 2 := by
  rw [normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure]
  exact ae_encard_fiber_eq_two hR

/-- The two-turn parameter integral is twice the true area, including the
correct multiplicity almost everywhere.

Math Workspace anchor: h-8312246327385328
-/
theorem cylinderEuclidean_double_integral_eq_twice_area {R H : ℝ} (hR : 0 < R) (hH : 0 < H) :
    (∫ p in cylinderAngleCoordinates ⁻¹' doubleDomain H,
      rectangular_gram_jacobian (fderiv ℝ (cylinderEuclidean R) p)) =
        2 * (normalizedHausdorffMeasure 2 (lateralSurface R H)).toReal := by
  rw [cylinderEuclidean_double_integral hR hH, normalizedHausdorffMeasure_cylinder_lateral hR hH,
    ENNReal.toReal_ofReal (by positivity)]
  ring

end MathLibrary.GeometricMeasureTheory
