import MathLibrary.GeometricMeasureTheory.RotatingSurface.RotatingSurfaceGeometry
import MathLibrary.GeometricMeasureTheory.RotatingSurface.RotatingSurfaceIntegral

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set
open scoped ENNReal

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

private theorem ribbonCoordinates_volumePreserving :
    MeasurePreserving (fun x : 𝔼[2] => (x 0, x 1)) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private theorem ribbonDensity_lintegral :
    (∫⁻ x in rotatingSurfaceDomain, rectifiableAreaDensity rotatingSurface x) =
      ENNReal.ofReal (Real.pi * ∫ u in (-1 : ℝ)..1, Real.sqrt (1 + u ^ 2)) := by
  have hContinuity : Continuous (fun u : ℝ => Real.sqrt (1 + u ^ 2)) := by fun_prop
  have hMeas : Measurable (fun u : ℝ => ENNReal.ofReal (Real.sqrt (1 + u ^ 2))) :=
    ENNReal.measurable_ofReal.comp hContinuity.measurable
  let f : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.sqrt (1 + z.1 ^ 2))
  have hf : Measurable f := hMeas.comp measurable_fst
  have hRectangle : MeasurableSet (Icc (-1 : ℝ) 1 ×ˢ Icc 0 Real.pi) :=
    measurableSet_Icc.prod measurableSet_Icc
  calc
    _ = ∫⁻ x in rotatingSurfaceDomain, f (x 0, x 1) := by
      simp only [rectifiableAreaDensity, rotatingSurface_jacobian, f]
    _ = ∫⁻ z in Icc (-1 : ℝ) 1 ×ˢ Icc 0 Real.pi, f z :=
      ribbonCoordinates_volumePreserving.setLIntegral_comp_preimage hRectangle hf
    _ = ∫⁻ u in Icc (-1 : ℝ) 1,
          ENNReal.ofReal (Real.sqrt (1 + u ^ 2)) * ENNReal.ofReal Real.pi := by
      change (∫⁻ z in Icc (-1 : ℝ) 1 ×ˢ Icc 0 Real.pi, f z
        ∂(volume : Measure ℝ).prod volume) = _
      rw [setLIntegral_prod f hf.aemeasurable]
      simp only [f, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
    _ = _ := by
      rw [lintegral_mul_const _ hMeas]
      rw [← ofReal_integral_eq_lintegral_ofReal hContinuity.continuousOn.integrableOn_Icc
        (ae_of_all _ fun u => Real.sqrt_nonneg (1 + u ^ 2))]
      rw [mul_comm, ← ENNReal.ofReal_mul Real.pi_pos.le,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

/-- Applying the smooth injective area formula to the actual closed
rectangle, and integrating out the angular parameter, gives the indicated
one-dimensional area integral for the measurable Euclidean image.

Math Workspace anchor: h-a971626f198e99a6
-/
theorem rotatingSurface_area_integral :
    MeasurableSet (rotatingSurface '' rotatingSurfaceDomain) ∧
      normalizedHausdorffMeasure 2 (rotatingSurface '' rotatingSurfaceDomain) =
        ENNReal.ofReal (Real.pi * ∫ u in (-1 : ℝ)..1, Real.sqrt (1 + u ^ 2)) := by
  have hMeas : MeasurableSet rotatingSurfaceDomain :=
    (measurableSet_Icc.prod measurableSet_Icc).preimage ribbonCoordinates_volumePreserving.measurable
  have hArea := smoothInjective_areaFormula (F := rotatingSurface) (U := univ)
    isOpen_univ hMeas (subset_univ _) rotatingSurface_contDiff.contDiffOn
    rotatingSurface_injective.injOn (fun x _ => rotatingSurface_fderiv_injective x)
  exact ⟨hArea.1, hArea.2.trans ribbonDensity_lintegral⟩

/-- The normalized two-dimensional Hausdorff measure of the actual
rotating-ribbon image is the stated finite real area.

Math Workspace anchor: h-a971626f198e99a6
-/
theorem rotatingSurface_area :
    normalizedHausdorffMeasure 2 (rotatingSurface '' rotatingSurfaceDomain) =
      ENNReal.ofReal (Real.pi * (Real.sqrt 2 + Real.log (1 + Real.sqrt 2))) := by
  rw [rotatingSurface_area_integral.2, rotatingSurface_intervalIntegral]

end MathLibrary.GeometricMeasureTheory
