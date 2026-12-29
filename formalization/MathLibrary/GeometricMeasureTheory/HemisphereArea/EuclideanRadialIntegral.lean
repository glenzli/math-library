import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Metric Set
open scoped ENNReal Real

private theorem complex_lintegral_ball_radial (R : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z in ball (0 : ℂ) R, f ‖z‖ =
      ENNReal.ofReal (2*Real.pi) * ∫⁻ r in Ioo 0 R, ENNReal.ofReal r * f r := by
  let F : ℂ → ℝ≥0∞ := (ball (0 : ℂ) R).indicator (fun z => f ‖z‖)
  let g (r : ℝ) := ENNReal.ofReal r * f r
  let mask := (Iio R).indicator g
  have hMeasMask : Measurable mask :=
    (ENNReal.continuous_ofReal.measurable.mul hf).indicator measurableSet_Iio
  have hMain :
      ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p) =
        ∫⁻ p in polarCoord.target, mask p.1 := by
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    have hRadius : 0 < p.1 := hp.1
    have hBall : Complex.polarCoord.symm p ∈ ball (0 : ℂ) R ↔ p.1 < R := by
      rw [mem_ball,dist_zero_right,Complex.norm_polarCoord_symm,abs_of_pos hRadius]
    change ENNReal.ofReal p.1 * (ball (0 : ℂ) R).indicator (fun z => f ‖z‖)
        (Complex.polarCoord.symm p) = (Iio R).indicator g p.1
    by_cases hSmall : p.1 ∈ Iio R
    · unfold g
      rw [indicator_of_mem (hBall.2 hSmall),indicator_of_mem hSmall,
        Complex.norm_polarCoord_symm,abs_of_pos hRadius]
    · rw [indicator_of_notMem (fun h => hSmall (hBall.1 h)),indicator_of_notMem hSmall,mul_zero]
  have hRestricted :
      ∫⁻ r in Ioi 0, mask r = ∫⁻ r in Ioo 0 R, g r := by
    change (∫⁻ r in Ioi 0, (Iio R).indicator g r) = _
    rw [lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
    congr 2
    ext r
    simp only [mem_inter_iff,mem_Iio,mem_Ioi,mem_Ioo,and_comm]
  have hFactors :
      ∫⁻ p in polarCoord.target, mask p.1 =
        ENNReal.ofReal (2*Real.pi) * ∫⁻ r in Ioo 0 R, g r := by
    change (∫⁻ p : ℝ × ℝ, mask p.1 ∂((volume : Measure ℝ).prod volume).restrict
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi)) = _
    rw [← Measure.prod_restrict]
    change (∫⁻ p : ℝ × ℝ, (mask ∘ Prod.fst) p ∂(volume.restrict (Ioi 0)).prod
      (volume.restrict (Ioo (-Real.pi) Real.pi))) = _
    rw [lintegral_prod _ (hMeasMask.comp measurable_fst).aemeasurable]
    change (∫⁻ r in Ioi 0, ∫⁻ _ in Ioo (-Real.pi) Real.pi, mask r) = _
    simp_rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo]
    rw [show Real.pi - -Real.pi = 2*Real.pi by ring,lintegral_mul_const _ hMeasMask,
      hRestricted,mul_comm]
  rw [← lintegral_indicator measurableSet_ball]
  exact (Complex.lintegral_comp_polarCoord_symm F).symm.trans (hMain.trans hFactors)

/-- Polar integration of a nonnegative radial function on the actual
Euclidean two-dimensional ball.

Math Workspace anchor: h-457ba871783f57ca
-/
theorem euclidean_finTwo_lintegral_ball_radial (R : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin 2)) R, f ‖x‖ =
      ENNReal.ofReal (2*Real.pi) * ∫⁻ r in Ioo 0 R, ENNReal.ofReal r * f r := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let F : ℂ → ℝ≥0∞ := (ball (0 : ℂ) R).indicator (fun z => f ‖z‖)
  have hPres := e.measurePreserving
  rw [← complex_lintegral_ball_radial R f hf,← lintegral_indicator measurableSet_ball,
    ← lintegral_indicator measurableSet_ball]
  change ∫⁻ x, (ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator (fun x => f ‖x‖) x =
    ∫⁻ z, F z
  rw [← hPres.lintegral_comp_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding F]
  apply lintegral_congr
  intro x
  have hMem : e x ∈ ball (0 : ℂ) R ↔ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
    simp only [mem_ball,dist_zero_right,e.norm_map]
  change (ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator (fun x => f ‖x‖) x = F (e x)
  unfold F
  by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R
  · rw [indicator_of_mem hx,indicator_of_mem (hMem.2 hx),e.norm_map]
  · rw [indicator_of_notMem hx,indicator_of_notMem (fun h => hx (hMem.1 h))]

end MathLibrary.GeometricMeasureTheory
