import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalPairCoordinates
import MathLibrary.GeometricMeasureTheory.ShortNormalCoordinates.ShortNormalLocalCalculus
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Change of variables on an actual normal-coordinate patch -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "V[" m "]" => EuclideanSpace ℝ (Fin m)

/-- The nonnegative Jacobian density after identifying the chart parameter
and the real displacement with the physical Euclidean domain. -/
def shortNormalChartVolumeDensity {m : ℕ} (f n : V[m] → V[m + 1]) (z : V[m] × ℝ) :
    ℝ≥0∞ :=
  ENNReal.ofReal |(fderiv ℝ (shortNormalChartMap f n ∘ shortNormalPairCoordinates m)
    ((shortNormalPairCoordinates m).symm z)).det|

theorem measurable_shortNormalChartVolumeDensity {m : ℕ} (f n : V[m] → V[m + 1]) :
    Measurable (shortNormalChartVolumeDensity f n) :=
  ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
    (ContinuousLinearMap.continuous_det.measurable.comp
      ((measurable_fderiv ℝ _).comp (shortNormalPairCoordinates m).symm.continuous.measurable)))

/-- The true Lebesgue volume of the image of a measurable product under an
injective normal chart is the iterated integral of its actual Jacobian. -/
theorem short_normal_chart_volume {m : ℕ} {f n : V[m] → V[m + 1]}
    {S : Set V[m]} {I : Set ℝ} (hS : MeasurableSet S) (hI : MeasurableSet I)
    (hf : ∀ u ∈ S, DifferentiableAt ℝ f u) (hn : ∀ u ∈ S, DifferentiableAt ℝ n u)
    (hinj : InjOn (shortNormalChartMap f n) (S ×ˢ I)) :
    MeasurableSet (shortNormalChartMap f n '' (S ×ˢ I)) ∧
    volume (shortNormalChartMap f n '' (S ×ˢ I)) =
      ∫⁻ u in S, ∫⁻ t in I, shortNormalChartVolumeDensity f n (u, t) := by
  let e := shortNormalPairCoordinates m
  let F := shortNormalChartMap f n ∘ e
  let R := e ⁻¹' (S ×ˢ I)
  have hR : MeasurableSet R := (hS.prod hI).preimage e.continuous.measurable
  have hF (z : V[m + 1]) (hz : z ∈ R) : DifferentiableAt ℝ F z := by
    have hu : (e z).1 ∈ S := hz.1
    have hfun : DifferentiableAt ℝ (shortNormalChartMap f n) (e z) :=
      ((hf _ hu).comp (e z) differentiableAt_fst).add
        (differentiableAt_snd.smul ((hn _ hu).comp (e z) differentiableAt_fst))
    exact hfun.comp z e.differentiableAt
  have hwithin (z : V[m + 1]) (hz : z ∈ R) :
      HasFDerivWithinAt F (fderiv ℝ F z) R z :=
    (hF z hz).hasFDerivAt.hasFDerivWithinAt
  have hinjF : InjOn F R := hinj.comp e.injective.injOn (fun _ hz => hz)
  have himage : F '' R = shortNormalChartMap f n '' (S ×ˢ I) := by
    change (shortNormalChartMap f n ∘ e) '' (e ⁻¹' (S ×ˢ I)) = _
    rw [Set.image_comp, e.surjective.image_preimage]
  refine ⟨himage ▸ measurable_image_of_fderivWithin hR hwithin hinjF, ?_⟩
  rw [← himage, ← lintegral_abs_det_fderiv_eq_addHaar_image volume hR hwithin hinjF]
  have hJ (z : V[m + 1]) : shortNormalChartVolumeDensity f n (e z) =
      ENNReal.ofReal |(fderiv ℝ F z).det| := by
    change ENNReal.ofReal |(fderiv ℝ F (e.symm (e z))).det| = _
    rw [e.symm_apply_apply]
  simp_rw [← hJ]
  rw [(shortNormalPairCoordinates_preserves_volume m).setLIntegral_comp_preimage (hS.prod hI)
    (measurable_shortNormalChartVolumeDensity f n)]
  exact setLIntegral_prod _ (measurable_shortNormalChartVolumeDensity f n).aemeasurable

end MathLibrary.GeometricMeasureTheory
