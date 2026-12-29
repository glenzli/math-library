import MathLibrary.GeometricMeasureTheory.Crofton.CroftonAngularAverage
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Tonelli's calculation for the measurable tangent field and any
nonnegative Borel weight. Only unit length almost everywhere is used in this
angular integration step, including when the weighted mass is infinite. -/
theorem crofton_weighted_tangent_angular_average (μ : Measure Plane) [SFinite μ]
    {τ : Plane → Plane} (hτ : Measurable τ) (hunit : ∀ᵐ x ∂μ, ‖τ x‖ = 1)
    {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ θ in Ico 0 Real.pi, ∫⁻ x, g x *
      ENNReal.ofReal |crofton_projection (crofton_normal θ) (τ x)| ∂μ) =
      2 * ∫⁻ x, g x ∂μ := by
  have hProj : Measurable (fun p : ℝ × Plane =>
      crofton_projection (crofton_normal p.1) (τ p.2)) :=
    continuous_crofton_projection_normal.measurable.comp
      (measurable_fst.prodMk (hτ.comp measurable_snd))
  have hAbs : Measurable (fun p : ℝ × Plane =>
      |crofton_projection (crofton_normal p.1) (τ p.2)|) :=
    continuous_abs.measurable.comp hProj
  have hWeight : Measurable (fun p : ℝ × Plane => g p.2 *
      ENNReal.ofReal |crofton_projection (crofton_normal p.1) (τ p.2)|) :=
    (hg.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp hAbs)
  let η : Measure ℝ := volume.restrict (Ico 0 Real.pi)
  let f (θ : ℝ) (x : Plane) := g x * ENNReal.ofReal |crofton_projection (crofton_normal θ) (τ x)|
  have hJoint : AEMeasurable (uncurry f) (η.prod μ) := hWeight.aemeasurable
  have hInner : (fun x => ∫⁻ θ, f θ x ∂η) =ᵐ[μ] fun x => 2 * g x := by
    filter_upwards [hunit] with x hx
    let q (θ : ℝ) := ENNReal.ofReal |crofton_projection (crofton_normal θ) (τ x)|
    have hPair : Continuous (fun θ : ℝ => (θ, τ x)) := continuous_id.prodMk continuous_const
    have hSection : Measurable q :=
      (continuous_crofton_projection_normal.comp hPair).abs.measurable.ennreal_ofReal
    have hAngle : (∫⁻ θ, q θ ∂η) = 2 := by
      simpa only [hx, ENNReal.ofReal_one, mul_one] using crofton_lintegral_abs_projection (τ x)
    calc
      _ = g x * (∫⁻ θ, q θ ∂η) := lintegral_const_mul (μ := η) (g x) hSection
      _ = _ := by rw [hAngle, mul_comm]
  calc
    _ = ∫⁻ x, (∫⁻ θ, f θ x ∂η) ∂μ := lintegral_lintegral_swap (μ := η) (ν := μ) hJoint
    _ = ∫⁻ x, 2 * g x ∂μ := lintegral_congr_ae hInner
    _ = _ := lintegral_const_mul (μ := μ) 2 hg

end MathLibrary.GeometricMeasureTheory
