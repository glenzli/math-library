import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The positive-measure Fubini step behind the cumulative formula -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- A genuine interval primitive transfers a finite positive-measure integral
to the cumulative mass. Both resulting integrands are integrable under their
actual measures. Only interval integrability of the derivative input is used. -/
theorem real_positive_measure_cumulative_of_primitive {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b : ℝ} (hSupport : μ (Icc a b)ᶜ = 0) {φ g : ℝ → ℝ}
    (hg : IntegrableOn g (Icc a b))
    (hFTC : ∀ x ∈ Icc a b, (∫ t in Icc x b, g t) = φ b - φ x) :
    Integrable φ μ ∧ IntegrableOn (fun t => μ.real (Iic t) * g t) (Icc a b) ∧
      ((∫ x, φ x ∂μ) = μ.real univ * φ b - ∫ t in Icc a b, μ.real (Iic t) * g t) := by
  let ν : Measure ℝ := volume.restrict (Icc a b)
  letI : IsFiniteMeasure ν := by
    constructor
    change (volume.restrict (Icc a b)) univ < ∞
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  let kernel : ℝ × ℝ → ℝ := ({p : ℝ × ℝ | p.1 ≤ p.2}).indicator (fun p => g p.2)
  have hBase : Integrable (fun p : ℝ × ℝ => g p.2) (μ.prod ν) :=
    (show Integrable g ν from hg).comp_snd μ
  have hKernel : Integrable kernel (μ.prod ν) :=
    hBase.indicator (measurableSet_le measurable_fst measurable_snd)
  let G (x : ℝ) : ℝ := ∫ t, kernel (x, t) ∂ν
  have hIntG : Integrable G μ := hKernel.integral_prod_left
  have hLeft (x : ℝ) (hx : x ∈ Icc a b) : G x = φ b - φ x := by
    have hCut : Ici x ∩ Icc a b = Icc x b := by
      ext t
      exact ⟨fun ht => ⟨ht.1, ht.2.2⟩, fun ht => ⟨ht.1, hx.1.trans ht.1, ht.2⟩⟩
    have hIndicator (t : ℝ) : kernel (x, t) = (Ici x).indicator g t := by
      by_cases ht : x ≤ t <;> simp [kernel, ht]
    simp only [G, hIndicator, integral_indicator measurableSet_Ici]
    change (∫ t, g t ∂((volume : Measure ℝ).restrict (Icc a b)).restrict (Ici x)) = _
    rw [Measure.restrict_restrict measurableSet_Ici, hCut]
    exact hFTC x hx
  have hRight (t : ℝ) : (∫ x, kernel (x, t) ∂μ) = μ.real (Iic t) * g t := by
    have hIndicator (x : ℝ) : kernel (x, t) = (Iic t).indicator (fun _ => g t) x := by
      by_cases hx : x ≤ t <;> simp [kernel, hx]
    simp only [hIndicator, integral_indicator_const _ measurableSet_Iic, smul_eq_mul]
  have hΦ : (fun x => φ b - G x) =ᵐ[μ] φ := by
    have hAE : ∀ᵐ x ∂μ, x ∈ Icc a b := ae_iff.mpr hSupport
    filter_upwards [hAE] with x hx
    rw [hLeft x hx]
    ring
  refine ⟨((integrable_const _).sub hIntG).congr hΦ,
    hKernel.integral_prod_right.congr (Eventually.of_forall hRight), ?_⟩
  have hFubini : (∫ x, G x ∂μ) = ∫ t, μ.real (Iic t) * g t ∂ν := by
    calc
      _ = ∫ p, kernel p ∂μ.prod ν := (integral_prod kernel hKernel).symm
      _ = ∫ t, ∫ x, kernel (x, t) ∂μ ∂ν := integral_prod_symm kernel hKernel
      _ = _ := by simp only [hRight]
  calc
    _ = ∫ x, φ b - G x ∂μ := integral_congr_ae hΦ.symm
    _ = μ.real univ * φ b - ∫ x, G x ∂μ := by
      rw [integral_sub (integrable_const _) hIntG, integral_const, smul_eq_mul]
    _ = _ := by rw [hFubini]

end MathLibrary.GeometricMeasureTheory
