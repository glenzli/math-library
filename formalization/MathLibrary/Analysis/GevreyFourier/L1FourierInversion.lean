import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

namespace MathLibrary.Analysis

open Filter MeasureTheory
open scoped ContDiff FourierTransform RealInnerProductSpace

/-- Almost-everywhere Fourier inversion for an integrable function whose Fourier
transform is also integrable. The inverse transform gives a continuous representative. -/
theorem ae_fourierInv_fourier_eq_of_integrable {f : ℝ → ℂ}
    (hf : Integrable f) (hF : Integrable (𝓕 f)) : 𝓕⁻ (𝓕 f) =ᵐ[volume] f := by
  have hInner : Continuous (fun p : ℝ × ℝ => (innerₗ ℝ) p.1 p.2) := continuous_inner
  have hInnerNeg : Continuous (fun p : ℝ × ℝ => (-innerₗ ℝ) p.1 p.2) := by
    simpa only [LinearMap.neg_apply] using hInner.neg
  have hCont : Continuous (𝓕⁻ (𝓕 f)) :=
    VectorFourier.fourierIntegral_continuous (L := -innerₗ ℝ)
      Real.continuous_fourierChar hInnerNeg hF
  apply ae_eq_of_integral_contDiff_smul_eq hCont.locallyIntegrable hf.locallyIntegrable
  intro φ hφDiff hφSupp
  let ψ (x : ℝ) : ℂ := φ x
  have hψDiff : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp hφDiff
  have hψSupp : HasCompactSupport ψ := hφSupp.mono fun x hx hZero =>
    hx (by simp [ψ, hZero])
  have hψInt : Integrable ψ := hψDiff.continuous.integrable_of_hasCompactSupport hψSupp
  let test := hψSupp.toSchwartzMap hψDiff
  have hψInvInt : Integrable (𝓕⁻ ψ) := by
    change Integrable (𝓕⁻ (test : ℝ → ℂ))
    rw [← SchwartzMap.fourierInv_coe test]
    exact (𝓕⁻ test).integrable
  have hψInversion : 𝓕 (𝓕⁻ ψ) = ψ := by
    change 𝓕 (𝓕⁻ (test : ℝ → ℂ)) = (test : ℝ → ℂ)
    rw [← SchwartzMap.fourierInv_coe test, ← SchwartzMap.fourier_coe (𝓕⁻ test),
      FourierTransform.fourier_fourierInv_eq]
  have hFlip : (innerₗ ℝ).flip = innerₗ ℝ := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simpa only [LinearMap.flip_apply, innerₗ_apply_apply] using (real_inner_comm x y)
  have hFlipNeg : (-innerₗ ℝ).flip = -innerₗ ℝ := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simpa only [LinearMap.flip_apply, LinearMap.neg_apply, innerₗ_apply_apply, neg_inj] using
      (real_inner_comm x y)
  have hInv : (∫ x, 𝓕⁻ (𝓕 f) x • ψ x) = ∫ ξ, 𝓕 f ξ • 𝓕⁻ ψ ξ := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -innerₗ ℝ)
      Real.continuous_fourierChar hInnerNeg hF hψInt
    rw [hFlipNeg] at h
    exact h
  have hFwd : (∫ ξ, 𝓕 f ξ • 𝓕⁻ ψ ξ) = ∫ x, f x • 𝓕 (𝓕⁻ ψ) x := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar hInner hf hψInvInt
    rw [hFlip] at h
    exact h
  calc
    (∫ x, φ x • 𝓕⁻ (𝓕 f) x) = ∫ x, 𝓕⁻ (𝓕 f) x • ψ x := by
      simp only [Complex.real_smul, ψ, smul_eq_mul, mul_comm]
    _ = ∫ ξ, 𝓕 f ξ • 𝓕⁻ ψ ξ := hInv
    _ = ∫ x, f x • 𝓕 (𝓕⁻ ψ) x := hFwd
    _ = ∫ x, φ x • f x := by
      rw [hψInversion]
      simp only [Complex.real_smul, ψ, smul_eq_mul, mul_comm]

end MathLibrary.Analysis
