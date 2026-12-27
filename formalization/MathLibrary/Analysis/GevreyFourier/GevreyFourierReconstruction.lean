import MathLibrary.Analysis.GevreyFourier.L1FourierInversion
import MathLibrary.Analysis.GevreyFourier.FourierNormalization
import MathLibrary.Analysis.GevreyFourier.GevreyFourierDecay
import MathLibrary.Analysis.GevreyFourier.StretchedExponentialMoments
import Mathlib.Analysis.Fourier.FourierTransformDeriv

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform RealInnerProductSpace ENNReal

private theorem moments_of_stretched_exp {F : ℝ → ℂ} {s C c : ℝ}
    (hF : AEStronglyMeasurable F) (hs : 1 ≤ s) (hC : 0 < C) (hc : 0 < c)
    (hBound : ∀ y : ℝ, ‖F y‖ ≤ C * Real.exp (-c * |y| ^ (1 / s))) :
    ∃ D A : ℝ, 0 < D ∧ 0 < A ∧ ∀ n : ℕ,
      Integrable (fun y : ℝ => y ^ n • F y) ∧
      (∫ y : ℝ, |y| ^ n * ‖F y‖) ≤ D * A ^ n * (n.factorial : ℝ) ^ s := by
  obtain ⟨D, A, hD, hA, hMoment⟩ := stretched_exp_moment_bound hc hs
  refine ⟨C * D, A, mul_pos hC hD, hA, fun n => ?_⟩
  obtain ⟨_, _, hInt, hIntegral⟩ := hMoment n
  have hMajorant (y : ℝ) : |y| ^ n * ‖F y‖ ≤ C * (|y| ^ n * Real.exp (-c * |y| ^ (1 / s))) := by
    calc
      _ ≤ |y| ^ n * (C * Real.exp (-c * |y| ^ (1 / s))) :=
        mul_le_mul_of_nonneg_left (hBound y) (by positivity)
      _ = _ := by ring
  have hDom := hInt.const_mul C
  have hMeas : AEStronglyMeasurable (fun y : ℝ => y ^ n • F y) := by
    simpa only [Complex.real_smul] using
      (Complex.continuous_ofReal.comp (continuous_id.pow n)).aestronglyMeasurable.mul hF
  have hIntegrable := hDom.mono' hMeas (Eventually.of_forall fun y => by
    simpa only [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow] using hMajorant y)
  have hNorm : Integrable (fun y : ℝ => |y| ^ n * ‖F y‖) := by
    simpa only [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow] using hIntegrable.norm
  refine ⟨hIntegrable, ?_⟩
  calc
    _ ≤ ∫ y : ℝ, C * (|y| ^ n * Real.exp (-c * |y| ^ (1 / s))) :=
      integral_mono hNorm hDom hMajorant
    _ = C * (∫ y : ℝ, |y| ^ n * Real.exp (-c * |y| ^ (1 / s))) := integral_const_mul C _
    _ ≤ C * (D * A ^ n * (n.factorial : ℝ) ^ s) := mul_le_mul_of_nonneg_left hIntegral hC.le
    _ = _ := by ring

/-- Stretched-exponential decay of the unscaled Fourier integral produces the actual
almost-everywhere inverse representative with a uniform Gevrey bound. An almost-everywhere
compact support of the input gives pointwise compact support of the representative.

Math Workspace anchor: h-051176febeea237e
-/
theorem gevrey_compact_representative_of_fourier_decay {f : ℝ → ℂ} {s C c : ℝ}
    (hf : Integrable f) (hSupp : ∃ K : Set ℝ, IsCompact K ∧ ∀ᵐ x ∂volume, x ∉ K → f x = 0)
    (hs : 1 ≤ s) (hC : 0 < C) (hc : 0 < c)
    (hBound : ∀ ξ : ℝ, ‖fourierUnscaled f ξ‖ ≤ C * Real.exp (-c * |ξ| ^ (1 / s))) :
    let g := 𝓕⁻ (𝓕 f)
    g =ᵐ[volume] f ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
      (∀ (n : ℕ) (x : ℝ), iteratedDeriv n g x = (1 / (2 * Real.pi) : ℝ) •
        ∫ ξ : ℝ, (Complex.I * (ξ : ℂ)) ^ n *
          Complex.exp ((x : ℂ) * (ξ : ℂ) * Complex.I) * fourierUnscaled f ξ) ∧
      ∃ D A : ℝ, 0 < D ∧ 0 < A ∧ ∀ (n : ℕ) (x : ℝ),
        ‖iteratedDeriv n g x‖ ≤ D * A ^ n * (n.factorial : ℝ) ^ s := by
  let τ : ℝ := 2 * Real.pi
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hFContinuous : Continuous (𝓕 f) := by
    exact VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hf
  have hBoundNorm (y : ℝ) :
      ‖𝓕 f y‖ ≤ C * Real.exp (-(c * τ ^ (1 / s)) * |y| ^ (1 / s)) := by
    have hFreq : τ * y / τ = y := mul_div_cancel_left₀ y hτ.ne'
    calc
      _ = ‖fourierUnscaled f (τ * y)‖ := by rw [fourierUnscaled, ← show 2 * Real.pi = τ from rfl, hFreq]
      _ ≤ C * Real.exp (-c * |τ * y| ^ (1 / s)) := hBound _
      _ = _ := by
        rw [abs_mul, abs_of_pos hτ, Real.mul_rpow hτ.le (abs_nonneg _)]
        have hExponent : -c * (τ ^ (1 / s) * |y| ^ (1 / s)) =
            -(c * τ ^ (1 / s)) * |y| ^ (1 / s) := by ring
        rw [hExponent]
  have hCN : 0 < c * τ ^ (1 / s) := mul_pos hc (Real.rpow_pos_of_pos hτ _)
  obtain ⟨_, _, _, _, hN⟩ := moments_of_stretched_exp hFContinuous.aestronglyMeasurable hs hC hCN hBoundNorm
  have hFMom (n : ℕ) : Integrable (fun y : ℝ => y ^ n • 𝓕 f y) := (hN n).1
  have hIntF : Integrable (𝓕 f) := by simpa only [pow_zero, Complex.real_smul, Complex.ofReal_one, one_mul] using hFMom 0
  have hSmoothForward : ContDiff ℝ ∞ (𝓕 (𝓕 f)) := Real.contDiff_fourier (N := ⊤) (fun n _ => by
    simpa only [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow] using (hFMom n).norm)
  have hNeg : 𝓕⁻ (𝓕 f) = fun x : ℝ => 𝓕 (𝓕 f) (-x) := funext (Real.fourierInv_eq_fourier_neg _)
  have hSmooth : ContDiff ℝ ∞ (𝓕⁻ (𝓕 f)) := by
    rw [hNeg]
    exact hSmoothForward.fun_comp contDiff_neg
  have hRep := ae_fourierInv_fourier_eq_of_integrable hf hIntF
  obtain ⟨K, hK, hZero⟩ := hSupp
  have hAEOutside : 𝓕⁻ (𝓕 f) =ᵐ[volume.restrict Kᶜ] (0 : ℝ → ℂ) := by
    apply (ae_restrict_iff' hK.isClosed.measurableSet.compl).mpr
    filter_upwards [hRep, hZero] with x hx hOutside hxK
    exact hx.trans (hOutside hxK)
  have hZeroOn := Measure.eqOn_open_of_ae_eq hAEOutside hK.isClosed.isOpen_compl
    hSmooth.continuous.continuousOn continuous_const.continuousOn
  have hCompact : HasCompactSupport (𝓕⁻ (𝓕 f)) := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun x hx => by
      by_contra hxK
      exact hx (hZeroOn hxK)) hK.isClosed
  have hFormula (n : ℕ) (x : ℝ) :
      iteratedDeriv n (𝓕⁻ (𝓕 f)) x = (1 / (2 * Real.pi) : ℝ) •
        ∫ ξ : ℝ, (Complex.I * (ξ : ℂ)) ^ n *
          Complex.exp ((x : ℂ) * (ξ : ℂ) * Complex.I) * fourierUnscaled f ξ :=
    iteratedDeriv_fourierInv_eq_textbook_integral (𝓕 f) hFMom n x
  refine ⟨hRep, hCompact, hSmooth, hFormula, ?_⟩
  have hUnscaledF : Continuous (fourierUnscaled f) :=
    hFContinuous.comp (continuous_id.div_const τ)
  obtain ⟨D, A, hD, hA, hU⟩ := moments_of_stretched_exp
    hUnscaledF.aestronglyMeasurable hs hC hc hBound
  have hCoeff : 0 < (1 / (2 * Real.pi) : ℝ) := by positivity
  refine ⟨(1 / (2 * Real.pi)) * D, A, mul_pos hCoeff hD, hA, fun n x => ?_⟩
  rw [hFormula, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hCoeff]
  have hKernel (ξ : ℝ) :
      ‖(Complex.I * (ξ : ℂ)) ^ n *
        Complex.exp ((x : ℂ) * (ξ : ℂ) * Complex.I) * fourierUnscaled f ξ‖ =
          |ξ| ^ n * ‖fourierUnscaled f ξ‖ := by
    rw [← Complex.ofReal_mul]
    simp only [norm_mul, norm_pow, Complex.norm_I, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_real, Real.norm_eq_abs, one_mul, mul_one]
  calc
    _ ≤ (1 / (2 * Real.pi)) * (∫ ξ : ℝ, |ξ| ^ n * ‖fourierUnscaled f ξ‖) := by
      have hRaw := norm_integral_le_integral_norm (μ := volume) (fun ξ : ℝ =>
        (Complex.I * (ξ : ℂ)) ^ n * Complex.exp ((x : ℂ) * (ξ : ℂ) * Complex.I) *
          fourierUnscaled f ξ)
      exact mul_le_mul_of_nonneg_left (by simpa only [hKernel] using hRaw) hCoeff.le
    _ ≤ (1 / (2 * Real.pi)) * (D * A ^ n * (n.factorial : ℝ) ^ s) :=
      mul_le_mul_of_nonneg_left (hU n).2 hCoeff.le
    _ = _ := by ring

/-- Changing the initial representative on a null set does not change its
unscaled Fourier transform. -/
theorem fourierUnscaled_congr_ae {f g : ℝ → ℂ} (heq : f =ᵐ[volume] g) :
    fourierUnscaled f = fourierUnscaled g := by
  funext ξ
  unfold fourierUnscaled
  rw [fourier_rescaled_eq_integral, fourier_rescaled_eq_integral]
  apply integral_congr_ae
  filter_upwards [heq] with x hx
  rw [hx]

/-- A compactly supported integrable function has stretched-exponential Fourier
decay exactly when its equivalence class has a compactly supported Gevrey representative.

Math Workspace anchor: h-051176febeea237e
-/
theorem fourier_decay_iff_ae_gevrey_representative {f : ℝ → ℂ} {s : ℝ}
    (hf : Integrable f) (hSupp : ∃ K : Set ℝ, IsCompact K ∧ ∀ᵐ x ∂volume, x ∉ K → f x = 0)
    (hs : 1 ≤ s) :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ξ : ℝ,
      ‖fourierUnscaled f ξ‖ ≤ C * Real.exp (-c * |ξ| ^ (1 / s))) ↔
    ∃ g : ℝ → ℂ, g =ᵐ[volume] f ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
      ∃ D A : ℝ, 0 < D ∧ 0 < A ∧ ∀ (n : ℕ) (x : ℝ),
        ‖iteratedDeriv n g x‖ ≤ D * A ^ n * (n.factorial : ℝ) ^ s := by
  constructor
  · rintro ⟨C, c, hC, hc, hDecay⟩
    obtain ⟨hRep, hCompact, hSmooth, _, hDerivative⟩ :=
      gevrey_compact_representative_of_fourier_decay hf hSupp hs hC hc hDecay
    exact ⟨𝓕⁻ (𝓕 f), hRep, hCompact, hSmooth, hDerivative⟩
  · rintro ⟨g, hRep, hCompact, hSmooth, D, A, hD, hA, hDerivative⟩
    obtain ⟨C, c, hC, hc, hDecay⟩ :=
      exists_stretched_exp_fourier_bound hs hA hD hSmooth hCompact hDerivative
    refine ⟨C, c, hC, hc, fun ξ => ?_⟩
    rw [← fourierUnscaled_congr_ae hRep, fourierUnscaled, fourier_rescaled_eq_integral]
    simpa only [neg_mul] using hDecay ξ

end MathLibrary.Analysis
