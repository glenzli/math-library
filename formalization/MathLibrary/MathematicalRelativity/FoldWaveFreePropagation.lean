import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! The actual damped Fresnel screen integral in the free-propagation normalization. -/

open Complex Filter MeasureTheory
open scoped Topology

namespace MathLibrary.MathematicalRelativity

/-- foldWaveScreenSquare.
Math Workspace anchor: h-a30aad25e0bb4d7d -/
noncomputable def foldWaveScreenSquare (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2 ^ 2

/-- foldWaveComplexKernel.
Math Workspace anchor: h-a055bc4d6f9170ef -/
noncomputable def foldWaveComplexKernel (w : ℝ) (T : (ℝ × ℝ) → ℝ) (x : ℝ × ℝ) : ℂ :=
  Complex.exp ((w : ℂ) * (T x : ℂ) * I)

/-- foldWaveFresnelPrefactor.
Math Workspace anchor: h-a055bc4d6f9170ef -/
noncomputable def foldWaveFresnelPrefactor (w : ℝ) : ℂ := (w : ℂ) / (2 * (Real.pi : ℂ) * I)

/-- foldWaveWeightedAmplitude.
Math Workspace anchor: h-a055bc4d6f9170ef -/
noncomputable def foldWaveWeightedAmplitude (w : ℝ) (T : (ℝ × ℝ) → ℝ)
    (a : (ℝ × ℝ) → ℂ) : ℂ :=
  foldWaveFresnelPrefactor w * ∫ x : ℝ × ℝ, a x * foldWaveComplexKernel w T x

/-- foldWaveFreePhase.
Math Workspace anchor: h-a30aad25e0bb4d7d -/
noncomputable def foldWaveFreePhase (y x : ℝ × ℝ) : ℝ := foldWaveScreenSquare (x - y) / 2

/-- foldWaveDampedFree.
Math Workspace anchor: h-a30aad25e0bb4d7d -/
noncomputable def foldWaveDampedFree (w η : ℝ) (y : ℝ × ℝ) : ℂ :=
  foldWaveWeightedAmplitude w (foldWaveFreePhase y)
    (fun x => Complex.exp (-(η : ℂ) * (foldWaveScreenSquare (x - y) : ℂ)))

private noncomputable def waveDampingParameter (w η : ℝ) : ℂ := (η : ℂ) - (w : ℂ) / 2 * I

private theorem free_integrand_eq (w η : ℝ) (y x : ℝ × ℝ) :
    Complex.exp (-(η : ℂ) * (foldWaveScreenSquare (x - y) : ℂ)) *
        foldWaveComplexKernel w (foldWaveFreePhase y) x =
      Complex.exp (-waveDampingParameter w η * (foldWaveScreenSquare (x - y) : ℂ)) := by
  unfold foldWaveComplexKernel foldWaveFreePhase waveDampingParameter
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- fold wave free damped integrable.
Math Workspace anchor: h-a30aad25e0bb4d7d -/
theorem fold_wave_free_damped_integrable (w : ℝ) {η : ℝ} (hη : 0 < η) (y : ℝ × ℝ) :
    Integrable (fun x => Complex.exp (-(η : ℂ) * (foldWaveScreenSquare (x - y) : ℂ)) *
      foldWaveComplexKernel w (foldWaveFreePhase y) x) := by
  let b := waveDampingParameter w η
  have hb : 0 < b.re := by simpa [b, waveDampingParameter, Complex.div_re] using hη
  have hf := integrable_cexp_neg_mul_sq hb
  have hProd := (hf.comp_sub_right y.1).mul_prod (hf.comp_sub_right y.2)
  convert hProd using 1
  funext x
  rw [free_integrand_eq, ← Complex.exp_add]
  congr 1
  simp only [foldWaveScreenSquare, Prod.fst_sub, Prod.snd_sub, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_pow]
  ring

/-- fold wave free gaussian integral.
Math Workspace anchor: h-a30aad25e0bb4d7d -/
theorem fold_wave_free_gaussian_integral (w : ℝ) {η : ℝ} (hη : 0 < η) (y : ℝ × ℝ) :
    (∫ x : ℝ × ℝ, Complex.exp (-(η : ℂ) * (foldWaveScreenSquare (x - y) : ℂ)) *
        foldWaveComplexKernel w (foldWaveFreePhase y) x) =
      (Real.pi : ℂ) / ((η : ℂ) - (w : ℂ) / 2 * I) := by
  let b := waveDampingParameter w η
  let g := fun x : ℝ => Complex.exp (-b * (x : ℂ) ^ 2)
  have hb : 0 < b.re := by simpa [b, waveDampingParameter, Complex.div_re] using hη
  simp_rw [free_integrand_eq]
  calc
    _ = ∫ x : ℝ × ℝ, g (x.1 - y.1) * g (x.2 - y.2) := by
      apply integral_congr_ae
      filter_upwards [] with x
      unfold g
      rw [← Complex.exp_add]
      congr 1
      simp only [foldWaveScreenSquare, Prod.fst_sub, Prod.snd_sub, Complex.ofReal_sub,
        Complex.ofReal_add, Complex.ofReal_pow]
      ring
    _ = (∫ t : ℝ, g t) ^ 2 := by
      change (∫ x : ℝ × ℝ, g (x.1 - y.1) * g (x.2 - y.2) ∂((volume : Measure ℝ).prod volume)) = _
      calc
        _ = (∫ t : ℝ, g (t - y.1)) * (∫ t : ℝ, g (t - y.2)) :=
          integral_prod_mul (μ := volume) (ν := volume) (fun t => g (t - y.1)) (fun t => g (t - y.2))
        _ = _ := by rw [integral_sub_right_eq_self g y.1, integral_sub_right_eq_self g y.2, pow_two]
    _ = _ := integral_gaussian_sq_complex hb

/-- fold wave free normalization.
Math Workspace anchor: h-a30aad25e0bb4d7d -/
theorem fold_wave_free_normalization {w η : ℝ} (hη : 0 < η) (y : ℝ × ℝ) :
    foldWaveDampedFree w η y = (w : ℂ) / ((w : ℂ) + 2 * I * (η : ℂ)) := by
  unfold foldWaveDampedFree foldWaveWeightedAmplitude foldWaveFresnelPrefactor
  rw [fold_wave_free_gaussian_integral]
  · have hb : (η : ℂ) - (w : ℂ) / 2 * I ≠ 0 := by
      intro h
      have he := congrArg Complex.re h
      simp at he
      exact hη.ne' he
    have hDen : (w : ℂ) + 2 * I * (η : ℂ) = 2 * I * ((η : ℂ) - (w : ℂ) / 2 * I) := by
      ring_nf
      rw [pow_two I, Complex.I_mul_I]
      ring
    rw [hDen]
    field_simp [Complex.I_ne_zero, hb, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  · exact hη

/-- fold wave free abel limit.
Math Workspace anchor: h-a30aad25e0bb4d7d -/
theorem fold_wave_free_abel_limit {w : ℝ} (hw : 0 < w) (y : ℝ × ℝ) :
    Tendsto (fun η => foldWaveDampedFree w η y) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
  let Q := fun η : ℝ => (w : ℂ) / ((w : ℂ) + 2 * I * (η : ℂ))
  have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have hC : ContinuousAt Q 0 := by
    unfold Q
    exact continuousAt_const.div (by fun_prop) (by simpa using hwC)
  have ht : Tendsto Q (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    have h := hC.tendsto.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa [Q, hwC] using h
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (fold_wave_free_normalization hη y).symm

/-- fold wave kernel norm.
Math Workspace anchor: h-a055bc4d6f9170ef -/
theorem fold_wave_kernel_norm (w : ℝ) (T : (ℝ × ℝ) → ℝ) (x : ℝ × ℝ) :
    ‖foldWaveComplexKernel w T x‖ = 1 := by
  simp [foldWaveComplexKernel, Complex.norm_exp, Complex.mul_re]

/-- fold wave unweighted not integrable.
Math Workspace anchor: h-a055bc4d6f9170ef -/
theorem fold_wave_unweighted_not_integrable (w : ℝ) (T : (ℝ × ℝ) → ℝ) :
    ¬ Integrable (foldWaveComplexKernel w T) := by
  intro h
  have hI : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) := by
    convert h.norm using 1
    funext x
    exact (fold_wave_kernel_norm w T x).symm
  have hFin := (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp hI
  have hn : (volume : Measure (ℝ × ℝ)) Set.univ = ⊤ := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)) Set.univ = ⊤
    rw [← Set.univ_prod_univ, Measure.prod_prod, Real.volume_univ]
    simp
  exact (hFin.measure_univ_lt_top.ne hn)

/-- fold wave compact integrable.
Math Workspace anchor: h-a055bc4d6f9170ef -/
theorem fold_wave_compact_integrable (w : ℝ) {T : (ℝ × ℝ) → ℝ} (hT : Continuous T)
    {a : (ℝ × ℝ) → ℂ} (ha : Continuous a) (hc : HasCompactSupport a) :
    Integrable (fun x => a x * foldWaveComplexKernel w T x) := by
  have hK : Continuous (foldWaveComplexKernel w T) := by unfold foldWaveComplexKernel; fun_prop
  exact (ha.mul hK).integrable_of_hasCompactSupport hc.mul_right

end MathLibrary.MathematicalRelativity
