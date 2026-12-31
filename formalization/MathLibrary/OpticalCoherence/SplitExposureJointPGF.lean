import MathLibrary.OpticalCoherence.SplitExposurePhotocount
import MathLibrary.OpticalCoherence.PhotocountGeneratingFunction

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- The generating function of the actual pair of detector counts. -/
def splitPhotocountPGF (ρ : Measure (ℕ × ℕ)) (z₁ z₂ : ℝ) : ℝ := ∫ p : ℕ × ℕ, z₁ ^ p.1 * z₂ ^ p.2 ∂ρ

private theorem poissonMeasure_dirac_mixture (r : NNReal) :
    poissonMeasure r = mixedPoissonMeasure (Measure.dirac r) := by
  apply Measure.ext_of_singleton
  intro n
  rw [mixedPoisson_singleton, lintegral_dirac' _ ((poisson_kernel_measurable n).ennreal_ofReal),
    poissonPMFReal_ofReal_eq_poissonPMF]
  exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)

private theorem poisson_pgf_lintegral (r : NNReal) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
    (∫⁻ n : ℕ, ENNReal.ofReal (z ^ n) ∂poissonMeasure r) = ENNReal.ofReal (Real.exp ((r : ℝ) * (z - 1))) := by
  have hLe : (∫⁻ n : ℕ, ENNReal.ofReal (z ^ n) ∂poissonMeasure r) ≤ 1 := by
    simpa using lintegral_mono (μ := poissonMeasure r) (g := fun _ : ℕ => (1 : ENNReal))
      (fun n => ENNReal.ofReal_le_one.mpr (pow_le_one₀ hz.1 hz.2))
  have hP : photocountPGF (poissonMeasure r) z = Real.exp ((r : ℝ) * (z - 1)) := by
    rw [poissonMeasure_dirac_mixture, mixedPoisson_pgf_energy (Measure.dirac r) z hz.1, integral_dirac]
  rw [← ENNReal.ofReal_toReal (ne_of_lt (hLe.trans_lt ENNReal.one_lt_top)), ← hP]
  unfold photocountPGF
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun k : ℕ => pow_nonneg hz.1 k) (by fun_prop)]

/-- Math Workspace anchor: h-ef393a7f985bd700.
Section 14.3. The joint count generating function comes from conditioning both
Poisson signals on the same exposure. -/
theorem splitExposure_jointPGF_source (μ : Measure NNReal) [IsProbabilityMeasure μ] (η₁ η₂ : NNReal)
    {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Icc (0 : ℝ) 1) (hz₂ : z₂ ∈ Icc (0 : ℝ) 1) :
    splitPhotocountPGF (splitExposurePhotocountLaw μ η₁ η₂) z₁ z₂ =
      ∫ x : NNReal, Real.exp (-((η₁ : ℝ) * (1 - z₁) + (η₂ : ℝ) * (1 - z₂)) * (x : ℝ)) ∂μ := by
  let κ := exposurePoissonKernel η₁ ×ₖ exposurePoissonKernel η₂
  unfold splitPhotocountPGF
  change (∫ p : ℕ × ℕ, z₁ ^ p.1 * z₂ ^ p.2 ∂μ.bind κ) = _
  have hMeas : Measurable (fun p : ℕ × ℕ => z₁ ^ p.1 * z₂ ^ p.2) := Measurable.of_discrete
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun p : ℕ × ℕ => mul_nonneg (pow_nonneg hz₁.1 p.1) (pow_nonneg hz₂.1 p.2))
      hMeas.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le) (by fun_prop),
    Measure.lintegral_bind κ.aemeasurable hMeas.ennreal_ofReal.aemeasurable]
  congr 1
  apply lintegral_congr
  intro x
  rw [show κ x = (poissonMeasure (η₁ * x)).prod (poissonMeasure (η₂ * x)) from Kernel.prod_apply _ _ _]
  simp_rw [ENNReal.ofReal_mul (pow_nonneg hz₁.1 _)]
  have hm₁ : Measurable (fun k : ℕ => ENNReal.ofReal (z₁ ^ k)) := Measurable.of_discrete
  have hm₂ : Measurable (fun k : ℕ => ENNReal.ofReal (z₂ ^ k)) := Measurable.of_discrete
  rw [lintegral_prod_mul hm₁.aemeasurable hm₂.aemeasurable, poisson_pgf_lintegral _ z₁ hz₁,
    poisson_pgf_lintegral _ z₂ hz₂, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  push_cast
  ring

end MathLibrary.OpticalCoherence
