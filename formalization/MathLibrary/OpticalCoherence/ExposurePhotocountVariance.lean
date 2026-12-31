import MathLibrary.OpticalCoherence.GaussianExposureVariance
import MathLibrary.OpticalCoherence.MixedPoissonFactorialMoments
import Mathlib.Probability.CondVar

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem rectangularExposureIntensity_measurable {E : ℝ × Ω → ℂ} (hE : Measurable E) (T : ℝ) :
    Measurable (rectangularExposureIntensity T E) := by
  by_cases hT : 0 < T
  · letI := rectangularExposureMeasure_probability hT
    exact (hE.norm.pow_const 2).stronglyMeasurable.integral_prod_left'.measurable
  · have hmass : (volume : Measure ℝ) (Set.Icc 0 T) = 0 := by
      rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_zero]
      exact le_of_not_gt hT
    have hzero : rectangularExposureMeasure T = 0 := by
      rw [rectangularExposureMeasure, ProbabilityTheory.cond, Measure.restrict_zero_set hmass, smul_zero]
    have he : rectangularExposureIntensity T E = fun _ => 0 := by
      funext p
      simp only [rectangularExposureIntensity, hzero, integral_zero_measure]
    exact he.symm ▸ measurable_const

/-- The detected rate obtained from the physical time-averaged intensity. -/
def rectangularExposurePhotocountRate (η T : ℝ) (E : ℝ × Ω → ℂ) (p : Ω) : ℝ≥0 :=
  Real.toNNReal ((η * T) * rectangularExposureIntensity T E p)

private theorem rectangularExposurePhotocountRate_measurable {E : ℝ × Ω → ℂ} (hE : Measurable E)
    (η T : ℝ) : Measurable (rectangularExposurePhotocountRate η T E) := by
  exact continuous_real_toNNReal.measurable.comp
    (measurable_const.mul (rectangularExposureIntensity_measurable hE T))

/-- At a fixed exposure the count is Poisson with the scaled random rate. -/
def rectangularExposurePhotocountLaw [IsProbabilityMeasure μ] {E : ℝ × Ω → ℂ} (hE : Measurable E)
    (η T : ℝ) : Measure ℕ :=
  letI := Measure.isProbabilityMeasure_map (rectangularExposurePhotocountRate_measurable hE η T).aemeasurable
    (μ := μ)
  mixedPoissonMeasure (μ.map (rectangularExposurePhotocountRate η T E))

/-- Math Workspace anchor: h-cd13ca44dbe23189. Separation of photon counting noise
from the actual rectangular-exposure intensity fluctuations by total variance. -/
theorem rectangularExposure_conditionalPhotocount_variance [IsProbabilityMeasure μ]
    {E : ℝ × Ω → ℂ} (hE : Measurable E) (η T : ℝ) {N : Ω → ℕ}
    (hN : MemLp (fun p => (N p : ℝ)) 2 μ)
    (hMean : μ[(fun p => (N p : ℝ)) | MeasurableSpace.comap (rectangularExposureIntensity T E) (borel ℝ)]
      =ᵐ[μ] fun p => (η * T) * rectangularExposureIntensity T E p)
    (hConditionalVar :
      Var[(fun p => (N p : ℝ)); μ | MeasurableSpace.comap (rectangularExposureIntensity T E) (borel ℝ)]
        =ᵐ[μ] fun p => (η * T) * rectangularExposureIntensity T E p) :
    Var[(fun p => (N p : ℝ)); μ] =
      (∫ p, (N p : ℝ) ∂μ) + (η * T) ^ 2 * Var[rectangularExposureIntensity T E; μ] := by
  let q := rectangularExposureIntensity T E
  have hm : MeasurableSpace.comap q (borel ℝ) ≤ ‹MeasurableSpace Ω› :=
    measurable_iff_comap_le.mp (rectangularExposureIntensity_measurable hE T)
  have hv := integral_condVar_add_variance_condExp hm hN
  have he := (integral_congr_ae hMean).symm.trans (integral_condExp hm)
  rw [integral_congr_ae hConditionalVar, he, variance_congr hMean, variance_const_mul] at hv
  exact hv.symm

/-- Math Workspace anchor: h-cd13ca44dbe23189. The actual mixed Poisson count law
has finite second moment and the claimed mean and variance. -/
theorem rectangularExposure_mixedPhotocount_moments [IsProbabilityMeasure μ]
    {E : ℝ × Ω → ℂ} (hE : Measurable E) {η T : ℝ} (hη : 0 ≤ η) (hT : 0 ≤ T)
    (hQ : MemLp (rectangularExposureIntensity T E) 2 μ) :
    let ν : Measure ℕ := rectangularExposurePhotocountLaw (μ := μ) hE η T
    MemLp (fun n : ℕ => (n : ℝ)) 2 ν ∧
      (∫ n : ℕ, (n : ℝ) ∂ν) = (η * T) * ∫ p, rectangularExposureIntensity T E p ∂μ ∧
      Var[(fun n : ℕ => (n : ℝ)); ν] =
        (∫ n : ℕ, (n : ℝ) ∂ν) + (η * T) ^ 2 * Var[rectangularExposureIntensity T E; μ] := by
  let Q := rectangularExposureIntensity T E
  let R := rectangularExposurePhotocountRate η T E
  let ρ := μ.map R
  have hR : AEMeasurable R μ := (rectangularExposurePhotocountRate_measurable hE η T).aemeasurable
  letI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hR
  let ν := mixedPoissonMeasure ρ
  have hRate : (fun x : ℝ≥0 => (x : ℝ)) ∘ R = fun p => (η * T) * Q p := by
    funext p
    apply Real.coe_toNNReal
    exact mul_nonneg (mul_nonneg hη hT) (integral_nonneg fun _ => sq_nonneg _)
  have hRateLp : MemLp (fun x : ℝ≥0 => (x : ℝ)) 2 ρ :=
    (memLp_map_measure_iff NNReal.continuous_coe.aestronglyMeasurable hR).mpr
      (hRate.symm ▸ hQ.const_smul (η * T))
  have hCountLp := (mixed_poisson_memLp_two_iff ρ).mpr hRateLp
  have hMean : (∫ n : ℕ, (n : ℝ) ∂ν) = (η * T) * ∫ p, Q p ∂μ := by
    rw [show (∫ n : ℕ, (n : ℝ) ∂ν) = _ from mixed_poisson_real_mean ρ]
    calc
      _ = ∫ p, ((fun x : ℝ≥0 => (x : ℝ)) ∘ R) p ∂μ := integral_map hR NNReal.continuous_coe.aestronglyMeasurable
      _ = _ := by
        rw [hRate]
        exact integral_const_mul _ _
  have hVar : Var[(fun x : ℝ≥0 => (x : ℝ)); ρ] = (η * T) ^ 2 * Var[Q; μ] := by
    rw [variance_map NNReal.continuous_coe.measurable.aemeasurable hR, hRate, variance_const_mul]
  refine ⟨hCountLp, hMean, ?_⟩
  have h := mixed_poisson_actual_variance ρ hCountLp
  exact sub_eq_iff_eq_add'.mp (h.1.trans (h.2.1.trans hVar))

end MathLibrary.OpticalCoherence
