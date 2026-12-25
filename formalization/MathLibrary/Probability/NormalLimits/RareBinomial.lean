import MathLibrary.Probability.NormalLimits.StandardizedBinomial
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace MathLibrary.Probability.NormalLimits

open MathLibrary.Probability.WeakConvergence
open MathLibrary.Probability.ContinuousDistributions

local notation "size[" n "]" => (n + 2)

local notation "standardNormalLaw" =>
  (Subtype.mk (gaussianReal 0 1) (inferInstance : IsProbabilityMeasure (gaussianReal 0 1)) : ProbabilityMeasure ℝ)

/-- Success probability on the row of length n+2. -/
noncomputable def rareProbability (n : ℕ) : ℝ≥0 := 1/((size[n] : ℕ) : ℝ≥0)

private theorem rareProbability_real (n : ℕ) :
    (rareProbability n : ℝ) = 1/((size[n] : ℕ) : ℝ) := by
  rw [rareProbability, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]

private theorem rareProbability_pos (n : ℕ) : 0 < (rareProbability n : ℝ) := by
  rw [rareProbability_real]
  positivity

private theorem rareProbability_lt_one (n : ℕ) : (rareProbability n : ℝ) < 1 := by
  rw [rareProbability_real, div_lt_iff₀ (by positivity)]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem rareProbability_le_one (n : ℕ) : rareProbability n ≤ 1 := by
  exact_mod_cast (rareProbability_lt_one n).le

private theorem rare_mean_one (n : ℕ) : ((size[n] : ℕ) : ℝ)*(rareProbability n : ℝ) = 1 := by
  rw [rareProbability_real, mul_one_div_cancel (by positivity : ((size[n] : ℕ) : ℝ) ≠ 0)]

/-- On row n the actual binomial count uses n+2 trials and success probability 1/(n+2). -/
noncomputable def rareBinomialStandardized (n : ℕ) : ProbabilityMeasure ℝ :=
  standardizedBinomial (rareProbability n) (rareProbability_le_one n) size[n]

/-- In the open interval between minus one and zero, the CDF is exactly the zero-count mass. -/
theorem rareBinomial_cdf_gap (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 0) :
    cdf (rareBinomialStandardized n : Measure ℝ) t = (1-(rareProbability n : ℝ))^size[n] := by
  let p := rareProbability n
  let M := size[n]
  let ν := (PMF.binomial p (rareProbability_le_one n) M).toMeasure
  let f := standardizedCount (p : ℝ) M
  have hGood : {k : Fin (M+1) | f k ≤ t} = {0} := by
    have hMean : (M : ℝ)*(p : ℝ) = 1 := rare_mean_one n
    have hVar : 0 < 1-(p : ℝ) := sub_pos.mpr (rareProbability_lt_one n)
    have hRoot : 0 < Real.sqrt (1-(p : ℝ)) := Real.sqrt_pos.2 hVar
    have hSmall : Real.sqrt (1-(p : ℝ)) < 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hVar.le
        (sub_lt_self (1 : ℝ) (rareProbability_pos n))
    ext k
    change f k ≤ t ↔ k = 0
    dsimp only [f]
    rw [standardizedCount, hMean, one_mul]
    constructor
    · intro hk
      by_contra! hn
      have hk1 : 0 < k.val := Nat.pos_of_ne_zero fun h => hn (Fin.ext (by simpa using h))
      have hk1' : (1 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hk1
      have hnon : 0 ≤ ((k.val : ℝ)-1)/Real.sqrt (1-(p : ℝ)) :=
        div_nonneg (sub_nonneg.mpr hk1') hRoot.le
      exact (not_le_of_gt ht.2) (hnon.trans hk)
    · rintro rfl
      apply le_of_lt
      apply (lt_of_lt_of_le ?_ ht.1.le)
      simp only [Fin.val_zero, Nat.cast_zero, zero_sub]
      rw [div_lt_iff₀ hRoot]
      linarith
  rw [cdf_eq_real]
  change (ν.map f).real (Iic t) = _
  rw [map_measureReal_apply Measurable.of_discrete measurableSet_Iic]
  change ν.real {k | f k ≤ t} = (1-(p : ℝ))^M
  rw [hGood, measureReal_def]
  dsimp only [ν]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.binomial_apply]
  have hpE : (p : ℝ≥0∞) ≤ 1 := by exact_mod_cast (rareProbability_le_one n)
  simp [ENNReal.toReal_pow, ENNReal.toReal_sub_of_le hpE ENNReal.one_ne_top]

/-- The whole open gap has the same limiting probability. -/
theorem rareBinomial_cdf_gap_limit {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 0) :
    Tendsto (fun n => cdf (rareBinomialStandardized n : Measure ℝ) t) atTop (𝓝 (Real.exp (-1))) := by
  simp only [rareBinomial_cdf_gap _ ht, rareProbability_real]
  have h := (Real.tendsto_one_add_div_pow_exp (-1)).comp (tendsto_add_atTop_nat 2)
  simpa only [Function.comp_def, sub_eq_add_neg, neg_div] using h

/-- The standard normal CDF is strictly increasing, since every positive-length interval
has positive mass under the standard normal law. -/
theorem standardNormal_cdf_strictMono : StrictMono (cdf (standardNormalLaw : Measure ℝ)) := by
  intro a b hab
  apply sub_pos.mp
  rw [← cdf_real_Ioc _ hab.le]
  have hnz : (gaussianReal 0 1) (Ioc a b) ≠ 0 := by
    intro h
    have hz := (gaussianReal_absolutelyContinuous' 0 (v := (1 : ℝ≥0)) (by norm_num)) h
    rw [Real.volume_Ioc] at hz
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hz
  change 0 < (gaussianReal 0 1).real (Ioc a b)
  rw [measureReal_def]
  exact ENNReal.toReal_pos hnz (measure_ne_top _ _)

/-- The rare array has a CDF plateau in a region where the standard normal CDF is strictly increasing. -/
theorem rareBinomial_not_standardNormal : ¬ CdfConverges rareBinomialStandardized atTop standardNormalLaw := by
  intro h
  have h₁ := h (-3/4) standardNormal_cdf_continuous.continuousAt
  have h₂ := h (-1/4) standardNormal_cdf_continuous.continuousAt
  have hA := tendsto_nhds_unique h₁ (rareBinomial_cdf_gap_limit (t := -3/4) (by norm_num : -3/4 ∈ Ioo (-1 : ℝ) 0))
  have hB := tendsto_nhds_unique h₂ (rareBinomial_cdf_gap_limit (t := -1/4) (by norm_num : -1/4 ∈ Ioo (-1 : ℝ) 0))
  have hs := standardNormal_cdf_strictMono (show (-3/4 : ℝ) < -1/4 by norm_num)
  exact hs.ne (hA.trans hB.symm)

end MathLibrary.Probability.NormalLimits
