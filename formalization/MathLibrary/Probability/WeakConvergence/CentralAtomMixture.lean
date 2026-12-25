import MathLibrary.Probability.ContinuousDistributions.UniformExamples

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace MathLibrary.Probability.WeakConvergence

open MathLibrary.Probability.ContinuousDistributions

noncomputable section

open Classical

local notation "mixedSupport" => Ioo (-1 : ℝ) 1

/-- A third of the output is concentrated at zero. The rest has uniform density on the interval. -/
def centralAtomMixture : Measure ℝ :=
  ENNReal.ofReal (1/3 : ℝ) • Measure.dirac 0 +
    ENNReal.ofReal (1/3 : ℝ) • volume.restrict mixedSupport

/-- The continuous component has weight two thirds on the normalized uniform law. -/
theorem centralAtomMixture_components :
    centralAtomMixture = ENNReal.ofReal (1/3 : ℝ) • Measure.dirac 0 +
      ENNReal.ofReal (2/3 : ℝ) • ProbabilityTheory.cond (volume : Measure ℝ) mixedSupport := by
  rw [centralAtomMixture, ProbabilityTheory.cond, smul_smul, Real.volume_Ioo]
  have h : (ENNReal.ofReal (2/3 : ℝ)) * (ENNReal.ofReal ((1 : ℝ) - -1))⁻¹ =
      ENNReal.ofReal (1/3 : ℝ) := by
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 - -1),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2/3)]
    norm_num
  rw [h]

instance centralAtomMixture_probability : IsProbabilityMeasure centralAtomMixture := by
  constructor
  simp only [centralAtomMixture, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ,
    Measure.restrict_apply_univ, Real.volume_Ioo, mul_one]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/3)]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem centralAtomMixture_event {A : Set ℝ} (hA : MeasurableSet A) :
    centralAtomMixture.real A = (1/3) * (if (0 : ℝ) ∈ A then 1 else 0) +
      (1/3) * (volume : Measure ℝ).real (A ∩ mixedSupport) := by
  classical
  have hAtom : (ENNReal.ofReal (1/3 : ℝ) • Measure.dirac (0 : ℝ)) A ≠ ∞ := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hPart : (ENNReal.ofReal (1/3 : ℝ) • (volume : Measure ℝ).restrict mixedSupport) A ≠ ∞ := by
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA]
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    have hf : (volume : Measure ℝ) mixedSupport < ∞ := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
    exact ((measure_mono inter_subset_right).trans_lt hf).ne
  rw [centralAtomMixture, measureReal_add_apply hAtom hPart]
  simp only [measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1/3 : ℝ)), Measure.dirac_apply' _ hA,
    Measure.restrict_apply hA, Set.indicator_apply, Pi.one_apply]
  split_ifs <;> norm_num

/-- The endpoints at minus one and one are continuous, and the atom contributes the middle jump. -/
theorem centralAtomMixture_cdf (t : ℝ) :
    cdf centralAtomMixture t =
      if t < -1 then 0 else if t < 0 then (t+1)/3 else if t < 1 then (t+2)/3 else 1 := by
  rw [cdf_eq_real, centralAtomMixture_event measurableSet_Iic]
  have hLength : (volume : Measure ℝ).real (Iic t ∩ mixedSupport) = max (min 1 t + 1) 0 := by
    rw [measureReal_def, inter_comm, measure_congr (Ioo_ae_eq_Ioc.inter EventuallyEq.rfl),
      Ioc_inter_Iic, Real.volume_Ioc, ENNReal.toReal_ofReal']
    congr 1
    ring
  rw [hLength]
  by_cases hLeft : t < -1
  · have ht : t < 0 := by linarith
    have hMax : min 1 t + 1 ≤ 0 := by rw [min_eq_right (by linarith)]; linarith
    simp [hLeft, if_neg (not_le.mpr ht), max_eq_right hMax]
  · rw [if_neg hLeft]
    by_cases hNeg : t < 0
    · have hMin : min (1 : ℝ) t = t := min_eq_right (by linarith)
      simp only [hNeg, if_true, mem_Iic, if_neg (not_le.mpr hNeg), hMin,
        max_eq_left (by linarith : 0 ≤ t+1)]
      ring
    · rw [if_neg hNeg]
      have ht0 : (0 : ℝ) ≤ t := le_of_not_gt hNeg
      by_cases hRight : t < 1
      · rw [if_pos hRight, min_eq_right hRight.le, max_eq_left (by linarith)]
        simp only [mem_Iic, if_pos ht0]
        ring
      · rw [if_neg hRight, min_eq_left (le_of_not_gt hRight), max_eq_left (by norm_num)]
        simp only [mem_Iic, if_pos ht0]
        norm_num

/-- The actual singleton masses determine precisely the continuity set. -/
theorem centralAtomMixture_singleton (t : ℝ) :
    centralAtomMixture {t} = if t = 0 then ENNReal.ofReal (1/3 : ℝ) else 0 := by
  have hVol : (volume : Measure ℝ) ({t} ∩ mixedSupport) = 0 :=
    measure_mono_null inter_subset_left (measure_singleton t)
  rw [centralAtomMixture, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton _), hVol, mul_zero, add_zero,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  by_cases h : t = 0
  · simp [h]
  · have hNot : (0 : ℝ) ∉ ({t} : Set ℝ) := by simpa only [mem_singleton_iff, eq_comm] using h
    simp [h, indicator_of_notMem hNot]

theorem centralAtomMixture_continuity (t : ℝ) :
    ContinuousAt (cdf centralAtomMixture) t ↔ t ≠ 0 := by
  rw [cdf_continuousAt_iff_no_point_mass, centralAtomMixture_singleton]
  by_cases h : t = 0 <;> simp [h]

/-- The left limit and the closed CDF value differ by the atom's one third of total mass. -/
theorem centralAtomMixture_zero_jump :
    Function.leftLim (cdf centralAtomMixture) 0 = 1/3 ∧ cdf centralAtomMixture 0 = 2/3 := by
  rw [cdf_leftLim_real, centralAtomMixture_event measurableSet_Iio, centralAtomMixture_cdf]
  have hSet : Iio (0 : ℝ) ∩ mixedSupport = Ioo (-1) 0 := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨h0,hx,_⟩
      exact ⟨hx,h0⟩
    · rintro ⟨hx,h0⟩
      exact ⟨h0,hx,by linarith⟩
  simp only [hSet, mem_Iio, lt_irrefl, if_false, mul_zero, zero_add, measureReal_def, Real.volume_Ioo]
  norm_num

/-- Including zero adds its atom to the length contribution over the interval. -/
theorem centralAtomMixture_interval_masses :
    centralAtomMixture.real (Ioc (-1/2) 0) = 1/2 ∧
      centralAtomMixture.real (Ioo (-1/2) 0) = 1/6 := by
  constructor
  · rw [cdf_real_Ioc _ (by norm_num), centralAtomMixture_cdf, centralAtomMixture_cdf]
    norm_num
  · rw [centralAtomMixture_event measurableSet_Ioo]
    have hSet : Ioo (-1/2 : ℝ) 0 ∩ mixedSupport = Ioo (-1/2) 0 := by
      apply inter_eq_left.mpr
      intro x hx
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    simp only [hSet, mem_Ioo, lt_irrefl, and_false, if_false, mul_zero, zero_add, measureReal_def, Real.volume_Ioo]
    norm_num

end
end MathLibrary.Probability.WeakConvergence
