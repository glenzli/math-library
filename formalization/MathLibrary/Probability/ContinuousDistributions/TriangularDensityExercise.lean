import MathLibrary.Probability.ContinuousDistributions.DensityCDF
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MathLibrary.Probability.ContinuousDistributions

noncomputable section

/-- The continuous triangular density centered at one with support from zero to two. -/
def triangularExerciseDensity (x : ℝ) : ℝ := max 0 (1 - |x-1|)

theorem triangularExercise_density_pieces (x : ℝ) :
    triangularExerciseDensity x = if x ≤ 0 then 0 else if x < 1 then x else if x < 2 then 2-x else 0 := by
  unfold triangularExerciseDensity
  split_ifs with h0 h1 h2
  · rw [abs_of_nonpos (by linarith : x - 1 ≤ 0), max_eq_left (by linarith)]
  · rw [abs_of_nonpos (by linarith : x - 1 ≤ 0), max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - 1), max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - 1), max_eq_left (by linarith)]

private theorem triangularExercise_continuous : Continuous triangularExerciseDensity := by
  unfold triangularExerciseDensity
  fun_prop

private theorem triangularExercise_eq_zero_outside (x : ℝ) (hx : x ∉ Ioc 0 2) :
    triangularExerciseDensity x = 0 := by
  rw [triangularExercise_density_pieces]
  by_cases h : x ≤ 0
  · rw [if_pos h]
  · have h' : 2 < x := by by_contra! hd; exact hx ⟨lt_of_not_ge h,hd⟩
    rw [if_neg h, if_neg (by linarith : ¬ x < 1), if_neg h'.not_gt]

private theorem triangularExercise_integrable : Integrable triangularExerciseDensity := by
  have hs : Function.support triangularExerciseDensity ⊆ Ioc 0 2 := by
    intro x hx
    by_contra h
    exact hx (triangularExercise_eq_zero_outside x h)
  exact (integrableOn_iff_integrable_of_support_subset hs).mp
    (triangularExercise_continuous.intervalIntegrable (μ := volume) 0 2).1

private theorem triangularExercise_left_area (t : ℝ) (ht : t ∈ Icc 0 1) :
    (∫ x in (0 : ℝ)..t, triangularExerciseDensity x) = t ^ 2 / 2 := by
  have hEq : EqOn triangularExerciseDensity (fun x : ℝ => x) (uIcc 0 t) := by
    intro x hx
    rw [uIcc_of_le ht.1] at hx
    have h : x ≤ 1 := hx.2.trans ht.2
    unfold triangularExerciseDensity
    rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (by linarith [hx.1])]
    ring
  rw [intervalIntegral.integral_congr hEq, integral_id]
  ring

private theorem triangularExercise_right_area (t : ℝ) (ht : t ∈ Icc 1 2) :
    (∫ x in t..(2 : ℝ), triangularExerciseDensity x) = (2 - t) ^ 2 / 2 := by
  have hEq : EqOn triangularExerciseDensity (fun x : ℝ => 2-x) (uIcc t 2) := by
    intro x hx
    rw [uIcc_of_le ht.2] at hx
    have h : 1 ≤ x := ht.1.trans hx.1
    unfold triangularExerciseDensity
    rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (by linarith [hx.2])]
    ring
  rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_sub, intervalIntegral.integral_const,
    integral_id, smul_eq_mul]
  · ring
  · exact intervalIntegrable_const
  · exact continuous_id.intervalIntegrable _ _

private theorem triangularExercise_full_area : (∫ x in (0 : ℝ)..2, triangularExerciseDensity x) = 1 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (triangularExercise_continuous.intervalIntegrable (μ := volume) 0 1)
    (triangularExercise_continuous.intervalIntegrable (μ := volume) 1 2),
    triangularExercise_left_area 1 (by norm_num [mem_Icc]),
    triangularExercise_right_area 1 (by norm_num [mem_Icc])]
  norm_num

/-- Exactly the coefficient one normalizes the triangular shape among nonnegative coefficients. -/
theorem triangularExercise_normalized_iff (c : ℝ) (hc : 0 ≤ c) :
    (∫⁻ x, ENNReal.ofReal (c * triangularExerciseDensity x)) = 1 ↔ c = 1 := by
  have hm := triangularExercise_continuous.measurable.ennreal_ofReal
  have hn : 0 ≤ᵐ[(volume : Measure ℝ)] triangularExerciseDensity :=
    ae_of_all _ (fun x => le_max_left _ _)
  have hInt : (∫⁻ x, ENNReal.ofReal (triangularExerciseDensity x)) = 1 := by
    have hF := (hasFiniteIntegral_iff_ofReal hn).mp triangularExercise_integrable.2
    rw [← ENNReal.ofReal_toReal hF.ne,
      ← integral_eq_lintegral_of_nonneg_ae hn triangularExercise_continuous.measurable.aestronglyMeasurable,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero triangularExercise_eq_zero_outside,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), triangularExercise_full_area, ENNReal.ofReal_one]
  simp only [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul _ hm, hInt, mul_one, ENNReal.ofReal_eq_one]

/-- The normalized triangular law on the actual real line. -/
def triangularExerciseLaw : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (triangularExerciseDensity x))

instance triangularExerciseLaw_probability : IsProbabilityMeasure triangularExerciseLaw := by
  apply densityLaw_isProbability
  simpa only [one_mul] using (triangularExercise_normalized_iff 1 zero_le_one).mpr rfl

private theorem triangularExercise_interval {a b : ℝ} (hab : a ≤ b) :
    cdf triangularExerciseLaw b - cdf triangularExerciseLaw a = ∫ x in a..b, triangularExerciseDensity x := by
  rw [← cdf_real_Ioc _ hab]
  exact (densityLaw_real_intervals triangularExercise_continuous.measurable (fun _ => le_max_left _ _) hab).2.1

/-- The actual triangular CDF below, within and above the support. -/
theorem triangularExercise_cdf (t : ℝ) :
    cdf triangularExerciseLaw t = if t ≤ 0 then 0 else if t < 1 then t^2/2
      else if t < 2 then 1 - (2-t)^2/2 else 1 := by
  have hf := triangularExercise_interval (by norm_num : (0 : ℝ) ≤ 2)
  rw [triangularExercise_full_area] at hf
  have hzero : cdf triangularExerciseLaw 0 = 0 := by
    linarith [cdf_nonneg triangularExerciseLaw (0 : ℝ), cdf_le_one triangularExerciseLaw (2 : ℝ)]
  have htwo : cdf triangularExerciseLaw 2 = 1 := by linarith
  split_ifs with h0 h1 h2
  · exact le_antisymm ((monotone_cdf triangularExerciseLaw h0).trans_eq hzero) (cdf_nonneg _ _)
  · have h := triangularExercise_interval (le_of_not_ge h0)
    rw [hzero,sub_zero,triangularExercise_left_area t ⟨le_of_not_ge h0,h1.le⟩] at h
    exact h
  · have h := triangularExercise_interval h2.le
    rw [htwo, triangularExercise_right_area t ⟨le_of_not_gt h1,h2.le⟩] at h
    linarith
  · exact le_antisymm (cdf_le_one _ _) (htwo.symm.trans_le (monotone_cdf triangularExerciseLaw (le_of_not_gt h2)))

/-- Both interval bounds are read from the same genuine CDF. -/
theorem triangularExercise_middle_three_quarters :
    triangularExerciseLaw.real (Ioc (1/2) (3/2)) = 3/4 := by
  rw [cdf_real_Ioc _ (by norm_num), triangularExercise_cdf, triangularExercise_cdf]
  norm_num

/-- Replacing the central density value by seven preserves the law and its CDF derivative. -/
theorem triangularExercise_edit_center :
    let edited := fun x : ℝ => if x = 1 then 7 else triangularExerciseDensity x
    let law := (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (edited x))
    law = triangularExerciseLaw ∧ HasDerivAt (cdf law) 1 1 ∧ edited 1 = 7 := by
  dsimp only
  have hEq : (volume : Measure ℝ).withDensity
      (fun x : ℝ => ENNReal.ofReal (if x = 1 then 7 else triangularExerciseDensity x)) = triangularExerciseLaw := by
    exact densityLaw_eq_of_eq_off_point _ _ 1 (fun x hx => if_neg hx)
  refine ⟨hEq,?_ , if_pos rfl⟩
  rw [hEq]
  letI : IsProbabilityMeasure ((volume : Measure ℝ).withDensity
      (fun x => ENNReal.ofReal (triangularExerciseDensity x))) := triangularExerciseLaw_probability
  have h := densityLaw_cdf_hasDerivAt triangularExercise_integrable triangularExercise_continuous.measurable
    (fun _ => le_max_left _ _) (t := 1) triangularExercise_continuous.continuousAt
  change HasDerivAt (cdf triangularExerciseLaw) (triangularExerciseDensity 1) 1 at h
  rw [show triangularExerciseDensity 1 = 1 by norm_num [triangularExerciseDensity]] at h
  exact h

end

end MathLibrary.Probability.ContinuousDistributions
