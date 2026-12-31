import MathLibrary.OpticalCoherence.UniformLineSpatialCoherence

/-!
# The numerical paraxial error in Exercise 3.4

Lengths are in metres. The reported decimal is certified by an exact
trigonometric value and rational upper and lower bounds.
-/

open MeasureTheory

noncomputable section

namespace MathLibrary.OpticalCoherence

private theorem spatial_cos_pi_tenth_bounds :
    (0.95105 : ℝ) < Real.cos (Real.pi / 10) ∧ Real.cos (Real.pi / 10) < 0.95107 := by
  have hcos : 0 ≤ Real.cos (Real.pi / 10) := Real.cos_nonneg_of_mem_Icc ⟨
    by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hdouble := Real.cos_two_mul (Real.pi / 10)
  rw [show 2 * (Real.pi / 10) = Real.pi / 5 by ring, Real.cos_pi_div_five] at hdouble
  have hsq : Real.cos (Real.pi / 10) ^ 2 = (5 + Real.sqrt 5) / 8 := by linarith
  have hslo : (2.23606 : ℝ) < Real.sqrt 5 := by
    apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ))]
    norm_num
  have hshi : Real.sqrt 5 < (2.23607 : ℝ) := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).1
    rw [Real.sq_sqrt (by norm_num : 0 ≤ (5 : ℝ))]
    norm_num
  constructor
  · apply (sq_lt_sq₀ (by norm_num) hcos).1
    rw [hsq]
    linarith
  · apply (sq_lt_sq₀ hcos (by norm_num)).1
    rw [hsq]
    linarith

theorem spatialExercise_sinc_eight_fifths :
    |Real.sinc (8 * Real.pi / 5)| = Real.cos (Real.pi / 10) / (8 * Real.pi / 5) := by
  have hpos : 0 < 8 * Real.pi / 5 := by positivity
  have hcos : 0 ≤ Real.cos (Real.pi / 10) := spatial_cos_pi_tenth_bounds.1.le.trans' (by norm_num)
  have hs : Real.sin (8 * Real.pi / 5) = -Real.cos (Real.pi / 10) := by
    rw [show 8 * Real.pi / 5 = -(Real.pi / 2 - Real.pi / 10) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_two_sub]
  rw [Real.sinc_of_ne_zero hpos.ne', hs, abs_div, abs_neg, abs_of_nonneg hcos, abs_of_pos hpos]

/-- The paraxial visibility rounds to `0.1892` in the specified geometry.

Math Workspace anchor: h-7a3f27909c7eb54b
-/
theorem spatialExercise_visibility_decimal :
    (0.18915 : ℝ) < |Real.sinc (8 * Real.pi / 5)| ∧ |Real.sinc (8 * Real.pi / 5)| < 0.18925 := by
  rw [spatialExercise_sinc_eight_fifths]
  have hpos : 0 < 8 * Real.pi / 5 := by positivity
  obtain ⟨hl, hu⟩ := spatial_cos_pi_tenth_bounds
  constructor
  · apply (lt_div_iff₀ hpos).2
    linarith [Real.pi_lt_d6]
  · apply (div_lt_iff₀ hpos).2
    linarith [Real.pi_gt_d6]

theorem spatialExercise_error_budget :
    2 * ((0.0009 : ℝ) / 1) ^ 2 + (2 * Real.pi / 0.0000005) * (0.0009 : ℝ) ^ 4 / (4 * 1 ^ 3) =
      0.00000162 + 0.0000006561 * Real.pi ∧
    2 * ((0.0009 : ℝ) / 1) ^ 2 + (2 * Real.pi / 0.0000005) * (0.0009 : ℝ) ^ 4 / (4 * 1 ^ 3) <
      0.0000037 := by
  have h : 2 * ((0.0009 : ℝ) / 1) ^ 2 + (2 * Real.pi / 0.0000005) * (0.0009 : ℝ) ^ 4 / (4 * 1 ^ 3) =
      0.00000162 + 0.0000006561 * Real.pi := by ring
  refine ⟨h, ?_⟩
  rw [h]
  linarith [Real.pi_lt_d2]

/-- Exercise 3.4 answer, equal exact intensities and a certified visibility error.

Math Workspace anchor: h-b2320fa200898eee
-/
theorem spatialExercise_exact_visibility {P : ℝ} (hP : 0 < P) :
    let ν := uniformLineSource 0 0.001
    let k := 2 * Real.pi / 0.0000005
    let V := visibility (spatialIntensity ν P 1 (-0.0004)) (spatialIntensity ν P 1 0.0004)
      (spatialCoherence ν P k 1 (-0.0004) 0.0004)
    let Vpar := ‖symmetricParaxialDegree ν 0.0000005 1 0.0008‖
    Vpar = |Real.sinc (8 * Real.pi / 5)| ∧
    spatialIntensity ν P 1 (-0.0004) = spatialIntensity ν P 1 0.0004 ∧ |V - Vpar| < 0.0000037 := by
  let ν := uniformLineSource 0 0.001
  letI : IsProbabilityMeasure ν := uniformLineSource_probability 0 (by norm_num)
  have hsupp (s : ℝ) (hs : s ∈ ν.support) : |-0.0004 - s| ≤ (0.0009 : ℝ) ∧ |0.0004 - s| ≤ 0.0009 := by
    obtain ⟨hl, hu⟩ := uniformLineSource_support 0 0.001 hs
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith
  have hI : spatialIntensity ν P 1 (-0.0004) = spatialIntensity ν P 1 0.0004 :=
    uniformLine_centered_intensity_even P 1 0.0004 (by norm_num)
  refine ⟨?_, hI, ?_⟩
  · change ‖symmetricParaxialDegree (uniformLineSource 0 0.001) 0.0000005 1 0.0008‖ = _
    rw [uniformLine_symmetric_visibility 0 _ (by norm_num) (by norm_num) (by norm_num)]
    congr 2
    ring
  · have herr := spatialVisibility_paraxial_error ν hP
      (by positivity : 0 ≤ 2 * Real.pi / 0.0000005) (by norm_num : 0 < (1 : ℝ))
      (-0.0004) 0.0004 hsupp hI
    have hb : (0.0004 : ℝ) - -0.0004 = 0.0008 := by norm_num
    rw [hb, ← symmetricParaxialDegree_eq_charFun ν 0.0000005 0.0008 (by norm_num : 0 < (1 : ℝ))] at herr
    exact herr.trans_lt spatialExercise_error_budget.2

end MathLibrary.OpticalCoherence
