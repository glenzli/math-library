import MathLibrary.GeometricMeasureTheory.AtomicFlatUnitSegment.RealCurrentFlatTest
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Smooth lower-bound tests for the uniform interval in exercise 35.1 -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENat

namespace MathLibrary.GeometricMeasureTheory

/-- The genuine restricted Lebesgue integral minus the evaluation at zero
approaches one half on smooth compactly supported tests with both global
bounds. -/
theorem exists_smooth_real_flat_test_for_uniform_interval {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, |φ x| ≤ 1) ∧ (∀ x, |deriv φ x| ≤ 1) ∧
      (1 / 2 : ℝ) - ε ≤ (∫ x in Icc (0 : ℝ) 1, φ x) - φ 0 := by
  obtain ⟨g, hg, hgS, hgRange, hgD, hgTest⟩ :=
    exists_smooth_real_flat_test_for_three_zero_two_one (scale := 1) (ε := 2 * ε)
      one_pos (mul_pos (by norm_num) hε)
  have hgEnd : g 1 ≤ g 0 - 1 + ε := by
    have hg0 := (abs_le.mp (hgRange 0)).2
    rw [min_eq_left (by norm_num : (1 : ℝ) ≤ 2)] at hgTest
    linarith only [hg0, hgTest]
  have hLipschitz : LipschitzWith 1 g := by
    apply lipschitzWith_of_nnnorm_deriv_le (hg.differentiable (by simp))
    intro t
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs]
    exact hgD t
  let φ : ℝ → ℝ := -g
  have hφ : ContDiff ℝ ∞ φ := hg.neg
  have hLower (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : φ 0 + x - ε ≤ φ x := by
    have hdist := hLipschitz.dist_le_mul x 1
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)] at hdist
    have hDiff := (le_abs_self (g x - g 1)).trans hdist
    change -g 0 + x - ε ≤ -g x
    linarith only [hDiff, hgEnd]
  have hAffine : Continuous (fun x : ℝ => φ 0 + x - ε) :=
    (continuous_const.add continuous_id).sub continuous_const
  have hMon : (∫ x in Icc (0 : ℝ) 1, φ 0 + x - ε) ≤ (∫ x in Icc (0 : ℝ) 1, φ x) :=
    setIntegral_mono_on hAffine.integrableOn_Icc hφ.continuous.integrableOn_Icc
      measurableSet_Icc hLower
  have hValue : (∫ x in Icc (0 : ℝ) 1, φ 0 + x - ε) = φ 0 + 1 / 2 - ε := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hAdd : IntervalIntegrable (fun x : ℝ => φ 0 + x) volume 0 1 :=
      (continuous_const.add continuous_id).intervalIntegrable 0 1
    have hError : IntervalIntegrable (fun _ : ℝ => ε) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have hBase : IntervalIntegrable (fun _ : ℝ => φ 0) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have hId : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hAdd hError, intervalIntegral.integral_add hBase hId]
    norm_num [intervalIntegral.integral_const, smul_eq_mul]
  refine ⟨φ, hφ, hgS.neg, ?_, ?_, ?_⟩
  · intro x
    change |-g x| ≤ 1
    simpa only [abs_neg] using hgRange x
  · intro x
    change |deriv (-g) x| ≤ 1
    simpa only [deriv.neg, abs_neg] using hgD x
  · linarith only [hMon, hValue]

end MathLibrary.GeometricMeasureTheory
