import MathLibrary.KineticTheoryOfGases.DoobZeroDrift

namespace MathLibrary.KineticTheoryOfGases.AsymmetricSpeedCost

open DoobZeroDrift

/-- Math Workspace anchor: h-c0746aab1b4467f8
Opposite speeds stay in the support. Their cost difference is the difference of the two
linear terms in (16.3), since the square-root term is even. -/
theorem supportedRate_asymmetry (a b : ℝ) {c w : ℝ} (hc : 0 < c) (hw : |w| ≤ c) :
    |-w| ≤ c ∧ supportedRate a b c w - supportedRate a b c (-w) = (a - b) * w / c := by
  refine ⟨by simpa using hw, ?_⟩
  have heven : Real.sqrt (1 - ((-w) / c) ^ 2) = Real.sqrt (1 - (w / c) ^ 2) := by
    rw [neg_div, neg_sq]
  simp only [supportedRate, heven]
  field_simp [hc.ne']
  ring

/-- Math Workspace anchor: h-c0746aab1b4467f8
The two endpoint costs equal the departure rates of the corresponding velocity states. -/
theorem supportedRate_endpoints (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    supportedRate a b c c = a ∧ supportedRate a b c (-c) = b := by
  have hpos : supportedRate a b c c = a := by
    simp only [supportedRate, div_self hc.ne', one_pow, sub_self, Real.sqrt_zero, mul_zero, sub_zero]
    field_simp [hc.ne']
    ring
  have hdiff := (supportedRate_asymmetry a b hc (le_of_eq (abs_of_pos hc))).2
  rw [hpos, mul_div_cancel_right₀ _ hc.ne'] at hdiff
  exact ⟨hpos, by linarith only [hdiff]⟩

/-- Math Workspace anchor: h-c0746aab1b4467f8
At the given parameters the central cost is `1/2` and the positive endpoint costs more
than the negative endpoint. -/
theorem exercise_16_3 :
    supportedRate 4 1 3 0 = 1 / 2 ∧
    supportedRate 4 1 3 3 = 4 ∧ supportedRate 4 1 3 (-3) = 1 ∧
    supportedRate 4 1 3 0 < supportedRate 4 1 3 (-3) ∧
    supportedRate 4 1 3 (-3) < supportedRate 4 1 3 3 := by
  have hzero : supportedRate 4 1 3 0 = 1 / 2 := by
    rw [(zeroSpeedCost (a := 4) (b := 1) (by norm_num) (by norm_num) 3).1, mul_one,
      ← show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  obtain ⟨hpos, hneg⟩ := supportedRate_endpoints 4 1 (c := 3) (by norm_num)
  refine ⟨hzero, hpos, hneg, ?_, ?_⟩
  · rw [hzero, hneg]
    norm_num
  · rw [hneg, hpos]
    norm_num

end MathLibrary.KineticTheoryOfGases.AsymmetricSpeedCost
