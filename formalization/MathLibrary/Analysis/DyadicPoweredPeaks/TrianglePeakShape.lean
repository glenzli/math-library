import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace MathLibrary.Analysis

/-- The unit triangular peak, extended by zero beyond its two endpoints. -/
noncomputable def trianglePeak (a b x : ℝ) : ℝ :=
  max 0 (min ((x - a) / ((b - a) / 2)) ((b - x) / ((b - a) / 2)))

theorem trianglePeak_nonneg (a b x : ℝ) : 0 ≤ trianglePeak a b x := le_max_left _ _

theorem trianglePeak_eq_zero_of_le_left {a b x : ℝ} (hab : a < b) (hx : x ≤ a) :
    trianglePeak a b x = 0 := by
  unfold trianglePeak
  exact max_eq_left ((min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) (by linarith)))

theorem trianglePeak_eq_zero_of_right_le {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    trianglePeak a b x = 0 := by
  unfold trianglePeak
  exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) (by linarith)))

theorem trianglePeak_eq_zero_of_not_mem_Ioo {a b x : ℝ} (hab : a < b)
    (hx : x ∉ Set.Ioo a b) : trianglePeak a b x = 0 := by
  by_cases hxa : x ≤ a
  · exact trianglePeak_eq_zero_of_le_left hab hxa
  · have hbx : b ≤ x := le_of_not_gt fun hxb => hx ⟨lt_of_not_ge hxa, hxb⟩
    exact trianglePeak_eq_zero_of_right_le hab hbx

theorem trianglePeak_midpoint {a b : ℝ} (hab : a < b) : trianglePeak a b ((a + b) / 2) = 1 := by
  have hHalf : (b - a) / 2 ≠ 0 := by linarith
  unfold trianglePeak
  rw [show (a + b) / 2 - a = (b - a) / 2 by ring,
    show b - (a + b) / 2 = (b - a) / 2 by ring, div_self hHalf, min_self, max_eq_right zero_le_one]

theorem trianglePeak_le_one {a b : ℝ} (hab : a < b) (x : ℝ) : trianglePeak a b x ≤ 1 := by
  unfold trianglePeak
  apply max_le zero_le_one
  have hHalf : 0 < (b - a) / 2 := by linarith
  by_cases hx : x ≤ (a + b) / 2
  · exact (min_le_left _ _).trans ((div_le_one₀ hHalf).2 (by linarith))
  · exact (min_le_right _ _).trans ((div_le_one₀ hHalf).2 (by linarith))

end MathLibrary.Analysis
