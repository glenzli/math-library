import MathLibrary.MathematicalGeophysicalModels.TwoLayerBetaThreshold

namespace MathLibrary.MathematicalGeophysicalModels

/-- The growth interval and the two classification checks for the specified parameters.

Math Workspace anchor: h-464a93c49c81f9aa
Math Workspace anchor: h-6f79534d6b538285
-/
theorem twoLayer_numeric_beta_growth_band (mean k ℓ : ℝ) (hk : 0 < k) :
    let s : ℝ := k ^ 2 + ℓ ^ 2
    |(2 : ℝ)| / (2 * 1) = 1 ∧ (1 : ℝ) < 5 / 4 ∧
    ((∃ c, twoLayerGrowingMode 1 2 (5 / 4) mean k ℓ c) ↔
      Real.sqrt (4 / 5) < s ∧ s < Real.sqrt (16 / 5)) ∧
    (s = 1 → ∃ c, twoLayerGrowingMode 1 2 (5 / 4) mean k ℓ c) ∧
    (s = 2 → ¬ ∃ c, twoLayerGrowingMode 1 2 (5 / 4) mean k ℓ c) := by
  dsimp only
  set s : ℝ := k ^ 2 + ℓ ^ 2 with hs_def
  have hs : 0 < s := by
    rw [hs_def]
    exact add_pos_of_pos_of_nonneg (pow_pos hk 2) (sq_nonneg ℓ)
  have hrad : Real.sqrt (4 * (1 : ℝ) ^ 4 - 2 ^ 2 * 1 ^ 2 / (5 / 4 : ℝ) ^ 2) = 6 / 5 := by
    rw [show 4 * (1 : ℝ) ^ 4 - 2 ^ 2 * 1 ^ 2 / (5 / 4 : ℝ) ^ 2 = (6 / 5 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : 0 ≤ (6 / 5 : ℝ))]
  have hsq : (∃ c, twoLayerGrowingMode 1 2 (5 / 4) mean k ℓ c) ↔
      4 / 5 < s ^ 2 ∧ s ^ 2 < 16 / 5 := by
    have h := twoLayer_beta_growth_interval 1 2 (5 / 4) mean k ℓ (by norm_num) hk (by norm_num)
    dsimp only at h
    rw [hrad] at h
    norm_num at h
    exact h
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [hsq, Real.sqrt_lt (by norm_num) hs.le, Real.lt_sqrt hs.le]
  · intro h
    apply hsq.mpr
    rw [h]
    norm_num
  · intro h hg
    have hu := (hsq.mp hg).2
    rw [h] at hu
    norm_num at hu

end MathLibrary.MathematicalGeophysicalModels
