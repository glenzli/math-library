import MathLibrary.GeometricMeasureTheory.CantorRetention.RetentionCantorDimension

/-! # A positive half-dimensional measure for the quarter-retention set -/

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

theorem quarter_retention_exponent :
    retentionCantorExponent (1 / 4) = (1 / 2 : ℝ) := by
  have hLog : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold retentionCantorExponent
  rw [show (1 : ℝ) / (1 / 4) = 4 by norm_num,
    show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  field_simp [hLog]
  norm_num

/-- The actual fair retention probability has a half-power interval bound
with constant two, for intervals shorter than the first gap. -/
theorem quarter_retention_interval_mass_bound {l u : ℝ} (hlu : l ≤ u)
    (hShort : u - l < 1 / 2) :
    retentionCantorProbability (1 / 4) (Icc l u) ≤
      (2 : ℝ≥0∞) * ENNReal.ofReal (u - l) ^ (1 / 2 : ℝ) := by
  have hMass := retentionCantorProbability_Icc_bound (a := 1 / 4)
    (by norm_num) (by norm_num) hlu
    (by simpa only [show (1 : ℝ) - 2 * (1 / 4) = 1 / 2 by norm_num] using hShort)
  rw [quarter_retention_exponent] at hMass
  have hConstant : (1 - 2 * (1 / 4 : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ 2 := calc
    _ = (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [show (1 : ℝ) - 2 * (1 / 4) = 1 / 2 by norm_num]
    _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    _ = 2 := by rw [Real.rpow_neg_one]; norm_num
  have hENN : ENNReal.ofReal ((1 - 2 * (1 / 4 : ℝ)) ^ (-(1 / 2 : ℝ))) ≤ 2 := by
    simpa using ENNReal.ofReal_le_ofReal hConstant
  exact hMass.trans (mul_le_mul_of_nonneg_right hENN (zero_le _))

/-- The actual Hausdorff measure at exponent one half is bounded below by
one half for the quarter-retention set. -/
theorem quarter_retention_half_measure_lower :
    (1 / 2 : ℝ≥0∞) ≤ μH[(1 / 2 : ℝ)] (retentionCantorSet (1 / 4)) := by
  have h := (line_mass_distribution_measure_and_dim
    (retentionCantorProbability_full (a := 1 / 4) (by norm_num) (by norm_num))
    (A := 2) (t := 1 / 2) (r₀ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (fun l u hlu hShort => by
      simpa using quarter_retention_interval_mass_bound hlu (by linarith))).1
  simpa [one_div] using h

/-- Every countable cover of sufficiently small diameter has at least one
half in its actual half-power diameter cost. No measurability of members of
the cover is required. -/
theorem quarter_retention_half_cover_cost_lower (U : ℕ → Set ℝ)
    (hCover : retentionCantorSet (1 / 4) ⊆ ⋃ i, U i)
    (hDiam : ∀ i, ediam (U i) ≤ ENNReal.ofReal (1 / 4)) :
    (1 / 2 : ℝ≥0∞) ≤ ∑' i, ediam (U i) ^ (1 / 2 : ℝ) := by
  let μ := OuterMeasure.mkMetric'.pre (fun S : Set ℝ => ediam S ^ (1 / 2 : ℝ))
    (ENNReal.ofReal (1 / 4))
  have hContent : (1 / 2 : ℝ≥0∞) ≤ μ (retentionCantorSet (1 / 4)) := by
    have h := line_mass_distribution_content_lower
      (retentionCantorProbability_full (a := 1 / 4) (by norm_num) (by norm_num))
      (A := 2) (t := 1 / 2) (r₀ := 1 / 4)
      (by norm_num) (by norm_num) (fun l u hlu hShort => by
        simpa using quarter_retention_interval_mass_bound hlu (by linarith))
      (δ := ENNReal.ofReal (1 / 4)) le_rfl
    simpa [μ, one_div] using h
  calc
    _ ≤ μ (retentionCantorSet (1 / 4)) := hContent
    _ ≤ μ (⋃ i, U i) := measure_mono hCover
    _ ≤ ∑' i, μ (U i) := measure_iUnion_le U
    _ ≤ _ := ENNReal.tsum_le_tsum fun i =>
      OuterMeasure.mkMetric'.pre_le (m := fun S : Set ℝ => ediam S ^ (1 / 2 : ℝ)) (hDiam i)

end MathLibrary.GeometricMeasureTheory
