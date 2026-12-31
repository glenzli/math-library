import MathLibrary.MathematicalControl.ScalarMemoryExactGain

/-!
# Feedback between two scalar systems with memory

The exact gains of the two recurrences yield the two disturbance bounds when the
second external input is zero.
-/

namespace MathLibrary.MathematicalControl

open scoped NNReal

noncomputable section

/-- The component with coefficients (1/2, 1/8).
Math Workspace anchor: h-7c17abac23376e8a. -/
def firstMemoryFeedbackComponent : BoundedSequence ℝ → BoundedSequence ℝ :=
  scalarMemoryMap (1 / 2) (1 / 8) (by norm_num)

/-- The component with coefficients (−1/4, 1/4).
Math Workspace anchor: h-7c17abac23376e8a. -/
def secondMemoryFeedbackComponent : BoundedSequence ℝ → BoundedSequence ℝ :=
  scalarMemoryMap (-1 / 4) (1 / 4) (by norm_num)

/-- The first recurrence has least incremental gain 1/4.
Math Workspace anchor: h-7c17abac23376e8a. -/
theorem first_memory_feedback_gain_iff (γ : ℝ≥0) :
    LipschitzWith γ firstMemoryFeedbackComponent ↔ (1 / 4 : ℝ≥0) ≤ γ := by
  rw [bounded_sequence_incremental_gain_iff, firstMemoryFeedbackComponent,
    scalar_memory_incremental_gain_iff]
  have hg : scalarMemoryGain (1 / 2) (1 / 8) = (1 / 4 : ℝ) := by norm_num [scalarMemoryGain]
  rw [hg]
  exact_mod_cast (Iff.rfl : ((1 / 4 : ℝ≥0) ≤ γ) ↔ (1 / 4 : ℝ≥0) ≤ γ)

/-- The second recurrence has least incremental gain 1/3.
Math Workspace anchor: h-7c17abac23376e8a. -/
theorem second_memory_feedback_gain_iff (γ : ℝ≥0) :
    LipschitzWith γ secondMemoryFeedbackComponent ↔ (1 / 3 : ℝ≥0) ≤ γ := by
  rw [bounded_sequence_incremental_gain_iff, secondMemoryFeedbackComponent,
    scalar_memory_incremental_gain_iff]
  have hg : scalarMemoryGain (-1 / 4) (1 / 4) = (1 / 3 : ℝ) := by norm_num [scalarMemoryGain]
  rw [hg]
  exact_mod_cast (Iff.rfl : ((1 / 3 : ℝ≥0) ≤ γ) ↔ (1 / 3 : ℝ≥0) ≤ γ)

/-- The one-input interconnection of the two recurrences has a unique bounded solution.
Math Workspace anchor: h-7c17abac23376e8a. -/
theorem scalar_memory_feedback_existsUnique (d : BoundedSequence ℝ) :
    ∃! y, IsBoundedFeedbackSolution firstMemoryFeedbackComponent secondMemoryFeedbackComponent d 0 y :=
  small_gain_feedback_existsUnique _ _ ((first_memory_feedback_gain_iff _).2 le_rfl)
    ((second_memory_feedback_gain_iff _).2 le_rfl) (by norm_num) d 0

private theorem scalar_memory_map_zero (a b : ℝ) (ha : |a| < 1) : scalarMemoryMap a b ha 0 = 0 :=
  norm_le_zero_iff.mp (by simpa only [norm_zero, mul_zero] using scalar_memory_map_norm_le a b ha 0)

/-- The two output bounds for a disturbance entering only the first component.
Math Workspace anchor: h-7c17abac23376e8a. -/
theorem scalar_memory_feedback_one_input_bounds (d : BoundedSequence ℝ)
    {y : BoundedSequence ℝ × BoundedSequence ℝ}
    (hy : IsBoundedFeedbackSolution firstMemoryFeedbackComponent secondMemoryFeedbackComponent d 0 y) :
    ‖y.1‖ ≤ (3 / 11 : ℝ) * ‖d‖ ∧ ‖y.2‖ ≤ (1 / 11 : ℝ) * ‖d‖ := by
  have h := small_gain_feedback_amplitude_bounds _ _
    ((first_memory_feedback_gain_iff _).2 le_rfl) ((second_memory_feedback_gain_iff _).2 le_rfl)
    (by norm_num) (scalar_memory_map_zero _ _ _) (scalar_memory_map_zero _ _ _) d 0 hy
  norm_num [NNReal.coe_div] at h
  exact ⟨by nlinarith only [h.1], by nlinarith only [h.2]⟩

end

end MathLibrary.MathematicalControl
