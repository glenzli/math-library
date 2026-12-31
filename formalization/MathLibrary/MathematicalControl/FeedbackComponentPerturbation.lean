import MathLibrary.MathematicalControl.CausalSmallGain

/-!
# Replacing one component in a feedback loop

Both loops have unique bounded outputs under the same incremental gain bounds.
The first replacement contributes a uniform error, and the unchanged second
component transfers the first output error with its own incremental gain.
-/

namespace MathLibrary.MathematicalControl

open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E]

/-- Comparing the original and modified equations gives the two coupled error inequalities.
Math Workspace anchor: h-bd8311d97f97b68f. -/
theorem small_gain_feedback_component_perturbation_steps
    (G₁ Ĝ₁ G₂ : BoundedSequence E → BoundedSequence E) {γ₁ γ₂ : ℝ≥0} {ε : ℝ}
    (hĜ₁ : LipschitzWith γ₁ Ĝ₁) (hG₂ : LipschitzWith γ₂ G₂)
    (hε : ∀ u, ‖Ĝ₁ u - G₁ u‖ ≤ ε) (d₁ d₂ : BoundedSequence E)
    {y z : BoundedSequence E × BoundedSequence E}
    (hy : IsBoundedFeedbackSolution G₁ G₂ d₁ d₂ y) (hz : IsBoundedFeedbackSolution Ĝ₁ G₂ d₁ d₂ z) :
    ‖z.1 - y.1‖ ≤ (γ₁ : ℝ) * ‖z.2 - y.2‖ + ε ∧ ‖z.2 - y.2‖ ≤ (γ₂ : ℝ) * ‖z.1 - y.1‖ := by
  have h₁ := (bounded_sequence_incremental_gain_iff Ĝ₁ γ₁).1 hĜ₁ (d₁ + z.2) (d₁ + y.2)
  rw [show d₁ + z.2 - (d₁ + y.2) = z.2 - y.2 by abel] at h₁
  constructor
  · calc
      ‖z.1 - y.1‖ = ‖(Ĝ₁ (d₁ + z.2) - Ĝ₁ (d₁ + y.2)) + (Ĝ₁ (d₁ + y.2) - G₁ (d₁ + y.2))‖ := by
        rw [hz.1, hy.1, sub_add_sub_cancel]
      _ ≤ ‖Ĝ₁ (d₁ + z.2) - Ĝ₁ (d₁ + y.2)‖ + ‖Ĝ₁ (d₁ + y.2) - G₁ (d₁ + y.2)‖ := norm_add_le _ _
      _ ≤ (γ₁ : ℝ) * ‖z.2 - y.2‖ + ε := add_le_add h₁ (hε (d₁ + y.2))
  · rw [hz.2, hy.2]
    have h₂ := (bounded_sequence_incremental_gain_iff G₂ γ₂).1 hG₂ (d₂ + z.1) (d₂ + y.1)
    rwa [show d₂ + z.1 - (d₂ + y.1) = z.1 - y.1 by abel] at h₂

/-- Under the small-gain condition, eliminating the coupled errors gives both explicit output bounds.
Math Workspace anchor: h-bd8311d97f97b68f. -/
theorem small_gain_feedback_component_perturbation_bounds
    (G₁ Ĝ₁ G₂ : BoundedSequence E → BoundedSequence E) {γ₁ γ₂ : ℝ≥0} {ε : ℝ}
    (hĜ₁ : LipschitzWith γ₁ Ĝ₁) (hG₂ : LipschitzWith γ₂ G₂) (hq : γ₁ * γ₂ < 1)
    (hε : ∀ u, ‖Ĝ₁ u - G₁ u‖ ≤ ε) (d₁ d₂ : BoundedSequence E)
    {y z : BoundedSequence E × BoundedSequence E}
    (hy : IsBoundedFeedbackSolution G₁ G₂ d₁ d₂ y) (hz : IsBoundedFeedbackSolution Ĝ₁ G₂ d₁ d₂ z) :
    ‖z.1 - y.1‖ ≤ ε / (1 - (γ₁ : ℝ) * γ₂) ∧ ‖z.2 - y.2‖ ≤ (γ₂ : ℝ) * ε / (1 - (γ₁ : ℝ) * γ₂) := by
  have h := small_gain_feedback_component_perturbation_steps G₁ Ĝ₁ G₂ hĜ₁ hG₂ hε d₁ d₂ hy hz
  have hprod : (γ₁ : ℝ) * γ₂ < 1 := by exact_mod_cast hq
  have hfirst : ‖z.1 - y.1‖ ≤ ε / (1 - (γ₁ : ℝ) * γ₂) := by
    apply (le_div_iff₀ (sub_pos.mpr hprod)).2
    nlinarith only [h.1, mul_le_mul_of_nonneg_left h.2 γ₁.coe_nonneg]
  refine ⟨hfirst, h.2.trans ?_⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hfirst γ₂.coe_nonneg

/-- The two loops are uniquely solvable, and their unique outputs satisfy the perturbation bounds.
Math Workspace anchor: h-bd8311d97f97b68f. -/
theorem small_gain_feedback_component_perturbation [CompleteSpace E]
    (G₁ Ĝ₁ G₂ : BoundedSequence E → BoundedSequence E) {γ₁ γ₂ : ℝ≥0} {ε : ℝ}
    (hG₁ : LipschitzWith γ₁ G₁) (hĜ₁ : LipschitzWith γ₁ Ĝ₁) (hG₂ : LipschitzWith γ₂ G₂)
    (hq : γ₁ * γ₂ < 1) (hε : ∀ u, ‖Ĝ₁ u - G₁ u‖ ≤ ε) (d₁ d₂ : BoundedSequence E) :
    (∃! y, IsBoundedFeedbackSolution G₁ G₂ d₁ d₂ y) ∧ (∃! z, IsBoundedFeedbackSolution Ĝ₁ G₂ d₁ d₂ z) ∧
      ∀ {y z}, IsBoundedFeedbackSolution G₁ G₂ d₁ d₂ y → IsBoundedFeedbackSolution Ĝ₁ G₂ d₁ d₂ z →
        ‖z.1 - y.1‖ ≤ ε / (1 - (γ₁ : ℝ) * γ₂) ∧ ‖z.2 - y.2‖ ≤ (γ₂ : ℝ) * ε / (1 - (γ₁ : ℝ) * γ₂) :=
  ⟨small_gain_feedback_existsUnique G₁ G₂ hG₁ hG₂ hq d₁ d₂,
    small_gain_feedback_existsUnique Ĝ₁ G₂ hĜ₁ hG₂ hq d₁ d₂,
    small_gain_feedback_component_perturbation_bounds G₁ Ĝ₁ G₂ hĜ₁ hG₂ hq hε d₁ d₂⟩

/-- A change confined to the first component can alter the second output, even at zero external input.
Math Workspace anchor: h-bd8311d97f97b68f. -/
theorem small_gain_feedback_component_perturbation_reaches_second :
    let one : BoundedSequence ℝ := BoundedContinuousFunction.const ℕ 1
    let G₁ : BoundedSequence ℝ → BoundedSequence ℝ := fun _ => 0
    let Ĝ₁ : BoundedSequence ℝ → BoundedSequence ℝ := fun _ => one
    let G₂ : BoundedSequence ℝ → BoundedSequence ℝ := id
    CausalSequenceMap G₁ ∧ CausalSequenceMap Ĝ₁ ∧ CausalSequenceMap G₂ ∧
      LipschitzWith 0 G₁ ∧ LipschitzWith 0 Ĝ₁ ∧ LipschitzWith 1 G₂ ∧
      (∀ u, ‖Ĝ₁ u - G₁ u‖ = 1) ∧ IsBoundedFeedbackSolution G₁ G₂ 0 0 (0, 0) ∧
      IsBoundedFeedbackSolution Ĝ₁ G₂ 0 0 (one, one) ∧ ‖one - 0‖ = 1 := by
  dsimp only
  have causalConst (c : BoundedSequence ℝ) : CausalSequenceMap (fun _ => c) := fun _ _ _ _ _ _ => rfl
  have normOne : ‖BoundedContinuousFunction.const ℕ (1 : ℝ) - 0‖ = 1 := by simp
  exact ⟨causalConst 0, causalConst _, fun _ _ _ h => h, LipschitzWith.const _, LipschitzWith.const _,
    LipschitzWith.id, fun _ => normOne, by simp [IsBoundedFeedbackSolution],
    by simp [IsBoundedFeedbackSolution], normOne⟩

end MathLibrary.MathematicalControl
