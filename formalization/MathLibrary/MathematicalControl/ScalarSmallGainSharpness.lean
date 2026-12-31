import MathLibrary.MathematicalControl.CausalSmallGain
import Mathlib.Tactic.Module

/-!
# The scalar memoryless feedback and simultaneous sharpness
-/

namespace MathLibrary.MathematicalControl

open scoped NNReal

noncomputable section

/-- The first memoryless scalar channel in the exercise.
Math Workspace anchor: h-ba220ea3188a5072. -/
def scalarSmallGainFirst (u : BoundedSequence ℝ) : BoundedSequence ℝ := (1 / 2 : ℝ) • u

/-- The second memoryless scalar channel in the exercise.
Math Workspace anchor: h-ba220ea3188a5072. -/
def scalarSmallGainSecond (u : BoundedSequence ℝ) : BoundedSequence ℝ := (2 / 5 : ℝ) • u

/-- Both maps are causal with the incremental gains used in the paired solution.
Math Workspace anchor: h-ba220ea3188a5072. -/
theorem scalar_small_gain_components :
    CausalSequenceMap scalarSmallGainFirst ∧ CausalSequenceMap scalarSmallGainSecond ∧
      LipschitzWith (1 / 2 : ℝ≥0) scalarSmallGainFirst ∧ LipschitzWith (2 / 5 : ℝ≥0) scalarSmallGainSecond := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k u v h j hj
    simp only [scalarSmallGainFirst, BoundedContinuousFunction.smul_apply, h j hj]
  · intro k u v h j hj
    simp only [scalarSmallGainSecond, BoundedContinuousFunction.smul_apply, h j hj]
  · refine (bounded_sequence_incremental_gain_iff _ _).2 fun u v => ?_
    unfold scalarSmallGainFirst
    rw [← smul_sub, norm_smul]
    norm_num [Real.norm_eq_abs]
  · refine (bounded_sequence_incremental_gain_iff _ _).2 fun u v => ?_
    unfold scalarSmallGainSecond
    rw [← smul_sub, norm_smul]
    norm_num [Real.norm_eq_abs]

/-- The exact bounded solution for arbitrary external inputs of the scalar channels.
Math Workspace anchor: h-ba220ea3188a5072. -/
def scalarSmallGainSolution (d₁ d₂ : BoundedSequence ℝ) : BoundedSequence ℝ × BoundedSequence ℝ :=
  ((5 / 8 : ℝ) • d₁ + (1 / 4 : ℝ) • d₂, (1 / 4 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂)

private theorem scalar_small_gain_candidate (d₁ d₂ : BoundedSequence ℝ) :
    IsBoundedFeedbackSolution scalarSmallGainFirst scalarSmallGainSecond d₁ d₂ (scalarSmallGainSolution d₁ d₂) := by
  constructor <;> dsimp [scalarSmallGainSolution, scalarSmallGainFirst, scalarSmallGainSecond] <;> module

/-- The displayed pair is the unique bounded solution of the actual exercise feedback equations.
Math Workspace anchor: h-ba220ea3188a5072. -/
theorem scalar_small_gain_solution_iff (d₁ d₂ : BoundedSequence ℝ) (y : BoundedSequence ℝ × BoundedSequence ℝ) :
    IsBoundedFeedbackSolution scalarSmallGainFirst scalarSmallGainSecond d₁ d₂ y ↔
      y = scalarSmallGainSolution d₁ d₂ := by
  obtain ⟨_, _, h₁, h₂⟩ := scalar_small_gain_components
  have hq : (1 / 2 : ℝ≥0) * (2 / 5) < 1 := by norm_num
  have h := small_gain_feedback_existsUnique scalarSmallGainFirst scalarSmallGainSecond h₁ h₂ hq d₁ d₂
  constructor
  · intro hy
    exact h.unique hy (scalar_small_gain_candidate d₁ d₂)
  · rintro rfl
    exact scalar_small_gain_candidate d₁ d₂

/-- Unit constant external signals compared with zero attain both bounds from the theorem.
Math Workspace anchor: h-ba220ea3188a5072. -/
theorem scalar_small_gain_simultaneous_sharpness :
    let d := BoundedContinuousFunction.const ℕ (1 : ℝ)
    let y := scalarSmallGainSolution d d
    let z := scalarSmallGainSolution 0 0
    ‖y.1 - z.1‖ = ((1 / 2 : ℝ) * ‖d - 0‖ + (1 / 2 : ℝ) * (2 / 5) * ‖d - 0‖) /
      (1 - (1 / 2 : ℝ) * (2 / 5)) ∧
    ‖y.2 - z.2‖ = ((2 / 5 : ℝ) * ‖d - 0‖ + (1 / 2 : ℝ) * (2 / 5) * ‖d - 0‖) /
      (1 - (1 / 2 : ℝ) * (2 / 5)) := by
  simp only [scalarSmallGainSolution, smul_zero, add_zero, sub_zero, ← add_smul, norm_smul,
    BoundedContinuousFunction.norm_const_eq]
  norm_num [Real.norm_eq_abs]

end

end MathLibrary.MathematicalControl
