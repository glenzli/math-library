import MathLibrary.MathematicalControl.CausalSmallGain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Memoryless feedback at unit gain product

Eliminating one output gives a scalar equation on bounded sequences. Identity
components have nonunique zero-input solutions, while negating one component
leaves both component gains unchanged and makes the solution unique.
-/

namespace MathLibrary.MathematicalControl

open scoped NNReal

noncomputable section

/-- A memoryless scalar multiplier has exact incremental gain equal to its absolute value.
Math Workspace anchor: h-ad053b364d1dfe70. -/
theorem memoryless_scaled_gain_iff (c : ℝ) (γ : ℝ≥0) :
    LipschitzWith γ (fun u : BoundedSequence ℝ => c • u) ↔ |c| ≤ (γ : ℝ) := by
  rw [bounded_sequence_incremental_gain_iff]
  simp only [← smul_sub, norm_smul, Real.norm_eq_abs]
  constructor
  · intro h
    simpa only [sub_zero, BoundedContinuousFunction.norm_const_eq, norm_one, mul_one] using
      h (BoundedContinuousFunction.const ℕ 1) 0
  · exact fun h u v => mul_le_mul_of_nonneg_right h (norm_nonneg (u - v))

/-- Elimination in the two memoryless feedback equations preserves the entire solution set.
Math Workspace anchor: h-ad053b364d1dfe70. -/
theorem memoryless_feedback_elimination_iff (a b : ℝ) (d₁ d₂ : BoundedSequence ℝ)
    (y : BoundedSequence ℝ × BoundedSequence ℝ) :
    IsBoundedFeedbackSolution (fun u => a • u) (fun u => b • u) d₁ d₂ y ↔
      (1 - a * b) • y.1 = a • d₁ + (a * b) • d₂ ∧ y.2 = b • (d₂ + y.1) := by
  constructor
  · intro h
    refine ⟨?_, h.2⟩
    ext k
    have h₁ := congrArg (fun u : BoundedSequence ℝ => u k) h.1
    have h₂ := congrArg (fun u : BoundedSequence ℝ => u k) h.2
    simp only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul] at h₁ h₂ ⊢
    linear_combination h₁ + a * h₂
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, h₂⟩
    ext k
    have h₁k := congrArg (fun u : BoundedSequence ℝ => u k) h₁
    have h₂k := congrArg (fun u : BoundedSequence ℝ => u k) h₂
    simp only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul] at h₁k h₂k ⊢
    linear_combination h₁k - a * h₂k

/-- When the eliminated coefficient is nonzero, both output sequences have explicit formulas.
Math Workspace anchor: h-ad053b364d1dfe70. -/
theorem memoryless_feedback_nonsingular_iff (a b : ℝ) (hab : 1 - a * b ≠ 0) (d₁ d₂ : BoundedSequence ℝ)
    (y : BoundedSequence ℝ × BoundedSequence ℝ) :
    IsBoundedFeedbackSolution (fun u => a • u) (fun u => b • u) d₁ d₂ y ↔
      y.1 = (a / (1 - a * b)) • d₁ + (a * b / (1 - a * b)) • d₂ ∧
      y.2 = (a * b / (1 - a * b)) • d₁ + (b / (1 - a * b)) • d₂ := by
  rw [memoryless_feedback_elimination_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    have first (k : ℕ) : y.1 k = a / (1 - a * b) * d₁ k + a * b / (1 - a * b) * d₂ k := by
      have hk := congrArg (fun u : BoundedSequence ℝ => u k) h₁
      simp only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul] at hk
      calc
        _ = (a * d₁ k + a * b * d₂ k) / (1 - a * b) := (eq_div_iff hab).2 (by rwa [mul_comm])
        _ = _ := by ring
    refine ⟨?_, ?_⟩
    · ext k
      simpa only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul] using first k
    · ext k
      have hk := congrArg (fun u : BoundedSequence ℝ => u k) h₂
      simp only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul] at hk ⊢
      rw [hk, first k]
      have hba : 1 - b * a ≠ 0 := by simpa only [mul_comm b a] using hab
      field_simp [hab, hba]
      ring
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂]
    constructor <;> ext k
    all_goals
      simp only [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply, smul_eq_mul]
      field_simp [hab]
    all_goals ring

/-- The identity and negation both have least incremental gain one.
Math Workspace anchor: h-ad053b364d1dfe70. -/
theorem identity_negation_memoryless_gains (γ : ℝ≥0) :
    (LipschitzWith γ (id : BoundedSequence ℝ → BoundedSequence ℝ) ↔ 1 ≤ γ) ∧
    (LipschitzWith γ (fun u : BoundedSequence ℝ => -u) ↔ 1 ≤ γ) := by
  constructor
  · simpa [id_def] using memoryless_scaled_gain_iff 1 γ
  · simpa using memoryless_scaled_gain_iff (-1) γ

/-- For two identity components, the zero-input solutions are precisely the diagonal pairs.
Math Workspace anchor: h-ad053b364d1dfe70. -/
theorem positive_unit_feedback_zero_iff (y : BoundedSequence ℝ × BoundedSequence ℝ) :
    IsBoundedFeedbackSolution id id 0 0 y ↔ y.1 = y.2 := by
  simpa only [IsBoundedFeedbackSolution, id_eq, zero_add] using
    (show (y.1 = y.2 ∧ y.2 = y.1) ↔ y.1 = y.2 from ⟨And.left, fun h => ⟨h, h.symm⟩⟩)

/-- At zero input, distinct constant signals give distinct solutions of the positive unit loop.
Math Workspace anchor: h-ad053b364d1dfe70. -/
theorem positive_unit_feedback_zero_nonunique :
    ¬ ∃! y : BoundedSequence ℝ × BoundedSequence ℝ, IsBoundedFeedbackSolution id id 0 0 y := by
  rintro ⟨y, _, hu⟩
  let u : BoundedSequence ℝ := BoundedContinuousFunction.const ℕ 1
  have hzero := hu (0, 0) ((positive_unit_feedback_zero_iff _).2 rfl)
  have hone := hu (u, u) ((positive_unit_feedback_zero_iff _).2 rfl)
  have h := congrArg (fun z : BoundedSequence ℝ × BoundedSequence ℝ => z.1 0) (hzero.trans hone.symm)
  norm_num [u] at h

/-- With one negative component, the two output formulas hold for arbitrary bounded inputs.
Math Workspace anchor: h-ad053b364d1dfe70. -/
theorem negative_unit_feedback_solution_iff (d₁ d₂ : BoundedSequence ℝ)
    (y : BoundedSequence ℝ × BoundedSequence ℝ) :
    IsBoundedFeedbackSolution id (fun u => -u) d₁ d₂ y ↔
      y.1 = (1 / 2 : ℝ) • (d₁ - d₂) ∧ y.2 = -(1 / 2 : ℝ) • (d₁ + d₂) := by
  have h := memoryless_feedback_nonsingular_iff 1 (-1) (by norm_num) d₁ d₂ y
  norm_num [id_def, smul_add, smul_sub, sub_eq_add_neg, neg_smul] at h ⊢
  exact h

/-- Negating the second component gives a unique bounded solution at the same gain product.
Math Workspace anchor: h-ad053b364d1dfe70. -/
theorem negative_unit_feedback_existsUnique (d₁ d₂ : BoundedSequence ℝ) :
    ∃! y : BoundedSequence ℝ × BoundedSequence ℝ, IsBoundedFeedbackSolution id (fun u => -u) d₁ d₂ y := by
  refine ⟨((1 / 2 : ℝ) • (d₁ - d₂), -(1 / 2 : ℝ) • (d₁ + d₂)),
    (negative_unit_feedback_solution_iff _ _ _).2 ⟨rfl, rfl⟩, ?_⟩
  intro y hy
  have h := (negative_unit_feedback_solution_iff _ _ _).1 hy
  exact Prod.ext h.1 h.2

end

end MathLibrary.MathematicalControl
