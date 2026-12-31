import MathLibrary.MathematicalControl.MemorylessFeedbackBoundary

/-!
# Exact solvability of two scalar memoryless feedback loops

With multipliers 2 and −1, the two external disturbances determine unique bounded
outputs. With multipliers 2 and 1/2, the compatibility equation determines whether
there is a solution, and the first output is free whenever one exists.
-/

namespace MathLibrary.MathematicalControl

open scoped NNReal

noncomputable section

/-- Doubling and negation have least incremental gains two and one, respectively.
Math Workspace anchor: h-27147c89239d1257. -/
theorem doubling_negation_memoryless_gains (γ : ℝ≥0) :
    (LipschitzWith γ (fun u : BoundedSequence ℝ => (2 : ℝ) • u) ↔ 2 ≤ γ) ∧
    (LipschitzWith γ (fun u : BoundedSequence ℝ => -u) ↔ 1 ≤ γ) := by
  constructor
  · simpa using memoryless_scaled_gain_iff 2 γ
  · exact (identity_negation_memoryless_gains γ).2

/-- With multipliers two and negative one, the paired formulas characterize all bounded solutions.
Math Workspace anchor: h-27147c89239d1257. -/
theorem doubling_negative_feedback_solution_iff (d₁ d₂ : BoundedSequence ℝ)
    (y : BoundedSequence ℝ × BoundedSequence ℝ) :
    IsBoundedFeedbackSolution (fun u => (2 : ℝ) • u) (fun u => -u) d₁ d₂ y ↔
      y.1 = (2 / 3 : ℝ) • (d₁ - d₂) ∧ y.2 = -(2 / 3 : ℝ) • d₁ - (1 / 3 : ℝ) • d₂ := by
  have h := memoryless_feedback_nonsingular_iff 2 (-1) (by norm_num) d₁ d₂ y
  norm_num [smul_add, smul_sub, sub_eq_add_neg, neg_smul] at h ⊢
  exact h

/-- The loop is uniquely solvable for every bounded input even though its gain product is two.
Math Workspace anchor: h-27147c89239d1257. -/
theorem doubling_negative_feedback_existsUnique (d₁ d₂ : BoundedSequence ℝ) :
    ∃! y : BoundedSequence ℝ × BoundedSequence ℝ,
      IsBoundedFeedbackSolution (fun u => (2 : ℝ) • u) (fun u => -u) d₁ d₂ y := by
  refine ⟨((2 / 3 : ℝ) • (d₁ - d₂), -(2 / 3 : ℝ) • d₁ - (1 / 3 : ℝ) • d₂),
    (doubling_negative_feedback_solution_iff _ _ _).2 ⟨rfl, rfl⟩, ?_⟩
  intro y hy
  have h := (doubling_negative_feedback_solution_iff _ _ _).1 hy
  exact Prod.ext h.1 h.2

/-- At multipliers two and one half, compatibility fixes the second output and leaves the first free.
Math Workspace anchor: h-27147c89239d1257. -/
theorem doubling_half_feedback_solution_iff (d₁ d₂ : BoundedSequence ℝ)
    (y : BoundedSequence ℝ × BoundedSequence ℝ) :
    IsBoundedFeedbackSolution (fun u => (2 : ℝ) • u) (fun u => (1 / 2 : ℝ) • u) d₁ d₂ y ↔
      (2 : ℝ) • d₁ + d₂ = 0 ∧ y.2 = (1 / 2 : ℝ) • (d₂ + y.1) := by
  have h := memoryless_feedback_elimination_iff 2 (1 / 2) d₁ d₂ y
  norm_num at h
  rw [smul_add]
  exact h.trans (and_congr eq_comm Iff.rfl)

/-- The singular loop has a bounded solution exactly when the combined forcing vanishes identically.
Math Workspace anchor: h-27147c89239d1257. -/
theorem doubling_half_feedback_exists_iff (d₁ d₂ : BoundedSequence ℝ) :
    (∃ y : BoundedSequence ℝ × BoundedSequence ℝ,
      IsBoundedFeedbackSolution (fun u => (2 : ℝ) • u) (fun u => (1 / 2 : ℝ) • u) d₁ d₂ y) ↔
      (2 : ℝ) • d₁ + d₂ = 0 := by
  constructor
  · rintro ⟨y, hy⟩
    exact ((doubling_half_feedback_solution_iff _ _ y).1 hy).1
  · intro h
    exact ⟨(0, (1 / 2 : ℝ) • (d₂ + 0)), (doubling_half_feedback_solution_iff _ _ _).2 ⟨h, rfl⟩⟩

/-- Whenever the singular loop is solvable, distinct choices of first output rule out uniqueness.
Math Workspace anchor: h-27147c89239d1257. -/
theorem doubling_half_feedback_never_unique (d₁ d₂ : BoundedSequence ℝ) :
    ¬ ∃! y : BoundedSequence ℝ × BoundedSequence ℝ,
      IsBoundedFeedbackSolution (fun u => (2 : ℝ) • u) (fun u => (1 / 2 : ℝ) • u) d₁ d₂ y := by
  rintro ⟨y, hy, huniq⟩
  have h := ((doubling_half_feedback_solution_iff _ _ y).1 hy).1
  let u : BoundedSequence ℝ := BoundedContinuousFunction.const ℕ 1
  have hzero := huniq (0, (1 / 2 : ℝ) • (d₂ + 0))
    ((doubling_half_feedback_solution_iff _ _ _).2 ⟨h, rfl⟩)
  have hone := huniq (u, (1 / 2 : ℝ) • (d₂ + u))
    ((doubling_half_feedback_solution_iff _ _ _).2 ⟨h, rfl⟩)
  have heq := congrArg (fun z : BoundedSequence ℝ × BoundedSequence ℝ => z.1 0) (hzero.trans hone.symm)
  norm_num [u] at heq

end

end MathLibrary.MathematicalControl
