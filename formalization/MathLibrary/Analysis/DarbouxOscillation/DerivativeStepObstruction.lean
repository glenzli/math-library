import Mathlib.Analysis.Calculus.Darboux

namespace MathLibrary.Analysis

open Set

/-- The step function proposed in the exercise as a derivative candidate. -/
noncomputable def candidateStepDerivative (x : ℝ) : ℝ := if x < 1 / 2 then -1 else 2

/-- The specified endpoint derivatives force every intermediate value on the interior.
The displayed jump candidate has those endpoint bounds and therefore cannot be a derivative.

Math Workspace anchor: h-891274a77d4551c5
-/
theorem derivative_intermediate_values_and_step_obstruction :
    (∀ f : ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f x) →
      deriv f 0 ≤ -1 → 2 ≤ deriv f 1 → Ioo (-1 : ℝ) 2 ⊆ deriv f '' Ioo 0 1) ∧
    ¬ ∃ f : ℝ → ℝ, (∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f x) ∧
      EqOn (deriv f) candidateStepDerivative (Icc 0 1) := by
  have hD (f : ℝ → ℝ) (hf : ∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f x)
      (h₀ : deriv f 0 ≤ -1) (h₁ : 2 ≤ deriv f 1) : Ioo (-1 : ℝ) 2 ⊆ deriv f '' Ioo 0 1 := by
    intro v hv
    exact exists_hasDerivWithinAt_eq_of_gt_of_lt zero_le_one
      (fun x hx => (hf x hx).hasDerivAt.hasDerivWithinAt) (h₀.trans_lt hv.1) (hv.2.trans_le h₁)
  refine ⟨hD, ?_⟩
  rintro ⟨f, hf, hEq⟩
  have h₀ : deriv f 0 = -1 := by
    rw [hEq (left_mem_Icc.mpr zero_le_one), candidateStepDerivative, if_pos (by norm_num)]
  have h₁ : deriv f 1 = 2 := by
    rw [hEq (right_mem_Icc.mpr zero_le_one), candidateStepDerivative, if_neg (by norm_num)]
  obtain ⟨x, hx, hd⟩ := hD f hf h₀.le h₁.ge (show (0 : ℝ) ∈ Ioo (-1) 2 from ⟨by norm_num, by norm_num⟩)
  rw [hEq (Ioo_subset_Icc_self hx), candidateStepDerivative] at hd
  split at hd <;> norm_num at hd

end MathLibrary.Analysis
