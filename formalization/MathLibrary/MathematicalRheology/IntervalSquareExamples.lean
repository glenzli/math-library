import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two explicit weighted square certificates on the unit interval -/

namespace MathLibrary.MathematicalRheology

open Polynomial Set

/-- The quadratic in Exercise 40.2.

Math Workspace anchor: h-2c9adcf1347c22f9
-/
noncomputable def intervalSquareWeight : ℝ[X] := X * (1 - X)

/-- This polynomial is nonnegative on `[0,1]` but is not a sum of any finite
family of unweighted polynomial squares, as witnessed by its value at `2`.

Math Workspace anchor: h-2c9adcf1347c22f9
-/
theorem interval_weight_needed :
    (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ intervalSquareWeight.eval x) ∧
    intervalSquareWeight.eval 2 = -2 ∧
    ∀ m : ℕ, ¬∃ q : Fin m → ℝ[X], intervalSquareWeight = ∑ i, (q i) ^ 2 := by
  have hValue : intervalSquareWeight.eval 2 = -2 := by norm_num [intervalSquareWeight]
  refine ⟨?_, hValue, ?_⟩
  · intro x hx
    simpa only [intervalSquareWeight, eval_mul, eval_sub, eval_one, eval_X] using
      mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  · intro m h
    obtain ⟨q, hq⟩ := h
    have hNonneg : 0 ≤ ∑ i, (q i).eval 2 ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hEval := congrArg (fun p : ℝ[X] => p.eval 2) hq
    simp only [hValue, eval_finset_sum, eval_pow] at hEval
    linarith

/-- The explicit even-degree certificate (40.5) with `n = 1`.

Math Workspace anchor: h-2c9adcf1347c22f9
-/
theorem interval_weighted_quadratic_certificate :
    let a₁ : ℝ[X] := 0
    let a₂ : ℝ[X] := 0
    let b₁ : ℝ[X] := 1
    let b₂ : ℝ[X] := 0
    intervalSquareWeight.natDegree ≤ 2 ∧
    a₁.natDegree ≤ 1 ∧ a₂.natDegree ≤ 1 ∧ b₁.natDegree ≤ 0 ∧ b₂.natDegree ≤ 0 ∧
    intervalSquareWeight = a₁ ^ 2 + a₂ ^ 2 + X * (1 - X) * (b₁ ^ 2 + b₂ ^ 2) := by
  refine ⟨?_, by simp, by simp, by simp, by simp, by simp [intervalSquareWeight]⟩
  unfold intervalSquareWeight
  compute_degree

/-- The polynomial in Exercise 40.3, written in actual polynomial operations.

Math Workspace anchor: h-4434f4020fc4c81a
-/
noncomputable def intervalPositiveCubic : ℝ[X] :=
  X * (2 * X - 1) ^ 2 + (1 - X) * (X + 1) ^ 2

/-- The odd-degree certificate has both advertised degree bounds. The
endpoints are one and the polynomial is strictly positive on the whole interval.

Math Workspace anchor: h-4434f4020fc4c81a
-/
theorem interval_cubic_odd_certificate :
    let a₁ : ℝ[X] := X + 1
    let a₂ : ℝ[X] := 0
    let b₁ : ℝ[X] := 2 * X - 1
    let b₂ : ℝ[X] := 0
    intervalPositiveCubic.natDegree ≤ 3 ∧
    a₁.natDegree ≤ 1 ∧ a₂.natDegree ≤ 1 ∧ b₁.natDegree ≤ 1 ∧ b₂.natDegree ≤ 1 ∧
    intervalPositiveCubic = (1 - X) * (a₁ ^ 2 + a₂ ^ 2) + X * (b₁ ^ 2 + b₂ ^ 2) ∧
    intervalPositiveCubic.eval 0 = 1 ∧ intervalPositiveCubic.eval 1 = 1 ∧
    ∀ x ∈ Icc (0 : ℝ) 1, 0 < intervalPositiveCubic.eval x := by
  dsimp only
  have hEval (x : ℝ) : intervalPositiveCubic.eval x =
      x * (2 * x - 1) ^ 2 + (1 - x) * (x + 1) ^ 2 := by
    norm_num [intervalPositiveCubic]
  have hDegree : intervalPositiveCubic.natDegree ≤ 3 := by
    unfold intervalPositiveCubic
    compute_degree
  have hA : ((X : ℝ[X]) + 1).natDegree ≤ 1 := by compute_degree
  have hB : ((2 : ℝ[X]) * X - 1).natDegree ≤ 1 := by compute_degree
  refine ⟨hDegree, hA, by simp, hB, by simp, ?_, by norm_num [hEval], by norm_num [hEval], ?_⟩
  · simp [intervalPositiveCubic, add_comm]
  · intro x hx
    by_cases hOne : x = 1
    · norm_num [hOne, hEval]
    · rw [hEval]
      have hLeft : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx.2 hOne)
      have hRight : 0 < x + 1 := by linarith [hx.1]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hx.1 (sq_nonneg _))
        (mul_pos hLeft (pow_pos hRight 2))

end MathLibrary.MathematicalRheology
