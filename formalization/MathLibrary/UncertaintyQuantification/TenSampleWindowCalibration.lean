import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace MathLibrary.UncertaintyQuantification

open scoped BigOperators

/-- The failure bound in (23.2) for the ten-observation exercise at content one half. -/
noncomputable def tenWindowFailureBound (k : ℕ) : ℝ :=
  (10 - k : ℕ) * ∑ j ∈ Finset.Icc k 10,
    (Nat.choose 10 j : ℝ) * (1 / 2) ^ j * (1 - 1 / 2) ^ (10 - j)

/-- Math Workspace anchor: h-297ea02548734b87

Exercise 23.2. Only width nine gives the requested guarantee from (23.2). -/
theorem ten_window_fixed_width_calibration :
    (∑ j ∈ Finset.Icc 8 10, (Nat.choose 10 j : ℝ) * (1 / 2) ^ j * (1 - 1 / 2) ^ (10 - j)) = 7 / 128 ∧
    tenWindowFailureBound 8 = 7 / 64 ∧ 1 / 20 < tenWindowFailureBound 8 ∧
    tenWindowFailureBound 9 = 11 / 1024 ∧ tenWindowFailureBound 9 < 1 / 20 ∧
    1 - tenWindowFailureBound 8 < 19 / 20 ∧ 19 / 20 ≤ 1 - tenWindowFailureBound 9 := by
  have h8 : Finset.Icc 8 10 = ({8, 9, 10} : Finset ℕ) := by decide
  have h9 : Finset.Icc 9 10 = ({9, 10} : Finset ℕ) := by decide
  norm_num [tenWindowFailureBound, h8, h9, Nat.choose]

end MathLibrary.UncertaintyQuantification
