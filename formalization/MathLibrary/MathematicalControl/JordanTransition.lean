import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.MathematicalControl

open Matrix MeasureTheory NormedSpace
open scoped BigOperators Matrix.Norms.Operator

noncomputable section

/-- The two-state Jordan generator with repeated eigenvalue minus two.
Math Workspace anchor: h-45cbb5006d673d7c -/
def jordanControlGenerator : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 1; 0, -2]

/-- The unit scalar input enters the second coordinate.
Math Workspace anchor: h-45cbb5006d673d7c -/
def jordanControlInput : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

private def jordanShift : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

private theorem exp_scalar_identity (a : ℝ) :
    exp (a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = Real.exp a • 1 := by
  simpa only [Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ] using
    (algebraMap_exp_comm (𝔸 := Matrix (Fin 2) (Fin 2) ℝ) a).symm

private theorem exp_jordanShift (t : ℝ) : exp (t • jordanShift) = 1 + t • jordanShift := by
  have hsquare : (t • jordanShift) ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, jordanShift, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [exp_eq_tsum_rat]
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro k hk
    have hle : 2 ≤ k := Nat.le_of_not_lt (fun hlt => hk (Finset.mem_range.mpr hlt))
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hle
    simp [pow_add, hsquare]

/-- The Jordan transition is the scalar exponential times the identity plus the nilpotent term.
Math Workspace anchor: h-45cbb5006d673d7c -/
theorem jordan_transition (t : ℝ) :
    exp (t • jordanControlGenerator) = Real.exp (-2 * t) • !![1, t; 0, 1] := by
  have hdecomp : t • jordanControlGenerator =
      (-2 * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • jordanShift := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [jordanControlGenerator, jordanShift, Matrix.one_apply, mul_comm]
  have hcomm : Commute ((-2 * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (t • jordanShift) :=
    (Commute.one_left _).smul_left _
  rw [hdecomp, Matrix.exp_add_of_commute _ _ hcomm, exp_scalar_identity, exp_jordanShift,
    smul_mul_assoc, one_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jordanShift, Matrix.one_apply]

/-- At residual time t, the effect of the unit input is the exponential times (t, 1).
Math Workspace anchor: h-45cbb5006d673d7c -/
theorem jordan_unit_input_response (t : ℝ) :
    exp (t • jordanControlGenerator) *ᵥ (jordanControlInput *ᵥ ![1]) =
      ![t * Real.exp (-2 * t), Real.exp (-2 * t)] := by
  rw [jordan_transition]
  ext i
  fin_cases i <;>
    norm_num [jordanControlInput, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_one, mul_comm]

private theorem decay_hasDerivAt (s : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (-2 * Real.exp (-2 * s)) s := by
  convert (Real.hasDerivAt_exp (-2 * s)).comp s
    ((hasDerivAt_const s (-2 : ℝ)).mul (hasDerivAt_id s)) using 1
  ring

/-- The interval integral of the decaying exponential used in the Jordan response.
Math Workspace anchor: h-45cbb5006d673d7c -/
theorem integral_exp_neg_two_mul (t : ℝ) :
    (∫ s in 0..t, Real.exp (-2 * s)) = (1 - Real.exp (-2 * t)) / 2 := by
  let F := fun s : ℝ => (1 - Real.exp (-2 * s)) / 2
  have hderiv (s : ℝ) : HasDerivAt F (Real.exp (-2 * s)) s := by
    convert ((hasDerivAt_const s (1 : ℝ)).sub (decay_hasDerivAt s)).div_const 2 using 1
    ring
  have hcont : Continuous (fun s : ℝ => Real.exp (-2 * s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    (hcont.intervalIntegrable _ _)]
  simp [F]

private theorem integral_time_mul_decay (t : ℝ) :
    (∫ s in 0..t, s * Real.exp (-2 * s)) = (1 - (1 + 2 * t) * Real.exp (-2 * t)) / 4 := by
  let F := fun s : ℝ => (1 - (1 + 2 * s) * Real.exp (-2 * s)) / 4
  have hderiv (s : ℝ) : HasDerivAt F (s * Real.exp (-2 * s)) s := by
    have hlin : HasDerivAt (fun q : ℝ => 1 + 2 * q) 2 s := by
      convert (hasDerivAt_const s (1 : ℝ)).add
        ((hasDerivAt_const s (2 : ℝ)).mul (hasDerivAt_id s)) using 1
      norm_num
    convert ((hasDerivAt_const s (1 : ℝ)).sub (hlin.mul (decay_hasDerivAt s))).div_const 4 using 1
    ring
  have hcont : Continuous (fun s : ℝ => s * Real.exp (-2 * s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    (hcont.intervalIntegrable _ _)]
  simp [F]

/-- The variation-of-constants integral for zero initial state and constant unit input.
Math Workspace anchor: h-45cbb5006d673d7c -/
def jordanConstantInputState (t : ℝ) : Fin 2 → ℝ :=
  fun i => ∫ s in 0..t, (exp ((t - s) • jordanControlGenerator) *ᵥ (jordanControlInput *ᵥ ![1])) i

/-- The two coordinates of the constant-input state in the Jordan example.
Math Workspace anchor: h-45cbb5006d673d7c -/
theorem jordan_constant_input_coordinates (t : ℝ) :
    jordanConstantInputState t =
      ![(1 - (1 + 2 * t) * Real.exp (-2 * t)) / 4, (1 - Real.exp (-2 * t)) / 2] := by
  ext i
  fin_cases i
  · simp only [jordanConstantInputState, jordan_unit_input_response]
    change (∫ s in 0..t, (t - s) * Real.exp (-2 * (t - s))) =
      (1 - (1 + 2 * t) * Real.exp (-2 * t)) / 4
    rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => s * Real.exp (-2 * s)) t,
      sub_self, sub_zero, integral_time_mul_decay]
  · simp only [jordanConstantInputState, jordan_unit_input_response]
    change (∫ s in 0..t, Real.exp (-2 * (t - s))) = (1 - Real.exp (-2 * t)) / 2
    rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => Real.exp (-2 * s)) t,
      sub_self, sub_zero, integral_exp_neg_two_mul]

end

end MathLibrary.MathematicalControl
