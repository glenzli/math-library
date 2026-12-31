import MathLibrary.MathematicalControl.DiscreteReachability
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MathLibrary.MathematicalControl

open Matrix

noncomputable section

/-- The state matrix that shifts the first coordinate into the second coordinate.
Math Workspace anchor: h-0fbd231dc47da6c1 -/
def shiftStateMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- The shared input matrix places the scalar input in the first coordinate.
Math Workspace anchor: h-0fbd231dc47da6c1 -/
def firstCoordinateInput : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

private theorem shift_step (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    discreteStep shiftStateMatrix firstCoordinateInput x u = ![u 0, x 0] := by
  ext i
  fin_cases i <;>
    norm_num [discreteStep, shiftStateMatrix, firstCoordinateInput, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_one]

/-- With the sole within-block column suppressed, the two-step reachability matrix is the identity.
Math Workspace anchor: h-0fbd231dc47da6c1 -/
theorem shift_reachabilityMatrix_two (i j : Fin 2) :
    reachabilityMatrix shiftStateMatrix firstCoordinateInput 2 i (j, 0) =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [reachabilityMatrix, shiftStateMatrix, firstCoordinateInput, Matrix.mul_apply,
      Matrix.one_apply, Fin.sum_univ_two]

/-- The shift system has the first coordinate axis as its one-step endpoint set from zero.
Math Workspace anchor: h-0fbd231dc47da6c1 -/
theorem shift_reachable_one :
    reachable shiftStateMatrix firstCoordinateInput 0 1 = Set.range (fun s : ℝ => ![s, 0]) := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u 0 0, ?_⟩
    change _ = discreteStep shiftStateMatrix firstCoordinateInput 0 (u 0)
    rw [shift_step]
    rfl
  · rintro ⟨s, rfl⟩
    refine ⟨fun _ => ![s], ?_⟩
    change discreteStep shiftStateMatrix firstCoordinateInput 0 ![s] = _
    rw [shift_step]
    rfl

/-- From zero, the earlier input becomes the second coordinate and the later input the first.
Math Workspace anchor: h-0fbd231dc47da6c1 -/
theorem shift_two_step_endpoint (u : Fin 2 → Fin 1 → ℝ) :
    stateAt shiftStateMatrix firstCoordinateInput 0 2 u = ![u 1 0, u 0 0] := by
  change discreteStep shiftStateMatrix firstCoordinateInput
    (discreteStep shiftStateMatrix firstCoordinateInput 0 (u 0)) (u 1) = _
  rw [shift_step, shift_step]
  rfl

/-- To reach the arbitrary target (a, b), enter b and then a.
Math Workspace anchor: h-0fbd231dc47da6c1 -/
theorem shift_target_inputs (a b : ℝ) :
    stateAt shiftStateMatrix firstCoordinateInput 0 2 ![![b], ![a]] = ![a, b] := by
  rw [shift_two_step_endpoint]
  rfl

/-- All targets are reachable from zero in two steps of the shift system.
Math Workspace anchor: h-0fbd231dc47da6c1 -/
theorem shift_reachable_two : reachable shiftStateMatrix firstCoordinateInput 0 2 = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro y
  refine ⟨![![y 1], ![y 0]], ?_⟩
  rw [shift_target_inputs]
  ext i
  fin_cases i <;> rfl

/-- The state matrix preserves the first coordinate and doubles the second.
Math Workspace anchor: h-d257bb6dbcf3368c -/
def doublingStateMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]

private theorem doubling_step (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    discreteStep doublingStateMatrix firstCoordinateInput x u = ![x 0 + u 0, 2 * x 1] := by
  ext i
  fin_cases i <;>
    norm_num [discreteStep, doublingStateMatrix, firstCoordinateInput, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_one]

/-- At any nonnegative power, the input column is still the first coordinate vector.
Math Workspace anchor: h-d257bb6dbcf3368c -/
theorem doubling_power_mul_input (N : ℕ) :
    doublingStateMatrix ^ N * firstCoordinateInput = firstCoordinateInput := by
  have hAB : doublingStateMatrix * firstCoordinateInput = firstCoordinateInput := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [doublingStateMatrix, firstCoordinateInput, Matrix.mul_apply, Fin.sum_univ_two]
  induction N with
  | zero => simp
  | succ N ih => rw [pow_succ', Matrix.mul_assoc, ih, hAB]

private theorem doubling_second_coordinate (x : Fin 2 → ℝ) (N : ℕ) (u : Fin N → Fin 1 → ℝ) :
    stateAt doublingStateMatrix firstCoordinateInput x N u 1 = (2 : ℝ) ^ N * x 1 := by
  induction N with
  | zero => simp [stateAt]
  | succ N ih =>
    rw [stateAt, doubling_step]
    change 2 * stateAt doublingStateMatrix firstCoordinateInput x N (fun j => u j.castSucc) 1 = _
    rw [ih, pow_succ', mul_assoc]

/-- A positive horizon leaves the second endpoint coordinate fixed and the first freely choosable.
Math Workspace anchor: h-d257bb6dbcf3368c -/
theorem doubling_reachable_positive (x : Fin 2 → ℝ) (N : ℕ) :
    reachable doublingStateMatrix firstCoordinateInput x (N + 1) =
      Set.range (fun s : ℝ => ![s, (2 : ℝ) ^ (N + 1) * x 1]) := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    let z := stateAt doublingStateMatrix firstCoordinateInput x (N + 1) u
    refine ⟨z 0, ?_⟩
    change ![z 0, (2 : ℝ) ^ (N + 1) * x 1] = z
    ext i
    fin_cases i
    · rfl
    · exact (doubling_second_coordinate x (N + 1) u).symm
  · rintro ⟨s, rfl⟩
    let z := stateAt doublingStateMatrix firstCoordinateInput x N (fun _ => 0)
    let u : Fin (N + 1) → Fin 1 → ℝ := Fin.lastCases (fun _ => s - z 0) (fun _ => 0)
    refine ⟨u, ?_⟩
    ext i
    fin_cases i
    · simp [stateAt, u, z, doubling_step]
    · exact doubling_second_coordinate x (N + 1) u

/-- At every positive horizon, the endpoint set from zero is the first coordinate axis.
Math Workspace anchor: h-d257bb6dbcf3368c -/
theorem doubling_reachable_from_zero_positive (N : ℕ) :
    reachable doublingStateMatrix firstCoordinateInput 0 (N + 1) =
      Set.range (fun s : ℝ => ![s, 0]) := by
  simpa using doubling_reachable_positive 0 N

/-- From zero, zero prefix inputs followed by s reach (s, 0).
Math Workspace anchor: h-d257bb6dbcf3368c -/
theorem doubling_last_input (N : ℕ) (s : ℝ) :
    stateAt doublingStateMatrix firstCoordinateInput 0 (N + 1)
      (Fin.lastCases (fun _ => s) (fun _ => 0)) = ![s, 0] := by
  rw [stateAt]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
  have hz : stateAt doublingStateMatrix firstCoordinateInput 0 N (fun _ => 0) = 0 := by
    simp [stateAt_eq_power_add_sum]
  rw [hz, doubling_step]
  simp

/-- From zero, the target (0, 1) is unreachable at every horizon, including zero.
Math Workspace anchor: h-d257bb6dbcf3368c -/
theorem doubling_target_unreachable_from_zero (N : ℕ) :
    ![0, 1] ∉ reachable doublingStateMatrix firstCoordinateInput 0 N := by
  rintro ⟨u, hu⟩
  have h := congrFun hu (1 : Fin 2)
  simp [doubling_second_coordinate] at h

/-- The zero-input endpoint from (0, 1) has second coordinate 2 to the horizon power.
Math Workspace anchor: h-3f8afc91ccdbcb70 -/
theorem doubling_power_nonzero_initial (N : ℕ) :
    doublingStateMatrix ^ N *ᵥ ![0, 1] = ![0, (2 : ℝ) ^ N] := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    ext i
    fin_cases i <;>
      norm_num [doublingStateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, pow_succ, mul_comm]

/-- From (0, 1), the zero-step set is a singleton and the positive-step sets are horizontal lines.
Math Workspace anchor: h-3f8afc91ccdbcb70 -/
theorem doubling_reachable_nonzero_initial (N : ℕ) :
    reachable doublingStateMatrix firstCoordinateInput ![0, 1] 0 = {![0, 1]} ∧
    reachable doublingStateMatrix firstCoordinateInput ![0, 1] (N + 1) =
      Set.range (fun s : ℝ => ![s, (2 : ℝ) ^ (N + 1)]) := by
  refine ⟨reachable_zero_steps doublingStateMatrix firstCoordinateInput ![0, 1], ?_⟩
  simpa using doubling_reachable_positive ![0, 1] N

/-- The zero input reaches (0, 2) in one step. The two-step and zero-step exclusions are exact.
Math Workspace anchor: h-3f8afc91ccdbcb70 -/
theorem doubling_nonzero_exact_times :
    stateAt doublingStateMatrix firstCoordinateInput ![0, 1] 1 (fun _ => 0) = ![0, 2] ∧
    ![0, 2] ∉ reachable doublingStateMatrix firstCoordinateInput ![0, 1] 2 ∧
    ![1, 1] ∉ reachable doublingStateMatrix firstCoordinateInput ![0, 1] 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [stateAt_eq_power_add_sum, doubling_power_nonzero_initial]
    norm_num
  · rw [(doubling_reachable_nonzero_initial 1).2]
    rintro ⟨s, h⟩
    have h1 := congrFun h (1 : Fin 2)
    norm_num at h1
  · rw [(doubling_reachable_nonzero_initial 0).1]
    intro h
    have h0 := congrFun (Set.mem_singleton_iff.mp h) (0 : Fin 2)
    norm_num at h0

end

end MathLibrary.MathematicalControl
