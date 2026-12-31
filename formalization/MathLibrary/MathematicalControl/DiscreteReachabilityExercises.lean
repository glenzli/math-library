import MathLibrary.MathematicalControl.DiscreteReachability
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.MathematicalControl

open Matrix

noncomputable section

private theorem scalar_step (x u : Fin 1 → ℝ) :
    discreteStep !![-2] !![3] x u 0 = -2 * x 0 + 3 * u 0 := by
  simp [discreteStep, dotProduct]

/-- The third state in the scalar recurrence with factors -2 and 3 and initial state 1.
Math Workspace anchor: h-d7e7d9199e2c32b0 -/
theorem scalar_third_state (u : Fin 3 → ℝ) :
    stateAt !![-2] !![3] ![1] 3 (fun j _ => u j) 0 =
      -8 + 12 * u 0 - 6 * u 1 + 3 * u 2 := by
  change discreteStep !![-2] !![3]
    (discreteStep !![-2] !![3] (discreteStep !![-2] !![3] ![1] (fun _ => u 0)) (fun _ => u 1))
    (fun _ => u 2) 0 = _
  simp only [scalar_step, Matrix.cons_val_zero]
  ring

/-- The input sequence (2, -1, 0) and its reversal give endpoints 22 and 4.
Math Workspace anchor: h-d7e7d9199e2c32b0 -/
theorem scalar_third_state_two_orders :
    stateAt !![-2] !![3] ![1] 3 (fun j _ => ![2, -1, 0] j) 0 = 22 ∧
    stateAt !![-2] !![3] ![1] 3 (fun j _ => ![0, -1, 2] j) 0 = 4 := by
  constructor
  · rw [scalar_third_state]
    change -8 + 12 * 2 - 6 * (-1) + 3 * 0 = (22 : ℝ)
    norm_num
  · rw [scalar_third_state]
    change -8 + 12 * 0 - 6 * (-1) + 3 * 2 = (4 : ℝ)
    norm_num

/-- The state matrix in the exercise with two input coordinates and a rank-one input matrix.
Math Workspace anchor: h-0be5027f38d3b0b3 -/
def twoInputStateMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]

/-- Both input columns point along the first state coordinate.
Math Workspace anchor: h-0be5027f38d3b0b3 -/
def twoInputMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 0]

private theorem twoInput_step (x u : Fin 2 → ℝ) :
    discreteStep twoInputStateMatrix twoInputMatrix x u =
      ![x 0 + (u 0 + 2 * u 1), x 0 + x 1] := by
  ext i
  fin_cases i <;>
    norm_num [discreteStep, twoInputStateMatrix, twoInputMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

/-- The two blocks of the two-step reachability matrix, in reverse time order.
Math Workspace anchor: h-0be5027f38d3b0b3 -/
theorem twoInput_reachability_blocks :
    (∀ i k, reachabilityMatrix twoInputStateMatrix twoInputMatrix 2 i (0, k) = twoInputMatrix i k) ∧
    (∀ i k, reachabilityMatrix twoInputStateMatrix twoInputMatrix 2 i (1, k) = !![1, 2; 1, 2] i k) := by
  constructor
  · intro i k
    simp [reachabilityMatrix]
  · intro i k
    fin_cases i <;> fin_cases k <;>
      norm_num [reachabilityMatrix, twoInputStateMatrix, twoInputMatrix, Matrix.mul_apply,
        Fin.sum_univ_two]

/-- With two inputs at a single time, the one-step endpoints form the first coordinate axis.
Math Workspace anchor: h-0be5027f38d3b0b3 -/
theorem twoInput_reachable_one :
    reachable twoInputStateMatrix twoInputMatrix 0 1 = Set.range (fun s : ℝ => ![s, 0]) := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u 0 0 + 2 * u 0 1, ?_⟩
    change _ = discreteStep twoInputStateMatrix twoInputMatrix 0 (u 0)
    rw [twoInput_step]
    simp
  · rintro ⟨s, rfl⟩
    refine ⟨fun _ => ![s, 0], ?_⟩
    change discreteStep twoInputStateMatrix twoInputMatrix 0 ![s, 0] = _
    rw [twoInput_step]
    simp

/-- The two-step endpoint formula in chronological coordinates for the two-input system.
Math Workspace anchor: h-0be5027f38d3b0b3 -/
theorem twoInput_two_step_endpoint (u : Fin 2 → Fin 2 → ℝ) :
    stateAt twoInputStateMatrix twoInputMatrix 0 2 u =
      ![(u 0 0 + 2 * u 0 1) + (u 1 0 + 2 * u 1 1), u 0 0 + 2 * u 0 1] := by
  change discreteStep twoInputStateMatrix twoInputMatrix
    (discreteStep twoInputStateMatrix twoInputMatrix 0 (u 0)) (u 1) = _
  rw [twoInput_step, twoInput_step]
  simp

/-- Two steps reach every state in the two-input exercise.
Math Workspace anchor: h-0be5027f38d3b0b3 -/
theorem twoInput_reachable_two :
    reachable twoInputStateMatrix twoInputMatrix 0 2 = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro y
  let u : Fin 2 → Fin 2 → ℝ := ![![y 1, 0], ![y 0 - y 1, 0]]
  refine ⟨u, ?_⟩
  rw [twoInput_two_step_endpoint]
  ext i
  fin_cases i <;> simp [u, add_comm]

/-- The two-step reachability matrix has full state rank.
Math Workspace anchor: h-0be5027f38d3b0b3 -/
theorem twoInput_reachability_rank :
    (reachabilityMatrix twoInputStateMatrix twoInputMatrix 2).rank = 2 :=
  (reachable_eq_univ_iff_rank twoInputStateMatrix twoInputMatrix 0 2).mp twoInput_reachable_two

/-- These are all chronological input pairs reaching the target (1, 3) in two steps.
Math Workspace anchor: h-0be5027f38d3b0b3 -/
theorem twoInput_target_iff (u : Fin 2 → Fin 2 → ℝ) :
    stateAt twoInputStateMatrix twoInputMatrix 0 2 u = ![1, 3] ↔
      ∃ s t : ℝ, u 0 = ![3 - 2 * s, s] ∧ u 1 = ![-2 - 2 * t, t] := by
  rw [twoInput_two_step_endpoint]
  constructor
  · intro h
    have hfirst : (u 0 0 + 2 * u 0 1) + (u 1 0 + 2 * u 1 1) = 1 := by
      simpa using congrFun h (0 : Fin 2)
    have hsecond : u 0 0 + 2 * u 0 1 = 3 := by
      simpa using congrFun h (1 : Fin 2)
    refine ⟨u 0 1, u 1 1, ?_, ?_⟩
    · ext i
      fin_cases i
      · simpa using (show u 0 0 = 3 - 2 * u 0 1 by linarith)
      · simp
    · ext i
      fin_cases i
      · simpa using (show u 1 0 = -2 - 2 * u 1 1 by linarith)
      · simp
  · rintro ⟨s, t, h₀, h₁⟩
    rw [h₀, h₁]
    ext i
    fin_cases i <;> norm_num

/-- The upper-triangular state matrix in the two-step minimum-time exercise.
Math Workspace anchor: h-67c618606d26e0d3 -/
def upperTriangularStateMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]

/-- The scalar input affects the second state coordinate.
Math Workspace anchor: h-67c618606d26e0d3 -/
def secondCoordinateInput : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

private theorem upperTriangular_step (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    discreteStep upperTriangularStateMatrix secondCoordinateInput x u =
      ![x 0 + x 1, x 1 + u 0] := by
  ext i
  fin_cases i <;>
    norm_num [discreteStep, upperTriangularStateMatrix, secondCoordinateInput, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.sum_univ_one]

/-- From (1, 2), zero steps give the singleton and one step gives the line of first coordinate 3.
Math Workspace anchor: h-67c618606d26e0d3 -/
theorem upperTriangular_reachable_zero_and_one :
    reachable upperTriangularStateMatrix secondCoordinateInput ![1, 2] 0 = {![1, 2]} ∧
    reachable upperTriangularStateMatrix secondCoordinateInput ![1, 2] 1 =
      Set.range (fun s : ℝ => ![3, s]) := by
  refine ⟨reachable_zero_steps upperTriangularStateMatrix secondCoordinateInput ![1, 2], ?_⟩
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨2 + u 0 0, ?_⟩
    change _ = discreteStep upperTriangularStateMatrix secondCoordinateInput ![1, 2] (u 0)
    rw [upperTriangular_step]
    norm_num
  · rintro ⟨s, rfl⟩
    refine ⟨fun _ => ![s - 2], ?_⟩
    change discreteStep upperTriangularStateMatrix secondCoordinateInput ![1, 2] ![s - 2] = _
    rw [upperTriangular_step]
    norm_num [add_comm]

/-- The target (1, 0) first occurs after two updates, using the inputs -4 and 2.
Math Workspace anchor: h-67c618606d26e0d3 -/
theorem upperTriangular_target_min_steps :
    ![1, 0] ∉ reachable upperTriangularStateMatrix secondCoordinateInput ![1, 2] 0 ∧
    ![1, 0] ∉ reachable upperTriangularStateMatrix secondCoordinateInput ![1, 2] 1 ∧
    stateAt upperTriangularStateMatrix secondCoordinateInput ![1, 2] 1 (fun _ => ![-4]) =
      ![3, -2] ∧
    stateAt upperTriangularStateMatrix secondCoordinateInput ![1, 2] 2 ![![-4], ![2]] = ![1, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [upperTriangular_reachable_zero_and_one.1]
    intro h
    have h1 := congrFun (Set.mem_singleton_iff.mp h) (1 : Fin 2)
    norm_num at h1
  · rw [upperTriangular_reachable_zero_and_one.2]
    rintro ⟨s, h⟩
    have h0 := congrFun h (0 : Fin 2)
    norm_num at h0
  · change discreteStep upperTriangularStateMatrix secondCoordinateInput ![1, 2] ![-4] = _
    rw [upperTriangular_step]
    norm_num
  · change discreteStep upperTriangularStateMatrix secondCoordinateInput
      (discreteStep upperTriangularStateMatrix secondCoordinateInput ![1, 2] ![-4]) ![2] = _
    rw [upperTriangular_step, upperTriangular_step]
    norm_num

end

end MathLibrary.MathematicalControl
