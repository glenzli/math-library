import MathLibrary.MathematicalControl.FiniteObservability
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.MathematicalControl

open Matrix

noncomputable section

private theorem not_observable_of_nonzero_kernel {n p m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin p) (Fin n) ℝ} {z : Fin n → ℝ}
    (hz : z ∈ observationKernel A C m) (hne : z ≠ 0) : ¬ observableWithin A C m := by
  intro h
  rw [(observableWithin_iff_kernel_bot A C m).mp h, Submodule.mem_bot] at hz
  exact hne hz

/-- The state update exchanges the two state coordinates.
Math Workspace anchor: h-77567356aa32108e -/
def swapStateMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- The output is the first coordinate plus alpha times the second.
Math Workspace anchor: h-77567356aa32108e -/
def swapOutput (α : ℝ) : Matrix (Fin 1) (Fin 2) ℝ := !![1, α]

/-- The two observation rows are (1, alpha) and (alpha, 1).
Math Workspace anchor: h-77567356aa32108e -/
theorem swap_observationMatrix_two (α : ℝ) (i j : Fin 2) :
    observationMatrix swapStateMatrix (swapOutput α) 2 (i, 0) j = !![1, α; α, 1] i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [observationMatrix, swapStateMatrix, swapOutput, Matrix.mul_apply, Fin.sum_univ_two]

/-- The first and second readings in the coordinate-swap system.
Math Workspace anchor: h-77567356aa32108e -/
theorem swap_readings (α : ℝ) (x : Fin 2 → ℝ) :
    outputAt swapStateMatrix (swapOutput α) x 0 = ![x 0 + α * x 1] ∧
    outputAt swapStateMatrix (swapOutput α) x 1 = ![α * x 0 + x 1] := by
  constructor
  all_goals
    rw [outputAt_eq_power, Matrix.mulVec_mulVec]
    ext i
    fin_cases i
    norm_num [swapStateMatrix, swapOutput, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]

/-- The output sequence of the swap system repeats after two updates.
Math Workspace anchor: h-77567356aa32108e -/
theorem swap_output_period_two (α : ℝ) (x : Fin 2 → ℝ) (k : ℕ) :
    outputAt swapStateMatrix (swapOutput α) x (k + 2) =
      outputAt swapStateMatrix (swapOutput α) x k := by
  have hsq : swapStateMatrix ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, swapStateMatrix, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  simp [outputAt_eq_power, pow_add, hsq]

/-- Zero or one reading fails for every value of alpha.
Math Workspace anchor: h-77567356aa32108e -/
theorem swap_not_observable_lt_two (α : ℝ) {m : ℕ} (hm : m < 2) :
    ¬ observableWithin swapStateMatrix (swapOutput α) m := by
  have hz : ![-α, 1] ∈ observationKernel swapStateMatrix (swapOutput α) 1 := by
    rw [mem_observationKernel_iff]
    intro k
    fin_cases k
    rw [(swap_readings α ![-α, 1]).1]
    ext i
    fin_cases i
    norm_num
  have hm' : m ≤ 1 := by omega
  apply not_observable_of_nonzero_kernel (observationKernel_antitone _ _ hm' hz)
  intro heq
  have h := congrFun heq (1 : Fin 2)
  norm_num at h

/-- At alpha equal to either one or minus one, the source pair has identical outputs forever.
Math Workspace anchor: h-77567356aa32108e -/
theorem swap_singular_indistinguishable (α : ℝ) (hα : α = 1 ∨ α = -1) :
    (![1, 0] : Fin 2 → ℝ) ≠ ![1 - α, 1] ∧
      ∀ k, outputAt swapStateMatrix (swapOutput α) ![1, 0] k =
        outputAt swapStateMatrix (swapOutput α) ![1 - α, 1] k := by
  refine ⟨?_, (outputs_eq_all_iff_sub_mem_kernel _ _ _ _).mpr ?_⟩
  · intro heq
    have h := congrFun heq (1 : Fin 2)
    norm_num at h
  · have hdiff : (![1, 0] : Fin 2 → ℝ) - ![1 - α, 1] = ![α, -1] := by
      ext i
      fin_cases i <;> norm_num
    rw [hdiff, mem_observationKernel_iff]
    intro k
    fin_cases k
    · rw [(swap_readings α ![α, -1]).1]
      ext i
      fin_cases i
      norm_num
    · rw [(swap_readings α ![α, -1]).2]
      ext i
      fin_cases i
      rcases hα with rfl | rfl <;> norm_num

private theorem swap_singular_not_observable (α : ℝ) (hα : α = 1 ∨ α = -1) :
    ¬ observable swapStateMatrix (swapOutput α) := by
  rintro ⟨m, h⟩
  obtain ⟨hne, hall⟩ := swap_singular_indistinguishable α hα
  apply hne
  apply h
  funext row
  exact congrFun (hall row.1) row.2

/-- At two readings, precisely alpha equal to one or minus one obstructs observability.
Math Workspace anchor: h-77567356aa32108e -/
theorem swap_observable_two_iff (α : ℝ) :
    observableWithin swapStateMatrix (swapOutput α) 2 ↔ α ≠ 1 ∧ α ≠ -1 := by
  constructor
  · intro h
    exact ⟨fun h₁ => swap_singular_not_observable α (.inl h₁) ⟨2, h⟩,
      fun h₁ => swap_singular_not_observable α (.inr h₁) ⟨2, h⟩⟩
  · rintro ⟨hp, hn⟩
    rw [observableWithin_iff_kernel_bot]
    refine le_antisymm ?_ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    have h := (mem_observationKernel_iff _ _ _ _).mp hx
    have h₀ := h 0
    have h₁ := h 1
    change outputAt _ _ x 0 = 0 at h₀
    change outputAt _ _ x 1 = 0 at h₁
    rw [(swap_readings α x).1] at h₀
    rw [(swap_readings α x).2] at h₁
    have hfirst : x 0 + α * x 1 = 0 := congrFun h₀ 0
    have hsecond : α * x 0 + x 1 = 0 := congrFun h₁ 0
    have ha : x 0 = -(α * x 1) := by linarith
    have hprod : (1 - α ^ 2) * x 1 = 0 := by
      calc
        (1 - α ^ 2) * x 1 = α * (-(α * x 1)) + x 1 := by ring
        _ = 0 := by rwa [← ha]
    have hcoef : 1 - α ^ 2 ≠ 0 := by
      intro hzero
      have hfac : (α - 1) * (α + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with hplus | hminus
      · exact hp (by linarith)
      · exact hn (by linarith)
    have hb : x 1 = 0 := (mul_eq_zero.mp hprod).resolve_left hcoef
    ext i
    fin_cases i
    · simp [ha, hb]
    · exact hb

/-- The swap system is observable exactly for alpha distinct from both exceptional values.
Math Workspace anchor: h-77567356aa32108e -/
theorem swap_observable_iff (α : ℝ) :
    observable swapStateMatrix (swapOutput α) ↔ α ≠ 1 ∧ α ≠ -1 := by
  rw [observable_iff_kernel_at_dimension, ← observableWithin_iff_kernel_bot]
  exact swap_observable_two_iff α

/-- The state update rotates the three coordinates, exposing the next coordinate at each step.
Math Workspace anchor: h-4afc8a73bf7057c0 -/
def cycleStateMatrix : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

/-- The two output components read the same coordinate with factors one and two.
Math Workspace anchor: h-4afc8a73bf7057c0 -/
def repeatedCoordinateOutput : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 2, 0, 0]

/-- The first three readings reveal the three coordinates, with the second component redundant.
Math Workspace anchor: h-4afc8a73bf7057c0 -/
theorem cycle_readings (x : Fin 3 → ℝ) :
    outputAt cycleStateMatrix repeatedCoordinateOutput x 0 = ![x 0, 2 * x 0] ∧
    outputAt cycleStateMatrix repeatedCoordinateOutput x 1 = ![x 1, 2 * x 1] ∧
    outputAt cycleStateMatrix repeatedCoordinateOutput x 2 = ![x 2, 2 * x 2] := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [outputAt_eq_power, Matrix.mulVec_mulVec]
    ext i
    fin_cases i <;>
      norm_num [cycleStateMatrix, repeatedCoordinateOutput, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ, pow_two]

private theorem repeated_coordinate_eq_zero (r : ℝ) : ![r, 2 * r] = 0 ↔ r = 0 := by
  constructor
  · intro h
    exact congrFun h 0
  · intro h
    rw [h]
    ext i
    fin_cases i <;> norm_num

/-- The one-reading kernel consists exactly of states (0, b, c).
Math Workspace anchor: h-4afc8a73bf7057c0 -/
theorem cycle_kernel_one (x : Fin 3 → ℝ) :
    x ∈ observationKernel cycleStateMatrix repeatedCoordinateOutput 1 ↔ x 0 = 0 := by
  rw [mem_observationKernel_iff]
  constructor
  · intro h
    have hz := h 0
    change outputAt _ _ x 0 = 0 at hz
    rw [(cycle_readings x).1] at hz
    exact (repeated_coordinate_eq_zero (x 0)).mp hz
  · intro h k
    fin_cases k
    rw [(cycle_readings x).1, repeated_coordinate_eq_zero]
    exact h

/-- The two-reading kernel consists exactly of states (0, 0, c).
Math Workspace anchor: h-4afc8a73bf7057c0 -/
theorem cycle_kernel_two (x : Fin 3 → ℝ) :
    x ∈ observationKernel cycleStateMatrix repeatedCoordinateOutput 2 ↔ x 0 = 0 ∧ x 1 = 0 := by
  rw [mem_observationKernel_iff]
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    change outputAt _ _ x 0 = 0 at h₀
    change outputAt _ _ x 1 = 0 at h₁
    rw [(cycle_readings x).1] at h₀
    rw [(cycle_readings x).2.1] at h₁
    exact ⟨(repeated_coordinate_eq_zero _).mp h₀, (repeated_coordinate_eq_zero _).mp h₁⟩
  · rintro ⟨h₀, h₁⟩ k
    fin_cases k
    · rw [(cycle_readings x).1, repeated_coordinate_eq_zero]
      exact h₀
    · rw [(cycle_readings x).2.1, repeated_coordinate_eq_zero]
      exact h₁

/-- The observation kernel after three readings is the zero subspace.
Math Workspace anchor: h-4afc8a73bf7057c0 -/
theorem cycle_kernel_three : observationKernel cycleStateMatrix repeatedCoordinateOutput 3 = ⊥ := by
  ext x
  rw [mem_observationKernel_iff, Submodule.mem_bot]
  constructor
  · intro h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    change outputAt _ _ x 0 = 0 at h₀
    change outputAt _ _ x 1 = 0 at h₁
    change outputAt _ _ x 2 = 0 at h₂
    rw [(cycle_readings x).1] at h₀
    rw [(cycle_readings x).2.1] at h₁
    rw [(cycle_readings x).2.2] at h₂
    ext i
    fin_cases i
    · exact (repeated_coordinate_eq_zero _).mp h₀
    · exact (repeated_coordinate_eq_zero _).mp h₁
    · exact (repeated_coordinate_eq_zero _).mp h₂
  · rintro rfl k
    simp [outputAt_eq_power]

/-- The rotating example needs exactly three readings to identify every initial state.
Math Workspace anchor: h-4afc8a73bf7057c0 -/
theorem cycle_minimum_readings :
    observableWithin cycleStateMatrix repeatedCoordinateOutput 3 ∧
      ∀ m < 3, ¬ observableWithin cycleStateMatrix repeatedCoordinateOutput m := by
  refine ⟨(observableWithin_iff_kernel_bot _ _ _).mpr cycle_kernel_three, ?_⟩
  intro m hm
  have hz : ![0, 0, 1] ∈ observationKernel cycleStateMatrix repeatedCoordinateOutput 2 :=
    (cycle_kernel_two _).mpr (by simp)
  have hm' : m ≤ 2 := by omega
  apply not_observable_of_nonzero_kernel (observationKernel_antitone _ _ hm' hz)
  intro h
  have h₂ := congrFun h (2 : Fin 3)
  change (1 : ℝ) = 0 at h₂
  norm_num at h₂

end

end MathLibrary.MathematicalControl
