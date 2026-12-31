import MathLibrary.MathematicalControl.ScalarMemoryExactGain

/-!
# One alternating input attains the exact gain of the scalar memory system
-/

namespace MathLibrary.MathematicalControl

open Filter Finset
open scoped BigOperators Topology

noncomputable section

/-- The single alternating input from the paired solution.
Math Workspace anchor: h-061423d678ced29e. -/
def scalarMemoryAlternatingInput : BoundedSequence ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun k => (-1 : ℝ) ^ k) 1 (by
    intro k
    simp)

/-- The alternating input has unit supremum norm.
Math Workspace anchor: h-061423d678ced29e. -/
theorem scalar_memory_alternating_input_norm : ‖scalarMemoryAlternatingInput‖ = 1 := by
  apply le_antisymm
  · unfold scalarMemoryAlternatingInput
    exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _
  · simpa [scalarMemoryAlternatingInput] using scalarMemoryAlternatingInput.norm_coe_le_norm 0

/-- The actual output of the prescribed scalar system driven by the alternating input.
Math Workspace anchor: h-061423d678ced29e. -/
def scalarMemoryAlternatingOutput : BoundedSequence ℝ :=
  scalarMemoryMap (-1 / 2) (3 / 4) (by norm_num) scalarMemoryAlternatingInput

/-- The exact state formula in the paired solution also gives zero at the initial index.
Math Workspace anchor: h-061423d678ced29e. -/
theorem scalar_memory_alternating_formula (k : ℕ) :
    scalarMemoryAlternatingOutput k = (-1 : ℝ) ^ (k - 1) * (3 / 2) * (1 - (1 / 2 : ℝ) ^ k) := by
  rw [scalarMemoryAlternatingOutput, scalar_memory_map_apply, scalar_memory_state_convolution]
  calc
    _ = ∑ j ∈ range k, (((-1 : ℝ) ^ (k - 1)) * (3 / 4)) * (1 / 2 : ℝ) ^ j := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      have hn : j + (k - 1 - j) = k - 1 := by omega
      change (3 / 4 : ℝ) * (-1 / 2) ^ j * (-1 : ℝ) ^ (k - 1 - j) = _
      rw [show (-1 / 2 : ℝ) = -1 * (1 / 2) by norm_num, mul_pow]
      calc
        _ = (((-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - 1 - j)) * (3 / 4)) * (1 / 2 : ℝ) ^ j := by ring
        _ = _ := by rw [← pow_add, hn]
    _ = _ := by
      rw [← mul_sum, scalar_memory_geometric_sum _ (by norm_num)]
      ring

/-- The absolute output is the increasing geometric expression, including the zero initial state.
Math Workspace anchor: h-061423d678ced29e. -/
theorem scalar_memory_alternating_abs (k : ℕ) :
    |scalarMemoryAlternatingOutput k| = (3 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ k) := by
  have hnonneg : 0 ≤ 1 - (1 / 2 : ℝ) ^ k :=
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  rw [scalar_memory_alternating_formula, abs_mul, abs_mul, abs_pow, abs_of_nonneg hnonneg]
  norm_num

/-- Every individual sample is strictly below the output's supremum.
Math Workspace anchor: h-061423d678ced29e. -/
theorem scalar_memory_alternating_sample_lt (k : ℕ) : |scalarMemoryAlternatingOutput k| < 3 / 2 := by
  rw [scalar_memory_alternating_abs]
  have hpos : 0 < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) _
  linarith

/-- The exact gain parameter at the stated recurrence coefficients.
Math Workspace anchor: h-061423d678ced29e. -/
theorem scalar_memory_alternating_gain : scalarMemoryGain (-1 / 2) (3 / 4) = 3 / 2 := by
  norm_num [scalarMemoryGain]

/-- The alternating input attains the least gain in the supremum norm on the whole sequence.
Math Workspace anchor: h-061423d678ced29e. -/
theorem scalar_memory_alternating_output_norm :
    ‖scalarMemoryAlternatingOutput‖ = scalarMemoryGain (-1 / 2) (3 / 4) := by
  apply le_antisymm
  · have h := scalar_memory_map_norm_le (-1 / 2) (3 / 4) (by norm_num) scalarMemoryAlternatingInput
    simpa only [scalarMemoryAlternatingOutput, scalar_memory_alternating_input_norm, mul_one] using h
  · rw [scalar_memory_alternating_gain]
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)
    have hlim : Tendsto (fun k => |scalarMemoryAlternatingOutput k|) atTop (𝓝 (3 / 2 : ℝ)) := by
      simpa only [scalar_memory_alternating_abs, sub_zero, mul_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h).const_mul (3 / 2 : ℝ)
    exact le_of_tendsto' hlim fun k => by
      simpa only [Real.norm_eq_abs] using scalarMemoryAlternatingOutput.norm_coe_le_norm k

end

end MathLibrary.MathematicalControl
