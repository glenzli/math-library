import MathLibrary.StochasticControl.MultichainDiscount
import MathLibrary.StochasticControl.MultichainExamples
import MathLibrary.StochasticControl.MultichainPeriodic

/-! Discounted values of the two fixed chains from Chapter 9. -/

open Filter
open scoped Topology

namespace MathLibrary.StochasticControl.AverageCost.MultichainExamples

noncomputable section

attribute [local simp] Matrix.cons_val_two Matrix.vecHead Matrix.vecTail

/-- Math Workspace anchor: h-40c08b5b4ff78363

The three original states have the stated exact discounted values. -/
theorem split_discounted_values {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β < 1) :
    discounted_cost splitKernel splitCost β =
      ![(5 / 3) / (1 - β) + (1 / 3) / (1 - β / 2), 3 / (1 - β), -1 / (1 - β)] := by
  let w : Fin 3 → ℝ :=
    ![(5 / 3) / (1 - β) + (1 / 3) / (1 - β / 2), 3 / (1 - β), -1 / (1 - β)]
  have hδ : 1 - β ≠ 0 := (sub_pos.mpr hβ₁).ne'
  have hh : 1 - β / 2 ≠ 0 := by linarith
  have ht : 2 - β ≠ 0 := by linarith
  symm
  apply eq_discounted_cost_of_equation splitKernel splitCost hβ hβ₁
  intro x
  change splitCost x + β * splitKernel.expect w x = w x
  fin_cases x
  · change splitCost 0 + β * transientRow.mean w = w 0
    norm_num [splitCost, Distribution.mean, transientRow, Fin.sum_univ_three, w]
    field_simp [hδ, hh, ht]
    ring
  · have he : splitKernel.expect w 1 = w 1 := Distribution.mean_dirac 1 w
    change splitCost 1 + β * splitKernel.expect w 1 = w 1
    rw [he]
    norm_num [splitCost, w]
    field_simp [hδ]
    ring
  · have he : splitKernel.expect w 2 = w 2 := Distribution.mean_dirac 2 w
    change splitCost 2 + β * splitKernel.expect w 2 = w 2
    rw [he]
    norm_num [splitCost, w]
    field_simp [hδ]
    ring

/-- Math Workspace anchor: h-40c08b5b4ff78363

After removing the gain pole the transient value tends to two thirds. -/
theorem split_discounted_constant_term :
    Tendsto (fun β : ℝ => discounted_cost splitKernel splitCost β 0 - (5 / 3) / (1 - β))
      (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 (splitBias 0)) := by
  have h : Tendsto (fun β : ℝ => (1 / 3) / (1 - β / 2)) (𝓝 1) (𝓝 ((1 / 3) / (1 - 1 / 2))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub (tendsto_id.div_const _)) (by norm_num)
  have h' := h.mono_left (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))
  have hlim : Tendsto (fun β : ℝ => (1 / 3) / (1 - β / 2)) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 (splitBias 0)) := by
    convert h' using 1
    norm_num [splitBias]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  rw [split_discounted_values hβ.1.le hβ.2]
  simp

/-- Math Workspace anchor: h-eef9b060718704e7

The alternating chain has the exact rational values at both states. -/
theorem alternating_discounted_values {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β < 1) :
    discounted_cost swap_kernel alternatingCost β =
      fun x => if x then (3 + β) / (1 - β ^ 2) else (1 + 3 * β) / (1 - β ^ 2) := by
  let w : Bool → ℝ := fun x => if x then (3 + β) / (1 - β ^ 2) else (1 + 3 * β) / (1 - β ^ 2)
  have hδ : 1 - β ^ 2 ≠ 0 := by
    have hprod : 0 < (1 - β) * (1 + β) := mul_pos (sub_pos.mpr hβ₁) (by linarith)
    nlinarith only [hprod]
  symm
  apply eq_discounted_cost_of_equation swap_kernel alternatingCost hβ hβ₁
  intro x
  have he : swap_kernel.expect w x = w (!x) := Distribution.mean_dirac _ _
  change alternatingCost x + β * swap_kernel.expect w x = w x
  rw [he]
  cases x <;> norm_num [alternatingCost, w] <;> field_simp [hδ] <;> ring

/-- Math Workspace anchor: h-eef9b060718704e7

Removing the mean term leaves the two stated rational biases. -/
theorem alternating_discounted_bias_formula {β : ℝ} (hβ : 0 ≤ β) (hβ₁ : β < 1) (x : Bool) :
    discounted_cost swap_kernel alternatingCost β x - 2 / (1 - β) =
      if x then 1 / (1 + β) else -1 / (1 + β) := by
  have hδ : 1 - β ≠ 0 := (sub_pos.mpr hβ₁).ne'
  have hplus : 1 + β ≠ 0 := by linarith
  rw [alternating_discounted_values hβ hβ₁, show 1 - β ^ 2 = (1 - β) * (1 + β) by ring]
  cases x <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> field_simp [hδ, hplus] <;> ring

/-- Math Workspace anchor: h-eef9b060718704e7

The two centered discounted values converge to their normalized biases. -/
theorem alternating_discounted_bias_limit (x : Bool) :
    Tendsto (fun β : ℝ => discounted_cost swap_kernel alternatingCost β x - 2 / (1 - β))
      (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 (alternatingBias x)) := by
  have he : Tendsto (fun β : ℝ => (if x then 1 else -1) / (1 + β)) (𝓝 1)
      (𝓝 ((if x then 1 else -1) / (1 + 1))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id) (by norm_num)
  have heq : ((if x then 1 else -1) / (1 + 1) : ℝ) = alternatingBias x := by
    cases x <;> norm_num [alternatingBias]
  rw [heq] at he
  refine (he.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  rw [alternating_discounted_bias_formula hβ.1.le hβ.2]
  cases x <;> simp

end

end MathLibrary.StochasticControl.AverageCost.MultichainExamples
