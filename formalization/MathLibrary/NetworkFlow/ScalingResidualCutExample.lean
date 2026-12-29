import MathLibrary.NetworkFlow.ScalingResidualCut
import MathLibrary.NetworkFlow.IndexedPathAugmentation
import MathLibrary.NetworkFlow.MaxFlowMinCut
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # The incoming-arc residual cut in Exercise 7.5 -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.ScalingResidualCutExample

open Network IndexedPathAugmentation

/-- Arc order: source to middle vertex, middle vertex to sink, sink to source.

Math Workspace anchor: h-96e81b1aab8c4eb2 -/
def graph : IndexedNetwork 3 3 := ⟨#v[0, 1, 2], #v[1, 2, 0]⟩

/-- Math Workspace anchor: h-96e81b1aab8c4eb2 -/
def capacities : Vector ℤ 3 := #v[8, 9, 4]
/-- Math Workspace anchor: h-96e81b1aab8c4eb2 -/
def before : Vector ℤ 3 := #v[5, 5, 2]
/-- Math Workspace anchor: h-96e81b1aab8c4eb2 -/
def afterReverse : Vector ℤ 3 := (updateFlow before 2 [.inr 2]).1
/-- Math Workspace anchor: h-96e81b1aab8c4eb2 -/
def afterForward : Vector ℤ 3 := (updateFlow afterReverse 3 [.inl 1, .inl 0]).1

/-- Math Workspace anchor: h-96e81b1aab8c4eb2 -/
abbrev val (x : Vector ℤ 3) : Fin 3 → ℝ := fun e => x.get e

/-- Math Workspace anchor: h-96e81b1aab8c4eb2 -/
theorem example_updates : afterReverse.toArray = #[5, 5, 0] ∧ afterForward.toArray = #[8, 8, 0] := by
  decide

private theorem feasible_from_middle (x : Vector ℤ 3)
    (bounds : ∀ e, 0 ≤ val x e ∧ val x e ≤ val capacities e)
    (middle : graph.network.divergence (val x) 1 = 0) :
    graph.network.FeasibleFlow 0 2 (val capacities) (val x) := by
  refine ⟨bounds, ?_⟩
  intro v hs ht
  fin_cases v
  · exact (hs rfl).elim
  · exact middle
  · exact (ht rfl).elim

/-- Math Workspace anchor: h-96e81b1aab8c4eb2 -/
theorem example_feasible :
    graph.network.FeasibleFlow 0 2 (val capacities) (val before) ∧
    graph.network.FeasibleFlow 0 2 (val capacities) (val afterReverse) ∧
    graph.network.FeasibleFlow 0 2 (val capacities) (val afterForward) := by
  refine ⟨feasible_from_middle _ ?_ ?_, feasible_from_middle _ ?_ ?_, feasible_from_middle _ ?_ ?_⟩
  case refine_1 | refine_3 | refine_5 =>
    intro e
    fin_cases e <;>
      norm_num [val, capacities, before, afterReverse, afterForward, updateFlow, Vector.get]
  all_goals
    simp only [divergence, outflow, inflow, Fin.sum_univ_three]
    norm_num [graph, val, IndexedNetwork.network, Fin.ext_iff, capacities, before, afterReverse,
      afterForward, updateFlow, Vector.get]

/-- Math Workspace anchor: h-96e81b1aab8c4eb2 -/
theorem example_values :
    graph.network.flow_value 0 (val before) = 3 ∧
    graph.network.flow_value 0 (val afterForward) = 8 := by
  simp only [flow_value, divergence, outflow, inflow, Fin.sum_univ_three]
  norm_num [graph, val, IndexedNetwork.network, Fin.ext_iff, before, afterReverse, afterForward,
    updateFlow, Vector.get]

/-- Math Workspace anchor: h-96e81b1aab8c4eb2 -/
theorem example_cut :
    graph.network.cut_capacity (val capacities) {0, 1} = 9 ∧
      graph.network.cost_residual_network.cut_capacity
        (cost_residual_capacity (fun _ => 0) (val capacities) (val before)) {0, 1} = 6 := by
  have crossing : graph.network.leaving {0, 1} = {1} := by decide
  have cap : graph.network.cut_capacity (val capacities) {0, 1} = 9 := by
    rw [cut_capacity, crossing, Finset.sum_singleton]
    norm_num [val, capacities, Vector.get]
  refine ⟨cap, ?_⟩
  rw [graph.network.residual_cut_identity example_feasible.1 (by decide) (by decide), cap, example_values.1]
  norm_num

private theorem no_source_threshold_step (v : Fin 3) :
    ¬ graph.network.ThresholdStep (val capacities) (val before) 4 0 v := by
  rintro ⟨label, tail, _, enough⟩
  cases label with
  | inl e =>
      fin_cases e <;>
        norm_num [graph, IndexedNetwork.network, cost_residual_network, cost_residual_capacity,
          val, before, capacities, Vector.get, Fin.ext_iff] at *
  | inr e =>
      fin_cases e <;>
        norm_num [graph, IndexedNetwork.network, cost_residual_network, cost_residual_capacity,
          val, before, capacities, Vector.get, Fin.ext_iff] at *

/-- Math Workspace anchor: h-96e81b1aab8c4eb2 -/
theorem example_reachable_threshold_four :
    graph.network.threshold_source_set (val capacities) (val before) 4 0 = {0} := by
  apply Finset.ext
  intro v
  rw [graph.network.mem_threshold_source_set, Finset.mem_singleton]
  constructor
  · intro walk
    induction walk with
    | refl => rfl
    | tail _ step ih =>
        subst ih
        exact (no_source_threshold_step _ step).elim
  · rintro rfl
    exact .refl

/-- Math Workspace anchor: h-96e81b1aab8c4eb2 -/
theorem example_final_optimal :
    graph.network.IsMaximumFlow 0 2 (val capacities) (val afterForward) ∧
      graph.network.flow_value 0 (val afterForward) - graph.network.flow_value 0 (val before) = 5 := by
  have crossing : graph.network.leaving {0} = {0} := by decide
  have total : graph.network.cut_capacity (val capacities) {0} = 8 := by
    rw [cut_capacity, crossing, Finset.sum_singleton]
    norm_num [val, capacities, Vector.get]
  refine ⟨⟨example_feasible.2.2, fun g feasible => ?_⟩, ?_⟩
  · rw [example_values.2, ← total]
    exact graph.network.flow_value_le_cut_capacity feasible (by decide) (by decide)
  · rw [example_values.1, example_values.2]
    norm_num

end MathLibrary.NetworkFlow.ScalingResidualCutExample
