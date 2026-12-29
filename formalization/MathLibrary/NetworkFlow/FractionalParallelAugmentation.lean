import MathLibrary.NetworkFlow.EdmondsKarpPathArithmetic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

open Quiver

namespace MathLibrary.NetworkFlow.FractionalParallelExample

/-- Vertices are s, a, t and the arcs are indexed in the order of exercise 5.1.

Math Workspace anchor: h-a43d4b68e80cabe9 -/
def graph : Network (Fin 3) (Fin 4) := ⟨![0, 0, 0, 1], ![2, 1, 1, 2]⟩

/-- The exact rational capacities, interpreted as real capacities.

Math Workspace anchor: h-a43d4b68e80cabe9 -/
noncomputable def capacities : Fin 4 → ℝ := ![1 / 6, 1 / 2, 1 / 3, 2 / 3]

/-- The flows after the first, second and third shortest augmentations.

Math Workspace anchor: h-a43d4b68e80cabe9 -/
noncomputable def firstFlow : Fin 4 → ℝ := ![1 / 6, 0, 0, 0]
/-- Math Workspace anchor: h-a43d4b68e80cabe9 -/
noncomputable def secondFlow : Fin 4 → ℝ := ![1 / 6, 1 / 2, 0, 1 / 2]
/-- Math Workspace anchor: h-a43d4b68e80cabe9 -/
noncomputable def finalFlow : Fin 4 → ℝ := ![1 / 6, 1 / 2, 1 / 6, 2 / 3]

private theorem initial_feasible : graph.FeasibleFlow 0 2 capacities 0 := by
  refine ⟨fun e => ?_, fun v _ _ => ?_⟩
  · fin_cases e <;> norm_num [capacities]
  · simp [Network.divergence, Network.outflow, Network.inflow]

/-- The first shortest path uses the direct original arc.

Math Workspace anchor: h-a43d4b68e80cabe9 -/
noncomputable def firstPath : graph.CapacityResidualPath capacities 0 0 2 := by
  letI := graph.cost_residual_quiver (fun _ => 0) capacities 0
  let a : graph.CapacityResidualArrow capacities 0 0 2 :=
    ⟨.inl 0, by norm_num [Network.cost_residual_capacity, capacities], rfl, rfl⟩
  exact Path.nil.cons a

/-- The second shortest path follows the first parallel original arc.

Math Workspace anchor: h-a43d4b68e80cabe9 -/
noncomputable def secondPath : graph.CapacityResidualPath capacities firstFlow 0 2 := by
  letI := graph.cost_residual_quiver (fun _ => 0) capacities firstFlow
  let a : graph.CapacityResidualArrow capacities firstFlow 0 1 :=
    ⟨.inl 1, by norm_num [Network.cost_residual_capacity, capacities, firstFlow], rfl, rfl⟩
  let b : graph.CapacityResidualArrow capacities firstFlow 1 2 :=
    ⟨.inl 3, by norm_num [Network.cost_residual_capacity, capacities, firstFlow,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail], rfl, rfl⟩
  exact (Path.nil.cons a).cons b

/-- The third shortest path follows the second parallel original arc.

Math Workspace anchor: h-a43d4b68e80cabe9 -/
noncomputable def thirdPath : graph.CapacityResidualPath capacities secondFlow 0 2 := by
  letI := graph.cost_residual_quiver (fun _ => 0) capacities secondFlow
  let a : graph.CapacityResidualArrow capacities secondFlow 0 1 :=
    ⟨.inl 2, by norm_num [Network.cost_residual_capacity, capacities, secondFlow,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail], rfl, rfl⟩
  let b : graph.CapacityResidualArrow capacities secondFlow 1 2 :=
    ⟨.inl 3, by norm_num [Network.cost_residual_capacity, capacities, secondFlow,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail], rfl, rfl⟩
  exact (Path.nil.cons a).cons b

private theorem no_direct_arrow_of_full {f : Fin 4 → ℝ} (hf : f 0 = 1 / 6) :
    ¬ Nonempty (graph.CapacityResidualArrow capacities f 0 2) := by
  rintro ⟨⟨label, residual, fromSource, intoSink⟩⟩
  cases label with
  | inl e =>
    fin_cases e
    · change 0 < (1 / 6 : ℝ) - f 0 at residual
      rw [hf, sub_self] at residual
      exact (lt_irrefl 0) residual
    · exact (show (1 : Fin 3) ≠ 2 by decide) intoSink
    · exact (show (1 : Fin 3) ≠ 2 by decide) intoSink
    · exact (show (1 : Fin 3) ≠ 0 by decide) fromSource
  | inr e =>
    fin_cases e
    · exact (show (2 : Fin 3) ≠ 0 by decide) fromSource
    · exact (show (1 : Fin 3) ≠ 0 by decide) fromSource
    · exact (show (1 : Fin 3) ≠ 0 by decide) fromSource
    · exact (show (2 : Fin 3) ≠ 0 by decide) fromSource

private theorem length_ge_two_of_no_direct {f : Fin 4 → ℝ}
    (h : ¬ Nonempty (graph.CapacityResidualArrow capacities f 0 2))
    (p : graph.CapacityResidualPath capacities f 0 2) :
    letI := graph.cost_residual_quiver (fun _ => 0) capacities f
    2 ≤ p.length := by
  letI := graph.cost_residual_quiver (fun _ => 0) capacities f
  cases p with
  | cons q a =>
    cases q with
    | nil => exact (h ⟨a⟩).elim
    | cons p b =>
      simp only [Path.length_cons]
      omega

private theorem shortest_first : graph.IsShortestAugmentingPath firstPath := by
  letI := graph.cost_residual_quiver (fun _ => 0) capacities (0 : Fin 4 → ℝ)
  refine ⟨by decide, fun q _ => ?_⟩
  cases q with
  | cons p a =>
    change 1 ≤ (p.cons a).length
    simp

private theorem initial_direct_label (a : graph.CapacityResidualArrow capacities 0 0 2) :
    a.val = Sum.inl 0 := by
  obtain ⟨label, residual, fromSource, intoSink⟩ := a
  cases label with
  | inl e =>
    fin_cases e
    · rfl
    · exact ((show (1 : Fin 3) ≠ 2 by decide) intoSink).elim
    · exact ((show (1 : Fin 3) ≠ 2 by decide) intoSink).elim
    · exact ((show (1 : Fin 3) ≠ 0 by decide) fromSource).elim
  | inr e =>
    change 0 < (0 : ℝ) - 0 at residual
    simp at residual

/-- The direct label is the only initial shortest path.

Math Workspace anchor: h-a43d4b68e80cabe9 -/
theorem initial_shortest_path_labels (p : graph.CapacityResidualPath capacities 0 0 2)
    (hp : graph.IsShortestAugmentingPath p) :
    graph.capacityPathLabels p = [Sum.inl 0] := by
  letI := graph.cost_residual_quiver (fun _ => 0) capacities (0 : Fin 4 → ℝ)
  have hlen : p.length ≤ 1 := graph.shortest_augmenting_path_le_length hp firstPath
  cases p with
  | cons q a =>
    cases q with
    | nil =>
      change [a.val] = _
      rw [initial_direct_label a]
    | cons q b =>
      simp only [Path.length_cons] at hlen
      omega

/-- After the second step only the second parallel label remains usable out of s.

Math Workspace anchor: h-a43d4b68e80cabe9 -/
theorem third_source_label {v : Fin 3}
    (a : graph.CapacityResidualArrow capacities secondFlow 0 v) : a.val = Sum.inl 2 := by
  obtain ⟨label, residual, fromSource, _⟩ := a
  cases label with
  | inl e =>
    fin_cases e
    · change 0 < (1 / 6 : ℝ) - 1 / 6 at residual
      norm_num at residual
    · change 0 < (1 / 2 : ℝ) - 1 / 2 at residual
      norm_num at residual
    · rfl
    · exact ((show (1 : Fin 3) ≠ 0 by decide) fromSource).elim
  | inr e =>
    fin_cases e
    · exact ((show (2 : Fin 3) ≠ 0 by decide) fromSource).elim
    · exact ((show (1 : Fin 3) ≠ 0 by decide) fromSource).elim
    · exact ((show (1 : Fin 3) ≠ 0 by decide) fromSource).elim
    · exact ((show (2 : Fin 3) ≠ 0 by decide) fromSource).elim

private theorem shortest_second : graph.IsShortestAugmentingPath secondPath := by
  refine ⟨by decide, fun q _ => ?_⟩
  change 2 ≤ _
  exact length_ge_two_of_no_direct (no_direct_arrow_of_full (by norm_num [firstFlow])) q

private theorem shortest_third : graph.IsShortestAugmentingPath thirdPath := by
  refine ⟨by decide, fun q _ => ?_⟩
  change 2 ≤ _
  exact length_ge_two_of_no_direct (no_direct_arrow_of_full (by norm_num [secondFlow])) q

private theorem step_from_exact_scan {f f' : Fin 4 → ℝ}
    (hf : graph.FeasibleFlow 0 2 capacities f) (p : graph.CapacityResidualPath capacities f 0 2)
    (hp : graph.IsShortestAugmentingPath p) {r : ℝ} (hr : 0 < r)
    (scan : (Network.countedBottleneck capacities f (graph.capacityPathLabels p)).1 = some r)
    (update : (Network.countedPathUpdate f r (graph.capacityPathLabels p)).1 = f') :
    graph.ShortestBottleneckStep capacities 0 2 f f' := by
  have hm := (Network.countedBottleneck_spec capacities f (graph.capacityPathLabels p)).2.2 r scan
  exact ⟨hf, p, r, hp, hr, hm.1, hm.2, update.symm.trans (graph.countedPathUpdate_eq_augmentation p r)⟩

/-- The three actual path minima in chronological order.

Math Workspace anchor: h-a43d4b68e80cabe9 -/
theorem bottleneck_values :
    (Network.countedBottleneck capacities 0 (graph.capacityPathLabels firstPath)).1 = some (1 / 6) ∧
    (Network.countedBottleneck capacities firstFlow (graph.capacityPathLabels secondPath)).1 = some (1 / 2) ∧
    (Network.countedBottleneck capacities secondFlow (graph.capacityPathLabels thirdPath)).1 = some (1 / 6) := by
  constructor
  · change (Network.countedBottleneck capacities 0 [Sum.inl 0]).1 = some (1 / 6)
    norm_num [Network.countedBottleneck, Network.cost_residual_capacity, capacities]
  constructor
  · change (Network.countedBottleneck capacities firstFlow [Sum.inl 3, Sum.inl 1]).1 = some (1 / 2)
    norm_num [Network.countedBottleneck, Network.cost_residual_capacity, capacities, firstFlow,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, min_def]
  · change (Network.countedBottleneck capacities secondFlow [Sum.inl 3, Sum.inl 2]).1 = some (1 / 6)
    norm_num [Network.countedBottleneck, Network.cost_residual_capacity, capacities, secondFlow,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, min_def]

/-- At the second step both separate source-to-relay labels have slack.
After taking the first label, only the second still has slack.

Math Workspace anchor: h-a43d4b68e80cabe9 -/
theorem parallel_label_order :
    firstFlow 1 < capacities 1 ∧ firstFlow 2 < capacities 2 ∧
    secondFlow 1 = capacities 1 ∧ secondFlow 2 < capacities 2 := by
  norm_num [firstFlow, secondFlow, capacities, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem first_update :
    (Network.countedPathUpdate 0 (1 / 6) (graph.capacityPathLabels firstPath)).1 = firstFlow := by
  change (Network.countedPathUpdate 0 (1 / 6) [Sum.inl 0]).1 = firstFlow
  funext e
  fin_cases e <;> norm_num [Network.countedPathUpdate, firstFlow, Function.update_apply, Fin.ext_iff]

private theorem second_update :
    (Network.countedPathUpdate firstFlow (1 / 2) (graph.capacityPathLabels secondPath)).1 = secondFlow := by
  change (Network.countedPathUpdate firstFlow (1 / 2) [Sum.inl 3, Sum.inl 1]).1 = secondFlow
  funext e
  fin_cases e <;> norm_num [Network.countedPathUpdate, firstFlow, secondFlow, Function.update_apply,
    Fin.ext_iff, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

private theorem third_update :
    (Network.countedPathUpdate secondFlow (1 / 6) (graph.capacityPathLabels thirdPath)).1 = finalFlow := by
  change (Network.countedPathUpdate secondFlow (1 / 6) [Sum.inl 3, Sum.inl 2]).1 = finalFlow
  funext e
  fin_cases e <;> norm_num [Network.countedPathUpdate, secondFlow, finalFlow, Function.update_apply,
    Fin.ext_iff, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

/-- The listed paths and bottlenecks give exactly the paired answer's three feasible flow states.

Math Workspace anchor: h-a43d4b68e80cabe9 -/
theorem three_exact_steps :
    graph.ShortestBottleneckStep capacities 0 2 0 firstFlow ∧
      graph.ShortestBottleneckStep capacities 0 2 firstFlow secondFlow ∧
      graph.ShortestBottleneckStep capacities 0 2 secondFlow finalFlow := by
  have step1 := step_from_exact_scan initial_feasible firstPath shortest_first (by norm_num)
    bottleneck_values.1 first_update
  have h₁ := graph.shortestBottleneckStep_feasible step1
  have step2 := step_from_exact_scan h₁ secondPath shortest_second (by norm_num)
    bottleneck_values.2.1 second_update
  have h₂ := graph.shortestBottleneckStep_feasible step2
  exact ⟨step1, step2,
    step_from_exact_scan h₂ thirdPath shortest_third (by norm_num) bottleneck_values.2.2 third_update⟩

/-- The exact run is a valid shortest-bottleneck run on the original fractional network.

Math Workspace anchor: h-a43d4b68e80cabe9 -/
theorem three_step_run : TransitionRun (graph.ShortestBottleneckStep capacities 0 2) 3 0 finalFlow :=
  .cons three_exact_steps.1 (.cons three_exact_steps.2.1 (.cons three_exact_steps.2.2 (.nil _)))

/-- The actual residual source set consists of s and a.

Math Workspace anchor: h-a43d4b68e80cabe9 -/
theorem final_residual_source_set : graph.residual_source_set capacities finalFlow 0 = {0, 1} := by
  let S : Finset (Fin 3) := {0, 1}
  have hleave : graph.leaving S = {0, 3} := by decide
  have henter : graph.entering S = ∅ := by decide
  have hfeas := graph.shortestBottleneckStep_feasible three_exact_steps.2.2
  have hclose : graph.ResidualClosed capacities finalFlow S := by
    refine (graph.residual_closed_iff_saturated hfeas S).2 ⟨?_, ?_⟩
    · intro e he
      rw [hleave] at he
      rcases Finset.mem_insert.mp he with rfl | he
      · rfl
      · obtain rfl := Finset.mem_singleton.mp he
        rfl
    · intro e he
      rw [henter] at he
      simp at he
  have hs : 0 ∈ S := by simp [S]
  apply Finset.Subset.antisymm
  · intro v hv
    exact graph.residual_reachable_mem_of_closed hclose hs (graph.mem_residual_source_set.mp hv)
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact graph.mem_residual_source_set.mpr .refl
    · obtain rfl := Finset.mem_singleton.mp hv
      apply graph.mem_residual_source_set.mpr
      exact Relation.ReflTransGen.single (.forward 2 (by norm_num [finalFlow, capacities,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]))

/-- The actual residual cut certifies the exact value of the terminal maximum flow.

Math Workspace anchor: h-a43d4b68e80cabe9 -/
theorem final_cut_value_and_optimality :
    graph.flow_value 0 finalFlow = 5 / 6 ∧ graph.cut_capacity capacities {0, 1} = 5 / 6 ∧
      graph.IsMaximumFlow 0 2 capacities finalFlow := by
  have hfeas := graph.shortestBottleneckStep_feasible three_exact_steps.2.2
  have ht : (2 : Fin 3) ∉ graph.residual_source_set capacities finalFlow 0 := by
    rw [final_residual_source_set]
    decide
  have hno : ¬ graph.ResidualReachable capacities finalFlow 0 2 :=
    fun h => ht (graph.mem_residual_source_set.mpr h)
  have hmax := graph.isMaximumFlow_of_no_capacity_path hfeas
    (fun h => hno (graph.residual_reachable_iff_capacity_path.mpr h))
  have hcut := (graph.residual_source_set_of_maximum (show (0 : Fin 3) ≠ 2 by decide) hmax).2
  rw [final_residual_source_set] at hcut
  have hleave : graph.leaving ({0, 1} : Finset (Fin 3)) = {0, 3} := by decide
  have hval : graph.cut_capacity capacities {0, 1} = 5 / 6 := by
    rw [Network.cut_capacity, hleave, Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [capacities, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  exact ⟨hcut.trans hval, hval, hmax⟩

end MathLibrary.NetworkFlow.FractionalParallelExample
