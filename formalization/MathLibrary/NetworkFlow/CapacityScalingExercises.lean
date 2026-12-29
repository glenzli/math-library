import MathLibrary.NetworkFlow.CapacityScalingExecutionSpec
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # Concrete and symbolic capacity-scaling exercises -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.CapacityScalingExercises

open Network CapacityScaling
open EdmondsKarpExecution (zeroState)

variable {n m : ℕ}

/-- Math Workspace anchor: h-3831e9b6249c02a0 -/
def laneGraph : IndexedNetwork 4 4 := ⟨#v[0, 1, 0, 2], #v[1, 3, 2, 3]⟩
/-- Math Workspace anchor: h-3831e9b6249c02a0 -/
def laneCaps : Vector ℤ 4 := #v[11, 7, 5, 5]

/-- Math Workspace anchor: h-3831e9b6249c02a0 -/
def laneStage8 : Stage 4 4 :=
  runThreshold laneGraph laneGraph.preprocess.1 laneCaps 0 3 8 8 (zeroState 4 4)
/-- Math Workspace anchor: h-3831e9b6249c02a0 -/
def laneStage4 : Stage 4 4 :=
  runThreshold laneGraph laneGraph.preprocess.1 laneCaps 0 3 4 8 laneStage8.state
/-- Math Workspace anchor: h-3831e9b6249c02a0 -/
def laneStage2 : Stage 4 4 :=
  runThreshold laneGraph laneGraph.preprocess.1 laneCaps 0 3 2 8 laneStage4.state
/-- Math Workspace anchor: h-3831e9b6249c02a0 -/
def laneStage1 : Stage 4 4 :=
  runThreshold laneGraph laneGraph.preprocess.1 laneCaps 0 3 1 8 laneStage2.state

/-- Math Workspace anchor: h-3831e9b6249c02a0 -/
theorem lane_run :
    let cap : Vector ℕ 4 := #v[11, 7, 5, 5]
    upperCapacity cap = 11 ∧ (leadingPower 2 (by decide) (upperCapacity cap)).threshold = 8 ∧
      (solve laneGraph cap 0 3).state.flow = laneStage1.state.flow := by
  decide +kernel

/-- Exercise 7.1: all four threshold searches finish and exactly two augmentations
occur, both at threshold four.

Math Workspace anchor: h-3831e9b6249c02a0 -/
theorem lane_counts :
    laneStage8.done = true ∧ laneStage4.done = true ∧ laneStage2.done = true ∧ laneStage1.done = true ∧
      laneStage8.augmentations = 0 ∧ laneStage4.augmentations = 2 ∧
      laneStage2.augmentations = 0 ∧ laneStage1.augmentations = 0 := by
  decide +kernel

/-- Math Workspace anchor: h-3831e9b6249c02a0 -/
theorem lane_flows :
    laneStage8.state.flow = #v[0, 0, 0, 0] ∧ laneStage4.state.flow = #v[7, 7, 5, 5] ∧
      laneStage2.state.flow = #v[7, 7, 5, 5] ∧ laneStage1.state.flow = #v[7, 7, 5, 5] := by
  decide +kernel

/-- Math Workspace anchor: h-3831e9b6249c02a0 -/
theorem lane_values :
    laneGraph.network.flow_value 0 (asReal laneStage8.state.flow) = 0 ∧
      laneGraph.network.flow_value 0 (asReal laneStage4.state.flow) = 12 ∧
      laneGraph.network.flow_value 0 (asReal laneStage2.state.flow) = 12 ∧
      laneGraph.network.flow_value 0 (asReal laneStage1.state.flow) = 12 := by
  rw [lane_flows.1, lane_flows.2.1, lane_flows.2.2.1, lane_flows.2.2.2]
  simp only [flow_value, divergence, inflow, outflow, Fin.sum_univ_succ]
  norm_num [laneGraph, asReal, IndexedNetwork.network, Vector.get, Fin.ext_iff]

/-- The independent branch updates send the same amounts and finish at the same flow
in both orders.

Math Workspace anchor: h-3831e9b6249c02a0 -/
theorem lane_orders :
    let a : List (ResidualLabel 4) := [.inl 1, .inl 0]
    let b : List (ResidualLabel 4) := [.inl 3, .inl 2]
    let empty := Vector.replicate 4 (0 : ℤ)
    let first := (IndexedPathAugmentation.updateFlow empty 7 a).1
    let second := (IndexedPathAugmentation.updateFlow empty 5 b).1
    (IndexedPathAugmentation.leastSlack (IndexedPathAugmentation.slack laneCaps empty) a).1 = some 7 ∧
      (IndexedPathAugmentation.leastSlack (IndexedPathAugmentation.slack laneCaps empty) b).1 = some 5 ∧
      (IndexedPathAugmentation.leastSlack (IndexedPathAugmentation.slack laneCaps first) b).1 = some 5 ∧
      (IndexedPathAugmentation.leastSlack (IndexedPathAugmentation.slack laneCaps second) a).1 = some 7 ∧
      (IndexedPathAugmentation.updateFlow first 5 b).1 = (IndexedPathAugmentation.updateFlow second 7 a).1 := by
  decide +kernel

/-- Math Workspace anchor: h-3831e9b6249c02a0 -/
theorem lane_cut :
    laneGraph.network.residual_source_set (asReal laneCaps) (asReal laneStage1.state.flow) 0 = {0, 1} ∧
      laneGraph.network.cut_capacity (asReal laneCaps) {0, 1} = 12 := by
  rw [lane_flows.2.2.2]
  let current : Fin 4 → ℝ := asReal (#v[7, 7, 5, 5] : Vector ℤ 4)
  let G := laneGraph.network
  have closed : G.ResidualClosed (asReal laneCaps) current {0, 1} := by
    intro v w hv step
    cases step with
    | forward e positive =>
        fin_cases e <;>
          norm_num [G, laneGraph, IndexedNetwork.network, asReal, current, laneCaps, Vector.get, Fin.ext_iff] at *
    | backward e positive =>
        fin_cases e <;>
          norm_num [G, laneGraph, IndexedNetwork.network, asReal, current, laneCaps, Vector.get, Fin.ext_iff] at *
  have reachMiddle : G.ResidualReachable (asReal laneCaps) current 0 1 := by
    have amount : current 0 < asReal laneCaps 0 := by norm_num [current, asReal, laneCaps, Vector.get]
    exact Relation.ReflTransGen.single (.forward 0 amount)
  have source : (0 : Fin 4) ∈ G.residual_source_set (asReal laneCaps) current 0 :=
    G.mem_residual_source_set.mpr .refl
  refine ⟨?_, ?_⟩
  · ext v
    constructor
    · intro hv
      exact G.residual_reachable_mem_of_closed closed (by decide)
        (G.mem_residual_source_set.mp hv)
    · intro hv
      rcases Finset.mem_insert.mp hv with rfl | h
      · exact source
      · obtain rfl := Finset.mem_singleton.mp h
        exact G.mem_residual_source_set.mpr reachMiddle
  · have cross : G.leaving {0, 1} = {1, 2} := by decide
    change G.cut_capacity (asReal laneCaps) {0, 1} = 12
    rw [cut_capacity, cross]
    norm_num [Finset.sum_insert, asReal, laneCaps, Vector.get, Fin.ext_iff]

/-- Three special vertices (source, sink, dead end), and d disjoint middle vertices.

Math Workspace anchor: h-accc07a31552f844 -/
abbrev BranchVertex (d : ℕ) := Fin 3 ⊕ Fin d
/-- Math Workspace anchor: h-accc07a31552f844 -/
abbrev BranchArc (d : ℕ) := (Fin d ⊕ Fin d) ⊕ Unit

/-- Math Workspace anchor: h-accc07a31552f844 -/
def branchGraph (d : ℕ) : Network (BranchVertex d) (BranchArc d) where
  tail
    | .inl (.inl _) => .inl 0
    | .inl (.inr i) => .inr i
    | .inr _ => .inl 0
  head
    | .inl (.inl i) => .inr i
    | .inl (.inr _) => .inl 1
    | .inr _ => .inl 2

/-- Math Workspace anchor: h-accc07a31552f844 -/
def branchCapacity {d : ℕ} (threshold : ℕ) : BranchArc d → ℝ
  | .inl _ => (threshold : ℝ) - 1
  | .inr _ => threshold

/-- Math Workspace anchor: h-accc07a31552f844 -/
def branchFlow {d : ℕ} (threshold : ℕ) : BranchArc d → ℝ
  | .inl _ => (threshold : ℝ) - 1
  | .inr _ => 0

private theorem branch_only_threshold {d threshold : ℕ} (positive : 2 ≤ threshold)
    {v w : BranchVertex d}
    (step : (branchGraph d).ThresholdStep (branchCapacity threshold) 0 threshold v w) :
    v = .inl 0 ∧ w = .inl 2 := by
  obtain ⟨label, tail, head, enough⟩ := step
  have h : 0 < (threshold : ℝ) := by exact_mod_cast (show 0 < threshold by omega)
  cases label with
  | inl a =>
      cases a with
      | inl a =>
          have no : ¬ (threshold : ℝ) ≤ (threshold : ℝ) - 1 := by linarith
          exact (no (by simpa [branchCapacity, cost_residual_capacity] using enough)).elim
      | inr _ => exact ⟨tail.symm, head.symm⟩
  | inr a =>
      exact ((not_le_of_gt h) (by simpa [cost_residual_capacity] using enough)).elim

/-- Only the source and the dead end are reached at the first threshold.

Math Workspace anchor: h-accc07a31552f844 -/
theorem branch_threshold_set (d threshold : ℕ) (positive : 2 ≤ threshold) :
    (branchGraph d).threshold_source_set (branchCapacity threshold) 0 threshold (.inl 0) =
       ({.inl 0, .inl 2} : Finset (BranchVertex d)) := by
  let G := branchGraph d
  apply Finset.ext
  intro v
  change v ∈ G.threshold_source_set (branchCapacity threshold) 0 threshold (.inl 0) ↔ _
  rw [G.mem_threshold_source_set, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro walk
    induction walk with
    | refl => exact Or.inl rfl
    | tail _ step _ => exact Or.inr (branch_only_threshold positive step).2
  · rintro (rfl | rfl)
    · exact .refl
    · apply Relation.ReflTransGen.single
      exact ⟨Sum.inl (Sum.inr ()), rfl, rfl, by simp [cost_residual_capacity, branchCapacity]⟩

/-- The dead-end arc sets the maximum capacity and thus the first binary threshold.

Math Workspace anchor: h-accc07a31552f844 -/
theorem branch_first_stage (d q : ℕ) (positive : 2 ≤ 2 ^ q) :
    IsGreatest (Set.range (branchCapacity (d := d) (2 ^ q))) ((2 ^ q : ℕ) : ℝ) ∧
      (leadingPower 2 (by decide) (2 ^ q)).threshold = 2 ^ q ∧
      ¬ (branchGraph d).ThresholdReachable (branchCapacity (2 ^ q)) 0
        ((2 ^ q : ℕ) : ℝ) (.inl 0) (.inl 1) := by
  have powPositive : 0 < 2 ^ q := by positivity
  have power := leadingPower_spec 2 (by decide) (2 ^ q) powPositive
  have exponent := leadingPower_log 2 (by decide) (2 ^ q) powPositive
  rw [Nat.log_pow (by decide)] at exponent
  refine ⟨⟨⟨.inr (), rfl⟩, ?_⟩, power.1.trans (congrArg (2 ^ ·) exponent), ?_⟩
  · rintro _ ⟨e, rfl⟩
    cases e <;> simp [branchCapacity]
  · intro route
    have reached := (branchGraph d).mem_threshold_source_set.mpr route
    rw [branch_threshold_set d (2 ^ q) positive] at reached
    simp at reached

private theorem branch_feasible (d threshold : ℕ) (positive : 2 ≤ threshold) :
    (branchGraph d).FeasibleFlow (.inl 0) (.inl 1) (branchCapacity threshold) (branchFlow threshold) := by
  have nonneg : 0 ≤ (threshold : ℝ) - 1 := by
    have bound : (1 : ℝ) ≤ threshold := by exact_mod_cast (show 1 ≤ threshold by omega)
    linarith
  refine ⟨?_, ?_⟩
  · intro e
    cases e with
    | inl _ => simpa [branchFlow, branchCapacity] using nonneg
    | inr _ => simp [branchFlow, branchCapacity]
  · intro v hs ht
    cases v with
    | inl i =>
        fin_cases i
        · exact (hs rfl).elim
        · exact (ht rfl).elim
        · simp [divergence, outflow, inflow, branchGraph, branchFlow, Fintype.sum_sum_type, Fin.ext_iff]
    | inr i => simp [divergence, outflow, inflow, branchGraph, branchFlow, Fintype.sum_sum_type]

/-- Exercise 7.2: d disjoint routes give the exact gap d(Δ-1), despite zero
augmentations being possible at threshold Δ.

Math Workspace anchor: h-accc07a31552f844 -/
theorem branch_exact_gap (d threshold : ℕ) (positive : 2 ≤ threshold) :
    let G := branchGraph d
    G.IsMaximumFlow (.inl 0) (.inl 1) (branchCapacity threshold) (branchFlow threshold) ∧
      G.flow_value (.inl 0) (branchFlow threshold) = (d : ℝ) * ((threshold : ℝ) - 1) ∧
      Fintype.card (BranchArc d) = 2 * d + 1 := by
  let G := branchGraph d
  have value : G.flow_value (.inl 0) (branchFlow threshold) = (d : ℝ) * ((threshold : ℝ) - 1) := by
    simp [G, flow_value, divergence, outflow, inflow, branchGraph, branchFlow, Fintype.sum_sum_type,
      Finset.sum_const, Fin.ext_iff]
    ring
  let S : Finset (BranchVertex d) := Finset.univ.erase (.inl 1)
  have cut : G.cut_capacity (branchCapacity threshold) S = (d : ℝ) * ((threshold : ℝ) - 1) := by
    simp [S, G, cut_capacity, leaving, Finset.sum_filter, Fintype.sum_sum_type, branchGraph,
      branchCapacity, Finset.sum_const, Fin.ext_iff]
    ring
  refine ⟨⟨branch_feasible d threshold positive, fun f h => ?_⟩, value, ?_⟩
  · rw [value, ← cut]
    exact G.flow_value_le_cut_capacity h (by simp [S]) (by simp [S])
  · simp [BranchArc, Fintype.card_sum, two_mul]

/-- Math Workspace anchor: h-accc07a31552f844 -/
theorem branch_gap_linear (d threshold : ℕ) (positive : 2 ≤ threshold) :
    (branchGraph d).flow_value (.inl 0) (branchFlow threshold) -
        (branchGraph d).flow_value (.inl 0) (0 : BranchArc d → ℝ) =
      ((Fintype.card (BranchArc d) : ℝ) - 1) * ((threshold : ℝ) - 1) / 2 := by
  have facts := branch_exact_gap d threshold positive
  rw [facts.2.1, facts.2.2]
  simp only [flow_value, divergence, outflow, inflow, Pi.zero_apply, ite_self, Finset.sum_const_zero, sub_zero]
  push_cast
  ring

/-- Counts in the general-base answer, for the actual solver and the actual leading
threshold, include the terminal threshold-one stage.

Math Workspace anchor: h-5133b5e1e4608a63 -/
theorem base_answer (G : IndexedNetwork n m) (cap : Vector ℕ m) (source target : Fin n)
    (distinct : source ≠ target) (b : ℕ) (base : 2 ≤ b) (U : ℕ)
    (largest : upperCapacity cap = U) (positive : 0 < U) :
    let out := solveBase G cap source target b base
    (leadingPower b base U).threshold = b ^ Nat.log b U ∧
      out.done = true ∧
      G.network.IsMaximumFlow source target (fun e => (cap.get e : ℝ)) (asReal out.state.flow) ∧
      out.stages = Nat.log b U + 1 ∧ out.augmentations ≤ b * m * (Nat.log b U + 1) := by
  have high := leadingPower_spec b base U positive
  have exponent := leadingPower_log b base U positive
  obtain ⟨done, maxFlow, stages, count, _⟩ := solveBase_correct G cap source target distinct b base
  rw [largest, if_neg (Nat.ne_of_gt positive)] at stages
  rw [stages] at count
  have castCap : asReal (integralCapacity cap) = (fun e => (cap.get e : ℝ)) := by
    funext e
    simp [asReal, integralCapacity, Vector.get]
  rw [castCap] at maxFlow
  exact ⟨high.1.trans (congrArg (b ^ ·) exponent), done, maxFlow, stages, count⟩

/-- A larger base can reduce the number of stages while increasing the product of
the stage count with the allowed per-stage factor.

Math Workspace anchor: h-5133b5e1e4608a63 -/
theorem larger_base_bound_tradeoff :
    Nat.log 17 16 + 1 < Nat.log 2 16 + 1 ∧
      2 * (Nat.log 2 16 + 1) < 17 * (Nat.log 17 16 + 1) := by decide

/-- The same graph runs in fewer stages with the larger base, but its extra
unit-capacity shortcut causes a second actual augmentation.

Math Workspace anchor: h-5133b5e1e4608a63 -/
theorem larger_base_actual_tradeoff :
    let G : IndexedNetwork 4 4 := ⟨#v[0, 1, 2, 1], #v[1, 2, 3, 3]⟩
    let cap : Vector ℕ 4 := #v[8, 8, 8, 1]
    let binary := solveBase G cap 0 3 2 (by decide)
    let large := solveBase G cap 0 3 17 (by decide)
    binary.done = true ∧ large.done = true ∧ binary.stages = 4 ∧ large.stages = 1 ∧
      binary.augmentations = 1 ∧ large.augmentations = 2 := by
  decide +kernel

/-- Math Workspace anchor: h-c1450a7d25a5bd63 -/
def reversalGraph : IndexedNetwork 4 5 := ⟨#v[0, 0, 1, 1, 2], #v[1, 2, 2, 3, 3]⟩
/-- Math Workspace anchor: h-c1450a7d25a5bd63 -/
def reversalCaps : Vector ℤ 5 := #v[8, 4, 8, 4, 8]

/-- Math Workspace anchor: h-c1450a7d25a5bd63 -/
def reversalStage8 : Stage 4 5 :=
  runThreshold reversalGraph reversalGraph.preprocess.1 reversalCaps 0 3 8 10 (zeroState 4 5)
/-- Math Workspace anchor: h-c1450a7d25a5bd63 -/
def reversalStage4 : Stage 4 5 :=
  runThreshold reversalGraph reversalGraph.preprocess.1 reversalCaps 0 3 4 10 reversalStage8.state

/-- Math Workspace anchor: h-c1450a7d25a5bd63 -/
theorem reversal_trace :
    reversalStage8.done = true ∧ reversalStage8.augmentations = 1 ∧
      reversalStage8.state.flow = #v[8, 0, 8, 0, 8] ∧
      reversalStage4.done = true ∧ reversalStage4.augmentations = 1 ∧
      reversalStage4.state.flow = #v[8, 4, 4, 4, 8] := by
  decide +kernel

/-- The two remaining thresholds both end without changing the flow.

Math Workspace anchor: h-c1450a7d25a5bd63 -/
theorem reversal_terminal :
    let table := reversalGraph.preprocess.1
    let two := runThreshold reversalGraph table reversalCaps 0 3 2 10 reversalStage4.state
    let one := runThreshold reversalGraph table reversalCaps 0 3 1 10 two.state
    two.done = true ∧ one.done = true ∧ two.augmentations = 0 ∧ one.augmentations = 0 ∧
      one.state.flow = reversalStage4.state.flow := by
  decide +kernel

/-- Math Workspace anchor: h-c1450a7d25a5bd63 -/
theorem reversal_cut :
    reversalGraph.network.flow_value 0 (asReal reversalStage4.state.flow) = 12 ∧
      reversalGraph.network.cut_capacity (asReal reversalCaps) {0} = 12 := by
  rw [reversal_trace.2.2.2.2.2]
  have cross : reversalGraph.network.leaving {0} = {0, 1} := by decide
  rw [cut_capacity, cross]
  simp only [flow_value, divergence, outflow, inflow, Fin.sum_univ_succ]
  norm_num [reversalGraph, reversalCaps, asReal, Vector.get, IndexedNetwork.network, Fin.ext_iff]

end MathLibrary.NetworkFlow.CapacityScalingExercises
