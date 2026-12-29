import MathLibrary.NetworkFlow.DinitzExecution
import MathLibrary.NetworkFlow.DinitzBlockingExecutionSpec
import MathLibrary.NetworkFlow.EdmondsKarpExecutionSpec
import Mathlib.Tactic.Ring

/-! # Complete Dinitz run and its operation bound -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.DinitzExecution

open Quiver Network
open EdmondsKarpExecution (State zeroState zeroState_feasible zeroState_flow)

variable {n m : Nat}

private theorem path_from_live (G : IndexedNetwork n m) [DecidableLT ℝ]
    (cap flow : Vector ℝ m) {source target : Fin n} {len : Nat}
    (p : AdjacencyBFS.LivePath G (IndexedNetwork.residualOpen cap flow) source target len) :
    letI := G.network.cost_residual_quiver (fun _ => 0) cap.get flow.get
    ∃ q : G.network.CapacityResidualPath cap.get flow.get source target, q.length = len := by
  letI := G.network.cost_residual_quiver (fun _ => 0) cap.get flow.get
  induction p with
  | nil => exact ⟨Path.nil, rfl⟩
  | cons previous a tail openArc ih =>
      obtain ⟨q, length⟩ := ih
      let edge : G.network.CapacityResidualArrow cap.get flow.get _ (G.network.cost_residual_network.head a) :=
        ⟨a, (IndexedNetwork.residualOpen_eq_true_iff cap flow a).mp openArc, tail, rfl⟩
      exact ⟨q.cons edge, by simp [length]⟩

private theorem path_to_live (G : IndexedNetwork n m) [DecidableLT ℝ]
    (cap flow : Vector ℝ m) {source target : Fin n}
    (p : G.network.CapacityResidualPath cap.get flow.get source target) :
    letI := G.network.cost_residual_quiver (fun _ => 0) cap.get flow.get
    AdjacencyBFS.LivePath G (IndexedNetwork.residualOpen cap flow) source target p.length := by
  letI := G.network.cost_residual_quiver (fun _ => 0) cap.get flow.get
  induction p with
  | nil => exact .nil
  | cons p a ih =>
      have walk := AdjacencyBFS.LivePath.cons ih a.val a.property.2.1
        ((IndexedNetwork.residualOpen_eq_true_iff cap flow a.val).mpr a.property.1)
      simpa only [a.property.2.2, Path.length_cons] using walk

private theorem search_distance (G : IndexedNetwork n m) [DecidableLT ℝ]
    (cap flow : Vector ℝ m) (source v : Fin n) (visits : BFSVisitTable n m) :
    let out := AdjacencyBFS.search G G.preprocess.1 (IndexedNetwork.residualOpen cap flow) source visits
    out.table.Seen v →
      G.network.residual_distance cap.get flow.get source v = ((out.table.cell v).level : ℕ∞) := by
  letI := G.network.cost_residual_quiver (fun _ => 0) cap.get flow.get
  dsimp only
  intro visited
  obtain ⟨_, paths, minimal⟩ :=
    AdjacencyBFS.search_shortest G (IndexedNetwork.residualOpen cap flow) source visits
  obtain ⟨p, plen⟩ := path_from_live G cap flow (paths v visited)
  rw [← plen]
  apply G.network.residual_distance_eq_of_length_minimal p
  intro q
  rw [plen]
  exact (minimal v q.length (path_to_live G cap flow q)).2

/-- Values read from the executable breadth-first table are the exact old residual ranks. -/
theorem cacheRanks_exact (G : IndexedNetwork n m) [DecidableLT ℝ]
    (cap flow : Vector ℝ m) (source : Fin n) (visits : BFSVisitTable n m) :
    let out := AdjacencyBFS.search G G.preprocess.1 (IndexedNetwork.residualOpen cap flow) source visits
    ∀ v, (cacheRanks out.table).get v = G.network.residualRank cap.get flow.get source v := by
  let out := AdjacencyBFS.search G G.preprocess.1 (IndexedNetwork.residualOpen cap flow) source visits
  change ∀ v, (cacheRanks out.table).get v = _
  intro v
  have h : (cacheRanks out.table).get v =
      (if out.table.Seen v then (out.table.cell v).level else n) := by
    simp [cacheRanks, Vector.get]
  change (cacheRanks out.table).get v = _
  rw [h, residualRank]
  by_cases visited : out.table.Seen v
  · rw [if_pos visited, search_distance G cap flow source v visits visited]
    rfl
  · obtain ⟨_, noPath⟩ := AdjacencyBFS.recover_shortest G cap flow source v visits
    have no : ¬ Nonempty (G.network.CapacityResidualPath cap.get flow.get source v) :=
      fun ⟨p⟩ => (noPath visited).2 p
    rw [if_neg visited, G.network.residual_distance_eq_top_of_no_path no, Fintype.card_fin]
    rfl

theorem applyUsage_exact (flow : Vector ℝ m) (used : DinitzBlockingExecution.PhaseFlow ℝ m) :
    (applyUsage flow used).get = applyLayerFlow flow.get (DinitzCursor.phaseValue used) := by
  funext e
  simp [applyUsage, Vector.get, applyLayerFlow, DinitzCursor.phaseValue]

private theorem positive_arc_count (G : IndexedNetwork n m) {cap flow : Fin m → ℝ}
    {source target : Fin n} (distinct : source ≠ target)
    (p : G.network.CapacityResidualPath cap flow source target) : 0 < m := by
  by_contra notPositive
  have empty : m = 0 := by omega
  subst m
  cases p with
  | nil => exact distinct rfl
  | cons q edge =>
      cases a : edge.val with
      | inl e => exact Fin.elim0 e
      | inr e => exact Fin.elim0 e

structure PhaseCorrect (G : IndexedNetwork n m) (cap : Vector ℝ m) (source target : Fin n)
    (state : State ℝ n m) (out : PhaseTrial ℝ n m) : Prop where
  success : out.advanced = true →
    G.network.DinitzPhase cap.get source target state.flow.get out.state.flow.get ∧
      out.work + 4 ≤ 400 * n * m
  failure : out.advanced = false → out.state.flow = state.flow ∧
    ¬ Nonempty (G.network.CapacityResidualPath cap.get state.flow.get source target) ∧
      out.work + 4 ≤ 21 + 32 * m

/-- The actual BFS constructs the exact old layers used by the blocking routine. A
successful routine changes the original flow by the recorded signed layer usage.

Math Workspace anchor: h-e7991b9c6c2e472d -/
theorem phase_real (G : IndexedNetwork n m) [DecidableLT ℝ] [DecidableLE ℝ]
    (cap : Vector ℝ m) (source target : Fin n) (distinct : source ≠ target) (state : State ℝ n m)
    (feasible : G.network.FeasibleFlow source target cap.get state.flow.get) :
    PhaseCorrect G cap source target state (phase G G.preprocess.1 cap source target state) := by
  let live := IndexedNetwork.residualOpen cap state.flow
  let searched := AdjacencyBFS.search G G.preprocess.1 live source state.visits
  have bfsWork : searched.work ≤ 11 + 32 * m := (AdjacencyBFS.search_work G live source state.visits).2
  let ranks := cacheRanks searched.table
  let limit := (searched.table.cell target).level
  have cache : ∀ v, ranks.get v = G.network.residualRank cap.get state.flow.get source v :=
    cacheRanks_exact G cap state.flow source state.visits
  by_cases found : searched.table.Seen target
  · have distance : G.network.residual_distance cap.get state.flow.get source target = (limit : ℕ∞) :=
      search_distance G cap state.flow source target state.visits found
    have finite : limit < n := by
      obtain inaccessible | ⟨k, smaller, d⟩ :=
        G.network.residual_distance_infty_or_small cap.get state.flow.get source target
      · rw [distance] at inaccessible
        simp at inaccessible
      · have equal : k = limit := by exact_mod_cast d.symm.trans distance
        simpa [equal] using smaller
    let blocked := DinitzBlockingExecution.block G G.preprocess.1 cap state.flow ranks source target limit
    obtain ⟨ending, flowProof, _, _, phaseWork⟩ :=
      DinitzBlockingExecution.block_correct G cap state.flow source target distinct ranks limit finite cache feasible
    have phaseValue : phase G G.preprocess.1 cap source target state =
        ⟨⟨applyUsage state.flow blocked.state.used, searched.table⟩, true,
          searched.work + blocked.work + 4 * n + 6 * m + 10⟩ := by
      change advanceAfterSearch G G.preprocess.1 cap state.flow source target searched = _
      rw [advanceAfterSearch, if_pos found]
      change completePhase state.flow searched blocked = _
      rw [completePhase, if_pos (show blocked.blocked = true from ending)]
    letI := G.network.cost_residual_quiver (fun _ => 0) cap.get state.flow.get
    obtain ⟨reachable, _⟩ := AdjacencyBFS.recover_shortest G cap state.flow source target state.visits
    obtain ⟨p, _, _⟩ := reachable found
    have hp : 0 < m := positive_arc_count G distinct p
    have hn : 0 < n := Nat.zero_lt_of_lt source.isLt
    have nTimes : n ≤ n * m := by
      calc n = n * 1 := (Nat.mul_one n).symm
           _ ≤ n * m := Nat.mul_le_mul_left _ hp
    have mTimes : m ≤ n * m := by
      calc m = 1 * m := (Nat.one_mul m).symm
           _ ≤ n * m := Nat.mul_le_mul_right _ hn
    have positive : 0 < n * m := Nat.mul_pos hn hp
    have wholeStage : (39 * limit + 34) * (m + 1) ≤ 146 * (n * m) := by
      calc
        _ ≤ (73 * n) * (2 * m) := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by ring
    have actualWork : blocked.work ≤ 3 * n + 136 * m + 9 + (39 * limit + 34) * (m + 1) :=
      phaseWork
    rw [phaseValue]
    refine ⟨fun _ => ⟨?_, ?_⟩, by simp⟩
    · exact ⟨feasible, limit, DinitzCursor.phaseValue blocked.state.used, distance, flowProof,
          applyUsage_exact state.flow blocked.state.used⟩
    · change searched.work + blocked.work + 4 * n + 6 * m + 10 + 4 ≤ 400 * n * m
      rw [Nat.mul_assoc]
      omega
  · obtain ⟨_, cannotReach⟩ := AdjacencyBFS.recover_shortest G cap state.flow source target state.visits
    have noPath : ¬ Nonempty (G.network.CapacityResidualPath cap.get state.flow.get source target) :=
      fun ⟨p⟩ => (cannotReach found).2 p
    have phaseValue : phase G G.preprocess.1 cap source target state =
        ⟨⟨state.flow, searched.table⟩, false, searched.work + 6⟩ := by
      change advanceAfterSearch G G.preprocess.1 cap state.flow source target searched = _
      rw [advanceAfterSearch, if_neg found]
    rw [phaseValue]
    refine ⟨by simp, fun _ => ⟨rfl, noPath, ?_⟩⟩
    change searched.work + 6 + 4 ≤ 21 + 32 * m
    omega

structure RunCorrect (G : IndexedNetwork n m) (cap : Vector ℝ m) (source target : Fin n)
    (fuel : Nat) (initial : State ℝ n m) (out : Execution ℝ n m) : Prop where
  steps : TransitionRun (G.network.DinitzPhase cap.get source target)
    out.phases initial.flow.get out.state.flow.get
  feasible : G.network.FeasibleFlow source target cap.get out.state.flow.get
  terminal : out.done = true → ¬ Nonempty (G.network.CapacityResidualPath cap.get out.state.flow.get source target)
  exhausted_fuel : out.done = false → out.phases = fuel
  work_bound : out.work ≤ 22 + 32 * m + (400 * n * m) * out.phases

theorem run_real (G : IndexedNetwork n m) [DecidableLT ℝ] [DecidableLE ℝ]
    (cap : Vector ℝ m) (source target : Fin n) (distinct : source ≠ target)
    (fuel : Nat) (state : State ℝ n m)
    (feasible : G.network.FeasibleFlow source target cap.get state.flow.get) :
    RunCorrect G cap source target fuel state (run G G.preprocess.1 cap source target fuel state) := by
  induction fuel generalizing state with
  | zero => exact ⟨.nil _, feasible, by simp [run], fun _ => rfl, by simp [run]; omega⟩
  | succ fuel ih =>
      let step := phase G G.preprocess.1 cap source target state
      have checked : PhaseCorrect G cap source target state step :=
        phase_real G cap source target distinct state feasible
      by_cases hasPhase : step.advanced = true
      · obtain ⟨actual, cost⟩ := checked.success hasPhase
        let next := run G G.preprocess.1 cap source target fuel step.state
        have feasibleAfter : G.network.FeasibleFlow source target cap.get step.state.flow.get := by
          obtain ⟨hbefore, _, _, _, blocking, equal⟩ := actual
          rw [equal]
          exact G.network.applyLayerFlow_feasible hbefore blocking
        have rest : RunCorrect G cap source target fuel step.state next := ih step.state feasibleAfter
        simp only [run, ← show step = phase G G.preprocess.1 cap source target state from rfl, if_pos hasPhase]
        refine ⟨.cons actual rest.steps, rest.feasible, rest.terminal,
          fun h => congrArg (· + 1) (rest.exhausted_fuel h), ?_⟩
        change next.work + step.work + 4 ≤ 22 + 32 * m + (400 * n * m) * (next.phases + 1)
        have h := rest.work_bound
        rw [Nat.mul_succ]
        omega
      · have noPhase : step.advanced = false := by
          cases h : step.advanced
          · rfl
          · exact (hasPhase h).elim
        obtain ⟨equal, noPath, cost⟩ := checked.failure noPhase
        simp only [run, ← show step = phase G G.preprocess.1 cap source target state from rfl, if_neg hasPhase]
        refine ⟨?_, equal ▸ feasible, fun _ => ?_, by simp, ?_⟩
        · change TransitionRun (G.network.DinitzPhase cap.get source target)
            0 state.flow.get step.state.flow.get
          rw [equal]
          exact .nil _
        · change ¬ Nonempty (G.network.CapacityResidualPath cap.get step.state.flow.get source target)
          rwa [equal]
        · change step.work + 4 ≤ 22 + 32 * m + (400 * n * m) * 0
          rw [Nat.mul_zero]
          omega

/-- Complete executable form of the layered-blocking-flow theorem. The bound includes
initialization, all layer setup, repeated cursor searches, actual updates, and termination.

Math Workspace anchor: h-e7991b9c6c2e472d -/
theorem solve_complete (G : IndexedNetwork n m) [DecidableLT ℝ] [DecidableLE ℝ]
    (cap : Vector ℝ m) (source target : Fin n) (distinct : source ≠ target)
    (capacities : ∀ e, 0 ≤ cap.get e) :
    let out := solve G cap source target
    out.done = true ∧ TransitionRun (G.network.DinitzPhase cap.get source target)
      out.phases 0 out.state.flow.get ∧ G.network.IsMaximumFlow source target cap.get out.state.flow.get ∧
      out.phases ≤ n - 1 ∧ out.work ≤ 500 * (n * n * m + n) := by
  let initial : State ℝ n m := zeroState n m
  let runOut := run G G.preprocess.1 cap source target n initial
  have checked : RunCorrect G cap source target n initial runOut :=
    run_real G cap source target distinct n initial (zeroState_feasible G cap source target capacities)
  have count : runOut.phases ≤ n - 1 := by
    simpa using G.network.dinitz_successful_phases_le distinct checked.steps
  have hn : 0 < n := Nat.zero_lt_of_lt source.isLt
  have done : runOut.done = true := by
    cases stopped : runOut.done
    · have exactCount := checked.exhausted_fuel stopped
      omega
    · rfl
  have trace := checked.steps
  have z : initial.flow.get = 0 := zeroState_flow n m
  rw [z] at trace
  refine ⟨done, trace,
    G.network.isMaximumFlow_of_no_capacity_path checked.feasible (checked.terminal done), count, ?_⟩
  have base := checked.work_bound
  have phaseCost : (400 * n * m) * runOut.phases ≤ 400 * (n * n * m) := by
    calc
      _ ≤ (400 * n * m) * n := Nat.mul_le_mul_left _ (count.trans (Nat.sub_le _ _))
      _ = _ := by ring
  have once : 1 ≤ n * n := Nat.mul_pos hn hn
  have arcCost : m ≤ n * n * m := by
    calc m = 1 * m := (Nat.one_mul _).symm
         _ ≤ n * n * m := Nat.mul_le_mul_right _ once
  change runOut.work + G.preprocess.2 + n + m + 8 ≤ _
  rw [G.preprocess_work]
  omega

end MathLibrary.NetworkFlow.DinitzExecution
