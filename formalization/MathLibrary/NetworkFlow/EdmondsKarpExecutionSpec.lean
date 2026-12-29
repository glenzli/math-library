import MathLibrary.NetworkFlow.EdmondsKarpExecution
import Mathlib.Tactic.Ring

/-! # Correctness and total operation count of the indexed Edmonds–Karp solver -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.EdmondsKarpExecution

open Quiver Network IndexedPathAugmentation

variable {n m : Nat}

private theorem label_count {V E : Type*} (G : Network V E) {cap f : E → ℝ} {s t : V}
    (p : G.CapacityResidualPath cap f s t) :
    letI := G.cost_residual_quiver (fun _ => 0) cap f
    (G.capacityPathLabels p).length = p.length := by
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  induction p with
  | nil => rfl
  | cons p a ih =>
      change (a.val :: G.capacityPathLabels p).length = (p.cons a).length
      simp [ih]

private theorem minimal_vertices {V E : Type*} (G : Network V E) {cap f : E → ℝ} {s t : V}
    (p : G.CapacityResidualPath cap f s t) :
    letI := G.cost_residual_quiver (fun _ => 0) cap f
    (∀ q : G.CapacityResidualPath cap f s t, p.length ≤ q.length) →
      p.vertices.Nodup ∧
        ∀ v ∈ p.vertices, ∃ j ≤ p.length, G.residual_distance cap f s v = (j : ℕ∞) := by
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  induction p with
  | nil =>
      intro minimum
      refine ⟨by simp, fun v hv => ?_⟩
      have same : v = s := by simpa using hv
      subst v
      exact ⟨0, le_rfl, G.residual_distance_eq_of_length_minimal Path.nil minimum⟩
  | @cons v w p a ih =>
      intro minimum
      have prefixMin (q : G.CapacityResidualPath cap f s v) : p.length ≤ q.length := by
        simpa using minimum (q.cons a)
      obtain ⟨unique, onPrefix⟩ := ih prefixMin
      have atEnd := G.residual_distance_eq_of_length_minimal (p.cons a) minimum
      refine ⟨?_, ?_⟩
      · rw [Path.vertices_cons, List.concat_eq_append, List.nodup_append]
        refine ⟨unique, by simp, ?_⟩
        intro u hu x hx same
        have equal : x = w := by simpa using hx
        subst x
        subst u
        obtain ⟨k, bound, distance⟩ := onPrefix w hu
        have impossible : k = p.length + 1 := by
          have h := distance.symm.trans atEnd
          rw [Path.length_cons] at h
          exact_mod_cast h
        omega
      · intro u hu
        rcases (Path.mem_vertices_cons p a).mp hu with previous | rfl
        · obtain ⟨j, bound, distance⟩ := onPrefix u previous
          exact ⟨j, bound.trans (Nat.le_succ _), distance⟩
        · exact ⟨(p.cons a).length, le_rfl, atEnd⟩

/-- A labelled walk that attains the actual residual distance is a simple shortest path. -/
theorem shortest_of_distance {V E : Type*} (G : Network V E) {cap f : E → ℝ} {s t : V}
    (p : G.CapacityResidualPath cap f s t) :
    letI := G.cost_residual_quiver (fun _ => 0) cap f
    G.residual_distance cap f s t = p.length → G.IsShortestAugmentingPath p := by
  letI := G.cost_residual_quiver (fun _ => 0) cap f
  intro distance
  have minimum (q : G.CapacityResidualPath cap f s t) : p.length ≤ q.length := by
    have h := G.residual_distance_le_length q
    rw [distance] at h
    exact_mod_cast h
  exact ⟨(minimal_vertices G p minimum).1, fun q _ => minimum q⟩

structure TrialCorrect (G : IndexedNetwork n m) (cap : Vector ℝ m) (source target : Fin n)
    (state : State ℝ n m) (out : Trial ℝ n m) : Prop where
  work_bound : out.work ≤ 19 + 47 * m
  success : out.sent = true →
    G.network.ShortestBottleneckStep cap.get source target state.flow.get out.state.flow.get
  failure : out.sent = false → out.state.flow = state.flow ∧
    ¬ Nonempty (G.network.CapacityResidualPath cap.get state.flow.get source target)

/-- Every successful loop round performs the full bottleneck augmentation on the shortest
path that its actual breadth-first search chose. A failed round witnesses residual nonreachability.

Math Workspace anchor: h-5bd29d0fa2b1eb43 -/
theorem trial_real (G : IndexedNetwork n m) [DecidableLT ℝ] [DecidableLE ℝ]
    (cap : Vector ℝ m) (source target : Fin n) (hst : source ≠ target) (state : State ℝ n m)
    (feasible : G.network.FeasibleFlow source target cap.get state.flow.get) :
    TrialCorrect G cap source target state (trial G G.preprocess.1 cap source target state) := by
  letI := G.network.cost_residual_quiver (fun _ => 0) cap.get state.flow.get
  let live := IndexedNetwork.residualOpen cap state.flow
  let searched := AdjacencyBFS.search G G.preprocess.1 live source state.visits
  let route := AdjacencyBFS.recover G source target searched.table
  have searchWork : searched.work + route.2 ≤ 15 + 37 * m :=
    AdjacencyBFS.search_and_recover_work G cap state.flow source target state.visits
  obtain ⟨reachable, unreachable⟩ :=
    AdjacencyBFS.recover_shortest G cap state.flow source target state.visits
  by_cases found : searched.table.Seen target
  · obtain ⟨p, compute, distance⟩ := reachable found
    have shortest := shortest_of_distance G.network p distance
    let labels := G.network.capacityPathLabels p
    have recovered : route.1 = some labels := congrArg Prod.fst compute
    have len : labels.length ≤ m := by
      simpa using G.network.shortest_path_label_count_le shortest
    have nonempty : labels ≠ [] := by
      intro e
      have count : labels.length = p.length := label_count G.network p
      rw [e, List.length_nil] at count
      have hz : G.network.residual_distance cap.get state.flow.get source target = 0 := by
        rw [distance, ← count]
        rfl
      exact hst (G.network.eq_of_residual_distance_zero hz)
    let amount := slack cap state.flow
    let scan := leastSlack amount labels
    have rExists : ∃ r, scan.1 = some r := by
      cases choice : scan.1 with
      | none => exact (nonempty ((leastSlack_none amount labels).mp choice)).elim
      | some r => exact ⟨r, rfl⟩
    obtain ⟨r, least⟩ := rExists
    let updated := updateFlow state.flow r labels
    have trialValue : trial G G.preprocess.1 cap source target state =
        ⟨⟨updated.1, searched.table⟩, true, searched.work + route.2 + 4 + scan.2 + updated.2⟩ := by
      change advanceOnRoute cap state.flow searched route = _
      rw [advanceOnRoute, recovered]
      dsimp only
      have least' : (leastSlack (slack cap state.flow) labels).1 = some r := least
      rw [least']
    obtain ⟨minimum, a, used, attained⟩ := leastSlack_real amount labels r least
    have capEquals : cost_residual_capacity (fun _ => 0) cap.get state.flow.get a = r :=
      (real_slack cap state.flow a).symm.trans attained
    have positive : 0 < r := capEquals ▸ G.network.label_positive_capacity p a used
    have changed : updated.1.get = G.network.augmented_flow p r :=
      (updateFlow_matches state.flow r labels).trans (G.network.countedPathUpdate_eq_augmentation p r)
    have scanWork : scan.2 ≤ 5 * labels.length := leastSlack_work amount labels
    have updateWork : updated.2 = 5 * labels.length := updateFlow_work state.flow r labels
    rw [trialValue]
    refine ⟨?_, fun _ => ?_, by simp⟩
    · change searched.work + route.2 + 4 + scan.2 + updated.2 ≤ 19 + 47 * m
      omega
    · exact ⟨feasible, p, r, shortest, positive,
        fun b hb => (minimum b hb).trans_eq (real_slack cap state.flow b),
        ⟨a, used, capEquals⟩, changed⟩
  · obtain ⟨compute, noPath⟩ := unreachable found
    have recovered : route.1 = none := congrArg Prod.fst compute
    have trialValue : trial G G.preprocess.1 cap source target state =
        ⟨⟨state.flow, searched.table⟩, false, searched.work + route.2 + 4⟩ := by
      change advanceOnRoute cap state.flow searched route = _
      rw [advanceOnRoute, recovered]
    rw [trialValue]
    exact ⟨by change searched.work + route.2 + 4 ≤ 19 + 47 * m; omega, by simp,
      fun _ => ⟨rfl, fun ⟨path⟩ => noPath path⟩⟩

structure RunCorrect (G : IndexedNetwork n m) (cap : Vector ℝ m) (source target : Fin n)
    (fuel : Nat) (initial : State ℝ n m) (out : Execution ℝ n m) : Prop where
  steps : TransitionRun (G.network.ShortestBottleneckStep cap.get source target)
    out.augmentations initial.flow.get out.state.flow.get
  feasible : G.network.FeasibleFlow source target cap.get out.state.flow.get
  terminal : out.done = true → ¬ Nonempty (G.network.CapacityResidualPath cap.get out.state.flow.get source target)
  exhausted_fuel : out.done = false → out.augmentations = fuel
  work_bound : out.work ≤ 1 + (23 + 47 * m) * (out.augmentations + 1)

/-- The executable finite prefix records its actual flow changes and operations, including
the unsuccessful search when one occurs. -/
theorem run_real (G : IndexedNetwork n m) [DecidableLT ℝ] [DecidableLE ℝ]
    (cap : Vector ℝ m) (source target : Fin n) (hst : source ≠ target) (fuel : Nat)
    (state : State ℝ n m) (feasible : G.network.FeasibleFlow source target cap.get state.flow.get) :
    RunCorrect G cap source target fuel state (run G G.preprocess.1 cap source target fuel state) := by
  induction fuel generalizing state with
  | zero =>
      exact ⟨.nil _, feasible, by simp [run], fun _ => rfl, by simp [run]⟩
  | succ fuel ih =>
      let attempt := trial G G.preprocess.1 cap source target state
      have correctness : TrialCorrect G cap source target state attempt :=
        trial_real G cap source target hst state feasible
      by_cases sent : attempt.sent = true
      · have step := correctness.success sent
        let next := run G G.preprocess.1 cap source target fuel attempt.state
        have rest : RunCorrect G cap source target fuel attempt.state next :=
          ih attempt.state (G.network.shortestBottleneckStep_feasible step)
        simp only [run, ← show attempt = trial G G.preprocess.1 cap source target state from rfl,
          if_pos sent]
        refine ⟨.cons step rest.steps, rest.feasible, rest.terminal,
          fun h => congrArg (· + 1) (rest.exhausted_fuel h), ?_⟩
        change next.work + attempt.work + 4 ≤ 1 + (23 + 47 * m) * (next.augmentations + 1 + 1)
        have w := rest.work_bound
        have a := correctness.work_bound
        rw [Nat.mul_succ]
        omega
      · have notSent : attempt.sent = false := by
          cases h : attempt.sent
          · rfl
          · exact (sent h).elim
        obtain ⟨flows, noPath⟩ := correctness.failure notSent
        simp only [run, ← show attempt = trial G G.preprocess.1 cap source target state from rfl,
          if_neg sent]
        refine ⟨?_, flows ▸ feasible, fun _ => ?_, by simp, ?_⟩
        · change TransitionRun (G.network.ShortestBottleneckStep cap.get source target)
            0 state.flow.get attempt.state.flow.get
          rw [flows]
          exact .nil _
        · change ¬ Nonempty (G.network.CapacityResidualPath cap.get attempt.state.flow.get source target)
          rwa [flows]
        · change attempt.work + 4 ≤ 1 + (23 + 47 * m) * (0 + 1)
          have h := correctness.work_bound
          rw [Nat.zero_add, Nat.mul_one]
          omega

theorem zeroState_flow (n m : Nat) : (zeroState (K := ℝ) n m).flow.get = 0 := by
  funext e
  simp [zeroState, Vector.get]

theorem zeroState_feasible (G : IndexedNetwork n m) (cap : Vector ℝ m) (source target : Fin n)
    (capacities : ∀ e, 0 ≤ cap.get e) :
    G.network.FeasibleFlow source target cap.get (zeroState (K := ℝ) n m).flow.get := by
  rw [zeroState_flow]
  simp [Network.FeasibleFlow, Network.divergence, Network.outflow, Network.inflow, capacities]

/-- From zero flow, the actual solver terminates at a maximum flow within the shortest
augmentation bound. The full counted work includes preallocation and the final search.

Math Workspace anchor: h-5bd29d0fa2b1eb43 -/
theorem solve_correct (G : IndexedNetwork n m) [DecidableLT ℝ] [DecidableLE ℝ]
    (cap : Vector ℝ m) (source target : Fin n) (hst : source ≠ target)
    (capacities : ∀ e, 0 ≤ cap.get e) :
    let out := solve G cap source target
    out.done = true ∧ G.network.IsMaximumFlow source target cap.get out.state.flow.get ∧
      out.augmentations ≤ augmentationLimit n m ∧
      out.work ≤ 2 * n + 12 * m + 9 + (23 + 47 * m) * (augmentationLimit n m + 1) := by
  let initial : State ℝ n m := zeroState n m
  have feasible : G.network.FeasibleFlow source target cap.get initial.flow.get :=
    zeroState_feasible G cap source target capacities
  let runOut := run G G.preprocess.1 cap source target (augmentationLimit n m + 1) initial
  have valid : RunCorrect G cap source target (augmentationLimit n m + 1) initial runOut :=
    run_real G cap source target hst _ initial feasible
  have steps := G.network.edmondsKarp_augmentation_count_le valid.steps
  have within : runOut.augmentations ≤ augmentationLimit n m := by
    simpa [augmentationLimit] using steps
  have done : runOut.done = true := by
    cases h : runOut.done
    · have used := valid.exhausted_fuel h
      omega
    · rfl
  have terminal := valid.terminal done
  have bound := valid.work_bound
  have budget : (23 + 47 * m) * (runOut.augmentations + 1) ≤
      (23 + 47 * m) * (augmentationLimit n m + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right within 1)
  refine ⟨done, G.network.isMaximumFlow_of_no_capacity_path valid.feasible terminal, within, ?_⟩
  change runOut.work + G.preprocess.2 + n + m + 8 ≤ _
  rw [G.preprocess_work]
  omega

/-- The complete run takes at most a constant multiple of n + m + nm² operations
and at most 2m(4n+1) successful augmentations under the exact arithmetic cost model.

Math Workspace anchor: h-5bd29d0fa2b1eb43 -/
theorem solve_work (G : IndexedNetwork n m) [DecidableLT ℝ] [DecidableLE ℝ]
    (cap : Vector ℝ m) (source target : Fin n) (hst : source ≠ target)
    (capacities : ∀ e, 0 ≤ cap.get e) :
    (solve G cap source target).work ≤ 1000 * (n + m + n * m * m) := by
  have cost := (solve_correct G cap source target hst capacities).2.2.2
  have vertex : 0 < n := Nat.zero_lt_of_lt source.isLt
  by_cases noArcs : m = 0
  · subst m
    simp [augmentationLimit] at cost ⊢
    omega
  · have arc : 0 < m := Nat.pos_of_ne_zero noArcs
    have atLeast : 1 ≤ n * m := Nat.mul_pos vertex arc
    have four : 4 * n + 1 ≤ 5 * n := by omega
    have ten : augmentationLimit n m ≤ 10 * (n * m) := by
      calc
        2 * m * (4 * n + 1) ≤ 2 * m * (5 * n) := Nat.mul_le_mul_left _ four
        _ = 10 * (n * m) := by ring
    have rounds : augmentationLimit n m + 1 ≤ 11 * (n * m) := by omega
    have perRound : 23 + 47 * m ≤ 70 * m := by omega
    have loops : (23 + 47 * m) * (augmentationLimit n m + 1) ≤ 770 * (n * m * m) := by
      calc
        _ ≤ (70 * m) * (11 * (n * m)) := Nat.mul_le_mul perRound rounds
        _ = _ := by ring
    omega

/-- Complete executable form of the shortest-augmentation theorem. The cost includes
the initial shared allocations and the last failed search.

Math Workspace anchor: h-5bd29d0fa2b1eb43 -/
theorem solve_complete (G : IndexedNetwork n m) [DecidableLT ℝ] [DecidableLE ℝ]
    (cap : Vector ℝ m) (source target : Fin n) (hst : source ≠ target)
    (capacities : ∀ e, 0 ≤ cap.get e) :
    let out := solve G cap source target
    out.done = true ∧
      TransitionRun (G.network.ShortestBottleneckStep cap.get source target)
        out.augmentations 0 out.state.flow.get ∧
      G.network.IsMaximumFlow source target cap.get out.state.flow.get ∧
      out.augmentations ≤ 10 * n * m ∧ out.work ≤ 1000 * (n + m + n * m * m) := by
  let out := solve G cap source target
  obtain ⟨done, maximum, count, _⟩ := solve_correct G cap source target hst capacities
  have steps := (run_real G cap source target hst (augmentationLimit n m + 1)
    (zeroState n m) (zeroState_feasible G cap source target capacities)).steps
  have actual : TransitionRun (G.network.ShortestBottleneckStep cap.get source target)
      out.augmentations 0 out.state.flow.get := by
    rwa [zeroState_flow] at steps
  have bound : augmentationLimit n m ≤ 10 * n * m := by
    have hn : 0 < n := Nat.zero_lt_of_lt source.isLt
    calc
      2 * m * (4 * n + 1) ≤ 2 * m * (5 * n) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  exact ⟨done, actual, maximum, count.trans bound, solve_work G cap source target hst capacities⟩

end MathLibrary.NetworkFlow.EdmondsKarpExecution
