import MathLibrary.NetworkFlow.DinitzBlockingExecution

/-! # Correctness and amortized work of one executable blocking phase -/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.DinitzBlockingExecution

open DinitzCursor IndexedPathAugmentation Network Quiver

variable {n m : Nat}

private theorem addUsage_value (used : PhaseFlow ℝ m) (a : ResidualLabel m) (r : ℝ) :
    phaseValue (addUsage used a r) = Function.update (phaseValue used) a (phaseValue used a + r) := by
  funext b
  cases a <;> cases b <;> simp [addUsage, phaseValue, set_get, Function.update_apply]

theorem updateUsage_matches (used : PhaseFlow ℝ m) (r : ℝ) (labels : List (ResidualLabel m)) :
    phaseValue (updateUsage used r labels).1 =
      phaseValue used + (Network.countedPathUpdate 0 r
        (labels.map (Sum.inl : ResidualLabel m → ResidualLabel m ⊕ ResidualLabel m))).1 := by
  induction labels with
  | nil => simp [updateUsage, Network.countedPathUpdate]
  | cons a rest ih =>
      simp only [updateUsage, addUsage_value, ih, List.map_cons, Network.countedPathUpdate]
      funext b
      by_cases eq : b = a
      · subst b
        simp [Pi.add_apply, add_assoc]
      · simp [Pi.add_apply, Function.update_of_ne eq]

private theorem trim_entries (state : Cursor n m) (v : Fin n) (a : ResidualLabel m)
    (rest : List (ResidualLabel m)) (row : state.rows.get v = a :: rest) :
    entries (replaceRow state v rest) ≤ entries state := by
  unfold entries
  apply Finset.sum_le_sum
  intro w _
  rw [replaceRow_get]
  by_cases eq : v = w
  · subst w
    rw [if_pos rfl, row, List.length_cons]
    exact Nat.le_succ _
  · rw [if_neg eq]

private theorem event_entries (G : IndexedNetwork n m) (live : ResidualLabel m → Bool)
    (source target : Fin n) (state : Cursor n m) (move : Move n m)
    (h : Event G live source target state move) :
    match move with
    | .halt _ next => entries next ≤ entries state
    | .advance next => entries next ≤ entries state := by
  cases h with
  | found | exhausted | inconsistent | push => exact le_rfl
  | skip a remaining row _ => exact trim_entries state _ a remaining row
  | backtrack a rest remaining stack emptyRow notTarget row =>
      exact trim_entries (setDead state (current G source state.stack)) _ a remaining row

private theorem run_entries (G : IndexedNetwork n m) (live : ResidualLabel m → Bool)
    (source target : Fin n) (fuel : Nat) (state : Cursor n m) :
    entries (DinitzCursor.run G live source target fuel state).cursor ≤ entries state := by
  induction fuel generalizing state with
  | zero => exact le_rfl
  | succ fuel ih =>
      have event := step_event G live source target state
      cases actual : step G live source target state with
      | halt reason next =>
          have less := event_entries G live source target state (.halt reason next) (actual ▸ event)
          simpa only [DinitzCursor.run, actual] using less
      | advance next =>
          have less := event_entries G live source target state (.advance next) (actual ▸ event)
          simpa only [DinitzCursor.run, actual] using (ih next).trans less

private theorem slack_criterion [DecidableLT ℝ] (cap flow : Vector ℝ m)
    (used : PhaseFlow ℝ m) (a : ResidualLabel m) :
    slackOpen cap flow used a = true ↔
      phaseValue used a < cost_residual_capacity (fun _ => 0) cap.get flow.get a := by
  cases a <;> simp [slackOpen, phaseValue, cost_residual_capacity]

private theorem layer_path (G : IndexedNetwork n m) (cap flow : Vector ℝ m) (used : PhaseFlow ℝ m)
    (source : Fin n) (limit : Nat) (keep live : ResidualLabel m → Bool)
    (layer : ∀ a, keep a = true → G.network.LayeredResidualArc cap.get flow.get source limit a)
    (slack : ∀ a, live a = true →
      phaseValue used a < cost_residual_capacity (fun _ => 0) cap.get flow.get a)
    (labels : List (ResidualLabel m)) (trail : Trail G keep live source labels) :
    let H := G.network.cost_residual_network
    let remaining := G.network.layerRemaining cap.get flow.get source limit (phaseValue used)
    ∃ p : H.CapacityResidualPath remaining 0 source (current G source labels),
      H.capacityPathLabels p = labels.map (Sum.inl : ResidualLabel m → ResidualLabel m ⊕ ResidualLabel m) := by
  let H := G.network.cost_residual_network
  let remaining := G.network.layerRemaining cap.get flow.get source limit (phaseValue used)
  letI := H.cost_residual_quiver (fun _ => 0) remaining 0
  induction trail with
  | nil => exact ⟨Path.nil, rfl⟩
  | @push rest previous a belongs openArc tail ih =>
      obtain ⟨p, hp⟩ := ih
      have h := G.network.pos_layerRemaining_iff.mpr ⟨layer a belongs, slack a openArc⟩
      let last : H.CapacityResidualArrow remaining 0 (current G source rest)
          (G.network.cost_residual_network.head a) :=
        ⟨.inl a, by simpa [cost_residual_capacity] using h, tail, rfl⟩
      refine ⟨p.cons last, ?_⟩
      change Sum.inl a :: H.capacityPathLabels p = Sum.inl a :: rest.map Sum.inl
      rw [hp]

private theorem kept_slack {G : IndexedNetwork n m} {keep live : ResidualLabel m → Bool}
    {source : Fin n} {labels : List (ResidualLabel m)} (trail : Trail G keep live source labels)
    (a : ResidualLabel m) (ha : a ∈ labels) : keep a = true ∧ live a = true := by
  induction trail with
  | nil => simp at ha
  | push path b kept openArc tail ih =>
      rcases List.mem_cons.mp ha with rfl | previous
      · exact ⟨kept, openArc⟩
      · exact ih previous

private theorem real_push (G : IndexedNetwork n m) [DecidableLT ℝ] [DecidableLE ℝ]
    (cap flow : Vector ℝ m) (source target : Fin n) (limit : Nat) (used : PhaseFlow ℝ m)
    (keep : ResidualLabel m → Bool)
    (oldLayer : ∀ a, keep a = true → G.network.LayeredResidualArc cap.get flow.get source limit a)
    (feasible : G.network.LayerFlowFeasible cap.get flow.get source target limit (phaseValue used))
    (labels : List (ResidualLabel m))
    (trail : Trail G keep (slackOpen cap flow used) source labels)
    (atTarget : current G source labels = target)
    (r : ℝ) (amount : (leastSlack (currentSlack cap flow used) labels).1 = some r) :
    G.network.DinitzLayerPush cap.get flow.get source target limit
      (phaseValue used) (phaseValue (updateUsage used r labels).1) := by
  let H := G.network.cost_residual_network
  let remaining := G.network.layerRemaining cap.get flow.get source limit (phaseValue used)
  letI := H.cost_residual_quiver (fun _ => 0) remaining 0
  obtain ⟨p0, matches0⟩ := layer_path G cap flow used source limit keep (slackOpen cap flow used)
    oldLayer (fun a h => (slack_criterion cap flow used a).mp h) labels trail
  have labelled : ∃ p : H.CapacityResidualPath remaining 0 source target,
      H.capacityPathLabels p = labels.map Sum.inl := by
    rw [← atTarget]
    exact ⟨p0, matches0⟩
  obtain ⟨p, labelsEq⟩ := labelled
  have pathShortest := G.network.layer_slack_path_is_shortest p
  obtain ⟨lower, a, usedArc, exactMinimum⟩ := leastSlack_real (currentSlack cap flow used) labels r amount
  have equalsCapacity (a : ResidualLabel m) (ha : a ∈ labels) :
      currentSlack cap flow used a = cost_residual_capacity (fun _ => 0) remaining 0 (.inl a) := by
    have kept := (kept_slack trail a ha).1
    change currentSlack cap flow used a = remaining a - 0
    rw [sub_zero]
    change slack cap flow a - phaseValue used a =
      G.network.layerRemaining cap.get flow.get source limit (phaseValue used) a
    rw [real_slack, layerRemaining, if_pos (oldLayer a kept)]
  have ha : Sum.inl a ∈ H.capacityPathLabels p := by rw [labelsEq]; exact List.mem_map_of_mem usedArc
  have attained : cost_residual_capacity (fun _ => 0) remaining 0 (.inl a) = r :=
    (equalsCapacity a usedArc).symm.trans exactMinimum
  have positive : 0 < r := attained ▸ H.label_positive_capacity p (.inl a) ha
  have nonnegative (a : ResidualLabel m) : 0 ≤ remaining a := by
    change 0 ≤ G.network.layerRemaining cap.get flow.get source limit (phaseValue used) a
    by_cases belongs : G.network.LayeredResidualArc cap.get flow.get source limit a
    · rw [layerRemaining, if_pos belongs]
      exact sub_nonneg.mpr (feasible.1 a).2
    · rw [layerRemaining, if_neg belongs]
  have zeroFeasible : H.FeasibleFlow source target remaining 0 := by
    simp [FeasibleFlow, divergence, outflow, inflow, nonnegative]
  let increment := H.augmented_flow p r
  have step : H.ShortestBottleneckStep remaining source target 0 increment := by
    refine ⟨zeroFeasible, p, r, pathShortest, positive, ?_, ⟨_, ha, attained⟩, rfl⟩
    intro b hb
    rw [labelsEq] at hb
    obtain ⟨label, inPath, rfl⟩ := List.mem_map.mp hb
    exact (lower label inPath).trans_eq (equalsCapacity label inPath)
  refine ⟨feasible, increment, ?_, step⟩
  rw [updateUsage_matches, ← labelsEq, H.countedPathUpdate_eq_augmentation]

private theorem slack_monotone {G : IndexedNetwork n m} [DecidableLT ℝ]
    {cap flow : Vector ℝ m} {source target : Fin n} {limit : Nat} {before after : PhaseFlow ℝ m}
    (push : G.network.DinitzLayerPush cap.get flow.get source target limit (phaseValue before) (phaseValue after)) :
    ∀ a, slackOpen cap flow after a = true → slackOpen cap flow before a = true := by
  obtain ⟨_, d, added, step⟩ := push
  have feasible := G.network.cost_residual_network.shortestBottleneckStep_feasible step
  intro a h
  have newer := (slack_criterion cap flow after a).mp h
  have mon : phaseValue before a ≤ phaseValue after a := by
    rw [added]
    exact le_add_of_nonneg_right (feasible.1 a).1
  exact (slack_criterion cap flow before a).mpr (mon.trans_lt newer)

structure TrialCorrect (G : IndexedNetwork n m) (cap flow : Vector ℝ m) (source target : Fin n)
    (limit : Nat) (keep : ResidualLabel m → Bool) [DecidableLT ℝ]
    (state : State ℝ n m) (next : Trial ℝ n m) : Prop where
  valid : Valid G keep (slackOpen cap flow next.state.used) source target next.state.cursor
  entries_le : entries next.state.cursor ≤ entries state.cursor
  work_bound : next.work + 48 * entries next.state.cursor ≤ 48 * entries state.cursor + (39 * limit + 30)
  success : next.pushed = true →
    G.network.DinitzLayerPush cap.get flow.get source target limit (phaseValue state.used) (phaseValue next.state.used)
  failure : next.pushed = false → next.state.used = state.used ∧
    ¬ Relation.ReflTransGen (G.network.LayerSlackStep cap.get flow.get source limit (phaseValue state.used))
      source target

/-- A real cursor search either closes the current layer graph or performs exactly the
greedy old-layer bottleneck push. The amortized charge includes its actual flow writes.

Math Workspace anchor: h-2375ae9189aec749 -/
theorem trial_real (G : IndexedNetwork n m) [DecidableLT ℝ] [DecidableLE ℝ]
    (cap flow : Vector ℝ m) (source target : Fin n) (hst : source ≠ target)
    (ranks : Vector Nat n) (limit : Nat) (finite : limit < n)
    (cache : ∀ v, ranks.get v = G.network.residualRank cap.get flow.get source v)
    (state : State ℝ n m)
    (valid : Valid G (layerMask G cap flow ranks limit) (slackOpen cap flow state.used)
      source target state.cursor)
    (budget : entries state.cursor ≤ 2 * m)
    (feasible : G.network.LayerFlowFeasible cap.get flow.get source target limit (phaseValue state.used)) :
    TrialCorrect G cap flow source target limit (layerMask G cap flow ranks limit)
      state (trial G cap flow source target limit state) := by
  let keep := layerMask G cap flow ranks limit
  let live := slackOpen cap flow state.used
  let found := search G live source target limit (2 * m) state.cursor
  obtain ⟨nextValid, debit, work, depth, result⟩ :=
    search_old_layer G cap flow state.used ranks source target limit (2 * m) finite cache state.cursor valid budget
  have entriesLe : entries found.cursor ≤ entries state.cursor :=
    run_entries G live source target _ (restart state.cursor)
  rcases result with yes | no
  · let labels := found.cursor.stack
    have nonempty : labels ≠ [] := by
      intro h
      have atTarget : current G source labels = target := yes.2
      rw [h, current] at atTarget
      exact hst atTarget
    let amount := currentSlack cap flow state.used
    let scan := leastSlack amount labels
    have amountExists : ∃ r, scan.1 = some r := by
      cases selected : scan.1 with
      | none => exact (nonempty ((leastSlack_none amount labels).mp selected)).elim
      | some r => exact ⟨r, rfl⟩
    obtain ⟨r, selected⟩ := amountExists
    let update := updateUsage state.used r labels
    have trialValue : trial G cap flow source target limit state =
        ⟨⟨restart found.cursor, update.1⟩, true, found.work + scan.2 + 2 * update.2 + 6⟩ := by
      change advanceOnStack cap flow state.used found = _
      rw [advanceOnStack, if_pos (show found.reason = .found from yes.1)]
      dsimp only
      have h : (leastSlack (currentSlack cap flow state.used) found.cursor.stack).1 = some r := selected
      rw [h]
    have actual := real_push G cap flow source target limit state.used keep
      (fun a h => (layerMask_exact G cap flow source ranks limit finite cache a).mp h)
      feasible labels nextValid.path yes.2 r selected
    have future := restart_valid nextValid (slack_monotone actual)
    have hdebit : found.moves + 2 * entries found.cursor ≤
        2 * entries state.cursor + labels.length := debit
    have hwork : found.work ≤ 24 * (found.moves + 1) := work
    have hdepth : labels.length ≤ limit := depth
    have hscan : scan.2 ≤ 5 * labels.length := leastSlack_work amount labels
    have hwrite : update.2 = 5 * labels.length := updateUsage_work state.used r labels
    rw [trialValue]
    refine ⟨future, entriesLe, ?_, fun _ => actual, by simp⟩
    change found.work + scan.2 + 2 * update.2 + 6 + 48 * entries found.cursor ≤ _
    omega
  · have notFound : found.reason ≠ .found := by rw [show found.reason = .exhausted from no.1]; decide
    have trialValue : trial G cap flow source target limit state =
        ⟨⟨found.cursor, state.used⟩, false, found.work + 6⟩ := by
      change advanceOnStack cap flow state.used found = _
      rw [advanceOnStack, if_neg notFound]
    have hdebit : found.moves + 2 * entries found.cursor ≤
        2 * entries state.cursor + found.cursor.stack.length := debit
    have empty : found.cursor.stack = [] := no.2.1
    have hwork : found.work ≤ 24 * (found.moves + 1) := work
    rw [empty, List.length_nil] at hdebit
    rw [trialValue]
    refine ⟨nextValid, entriesLe, ?_, by simp, fun _ => ⟨rfl, no.2.2⟩⟩
    change found.work + 6 + 48 * entries found.cursor ≤ _
    omega


structure RunCorrect (G : IndexedNetwork n m) (cap flow : Vector ℝ m) (source target : Fin n)
    (limit fuel : Nat) (keep : ResidualLabel m → Bool) [DecidableLT ℝ]
    (state : State ℝ n m) (out : Execution ℝ n m) : Prop where
  steps : TransitionRun (G.network.DinitzLayerPush cap.get flow.get source target limit)
    out.pushes (phaseValue state.used) (phaseValue out.state.used)
  valid : Valid G keep (slackOpen cap flow out.state.used) source target out.state.cursor
  feasible : G.network.LayerFlowFeasible cap.get flow.get source target limit (phaseValue out.state.used)
  terminal : out.blocked = true →
    G.network.LayerBlockingFlow cap.get flow.get source target limit (phaseValue out.state.used)
  exhausted_fuel : out.blocked = false → out.pushes = fuel
  work_bound : out.work + 48 * entries out.state.cursor ≤
    1 + 48 * entries state.cursor + (39 * limit + 34) * (out.pushes + 1)

/-- Each actual prefix is a sequence of greedy layer pushes, with work charged against
the initial cursor rows and the actual number of successful pushes. -/
theorem run_real (G : IndexedNetwork n m) [DecidableLT ℝ] [DecidableLE ℝ]
    (cap flow : Vector ℝ m) (source target : Fin n) (hst : source ≠ target) (ranks : Vector Nat n)
    (limit : Nat) (finite : limit < n)
    (cache : ∀ v, ranks.get v = G.network.residualRank cap.get flow.get source v)
    (fuel : Nat) (state : State ℝ n m)
    (valid : Valid G (layerMask G cap flow ranks limit) (slackOpen cap flow state.used)
      source target state.cursor)
    (budget : entries state.cursor ≤ 2 * m)
    (feasible : G.network.LayerFlowFeasible cap.get flow.get source target limit (phaseValue state.used)) :
    RunCorrect G cap flow source target limit fuel (layerMask G cap flow ranks limit)
      state (run G cap flow source target limit fuel state) := by
  induction fuel generalizing state with
  | zero => exact ⟨.nil _, valid, feasible, by simp [run], fun _ => rfl, by simp [run]⟩
  | succ fuel ih =>
      let attempt := trial G cap flow source target limit state
      have correct : TrialCorrect G cap flow source target limit (layerMask G cap flow ranks limit)
          state attempt := trial_real G cap flow source target hst ranks limit finite cache state valid budget feasible
      by_cases pushed : attempt.pushed = true
      · have step := correct.success pushed
        let next := run G cap flow source target limit fuel attempt.state
        have rest : RunCorrect G cap flow source target limit fuel (layerMask G cap flow ranks limit)
            attempt.state next :=
          ih attempt.state correct.valid (correct.entries_le.trans budget)
            (G.network.layerPush_preserves_feasible step)
        simp only [run, ← show attempt = trial G cap flow source target limit state from rfl, if_pos pushed]
        refine ⟨.cons step rest.steps, rest.valid, rest.feasible, rest.terminal,
          fun h => congrArg (· + 1) (rest.exhausted_fuel h), ?_⟩
        change next.work + attempt.work + 4 + 48 * entries next.state.cursor ≤
          1 + 48 * entries state.cursor + (39 * limit + 34) * (next.pushes + 1 + 1)
        rw [Nat.mul_succ]
        have before := correct.work_bound
        have later := rest.work_bound
        omega
      · have notPushed : attempt.pushed = false := by
          cases h : attempt.pushed
          · rfl
          · exact (pushed h).elim
        obtain ⟨same, noPath⟩ := correct.failure notPushed
        simp only [run, ← show attempt = trial G cap flow source target limit state from rfl, if_neg pushed]
        refine ⟨?_, correct.valid, same ▸ feasible, fun _ => ?_, by simp, ?_⟩
        · change TransitionRun (G.network.DinitzLayerPush cap.get flow.get source target limit)
            0 (phaseValue state.used) (phaseValue attempt.state.used)
          rw [same]
          exact .nil _
        · change G.network.LayerBlockingFlow cap.get flow.get source target limit (phaseValue attempt.state.used)
          rw [same]
          exact ⟨feasible.1, feasible.2.1, feasible.2.2, noPath⟩
        · change attempt.work + 4 + 48 * entries attempt.state.cursor ≤
            1 + 48 * entries state.cursor + (39 * limit + 34) * (0 + 1)
          rw [Nat.zero_add, Nat.mul_one]
          have h := correct.work_bound
          omega

private theorem decreasing_slack (G : IndexedNetwork n m) (cap flow : Vector ℝ m)
    (source target : Fin n) (limit : Nat) {a b : ResidualLabel m → ℝ} {k : ℕ}
    (h : TransitionRun (G.network.DinitzLayerPush cap.get flow.get source target limit) k a b) :
    k + (G.network.slackLayerLabels cap.get flow.get source limit b).card ≤
      (G.network.slackLayerLabels cap.get flow.get source limit a).card := by
  induction h with
  | nil => simp
  | cons step _ tail =>
      have lost := G.network.layerPush_slack_count_lt step
      omega

theorem initial_flow (G : IndexedNetwork n m) [DecidableLT ℝ] (rows : IndexedNetwork.Rows n m)
    (cap flow : Vector ℝ m) (ranks : Vector Nat n) (limit : Nat) :
    phaseValue (initial G rows cap flow ranks limit).used = 0 := by
  funext a
  cases a <;> simp [initial, phaseValue, Vector.get]

private theorem initial_feasible (G : IndexedNetwork n m) [DecidableLT ℝ] (cap flow : Vector ℝ m)
    (source target : Fin n) (ranks : Vector Nat n) (limit : Nat)
    (feasible : G.network.FeasibleFlow source target cap.get flow.get) :
    G.network.LayerFlowFeasible cap.get flow.get source target limit
      (phaseValue (initial G G.preprocess.1 cap flow ranks limit).used) := by
  rw [initial_flow]
  have slack (a : ResidualLabel m) : 0 ≤ cost_residual_capacity (fun _ => 0) cap.get flow.get a := by
    cases a with
    | inl e => exact sub_nonneg.mpr (feasible.1 e).2
    | inr e => simpa [cost_residual_capacity] using (feasible.1 e).1
  simp [LayerFlowFeasible, divergence, outflow, inflow, slack]

/-- A complete executable phase starts from zero label usage, performs at most m bottleneck
pushes, and terminates with a genuine blocking flow of the original old-layer graph.

Math Workspace anchor: h-2375ae9189aec749 -/
theorem block_correct (G : IndexedNetwork n m) [DecidableLT ℝ] [DecidableLE ℝ]
    (cap flow : Vector ℝ m) (source target : Fin n) (hst : source ≠ target)
    (ranks : Vector Nat n) (limit : Nat) (finite : limit < n)
    (cache : ∀ v, ranks.get v = G.network.residualRank cap.get flow.get source v)
    (feasible : G.network.FeasibleFlow source target cap.get flow.get) :
    let result := block G G.preprocess.1 cap flow ranks source target limit
    result.blocked = true ∧
      G.network.LayerBlockingFlow cap.get flow.get source target limit (phaseValue result.state.used) ∧
      TransitionRun (G.network.DinitzLayerPush cap.get flow.get source target limit)
        result.pushes 0 (phaseValue result.state.used) ∧ result.pushes ≤ m ∧
      result.work ≤ 3 * n + 136 * m + 9 + (39 * limit + 34) * (m + 1) := by
  let start := initial G G.preprocess.1 cap flow ranks limit
  let out := run G cap flow source target limit (m + 1) start
  let keep := layerMask G cap flow ranks limit
  have valid : Valid G keep (slackOpen cap flow start.used) source target start.cursor :=
    initial_valid G keep _ source target
  have budget : entries start.cursor ≤ 2 * m := initial_entries G keep
  have checked : RunCorrect G cap flow source target limit (m + 1) keep start out :=
    run_real G cap flow source target hst ranks limit finite cache (m + 1)
      start valid budget (initial_feasible G cap flow source target ranks limit feasible)
  have fewer := decreasing_slack G cap flow source target limit checked.steps
  have all : (G.network.slackLayerLabels cap.get flow.get source limit (phaseValue start.used)).card ≤ m := by
    simpa using G.network.slackLayerLabels_card_le cap.get flow.get source limit (phaseValue start.used)
  have count : out.pushes ≤ m := by omega
  have done : out.blocked = true := by
    cases status : out.blocked
    · have impossible := checked.exhausted_fuel status
      omega
    · rfl
  have zero : phaseValue start.used = 0 := initial_flow G G.preprocess.1 cap flow ranks limit
  have steps := checked.steps
  rw [zero] at steps
  refine ⟨done, checked.terminal done, steps, count, ?_⟩
  have work := checked.work_bound
  have rounds : (39 * limit + 34) * (out.pushes + 1) ≤ (39 * limit + 34) * (m + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right count 1)
  change out.work + 3 * n + 40 * m + 8 ≤ _
  omega

end MathLibrary.NetworkFlow.DinitzBlockingExecution
