import MathLibrary.NetworkFlow.CapacityScalingExecution
import MathLibrary.NetworkFlow.CapacityScalingAugmentationSpec
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! # Complete integer scaling phases and operation count -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.CapacityScaling

open EdmondsKarpExecution (State zeroState)
open Network

variable {n m : Nat}

theorem leadingPower_spec (b : ℕ) (base : 2 ≤ b) (upper : ℕ) (positive : 0 < upper) :
    let result := leadingPower b base upper
    result.threshold = b ^ result.exponent ∧
      result.threshold ≤ upper ∧ upper < result.threshold * b ∧
      result.work ≤ 5 * (result.exponent + 1) := by
  induction upper using Nat.strongRecOn with
  | ind u ih =>
      rw [leadingPower]
      split
      · rename_i small
        exact ⟨rfl, positive, by simpa using small, by decide⟩
      · rename_i notSmall
        have bpos : 0 < b := by omega
        have proper : u / b < u := Nat.div_lt_self positive (by omega)
        have quotient : 0 < u / b := by
          exact Nat.div_pos (by omega) bpos
        let prev := leadingPower b base (u / b)
        have hp : prev.threshold = b ^ prev.exponent ∧ prev.threshold ≤ u / b ∧
            u / b < prev.threshold * b ∧ prev.work ≤ 5 * (prev.exponent + 1) :=
          ih (u / b) proper quotient
        refine ⟨?_, (Nat.le_div_iff_mul_le bpos).1 hp.2.1,
          (Nat.div_lt_iff_lt_mul bpos).1 hp.2.2.1, ?_⟩
        · change prev.threshold * b = b ^ (prev.exponent + 1)
          rw [hp.1, pow_succ]
        · change prev.work + 5 ≤ 5 * (prev.exponent + 1 + 1)
          have h := hp.2.2.2
          omega

theorem leadingPower_log (b : ℕ) (base : 2 ≤ b) (upper : ℕ) (positive : 0 < upper) :
    (leadingPower b base upper).exponent = Nat.log b upper := by
  let result := leadingPower b base upper
  have data : result.threshold = b ^ result.exponent ∧ result.threshold ≤ upper ∧
      upper < result.threshold * b ∧ result.work ≤ 5 * (result.exponent + 1) :=
    leadingPower_spec b base upper positive
  have h := Nat.log_eq_of_pow_le_of_lt_pow
    (data.1 ▸ data.2.1) (by rw [pow_succ, ← data.1]; exact data.2.2.1)
  exact h.symm

theorem upperCapacity_bound (cap : Vector ℕ m) (e : Fin m) : cap.get e ≤ upperCapacity cap := by
  have all (labels : List (Fin m)) (h : e ∈ labels) : cap.get e ≤ capacityMaximum cap labels := by
    induction labels with
    | nil => simp at h
    | cons a rest ih =>
        rcases List.mem_cons.mp h with rfl | older
        · exact le_max_left _ _
        · exact (ih older).trans (le_max_right _ _)
  exact all _ (by simp)

private theorem integralCapacity_get (cap : Vector ℕ m) (e : Fin m) :
    (integralCapacity cap).get e = (cap.get e : ℤ) := by
  simp [integralCapacity, Vector.get]

structure StageCorrect (G : IndexedNetwork n m) (cap : Vector ℤ m) (source target : Fin n)
    (d fuel : ℕ) (initial : State ℤ n m) (out : Stage n m) : Prop where
  trace : TransitionRun (BottleneckPush G cap source target d) out.augmentations initial.flow out.state.flow
  feasible : G.network.FeasibleFlow source target (asReal cap) (asReal out.state.flow)
  increase : G.network.flow_value source (asReal initial.flow) + (out.augmentations : ℝ) * d ≤
    G.network.flow_value source (asReal out.state.flow)
  terminal : out.done = true →
    ¬ G.network.ThresholdReachable (asReal cap) (asReal out.state.flow) d source target
  exhausted_fuel : out.done = false → out.augmentations = fuel
  work_bound : out.work ≤ 1 + (23 + 47 * m) * (out.augmentations + 1)

theorem runThreshold_correct (G : IndexedNetwork n m) (cap : Vector ℤ m) (source target : Fin n)
    (distinct : source ≠ target) (d fuel : ℕ) (positive : 0 < d) (state : State ℤ n m)
    (feasible : G.network.FeasibleFlow source target (asReal cap) (asReal state.flow)) :
    StageCorrect G cap source target d fuel state (runThreshold G G.preprocess.1 cap source target d fuel state) := by
  induction fuel generalizing state with
  | zero => exact ⟨.nil _, feasible, by simp [runThreshold], by simp [runThreshold],
      fun _ => rfl, by simp [runThreshold]⟩
  | succ fuel ih =>
      let attempt := trial G G.preprocess.1 cap source target d state
      have correct : TrialCorrect G cap source target d state attempt :=
        trial_correct G cap source target distinct d positive state feasible
      by_cases sent : attempt.sent = true
      · obtain ⟨feasibleAfter, growth⟩ := correct.success sent
        let next := runThreshold G G.preprocess.1 cap source target d fuel attempt.state
        have later : StageCorrect G cap source target d fuel attempt.state next := ih _ feasibleAfter
        simp only [runThreshold, ← show attempt = trial G G.preprocess.1 cap source target d state from rfl,
          if_pos sent]
        refine ⟨.cons (correct.exact_push sent) later.trace, later.feasible, ?_, later.terminal,
          fun h => congrArg (· + 1) (later.exhausted_fuel h), ?_⟩
        · change G.network.flow_value source (asReal state.flow) + ((next.augmentations + 1 : ℕ) : ℝ) * d ≤ _
          push_cast
          rw [add_mul, one_mul]
          have subsequent := later.increase
          linarith
        · change next.work + attempt.work + 4 ≤ 1 + (23 + 47 * m) * (next.augmentations + 1 + 1)
          rw [Nat.mul_succ]
          have w := later.work_bound
          have w' := correct.work_bound
          omega
      · have missing : attempt.sent = false := by
          cases h : attempt.sent
          · rfl
          · exact (sent h).elim
        obtain ⟨same, noPath⟩ := correct.failure missing
        simp only [runThreshold, ← show attempt = trial G G.preprocess.1 cap source target d state from rfl,
          if_neg sent]
        refine ⟨?_, same ▸ feasible, ?_, fun _ => ?_, by simp, ?_⟩
        · change TransitionRun (BottleneckPush G cap source target d) 0 state.flow attempt.state.flow
          rw [same]
          exact .nil _
        · change G.network.flow_value source (asReal state.flow) + ((0 : ℕ) : ℝ) * d ≤
            G.network.flow_value source (asReal attempt.state.flow)
          rw [same, Nat.cast_zero, zero_mul, add_zero]
        · change ¬ G.network.ThresholdReachable (asReal cap) (asReal attempt.state.flow) d source target
          rwa [same]
        · change attempt.work + 4 ≤ 1 + (23 + 47 * m) * (0 + 1)
          rw [Nat.zero_add, Nat.mul_one]
          have h := correct.work_bound
          omega

/-- The actual stage necessarily stops below the strict augmentation bound if its
initial gap is strictly below b times the number of arcs times the threshold.

Math Workspace anchor: h-cc4557c83ac34bab -/
theorem threshold_stage_count (G : IndexedNetwork n m) (cap : Vector ℤ m) (source target : Fin n)
    (distinct : source ≠ target) (d b : ℕ) (positive : 0 < d) (state : State ℤ n m)
    (feasible : G.network.FeasibleFlow source target (asReal cap) (asReal state.flow)) (upper : ℝ)
    (upper_bound : ∀ f, G.network.FeasibleFlow source target (asReal cap) f → G.network.flow_value source f ≤ upper)
    (initial_gap : upper - G.network.flow_value source (asReal state.flow) < ((b * m : ℕ) : ℝ) * d) :
    let out := runThreshold G G.preprocess.1 cap source target d (b * m) state
    StageCorrect G cap source target d (b * m) state out ∧ out.done = true ∧ out.augmentations < b * m := by
  let out := runThreshold G G.preprocess.1 cap source target d (b * m) state
  have proof : StageCorrect G cap source target d (b * m) state out :=
    runThreshold_correct G cap source target distinct d (b * m) positive state feasible
  have count : out.augmentations < b * m := by
    by_contra tooMany
    have nat : b * m ≤ out.augmentations := Nat.le_of_not_gt tooMany
    have real : ((b * m : ℕ) : ℝ) ≤ (out.augmentations : ℝ) := by exact_mod_cast nat
    have steps := mul_le_mul_of_nonneg_right real (Nat.cast_nonneg d)
    have reaches := proof.increase
    have upper := upper_bound _ proof.feasible
    linarith
  have done : out.done = true := by
    cases h : out.done
    · have exactCount := proof.exhausted_fuel h
      omega
    · rfl
  exact ⟨proof, done, count⟩

private theorem cutoff_gap (G : IndexedNetwork n m) (cap : Vector ℤ m) (source target : Fin n)
    (b d : ℕ) (base : 2 ≤ b) (positive : 0 < d) (arcs : 0 < m)
    (flow : Vector ℤ m)
    (feasible : G.network.FeasibleFlow source target (asReal cap) (asReal flow))
    (stopped : ¬ G.network.ThresholdReachable (asReal cap) (asReal flow) (↑(b * d : ℕ) : ℝ) source target) :
    ∃ upper : ℝ,
      (∀ f, G.network.FeasibleFlow source target (asReal cap) f → G.network.flow_value source f ≤ upper) ∧
      upper - G.network.flow_value source (asReal flow) < ((b * m : ℕ) : ℝ) * d := by
  let S := G.network.threshold_source_set (asReal cap) (asReal flow) (↑(b * d : ℕ) : ℝ) source
  have inside : source ∈ S := G.network.mem_threshold_source_set.mpr .refl
  have outside : target ∉ S := fun h => stopped (G.network.mem_threshold_source_set.mp h)
  let gap := G.network.cut_capacity (asReal cap) S
  refine ⟨gap, fun _ hf => G.network.flow_value_le_cut_capacity hf inside outside, ?_⟩
  have bound :=
    G.network.integer_threshold_residual_cut_bound cap.get flow.get source target (b * d)
      (Nat.mul_pos (by omega) positive) feasible stopped
  change G.network.cost_residual_network.cut_capacity
    (cost_residual_capacity (fun _ => 0) (asReal cap) (asReal flow)) S ≤ _ at bound
  rw [G.network.residual_cut_identity feasible inside outside, Fintype.card_fin] at bound
  change G.network.cut_capacity (asReal cap) S - G.network.flow_value source (asReal flow) < _
  have mpos : 0 < (m : ℝ) := by exact_mod_cast arcs
  push_cast at bound ⊢
  linarith [show (m : ℝ) * ((b : ℝ) * d - 1) < (b : ℝ) * m * d by
    calc
      _ = (b : ℝ) * m * d - m := by ring
      _ < _ := sub_lt_self _ mpos]


/-- The executable sequence for the given initial threshold exhausts every stage,
including the last one at threshold one, and carries the bounds through the actual cuts. -/
theorem runStages_correct (G : IndexedNetwork n m) (cap : Vector ℤ m) (source target : Fin n)
    (distinct : source ≠ target) (b : ℕ) (base : 2 ≤ b) (arcs : 0 < m) (q : ℕ)
    (state : State ℤ n m) (feasible : G.network.FeasibleFlow source target (asReal cap) (asReal state.flow))
    (upper : ℝ) (upper_bound : ∀ f, G.network.FeasibleFlow source target (asReal cap) f →
      G.network.flow_value source f ≤ upper)
    (starting_gap : upper - G.network.flow_value source (asReal state.flow) <
      ((b * m : ℕ) : ℝ) * ((b ^ q : ℕ) : ℝ)) :
    let out := runStages G G.preprocess.1 cap source target b (q + 1) (b ^ q) state
    out.done = true ∧ G.network.IsMaximumFlow source target (asReal cap) (asReal out.state.flow) ∧
      out.stages = q + 1 ∧ out.augmentations ≤ b * m * (q + 1) ∧
      out.work ≤ (6 + (23 + 47 * m) * (b * m)) * (q + 1) := by
  induction q generalizing state upper with
  | zero =>
      let current := runThreshold G G.preprocess.1 cap source target 1 (b * m) state
      have gap : upper - G.network.flow_value source (asReal state.flow) <
          ((b * m : ℕ) : ℝ) * (1 : ℕ) := by simpa [pow_zero] using starting_gap
      obtain ⟨correct, done, count⟩ :=
        threshold_stage_count G cap source target distinct 1 b (by decide) state feasible upper upper_bound gap
      have stops := correct.terminal done
      have optimal : G.network.IsMaximumFlow source target (asReal cap) (asReal current.state.flow) := by
        refine ⟨correct.feasible, ?_⟩
        apply G.network.optimal_of_integer_threshold_one cap.get current.state.flow.get source target correct.feasible
        simpa only [Nat.cast_one] using stops
      have result : runStages G G.preprocess.1 cap source target b (0 + 1) (b ^ 0) state =
          ⟨current.state, true, 1, current.augmentations, current.work + 5⟩ := by
        rw [pow_zero, runStages]
        change (if current.done then _ else _) = _
        rw [if_pos done]
        rfl
      rw [result]
      have count' : current.augmentations + 1 ≤ b * m := count
      have allowed : (23 + 47 * m) * (current.augmentations + 1) ≤ (23 + 47 * m) * (b * m) :=
        Nat.mul_le_mul_left _ count'
      have w : current.work ≤ 1 + (23 + 47 * m) * (current.augmentations + 1) := correct.work_bound
      exact ⟨rfl, optimal, rfl, by simpa using count.le, by simpa only [Nat.zero_add, Nat.mul_one] using
        (show current.work + 5 ≤ 6 + (23 + 47 * m) * (b * m) by omega)⟩
  | succ q ih =>
      let d := b ^ (q + 1)
      have positive : 0 < d := Nat.pow_pos (by omega)
      let current := runThreshold G G.preprocess.1 cap source target d (b * m) state
      obtain ⟨correct, done, count⟩ :=
        threshold_stage_count G cap source target distinct d b positive state feasible
          upper upper_bound starting_gap
      have oldLevel : b * b ^ q = d := by simp [d, pow_succ, Nat.mul_comm b]
      have lowPositive : 0 < b ^ q := Nat.pow_pos (by omega)
      have stops := correct.terminal done
      obtain ⟨newUpper, newUpperBound, newGap⟩ := cutoff_gap G cap source target b (b ^ q) base lowPositive arcs
          current.state.flow correct.feasible (by rw [oldLevel]; exact stops)
      let below := runStages G G.preprocess.1 cap source target b (q + 1) (b ^ q) current.state
      obtain ⟨restDone, restOptimal, restStages, restCount, restWork⟩ :=
        ih current.state correct.feasible newUpper newUpperBound newGap
      have division : d / b = b ^ q := by
        rw [show d = b ^ q * b from pow_succ b q, Nat.mul_div_left _ (by omega : 0 < b)]
      have result : runStages G G.preprocess.1 cap source target b (q + 1 + 1) d state =
          ⟨below.state, below.done, below.stages + 1,
            below.augmentations + current.augmentations, below.work + current.work + 5⟩ := by
        rw [runStages]
        change (if current.done then _ else _) = _
        rw [if_pos done, if_neg (Nat.succ_ne_zero q), division]
      change let out := runStages G G.preprocess.1 cap source target b (q + 1 + 1) d state
        out.done = true ∧ G.network.IsMaximumFlow source target (asReal cap) (asReal out.state.flow) ∧
        out.stages = q + 1 + 1 ∧ out.augmentations ≤ b * m * (q + 1 + 1) ∧
        out.work ≤ (6 + (23 + 47 * m) * (b * m)) * (q + 1 + 1)
      rw [result]
      have nPhases : below.stages = q + 1 := restStages
      have restN : below.augmentations ≤ b * m * (q + 1) := restCount
      have restW : below.work ≤ (6 + (23 + 47 * m) * (b * m)) * (q + 1) := restWork
      have currentCount : current.augmentations + 1 ≤ b * m := count
      have curW : current.work ≤ 1 + (23 + 47 * m) * (current.augmentations + 1) := correct.work_bound
      have allowed : (23 + 47 * m) * (current.augmentations + 1) ≤ (23 + 47 * m) * (b * m) :=
        Nat.mul_le_mul_left _ currentCount
      refine ⟨restDone, restOptimal, ?_, ?_, ?_⟩
      · change below.stages + 1 = q + 1 + 1
        rw [nPhases]
      · change below.augmentations + current.augmentations ≤ b * m * (q + 1 + 1)
        rw [Nat.mul_succ]
        omega
      · change below.work + current.work + 5 ≤ (6 + (23 + 47 * m) * (b * m)) * (q + 1 + 1)
        rw [Nat.mul_succ]
        omega

private theorem zeroFlow (n m : ℕ) : asReal (zeroState (K := ℤ) n m).flow = 0 := by
  funext e
  simp [asReal, zeroState, Vector.get]

private theorem capacity_cast (cap : Vector ℕ m) :
    asReal (integralCapacity cap) = fun e => (cap.get e : ℝ) := by
  funext e
  simp [asReal, integralCapacity_get]

private theorem value_upper_bound (G : IndexedNetwork n m) (cap : Vector ℕ m) (source target : Fin n)
    (distinct : source ≠ target) (f : Fin m → ℝ)
    (feasible : G.network.FeasibleFlow source target (asReal (integralCapacity cap)) f) :
    G.network.flow_value source f ≤ (m : ℝ) * (upperCapacity cap : ℝ) := by
  have sourceBound := G.network.flow_value_le_cut_capacity feasible (S := {source})
    (by simp) (by simpa using distinct.symm)
  refine sourceBound.trans ?_
  unfold cut_capacity
  rw [capacity_cast]
  calc
    ∑ e ∈ G.network.leaving {source}, (cap.get e : ℝ) ≤
      ∑ _ ∈ G.network.leaving {source}, (upperCapacity cap : ℝ) := by
        exact Finset.sum_le_sum fun e _ => by exact_mod_cast upperCapacity_bound cap e
    _ = ((G.network.leaving {source}).card : ℝ) * (upperCapacity cap : ℝ) := by
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show (G.network.leaving {source}).card ≤ m from
        by simpa using Finset.card_le_univ (G.network.leaving {source}))) (Nat.cast_nonneg _)

/-- General base version: the actual algorithm uses the leading base power, and its
number of stages is one plus the logarithm when the capacity maximum is positive. -/
theorem solveBase_correct (G : IndexedNetwork n m) (cap : Vector ℕ m) (source target : Fin n)
    (distinct : source ≠ target) (b : ℕ) (base : 2 ≤ b) :
    let out := solveBase G cap source target b base
    out.done = true ∧ G.network.IsMaximumFlow source target (asReal (integralCapacity cap)) (asReal out.state.flow) ∧
      out.stages = (if upperCapacity cap = 0 then 0 else Nat.log b (upperCapacity cap) + 1) ∧
      out.augmentations ≤ b * m * out.stages ∧
      out.work ≤ 2 * n + 18 * m + 8 + (11 + (23 + 47 * m) * (b * m)) * out.stages := by
  let upper := upperCapacity cap
  let u := integralCapacity cap
  let initial := zeroState (K := ℤ) n m
  have zero := zeroFlow n m
  have feasible : G.network.FeasibleFlow source target (asReal u) (asReal initial.flow) := by
    change G.network.FeasibleFlow source target (asReal (integralCapacity cap))
      (asReal (zeroState (K := ℤ) n m).flow)
    rw [capacity_cast, zero]
    simp [FeasibleFlow, divergence, outflow, inflow]
  have ub := value_upper_bound G cap source target distinct
  by_cases h : upper = 0
  · have result : solveBase G cap source target b base = ⟨initial, true, 0, 0, n + 6 * m + 3⟩ := by
      rw [solveBase, if_pos (show upperCapacity cap = 0 from h)]
    rw [result]
    refine ⟨rfl, ⟨feasible, ?_⟩, ?_, by simp, ?_⟩
    · intro f hf
      have z := ub f hf
      rw [show upperCapacity cap = 0 from h] at z
      change G.network.flow_value source f ≤ G.network.flow_value source (asReal (zeroState (K := ℤ) n m).flow)
      rw [zero]
      simpa [flow_value, divergence, outflow, inflow] using z
    · simp [show upperCapacity cap = 0 from h]
    · change n + 6 * m + 3 ≤ 2 * n + 18 * m + 8 + (11 + (23 + 47 * m) * (b * m)) * 0
      rw [Nat.mul_zero]
      omega
  · have positive : 0 < upper := Nat.pos_of_ne_zero h
    have nonempty : 0 < m := by
      by_contra hm
      have eq : m = 0 := by omega
      subst m
      exact h (by simp [upper, upperCapacity, capacityMaximum])
    let seed := leadingPower b base upper
    let exponent := seed.exponent
    obtain ⟨power, _, height, seedWork⟩ := leadingPower_spec b base upper positive
    have equality : seed.threshold = b ^ exponent := power
    have higher : upper < seed.threshold * b := height
    have costSeed : seed.work ≤ 5 * (exponent + 1) := seedWork
    have gap : (m : ℝ) * (upper : ℝ) - G.network.flow_value source (asReal initial.flow) <
        ((b * m : ℕ) : ℝ) * ((b ^ exponent : ℕ) : ℝ) := by
      change (m : ℝ) * (upper : ℝ) - G.network.flow_value source (asReal (zeroState (K := ℤ) n m).flow) < _
      rw [zero]
      have flowZero : G.network.flow_value source 0 = 0 := by simp [flow_value, divergence, outflow, inflow]
      rw [flowZero, sub_zero, ← equality]
      have realHeight : (upper : ℝ) < (seed.threshold : ℝ) * b := by exact_mod_cast higher
      have mult := mul_lt_mul_of_pos_left realHeight (show (0 : ℝ) < m by exact_mod_cast nonempty)
      push_cast
      convert mult using 1
      ring
    let stages := runStages G G.preprocess.1 u source target b (exponent + 1) (b ^ exponent) initial
    obtain ⟨done, maximum, count, attempts, usedWork⟩ :=
      runStages_correct G u source target distinct b base nonempty exponent initial feasible
        ((m : ℝ) * upper) ub gap
    have result : solveBase G cap source target b base =
        { stages with work := stages.work + G.preprocess.2 + n + 7 * m + seed.work + 8 } := by
      rw [solveBase, if_neg (show upperCapacity cap ≠ 0 from h)]
      have threshold : (leadingPower b base (upperCapacity cap)).threshold = b ^ exponent := equality
      simp only [threshold]
      rfl
    have logEq : exponent = Nat.log b (upperCapacity cap) := leadingPower_log b base upper positive
    have count' : stages.stages = exponent + 1 := count
    have work' : stages.work ≤ (6 + (23 + 47 * m) * (b * m)) * (exponent + 1) := usedWork
    rw [result]
    refine ⟨done, maximum, ?_, ?_, ?_⟩
    · change stages.stages = _
      rw [count', logEq, if_neg (show upperCapacity cap ≠ 0 from h)]
    · change stages.augmentations ≤ b * m * stages.stages
      rw [count']
      exact attempts
    · change stages.work + G.preprocess.2 + n + 7 * m + seed.work + 8 ≤
        2 * n + 18 * m + 8 + (11 + (23 + 47 * m) * (b * m)) * stages.stages
      rw [G.preprocess_work, count', add_mul]
      have expanded : (6 + (23 + 47 * m) * (b * m)) * (exponent + 1) =
          6 * (exponent + 1) + ((23 + 47 * m) * (b * m)) * (exponent + 1) := add_mul _ _ _
      rw [expanded] at work'
      omega

/-- Complete binary capacity scaling from zero flow. With positive maximum capacity
the loop has exactly one plus the binary logarithm stages, returns an integer maximum
even against real competitors, and satisfies the full indexed operation bound.

Math Workspace anchor: h-cc4557c83ac34bab -/
theorem solve_complete (G : IndexedNetwork n m) (cap : Vector ℕ m) (source target : Fin n)
    (distinct : source ≠ target) :
    let out := solve G cap source target
    out.done = true ∧ G.network.IsMaximumFlow source target (fun e => (cap.get e : ℝ)) (asReal out.state.flow) ∧
      (upperCapacity cap = 0 →
        out.stages = 0 ∧ out.augmentations = 0 ∧ asReal out.state.flow = 0 ∧ out.work ≤ n + 6 * m + 3) ∧
      (0 < upperCapacity cap →
        out.stages = Nat.log 2 (upperCapacity cap) + 1 ∧
          out.augmentations ≤ 2 * m * (Nat.log 2 (upperCapacity cap) + 1) ∧
          out.work ≤ 500 * m * (n + m) * (Nat.log 2 (upperCapacity cap) + 1)) := by
  let out := solve G cap source target
  obtain ⟨done, optimal, staged, attempts, cost⟩ :=
    solveBase_correct G cap source target distinct 2 (by decide)
  refine ⟨done, ?_, ?_, ?_⟩
  · rwa [capacity_cast] at optimal
  · intro zero
    change out.stages = 0 ∧ out.augmentations = 0 ∧ asReal out.state.flow = 0 ∧ out.work ≤ n + 6 * m + 3
    rw [show out = solveBase G cap source target 2 (by decide) from rfl, solveBase, if_pos zero]
    exact ⟨rfl, rfl, zeroFlow n m, le_rfl⟩
  · intro positive
    let k := Nat.log 2 (upperCapacity cap) + 1
    have stages : out.stages = k := by
      simpa only [if_neg (Nat.ne_of_gt positive)] using staged
    have p : 0 < m := by
      by_contra hm
      have e : m = 0 := by omega
      subst m
      simp [upperCapacity, capacityMaximum] at positive
    have pn : 0 < n := Nat.zero_lt_of_lt source.isLt
    have pk : 0 < k := Nat.succ_pos _
    have hcost : out.work ≤ 2 * n + 18 * m + 8 + (11 + (23 + 47 * m) * (2 * m)) * k := by
      change out.work ≤ 2 * n + 18 * m + 8 + (11 + (23 + 47 * m) * (2 * m)) * out.stages at cost
      rwa [stages] at cost
    have mSquared : m ≤ m * m := by
      calc
        m = m * 1 := (Nat.mul_one m).symm
        _ ≤ m * m := Nat.mul_le_mul_left _ p
    have perStage : 11 + (23 + 47 * m) * (2 * m) ≤ 151 * (m * m) := by
      calc
        _ = 11 + 46 * m + 94 * (m * m) := by ring
        _ ≤ _ := by omega
    have boundedStages : (11 + (23 + 47 * m) * (2 * m)) * k ≤ 151 * (m * (n + m) * k) := by
      have h : m * m ≤ m * (n + m) := Nat.mul_le_mul_left _ (by omega)
      calc
        _ ≤ (151 * (m * (n + m))) * k :=
          Nat.mul_le_mul_right _ (perStage.trans (Nat.mul_le_mul_left _ h))
        _ = _ := by ring
    have initCharge : 2 * n + 18 * m + 8 ≤ 26 * (n + m) := by omega
    have terms : n + m ≤ m * (n + m) * k := by
      calc
        n + m = 1 * (n + m) * 1 := by simp
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ p) pk
    change out.stages = k ∧ out.augmentations ≤ 2 * m * k ∧ out.work ≤ 500 * m * (n + m) * k
    refine ⟨stages, ?_, ?_⟩
    · change out.augmentations ≤ 2 * m * out.stages at attempts
      rwa [stages] at attempts
    · rw [show 500 * m * (n + m) * k = 500 * (m * (n + m) * k) by ring]
      omega

end MathLibrary.NetworkFlow.CapacityScaling
