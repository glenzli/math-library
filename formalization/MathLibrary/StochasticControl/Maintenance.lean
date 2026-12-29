import MathLibrary.StochasticControl.FiniteHorizon

/-! The two-round maintenance model and its open-loop and randomized variants. -/

namespace MathLibrary.StochasticControl.Maintenance

noncomputable section

/-- For states, `false` is good and `true` is broken. For actions, they mean wait and repair. -/
def failure_probability : Bool → Bool → ℝ
  | false, false => 1 / 4
  | false, true => 0
  | true, false => 1
  | true, true => 1 / 4

private def binary_law (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) : Distribution Bool where
  weight x := if x then q else 1 - q
  nonneg x := by cases x <;> simp [hq, sub_nonneg.mpr hq']
  sum_eq_one := by
    rw [Fintype.sum_bool]
    change q + (1 - q) = 1
    ring

private theorem mean_binary_law (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (f : Bool → ℝ) :
    (binary_law q hq hq').mean f = (1 - q) * f false + q * f true := by
  rw [Distribution.mean, Fintype.sum_bool]
  exact add_comm _ _

def stage (repairCost : ℝ) : Stage Bool where
  Action _ := Bool
  actionFintype _ := inferInstance
  actionNonempty _ := inferInstance
  transition x a := binary_law (failure_probability x a)
    (by cases x <;> cases a <;> norm_num [failure_probability])
    (by cases x <;> cases a <;> norm_num [failure_probability])
  cost _ a := if a then repairCost else 0

@[simp] private theorem stage_cost (k : ℝ) (x a : Bool) :
    (stage k).cost x a = if a then k else 0 := rfl

@[simp] private theorem stage_mean (k : ℝ) (x a : Bool) (f : Bool → ℝ) :
    ((stage k).transition x a).mean f =
      (1 - failure_probability x a) * f false + failure_probability x a * f true := by
  simp only [stage, mean_binary_law]

def terminal (x : Bool) : ℝ := if x then 12 else 0

private theorem bellman_eq_min (k : ℝ) (f : Bool → ℝ) (x : Bool) :
    (stage k).bellman f x =
      min ((stage k).action_value f x false) ((stage k).action_value f x true) := by
  refine le_antisymm (le_min ((stage k).bellman_le f x false) ((stage k).bellman_le f x true)) ?_
  obtain ⟨a, ha⟩ := (stage k).exists_minimizer f x
  rw [← ha]
  cases a
  · exact min_le_left _ _
  · exact min_le_right _ _

private theorem last_action_value (x a : Bool) :
    (stage 4).action_value terminal x a = (if a then 4 else 0) + 12 * failure_probability x a := by
  simp [Stage.action_value, terminal]
  ring

/-- Math Workspace anchor: h-f0df99faeb973b8b

The optimal one-round costs for a good and a broken device. -/
theorem last_values (x : Bool) : value terminal [stage 4] x = if x then 7 else 3 := by
  change (stage 4).bellman terminal x = _
  cases x <;> norm_num [bellman_eq_min, last_action_value, failure_probability, min_def]

/-- Math Workspace anchor: h-f0df99faeb973b8b

The last-round minimizer is unique in each state. -/
theorem last_action_minimizes (x a : Bool) :
    (stage 4).action_value terminal x a = value terminal [stage 4] x ↔ a = x := by
  cases x <;> cases a <;> norm_num [last_action_value, last_values, failure_probability]

def last_policy : MarkovPolicy [stage 4] := ⟨id, PUnit.unit⟩

theorem last_policy_is_greedy : last_policy.IsGreedy terminal := by
  refine ⟨fun x => ?_, trivial⟩
  change (stage 4).action_value terminal x x = value terminal [stage 4] x
  exact (last_action_minimizes x x).mpr rfl

private theorem first_action_value (k : ℝ) (x a : Bool) :
    (stage k).action_value (value terminal [stage 4]) x a =
      (if a then k else 0) + 3 + 4 * failure_probability x a := by
  simp [Stage.action_value, last_values]
  ring

private theorem wait_value (k : ℝ) (x : Bool) :
    (stage k).action_value (value terminal [stage 4]) x false = if x then 7 else 4 := by
  cases x <;> norm_num [first_action_value, failure_probability]

private theorem repair_value (k : ℝ) (x : Bool) :
    (stage k).action_value (value terminal [stage 4]) x true = k + if x then 4 else 3 := by
  cases x <;> norm_num [first_action_value, failure_probability]
  ring

/-- Math Workspace anchor: h-65a63f06098328d1

The two initial values when the first repair has price `k`. -/
theorem first_values (k : ℝ) :
    value terminal [stage k, stage 4] false = min 4 (k + 3) ∧
    value terminal [stage k, stage 4] true = min 7 (k + 4) := by
  change (stage k).bellman (value terminal [stage 4]) false = _ ∧
    (stage k).bellman (value terminal [stage 4]) true = _
  simp [bellman_eq_min, wait_value, repair_value]

def repair_threshold (x : Bool) : ℝ := if x then 3 else 1

/-- Math Workspace anchor: h-65a63f06098328d1

Below the threshold, repair minimizes. Above it, waiting minimizes. At equality both do. -/
theorem first_action_minimizes (k : ℝ) (x a : Bool) :
    (stage k).action_value (value terminal [stage 4]) x a = value terminal [stage k, stage 4] x ↔
      if a then k ≤ repair_threshold x else repair_threshold x ≤ k := by
  cases x <;> cases a <;>
    simp only [wait_value, repair_value, (first_values k).1, (first_values k).2, repair_threshold,
      Bool.false_eq_true, ↓reduceIte]
  all_goals
    rw [eq_comm]
    first
    | rw [min_eq_left_iff]
    | rw [min_eq_right_iff]
    constructor <;> (intro h; linarith)

/-- An arbitrary initial randomization followed by the optimal last action table. -/
def first_mixed_policy (k : ℝ) (x : Bool) (μ : Distribution Bool) :
    PolicyTree [stage k, stage 4] x := ⟨μ, fun _ y => last_policy.to_tree y⟩

theorem first_mixed_cost (k : ℝ) (x : Bool) (μ : Distribution Bool) :
    (first_mixed_policy k x μ).expected_cost terminal =
      μ.mean ((stage k).action_value (value terminal [stage 4]) x) := by
  rw [PolicyTree.expected_cost_cons]
  change μ.mean (fun a => (stage k).cost x a +
    ((stage k).transition x a).mean fun y => (last_policy.to_tree y).expected_cost terminal) = _
  simp only [last_policy_is_greedy.expected_cost_eq]
  rfl

/-- Math Workspace anchor: h-65a63f06098328d1

With optimal continuation, a mixture is optimal exactly when each supported action minimizes. -/
theorem first_mixed_policy_optimal_iff (k : ℝ) (x : Bool) (μ : Distribution Bool) :
    (first_mixed_policy k x μ).expected_cost terminal = value terminal [stage k, stage 4] x ↔
      ∀ a : Bool, 0 < μ.weight a → if a then k ≤ repair_threshold x else repair_threshold x ≤ k := by
  rw [first_mixed_cost, ← sub_eq_zero]
  rw [← μ.mean_const (value terminal [stage k, stage 4] x), ← Distribution.mean_sub]
  change μ.mean (gap terminal (stage k) [stage 4] x) = 0 ↔ _
  rw [μ.mean_eq_zero_iff (fun a => gap_nonneg terminal (stage k) [stage 4] x a)]
  simp only [gap, sub_eq_zero, first_action_minimizes]

/-- Math Workspace anchor: h-65a63f06098328d1

Even with arbitrary continuation, a strictly inferior initial action cannot get positive mass. -/
theorem optimal_first_action (k : ℝ) (x : Bool) (p : PolicyTree [stage k, stage 4] x)
    (hp : p.expected_cost terminal = value terminal [stage k, stage 4] x)
    (a : Bool) (ha : 0 < p.1.weight a) :
    if a then k ≤ repair_threshold x else repair_threshold x ≤ k :=
  (first_action_minimizes k x a).mp ((p.optimal_iff_greedy_on_reachable terminal).mp hp a ha).1

def feedback_policy : MarkovPolicy [stage 4, stage 4] := ⟨fun _ => false, last_policy⟩

/-- Math Workspace anchor: h-f0df99faeb973b8b

Waiting first, then waiting only in the good state, attains the indicated values. -/
theorem feedback_cost (x : Bool) :
    (feedback_policy.to_tree x).expected_cost terminal = value terminal [stage 4, stage 4] x ∧
    value terminal [stage 4, stage 4] x = if x then 7 else 4 := by
  have hg : feedback_policy.IsGreedy terminal :=
    ⟨fun y => (first_action_minimizes 4 y false).mpr (by cases y <;> norm_num [repair_threshold]),
      last_policy_is_greedy⟩
  refine ⟨hg.expected_cost_eq x, ?_⟩
  cases x <;> norm_num [(first_values 4).1, (first_values 4).2, min_def]

/-- Math Workspace anchor: h-f0df99faeb973b8b

Direct accounting of maintenance and terminal loss from a good device. -/
theorem feedback_expected_components :
    (feedback_policy.to_tree false).expect
      (fun ⟨a, x, b, _, _⟩ => (stage 4).cost false a + (stage 4).cost x b) = 1 ∧
    (feedback_policy.to_tree false).expect
      (fun ⟨_, _, _, y, _⟩ => terminal y) = 3 := by
  constructor <;>
    norm_num [feedback_policy, last_policy, MarkovPolicy.to_tree, PolicyTree.expect,
      failure_probability, terminal]

/-- Math Workspace anchor: h-e6b457869059f3e4

Changing the first action only at a broken start preserves the good-start value and raises
the broken-start cost from seven to eight. -/
theorem altered_feedback (x : Bool) :
    (first_mixed_policy 4 x (Distribution.dirac x)).expected_cost terminal = if x then 8 else 4 := by
  rw [first_mixed_cost, Distribution.mean_dirac]
  cases x <;> norm_num [wait_value, repair_value]

/-- An open-loop sequence fixes both actions before either transition occurs. -/
def fixed_policy (a b : Bool) : MarkovPolicy [stage 4, stage 4] :=
  ⟨fun _ => a, ⟨fun _ => b, PUnit.unit⟩⟩

/-- Math Workspace anchor: h-f0df99faeb973b8b

A broken device that is never serviced is still broken at delivery. -/
theorem always_wait_broken_cost :
    ((fixed_policy false false).to_tree true).expected_cost terminal = 12 := by
  norm_num [fixed_policy, MarkovPolicy.to_tree, PolicyTree.expected_cost, PolicyTree.expect,
    Trajectory.total_cost, failure_probability, terminal]

def fixed_failure (a b : Bool) : ℝ :=
  ((fixed_policy a b).to_tree false).expect (fun ⟨_, _, _, y, _⟩ => if y then 1 else 0)

def fixed_cost (a b : Bool) : ℝ := ((fixed_policy a b).to_tree false).expected_cost terminal

def fixed_maintenance (a b : Bool) : ℝ :=
  ((fixed_policy a b).to_tree false).expect
    (fun ⟨a₀, x, a₁, _, _⟩ => (stage 4).cost false a₀ + (stage 4).cost x a₁)

/-- Math Workspace anchor: h-4b352a92cb719037

Exact failure probabilities, repair charges, and total costs for all four fixed action sequences. -/
theorem fixed_table (a b : Bool) : (fixed_failure a b, fixed_maintenance a b, fixed_cost a b) =
    match a, b with
    | false, false => (7 / 16, 0, 21 / 4)
    | false, true => (1 / 16, 4, 19 / 4)
    | true, false => (1 / 4, 4, 7)
    | true, true => (0, 8, 8) := by
  cases a <;> cases b <;>
    norm_num [fixed_failure, fixed_maintenance, fixed_cost, fixed_policy, MarkovPolicy.to_tree,
      PolicyTree.expected_cost, PolicyTree.expect, Trajectory.total_cost, failure_probability, terminal]

/-- Math Workspace anchor: h-4b352a92cb719037

Independent advance randomization cannot improve upon the best fixed sequence, while feedback
improves the cost by three quarters. -/
theorem fixed_mixture_minimum :
    IsLeast (Set.range fun μ : Distribution (Bool × Bool) =>
      μ.mean fun p => fixed_cost p.1 p.2) (19 / 4) ∧
    (19 / 4 : ℝ) - (feedback_policy.to_tree false).expected_cost terminal = 3 / 4 := by
  have hCost (a b : Bool) : 19 / 4 ≤ fixed_cost a b := by
    have h := congrArg (fun row => row.2.2) (fixed_table a b)
    cases a <;> cases b <;> norm_num at h ⊢ <;> linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨Distribution.dirac (false, true), ?_⟩
    simpa only [Distribution.mean_dirac] using congrArg (fun row => row.2.2) (fixed_table false true)
  · rintro _ ⟨μ, rfl⟩
    have h := μ.mean_nonneg (fun p => sub_nonneg.mpr (hCost p.1 p.2))
    rw [Distribution.mean_sub, Distribution.mean_const] at h
    exact sub_nonneg.mp h
  · rw [(feedback_cost false).1, (feedback_cost false).2]
    norm_num

end

end MathLibrary.StochasticControl.Maintenance
