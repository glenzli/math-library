import MathLibrary.StochasticControl.RiskSensitiveResidualExercises

/-! The original two-action risk versus arithmetic-average comparison. -/

open Filter
open scoped Topology

namespace MathLibrary.StochasticControl.ExponentialRisk

open AverageCost Discounted

noncomputable section

def choiceStateCost (x : Bool) : ℝ := if x then 2 else 0

def choiceActionRow (a : Bool) : Distribution Bool :=
  if a then Distribution.bernoulli (1 / 4) (by norm_num) (by norm_num)
  else Distribution.bernoulli (1 / 2) (by norm_num) (by norm_num)

/-- Math Workspace anchor: h-7b49bbdb49cce9ba

The actual two-action stage uses the textbook base costs, charges and transition laws. -/
def actionChoiceRiskStage : Stage Bool where
  Action _ := Bool
  actionFintype _ := inferInstance
  actionNonempty _ := inferInstance
  transition _ a := choiceActionRow a
  cost x a := choiceStateCost x + if a then 1 / 2 else 0

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem exp_log_two_twice : Real.exp (Real.log 2 * 2) = 4 := by
  rw [show Real.log 2 * 2 = Real.log 2 + Real.log 2 by ring, Real.exp_add, Real.exp_log (by norm_num)]
  norm_num

private theorem choiceActionRow_moment (a : Bool) :
    exponentialMoment (choiceActionRow a) (Real.log 2) choiceStateCost =
      if a then 7 / 4 else 5 / 2 := by
  cases a <;> norm_num [choiceActionRow, exponentialMoment, Distribution.mean_bernoulli,
    choiceStateCost, exp_log_two_twice]

private theorem choice_rate_log_identity :
    Real.log (7 * Real.sqrt 2 / 4) / Real.log 2 = 1 / 2 + Real.log (7 / 4) / Real.log 2 := by
  rw [show 7 * Real.sqrt 2 / 4 = (7 / 4) * Real.sqrt 2 by ring,
    Real.log_mul (by norm_num) (by positivity), Real.log_sqrt (by norm_num)]
  field_simp [log_two_pos.ne']
  ring

/-- Math Workspace anchor: h-7b49bbdb49cce9ba

The original logarithmic action candidates are the two closed forms in the solution. -/
theorem actionChoiceRiskStage_candidates (x : Bool) (a : Bool) :
    actionChoiceRiskStage.cost x a +
      certaintyEquivalent (actionChoiceRiskStage.transition x a) (Real.log 2) choiceStateCost =
      choiceStateCost x + if a then Real.log (7 * Real.sqrt 2 / 4) / Real.log 2 else
        Real.log (5 / 2) / Real.log 2 := by
  change (choiceStateCost x + if a then 1 / 2 else 0) +
    certaintyEquivalent (choiceActionRow a) (Real.log 2) choiceStateCost = _
  rw [certaintyEquivalent, choiceActionRow_moment, choice_rate_log_identity]
  cases a <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, add_assoc]

/-- Math Workspace anchor: h-7b49bbdb49cce9ba

The second action's strictly smaller logarithmic cost follows from the exact squared comparison. -/
theorem actionChoiceRiskStage_risk_ordering :
    Real.log (7 * Real.sqrt 2 / 4) / Real.log 2 < Real.log (5 / 2) / Real.log 2 := by
  have hcompare : 7 * Real.sqrt 2 / 4 < (5 / 2 : ℝ) := by
    apply (sq_lt_sq₀ (by positivity) (by norm_num)).mp
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact div_lt_div_of_pos_right (Real.log_lt_log (by positivity) hcompare) log_two_pos

private theorem actionChoiceRiskStage_Bellman_at_bias (x : Bool) :
    logarithmicBellman (Real.log 2) actionChoiceRiskStage choiceStateCost x =
      choiceStateCost x + Real.log (7 * Real.sqrt 2 / 4) / Real.log 2 := by
  apply (logarithmicBellman_isLeast log_two_pos actionChoiceRiskStage choiceStateCost x).unique
  constructor
  · exact ⟨true, actionChoiceRiskStage_candidates x true⟩
  · rintro _ ⟨a, rfl⟩
    change choiceStateCost x + _ ≤ actionChoiceRiskStage.cost x a +
      certaintyEquivalent (actionChoiceRiskStage.transition x a) (Real.log 2) choiceStateCost
    rw [actionChoiceRiskStage_candidates x a]
    cases a
    · exact add_le_add le_rfl actionChoiceRiskStage_risk_ordering.le
    · exact le_rfl

/-- Math Workspace anchor: h-7b49bbdb49cce9ba

The second action is the unique minimizing action at each state. -/
theorem actionChoiceRiskStage_unique_minimizer (x : Bool) :
    logarithmicGreedyActions (Real.log 2) actionChoiceRiskStage choiceStateCost x = {true} := by
  ext a
  change (actionChoiceRiskStage.cost x a +
    certaintyEquivalent (actionChoiceRiskStage.transition x a) (Real.log 2) choiceStateCost =
    logarithmicBellman (Real.log 2) actionChoiceRiskStage choiceStateCost x) ↔ a = true
  rw [actionChoiceRiskStage_candidates x a, actionChoiceRiskStage_Bellman_at_bias]
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte, add_right_inj]
    constructor
    · intro h
      exact (ne_of_gt actionChoiceRiskStage_risk_ordering h).elim
    · intro h
      cases h
  · simp

/-- Math Workspace anchor: h-7b49bbdb49cce9ba

The explicitly normalized bias gives the claimed growth, attained by the actual stationary strategy and optimal among history strategies. -/
theorem actionChoiceRiskStage_optimal_risk :
    let rate := Real.log (7 * Real.sqrt 2 / 4) / Real.log 2
    choiceStateCost false = 0 ∧ LogBellmanSolution (Real.log 2) actionChoiceRiskStage rate choiceStateCost ∧
      ∀ x : Bool, Tendsto (historyRiskAverage (Real.log 2)
        (Strategy.stationary (fun _ => true) : Strategy actionChoiceRiskStage x)) atTop (𝓝 rate) ∧
        ∀ π : Strategy actionChoiceRiskStage x, rate ≤ liminf (historyRiskAverage (Real.log 2) π) atTop := by
  dsimp only
  have hsol : LogBellmanSolution (Real.log 2) actionChoiceRiskStage
      (Real.log (7 * Real.sqrt 2 / 4) / Real.log 2) choiceStateCost :=
    funext actionChoiceRiskStage_Bellman_at_bias
  have hmin : stationaryLogarithmicBellman (Real.log 2) actionChoiceRiskStage (fun _ => true) choiceStateCost =
      logarithmicBellman (Real.log 2) actionChoiceRiskStage choiceStateCost := by
    funext y
    exact (actionChoiceRiskStage_candidates y true).trans (actionChoiceRiskStage_Bellman_at_bias y).symm
  exact ⟨rfl, hsol, fun x => ⟨minimizing_stationary_risk_growth log_two_pos hsol (fun _ => true) hmin x,
    history_risk_liminf_ge_growth log_two_pos hsol⟩⟩

/-- Math Workspace anchor: h-7b49bbdb49cce9ba

Both arithmetic Bellman action values give the same average-rate equation. -/
theorem actionChoiceRiskStage_expected_candidates (x : Bool) (a : Bool) :
    actionChoiceRiskStage.action_value choiceStateCost x a = 1 + choiceStateCost x := by
  change (choiceStateCost x + if a then 1 / 2 else 0) + (choiceActionRow a).mean choiceStateCost = _
  cases a <;> norm_num [choiceActionRow, Distribution.mean_bernoulli, choiceStateCost] <;> ring

/-- Math Workspace anchor: h-7b49bbdb49cce9ba

The actual two fixed policies both have arithmetic average cost one. -/
theorem actionChoiceRiskStage_arithmetic_average_tie (a : Bool) (x : Bool) :
    let π : Strategy actionChoiceRiskStage x := Strategy.stationary (fun _ => a)
    Tendsto (expected_average π) atTop (𝓝 1) ∧ average_cost π = 1 := by
  have hsol : AverageSolution actionChoiceRiskStage 1 choiceStateCost := by
    intro y
    obtain ⟨b, hb⟩ := actionChoiceRiskStage.exists_minimizer choiceStateCost y
    exact (actionChoiceRiskStage_expected_candidates y b).symm.trans hb
  have hg : GreedyFor (Strategy.stationary (fun _ => a) : Strategy actionChoiceRiskStage x) choiceStateCost :=
    stationary_is_greedy (m := actionChoiceRiskStage) (x := x) choiceStateCost (fun _ => a)
      (fun y => (actionChoiceRiskStage_expected_candidates y a).trans (hsol y))
  have hl := greedy_solution_converges hsol hg
  exact ⟨hl, hl.limsup_eq⟩

end

end MathLibrary.StochasticControl.ExponentialRisk
