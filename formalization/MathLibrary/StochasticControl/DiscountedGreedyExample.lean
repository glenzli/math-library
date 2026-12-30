import MathLibrary.StochasticControl.DiscountedCostShift
import MathLibrary.StochasticControl.DiscountedExamples
import MathLibrary.StochasticControl.DiscountedMaintenance

/-! The three-state example comparing immediate and optimal discounted costs. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.Discounted.GreedyExample

noncomputable section

/-- `none` is the start, `some false` is the costly absorbing state, and `some true` is free. -/
abbrev State := Option Bool

abbrev Action : State → Type
  | none => Bool
  | some _ => PUnit

/-- At the start, the action selects the absorbing state and charges two for the free state. -/
def model : Stage State where
  Action := Action
  actionFintype x := by cases x <;> infer_instance
  actionNonempty x := by cases x <;> infer_instance
  transition
    | none, a => Distribution.dirac (some a)
    | some b, _ => Distribution.dirac (some b)
  cost
    | none, a => if a then 2 else 0
    | some b, _ => if b then 0 else 10

theorem first_action_value (w : State → ℝ) (a : Bool) :
    action_value model (1 / 2) w none a = (if a then 2 else 0) + (1 / 2) * w (some a) := by
  rw [action_value_eq]
  change (if a then 2 else 0) + (1 / 2) * (Distribution.dirac (some a)).mean w = _
  rw [Distribution.mean_dirac]

theorem absorbing_action_value (w : State → ℝ) (b : Bool) (a : PUnit) :
    action_value model (1 / 2) w (some b) a = (if b then 0 else 10) + (1 / 2) * w (some b) := by
  rw [action_value_eq]
  change (if b then 0 else 10) + (1 / 2) * (Distribution.dirac (some b)).mean w = _
  rw [Distribution.mean_dirac]

theorem bellman_start (w : State → ℝ) : bellman model (1 / 2) w none =
    min ((1 / 2) * w (some false)) (2 + (1 / 2) * w (some true)) := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · simpa only [first_action_value, Bool.false_eq_true, ↓reduceIte, zero_add] using
      bellman_le model (1 / 2) w none false
  · exact (bellman_le model (1 / 2) w none true).trans_eq (first_action_value w true)
  · obtain ⟨a, ha⟩ := exists_minimizing_action model (1 / 2) w none
    change Bool at a
    rw [← ha, first_action_value]
    cases a
    · exact (min_le_left _ _).trans_eq (zero_add _).symm
    · exact min_le_right _ _

theorem bellman_absorbing (w : State → ℝ) (b : Bool) :
    bellman model (1 / 2) w (some b) = (if b then 0 else 10) + (1 / 2) * w (some b) := by
  obtain ⟨a, ha⟩ := exists_minimizing_action model (1 / 2) w (some b)
  exact ha.symm.trans (absorbing_action_value w b a)

/-- Math Workspace anchor: h-de44c2e0392624a6

Greediness at the zero value function selects the free transition to the costly state. -/
theorem zero_greedy_action (a : Bool) :
    action_value model (1 / 2) 0 none a = bellman model (1 / 2) 0 none ↔ a = false := by
  cases a <;> norm_num [first_action_value, bellman_start, min_def]

def initial_free : (x : State) → model.Action x
  | none => false
  | some _ => PUnit.unit

def initial_paid : (x : State) → model.Action x
  | none => true
  | some _ => PUnit.unit

def candidate (initial : ℝ) : State → ℝ
  | none => initial
  | some false => 20
  | some true => 0

theorem initial_free_fixed : stationary_operator model (1 / 2) initial_free (candidate 10) =
    candidate 10 := by
  funext x
  cases x with
  | none =>
      change action_value model (1 / 2) (candidate 10) none false = _
      norm_num [first_action_value, candidate]
  | some b =>
      change action_value model (1 / 2) (candidate 10) (some b) PUnit.unit = _
      cases b <;> norm_num [absorbing_action_value, candidate]

theorem initial_paid_fixed : stationary_operator model (1 / 2) initial_paid (candidate 2) =
    candidate 2 := by
  funext x
  cases x with
  | none =>
      change action_value model (1 / 2) (candidate 2) none true = _
      norm_num [first_action_value, candidate]
  | some b =>
      change action_value model (1 / 2) (candidate 2) (some b) PUnit.unit = _
      cases b <;> norm_num [absorbing_action_value, candidate]

theorem optimal_candidate_fixed : bellman model (1 / 2) (candidate 2) = candidate 2 := by
  funext x
  cases x with
  | none => norm_num [bellman_start, candidate, min_def]
  | some b => cases b <;> norm_num [bellman_absorbing, candidate]

/-- Math Workspace anchor: h-de44c2e0392624a6

The free first move costs ten in total. Paying two immediately gives total cost two and
attains the minimum among all history-dependent randomized policies. -/
theorem exact_costs :
    infinite_cost (1 / 2) (Strategy.stationary initial_free : Strategy model none) = 10 ∧
    infinite_cost (1 / 2) (Strategy.stationary initial_paid : Strategy model none) = 2 ∧
    IsLeast (Set.range fun π : Strategy model none => infinite_cost (1 / 2) π) 2 := by
  have hβ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hβ' : (1 / 2 : ℝ) < 1 := by norm_num
  exact ⟨stationary_fixed_cost hβ hβ' initial_free_fixed,
    stationary_fixed_cost hβ hβ' initial_paid_fixed,
    (stationary_optimality model hβ hβ' optimal_candidate_fixed).2.1 none⟩

private theorem absorbing_prefix_value (π : Strategy model none) (N : ℕ) {t : ℕ} {b : Bool}
    (h : History model none t (some b)) :
    prefix_value (1 / 2) π (fun {_ y} _ => candidate 2 y) N h = candidate 2 (some b) := by
  induction N generalizing t with
  | zero => rfl
  | succ N ih =>
      change (π h).mean (fun a : PUnit => (if b then 0 else 10) + (1 / 2) *
        (Distribution.dirac (some b)).mean (fun z =>
          prefix_value (1 / 2) π (fun {_ y} _ => candidate 2 y) N (h.step a z))) = _
      simp only [Distribution.mean_dirac, ih]
      cases b <;> norm_num [candidate]
      all_goals exact (π h).mean_const _

def branch_cost (a : Bool) : ℝ := if a then 2 else 10

private theorem first_mixture_prefix (π : Strategy model none) (N : ℕ) :
    prefix_value (1 / 2) π (fun {_ y} _ => candidate 2 y) (N + 1) History.start =
      (π History.start).mean branch_cost := by
  change (π History.start).mean (fun a : Bool => (if a then 2 else 0) + (1 / 2) *
    (Distribution.dirac (some a)).mean (fun z =>
      prefix_value (1 / 2) π (fun {_ y} _ => candidate 2 y) N (History.start.step a z))) = _
  simp only [Distribution.mean_dirac, absorbing_prefix_value]
  apply congrArg (π History.start).mean
  funext a
  cases a <;> norm_num [candidate, branch_cost]

/-- Math Workspace anchor: h-de44c2e0392624a6

An arbitrary randomized first action gives exactly the mixture of the two branch costs. -/
theorem first_mixture_cost (π : Strategy model none) :
    infinite_cost (1 / 2) π = 10 * (π History.start).weight false + 2 * (π History.start).weight true := by
  have hβ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hβ' : (1 / 2 : ℝ) < 1 := by norm_num
  let v := (π History.start).mean branch_cost
  let R := (tail_radius model (1 / 2) + sup_norm (candidate 2)) / 2
  have hR : 0 ≤ R := div_nonneg (add_nonneg
    (div_nonneg (max_cost_nonneg model) (sub_pos.mpr hβ').le) (sup_norm_nonneg _)) (by norm_num)
  have hd (N : ℕ) : |infinite_cost (1 / 2) π - v| ≤ (1 / 2) ^ N * R := by
    have hf := prefix_terminal_distance hβ π (f := fun {_ y} _ => candidate 2 y)
      (g := fun _ => 0) (r := sup_norm (candidate 2))
      (fun {_ y} _ => by simpa only [sub_zero] using abs_le_sup_norm (candidate 2) y)
      (N + 1) History.start
    rw [first_mixture_prefix] at hf
    change |v - truncated_cost (1 / 2) π (N + 1)| ≤ _ at hf
    rw [abs_sub_comm] at hf
    have ht := infinite_cost_tail hβ hβ' π (N + 1)
    calc
      _ ≤ |infinite_cost (1 / 2) π - truncated_cost (1 / 2) π (N + 1)| +
          |truncated_cost (1 / 2) π (N + 1) - v| := abs_sub_le _ _ _
      _ ≤ _ := (add_le_add ht hf).trans_eq (by rw [pow_succ]; unfold R; ring)
  have hcost : infinite_cost (1 / 2) π = v := by
    apply le_antisymm (le_of_geometric_error hβ hβ' hR ?_) (le_of_geometric_error hβ hβ' hR ?_)
    · intro N
      linarith only [(abs_le.mp (hd N)).2]
    · intro N
      linarith only [(abs_le.mp (hd N)).1]
  rw [hcost]
  unfold v Distribution.mean
  change (∑ a : Bool, (π History.start).weight a * branch_cost a) = _
  rw [Fintype.sum_bool]
  norm_num [branch_cost]
  ring

end

end MathLibrary.StochasticControl.Discounted.GreedyExample
