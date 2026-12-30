import MathLibrary.StochasticControl.DiscountedOccupationDual

/-! Full-support occupations and the two isolated states of Exercise 7.3. -/

open scoped BigOperators
open MathLibrary.StochasticControl.AverageCost.Kernel (induced_strategy)

namespace MathLibrary.StochasticControl.Discounted.Occupation

universe u v

noncomputable section

section FullSupport

variable {S : Type u} [Fintype S] {m : Stage.{u, v} S}

theorem rowMass_pos_of_initial_pos {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    {ν : Distribution S} {d : Table m} (hd : Feasible β ν d) {x : S}
    (hx : 0 < ν.weight x) : 0 < rowMass d x := by
  have hi : 0 ≤ incoming d x :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hd.1 i) ((m.transition i.1 i.2).nonneg x)
  rw [hd.2 x]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hβ') hx) (mul_nonneg hβ hi)

theorem normalizeRows_minimizing_of_full_support [Nonempty S] {β : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) {ν : Distribution S} (hν : ∀ x, 0 < ν.weight x)
    {d : Table m} (hd : Feasible β ν d)
    (hopt : IsLeast (tableCost m '' {d' | Feasible β ν d'}) (tableCost m d))
    {v : S → ℝ} (hv : bellman m β v = v)
    (fallback : (x : S) → Distribution (m.Action x)) (x : S) (a : m.Action x)
    (ha : 0 < (normalizeRows d hd.1 fallback x).weight a) :
    action_value m β v x a = bellman m β v x := by
  have hdual : DualFeasible m β v := (dualFeasible_iff_le_bellman β v).2 hv.ge
  obtain ⟨_, _, _, _, hleast, _⟩ := greedy_optimal_certificate hβ hβ' ν hv
  have he : tableCost m d = dualValue β ν v :=
    le_antisymm (hopt.2 hleast.1) (weak_duality hd hdual)
  have hpos : 0 < d ⟨x, a⟩ := by
    rw [normalizeRows_factor hd.1 fallback x a]
    exact mul_pos (rowMass_pos_of_initial_pos hβ hβ' hd (hν x)) ha
  have hz := (gap_eq_zero_iff hd hdual).1 he ⟨x, a⟩ hpos
  exact (sub_eq_zero.mp hz).trans (congrFun hv x).symm

/-- A randomized rule supported on Bellman-minimizing actions attains the fixed point at each start. -/
theorem randomized_stationary_cost_eq_of_minimizing_support [Nonempty S] {β : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) {v : S → ℝ} (hv : bellman m β v = v)
    (μ : (x : S) → Distribution (m.Action x))
    (hμ : ∀ x a, 0 < (μ x).weight a → action_value m β v x a = bellman m β v x)
    (x : S) : infinite_cost β (induced_strategy μ : Strategy m x) = v x := by
  let ν := Distribution.dirac x
  let π (y : S) : Strategy m y := induced_strategy μ
  let d := occupation β ν π
  have hd : Feasible β ν d := occupation_feasible hβ hβ' ν π
  have hdual : DualFeasible m β v := (dualFeasible_iff_le_bellman β v).2 hv.ge
  have hz : tableCost m d = dualValue β ν v := (gap_eq_zero_iff hd hdual).2 (by
    rintro ⟨y, a⟩ hpos
    have hfa : d ⟨y, a⟩ = rowMass d y * (μ y).weight a :=
      occupation_stationary_factor hβ hβ' ν μ y a
    have ha : 0 < (μ y).weight a := by
      by_contra! h
      have he : (μ y).weight a = 0 := le_antisymm h ((μ y).nonneg a)
      rw [hfa, he, mul_zero] at hpos
      exact (lt_irrefl 0) hpos
    exact sub_eq_zero.mpr ((hμ y a ha).trans (congrFun hv y)))
  have hc : (1 - β) * infinite_cost β (induced_strategy μ : Strategy m x) = (1 - β) * v x := by
    simpa only [d, tableCost_eq_normalized_cost hβ hβ', dualValue, ν, π, Distribution.mean_dirac]
      using hz
  exact mul_left_cancel₀ (sub_ne_zero.mpr hβ'.ne') hc

/-- Math Workspace anchor: h-2040d8451a5a1a78

A full-support initial law makes row normalization of every optimal table optimal at every start. -/
theorem normalizeRows_optimal_from_every_state [Nonempty S] {β : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) {ν : Distribution S} (hν : ∀ x, 0 < ν.weight x)
    {d : Table m} (hd : Feasible β ν d)
    (hopt : IsLeast (tableCost m '' {d' | Feasible β ν d'}) (tableCost m d))
    {v : S → ℝ} (hv : bellman m β v = v)
    (fallback : (x : S) → Distribution (m.Action x)) (x : S) :
    let π : Strategy m x := induced_strategy (normalizeRows d hd.1 fallback)
    infinite_cost β π = v x ∧
      IsLeast (Set.range fun other : Strategy m x => infinite_cost β other) (infinite_cost β π) := by
  let μ := normalizeRows d hd.1 fallback
  have hc := randomized_stationary_cost_eq_of_minimizing_support hβ hβ' hv μ
    (normalizeRows_minimizing_of_full_support hβ hβ' hν hd hopt hv fallback) x
  refine ⟨hc, ⟨⟨induced_strategy μ, rfl⟩, ?_⟩⟩
  rintro _ ⟨π, rfl⟩
  exact hc.le.trans (fixed_le_cost hβ hβ' hv π)

end FullSupport

namespace TwoIsolatedStates

abbrev Action : Bool → Type
  | false => PUnit
  | true => Bool

/-- The first state has one free self-loop. The second has both a free and a costly self-loop. -/
def model : Stage Bool where
  Action := Action
  actionFintype x := by cases x <;> infer_instance
  actionNonempty x := by cases x <;> infer_instance
  transition x _ := Distribution.dirac x
  cost
    | false, _ => 0
    | true, a => if a then 1 else 0

def costlyRule : (x : Bool) → model.Action x
  | false => PUnit.unit
  | true => true

def freeRule : (x : Bool) → model.Action x
  | false => PUnit.unit
  | true => false

def costlyValue (β : ℝ) (x : Bool) : ℝ := if x then (1 - β)⁻¹ else 0

private theorem self_loop_action_value (β : ℝ) (v : Bool → ℝ) (x : Bool) (a : model.Action x) :
    action_value model β v x a = model.cost x a + β * v x := by
  rw [action_value_eq]
  change _ + β * (Distribution.dirac x).mean v = _
  rw [Distribution.mean_dirac]

private theorem free_stationary_zero (β : ℝ) :
    stationary_operator model β freeRule 0 = 0 := by
  funext x
  rw [stationary_operator, self_loop_action_value]
  cases x <;> simp [model, freeRule]

theorem zero_bellman_fixed (β : ℝ) : bellman model β 0 = 0 := by
  funext x
  apply le_antisymm
  · exact (bellman_le model β 0 x (freeRule x)).trans_eq (congrFun (free_stationary_zero β) x)
  · obtain ⟨a, ha⟩ := exists_minimizing_action model β 0 x
    rw [← ha, self_loop_action_value]
    simp only [Pi.zero_apply, mul_zero, add_zero]
    cases x
    · exact le_rfl
    · change Bool at a
      cases a
      · exact le_rfl
      · exact zero_le_one

private theorem costly_stationary_fixed {β : ℝ} (hβ' : β < 1) :
    stationary_operator model β costlyRule (costlyValue β) = costlyValue β := by
  funext x
  rw [stationary_operator, self_loop_action_value]
  cases x
  · simp [model, costlyRule, costlyValue]
  · change 1 + β * (1 - β)⁻¹ = (1 - β)⁻¹
    have hden : 1 - β ≠ 0 := sub_ne_zero.mpr hβ'.ne'
    field_simp
    ring

theorem free_cost {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (x : Bool) :
    infinite_cost β (Strategy.stationary freeRule : Strategy model x) = 0 :=
  stationary_fixed_cost hβ hβ' (free_stationary_zero β)

theorem costly_cost {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (x : Bool) :
    infinite_cost β (Strategy.stationary costlyRule : Strategy model x) = costlyValue β x :=
  stationary_fixed_cost hβ hβ' (costly_stationary_fixed hβ')

/-- Math Workspace anchor: h-2040d8451a5a1a78

The costly rule is optimal from the first state and strictly worse than the free rule from the second. -/
theorem costly_optimal_at_first_strictly_worse_at_second {β : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) :
    IsLeast (Set.range fun π : Strategy model false => infinite_cost β π)
      (infinite_cost β (Strategy.stationary costlyRule : Strategy model false)) ∧
    infinite_cost β (Strategy.stationary freeRule : Strategy model true) <
      infinite_cost β (Strategy.stationary costlyRule : Strategy model true) := by
  constructor
  · refine ⟨⟨Strategy.stationary costlyRule, rfl⟩, ?_⟩
    rintro _ ⟨π, rfl⟩
    rw [costly_cost hβ hβ' false]
    exact fixed_le_cost hβ hβ' (zero_bellman_fixed β) π
  · rw [free_cost hβ hβ' true, costly_cost hβ hβ' true]
    exact inv_pos.mpr (sub_pos.mpr hβ')

end TwoIsolatedStates

end

end MathLibrary.StochasticControl.Discounted.Occupation
