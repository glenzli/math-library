import MathLibrary.StochasticControl.RelativeValueIteration
import MathLibrary.StochasticControl.PoissonExamples

/-! Exact finite-state examples for the average and discounted Bellman equations. -/

open Filter
open scoped Topology

namespace MathLibrary.StochasticControl.AverageCost.FiniteNumerical

open Discounted

noncomputable section

private theorem unique_normalized_pair {S : Type*} [Fintype S] [Nonempty S]
    {m : Stage S} {ν : Distribution S} {ε : ℝ} (hm : CommonMinorization m ν ε)
    {z : S} {g g' : ℝ} {h h' : S → ℝ} (hz : h z = 0) (hz' : h' z = 0)
    (hh : AverageSolution m g h) (hh' : AverageSolution m g' h') : g = g' ∧ h = h' := by
  obtain ⟨p, _, hp⟩ := normalized_average_solution hm z
  obtain ⟨_, hg⟩ := normalized_solution_is_fixed hz hh
  obtain ⟨_, hg'⟩ := normalized_solution_is_fixed hz' hh'
  have h₁ : h = p := hp h ⟨hz, hg ▸ hh⟩
  have h₂ : h' = p := hp h' ⟨hz', hg' ▸ hh'⟩
  have he : h = h' := h₁.trans h₂.symm
  exact ⟨by rw [hg, he, ← hg'], he⟩

namespace TwoState

/-- The reference state is `false`. The other state admits actions `false` and `true`. -/
abbrev Action : Bool → Type
  | false => PUnit
  | true => Bool

def row_zero : Distribution Bool := Distribution.bernoulli (1 / 4) (by norm_num) (by norm_num)

/-- A two-state stage with the given one-parameter cost vector. -/
def stage (k : ℝ) : Stage Bool where
  Action := Action
  actionFintype x := by cases x <;> infer_instance
  actionNonempty x := by cases x <;> infer_instance
  transition
    | false, _ => row_zero
    | true, false => uniform_bool
    | true, true => Distribution.dirac false
  cost
    | false, _ => 0
    | true, false => 2
    | true, true => k

private theorem action_at_discount_one (k : ℝ) (v : Bool → ℝ) (x : Bool) (a : (stage k).Action x) :
    (stage k).action_value v x a = action_value (stage k) 1 v x a := by
  simp only [action_value_eq, Stage.action_value, one_mul]

theorem discounted_action_zero (k β : ℝ) (v : Bool → ℝ) (a : PUnit) :
    action_value (stage k) β v false a = β * ((3 / 4) * v false + (1 / 4) * v true) := by
  rw [action_value_eq]
  change 0 + β * row_zero.mean v = _
  rw [row_zero, Distribution.mean_bernoulli]
  norm_num

theorem discounted_action_left (k β : ℝ) (v : Bool → ℝ) :
    action_value (stage k) β v true false = 2 + β * (v false + v true) / 2 := by
  rw [action_value_eq]
  change 2 + β * uniform_bool.mean v = _
  rw [uniform_bool, Distribution.mean_bernoulli]
  ring

theorem discounted_action_right (k β : ℝ) (v : Bool → ℝ) :
    action_value (stage k) β v true true = k + β * v false := by
  rw [action_value_eq]
  change k + β * (Distribution.dirac false).mean v = _
  rw [Distribution.mean_dirac]

theorem discounted_bellman_zero (k β : ℝ) (v : Bool → ℝ) :
    bellman (stage k) β v false = β * ((3 / 4) * v false + (1 / 4) * v true) := by
  obtain ⟨a, ha⟩ := exists_minimizing_action (stage k) β v false
  exact ha.symm.trans (discounted_action_zero k β v a)

theorem discounted_bellman_one (k β : ℝ) (v : Bool → ℝ) :
    bellman (stage k) β v true = min (2 + β * (v false + v true) / 2) (k + β * v false) := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · exact (bellman_le _ _ _ _ false).trans_eq (discounted_action_left k β v)
  · exact (bellman_le _ _ _ _ true).trans_eq (discounted_action_right k β v)
  · obtain ⟨a, ha⟩ := exists_minimizing_action (stage k) β v true
    change Bool at a
    rw [← ha]
    cases a
    · rw [discounted_action_left]
      exact min_le_left _ _
    · rw [discounted_action_right]
      exact min_le_right _ _

theorem average_bellman_zero (k : ℝ) (v : Bool → ℝ) :
    average_bellman (stage k) v false = (3 / 4) * v false + (1 / 4) * v true := by
  simpa only [bellman_discount_one, one_mul] using discounted_bellman_zero k 1 v

theorem average_bellman_one (k : ℝ) (v : Bool → ℝ) :
    average_bellman (stage k) v true = min (2 + (v false + v true) / 2) (k + v false) := by
  simpa only [bellman_discount_one, one_mul] using discounted_bellman_one k 1 v

theorem common_minorization (k : ℝ) : CommonMinorization (stage k) (Distribution.dirac false) (1 / 2) := by
  classical
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro x a y
  cases y with
  | false =>
      cases x with
      | false =>
          change (1 / 2) * (Distribution.dirac false).weight false ≤ row_zero.weight false
          norm_num [Distribution.dirac, row_zero, Distribution.bernoulli]
      | true =>
          change Bool at a
          cases a
          · change (1 / 2) * (Distribution.dirac false).weight false ≤ uniform_bool.weight false
            norm_num [Distribution.dirac, uniform_bool_weights.1]
          · change (1 / 2) * (Distribution.dirac false).weight false ≤ (Distribution.dirac false).weight false
            norm_num [Distribution.dirac]
  | true => simpa [Distribution.dirac] using ((stage k).transition x a).nonneg true

def profile (d : ℝ) (x : Bool) : ℝ := if x then d else 0

theorem average_equations (k d g : ℝ) :
    AverageSolution (stage k) g (profile d) ↔ g = d / 4 ∧ g + d = min (2 + d / 2) k := by
  constructor
  · intro h
    have h₀ := h false
    have h₁ := h true
    rw [average_bellman_zero] at h₀
    rw [average_bellman_one] at h₁
    exact ⟨by norm_num [profile] at h₀; linarith only [h₀], by simpa [profile] using h₁⟩
  · rintro ⟨h₀, h₁⟩ x
    cases x
    · rw [average_bellman_zero]; norm_num [profile]; linarith only [h₀]
    · rw [average_bellman_one]; simpa [profile] using h₁

def bias_gap (k : ℝ) : ℝ := min (4 * k / 5) (8 / 3)

def average_bias (k : ℝ) : Bool → ℝ := profile (bias_gap k)

def average_gain (k : ℝ) : ℝ := min (k / 5) (2 / 3)

theorem bias_gap_of_le {k : ℝ} (hk : k ≤ 10 / 3) : bias_gap k = 4 * k / 5 :=
  min_eq_left (by linarith only [hk])

theorem bias_gap_of_ge {k : ℝ} (hk : 10 / 3 ≤ k) : bias_gap k = 8 / 3 :=
  min_eq_right (by linarith only [hk])

theorem gain_of_le {k : ℝ} (hk : k ≤ 10 / 3) : average_gain k = k / 5 :=
  min_eq_left (by linarith only [hk])

theorem gain_of_ge {k : ℝ} (hk : 10 / 3 ≤ k) : average_gain k = 2 / 3 :=
  min_eq_right (by linarith only [hk])

/-- Math Workspace anchor: h-05e94ced2a919ada

The normalized bias and mean cost solve the two-state Bellman equation for every cost parameter. -/
theorem average_solution (k : ℝ) : AverageSolution (stage k) (average_gain k) (average_bias k) := by
  apply (average_equations k (bias_gap k) (average_gain k)).2
  rcases le_total k (10 / 3) with hk | hk
  · rw [bias_gap_of_le hk, gain_of_le hk, min_eq_right (by linarith only [hk])]
    constructor <;> ring
  · rw [bias_gap_of_ge hk, gain_of_ge hk, min_eq_left (by linarith only [hk])]
    constructor <;> norm_num

theorem normalized_solution_values {k g : ℝ} {h : Bool → ℝ} (hz : h false = 0)
    (hh : AverageSolution (stage k) g h) : g = average_gain k ∧ h = average_bias k :=
  unique_normalized_pair (common_minorization k) hz rfl hh (average_solution k)

theorem average_minimizing_actions (k : ℝ) :
    ((stage k).action_value (average_bias k) true false = average_bellman (stage k) (average_bias k) true ↔
      10 / 3 ≤ k) ∧
    ((stage k).action_value (average_bias k) true true = average_bellman (stage k) (average_bias k) true ↔
      k ≤ 10 / 3) := by
  have hleft : (stage k).action_value (average_bias k) true false = 2 + bias_gap k / 2 := by
    simpa [action_value_eq, Stage.action_value, average_bias, profile] using
      discounted_action_left k 1 (average_bias k)
  have hright : (stage k).action_value (average_bias k) true true = k := by
    simpa [action_value_eq, Stage.action_value, average_bias, profile] using
      discounted_action_right k 1 (average_bias k)
  have hmin : average_bellman (stage k) (average_bias k) true = min (2 + bias_gap k / 2) k := by
    rw [average_bellman_one]
    simp [average_bias, profile]
  rw [hleft, hright, hmin, eq_comm (a := 2 + bias_gap k / 2), min_eq_left_iff,
    eq_comm (a := k), min_eq_right_iff]
  rcases le_total k (10 / 3) with hk | hk
  · rw [bias_gap_of_le hk]
    constructor <;> constructor <;> intro ht <;> linarith only [ht]
  · rw [bias_gap_of_ge hk]
    constructor <;> constructor <;> intro ht <;> linarith only [ht]

def table (k : ℝ) (a : Bool) : (x : Bool) → (stage k).Action x
  | false => PUnit.unit
  | true => a

private theorem constant_table_average {k d g : ℝ} {a : Bool}
    (h : ∀ x, (stage k).action_value (profile d) x (table k a x) = g + profile d x)
    (x : Bool) : Tendsto (expected_average (Strategy.stationary (table k a) : Strategy (stage k) x)) atTop (𝓝 g) := by
  let μ (y : Bool) : Distribution ((stage k).Action y) := Distribution.dirac (table k a y)
  have hh : Poisson (Kernel.induced (stage k) μ) (Kernel.induced_cost (stage k) μ) g (profile d) := by
    intro y
    change profile d y - (mix (μ y) ((stage k).transition y)).mean (profile d) =
      (μ y).mean ((stage k).cost y) - g
    simp only [mean_mix, μ, Distribution.mean_dirac]
    have he := h y
    unfold Stage.action_value at he
    linarith only [he]
  refine Metric.tendsto_atTop.2 fun η hη => ?_
  obtain ⟨N, hN⟩ := expected_average_converges hh hη
  refine ⟨N, fun n hn => ?_⟩
  have ht := hN n hn x
  rw [Kernel.induced_ledger] at ht
  simpa only [Real.dist_eq, expected_average, expected_ledger] using ht

theorem left_table_average (k : ℝ) (x : Bool) :
    Tendsto (expected_average (Strategy.stationary (table k false) : Strategy (stage k) x)) atTop (𝓝 (2 / 3)) := by
  refine constant_table_average (d := 8 / 3) ?_ x
  intro y
  rw [action_at_discount_one]
  cases y
  · rw [discounted_action_zero]; norm_num [profile]
  · change action_value (stage k) 1 (profile (8 / 3)) true false = _
    rw [discounted_action_left]; norm_num [profile]

theorem right_table_average (k : ℝ) (x : Bool) :
    Tendsto (expected_average (Strategy.stationary (table k true) : Strategy (stage k) x)) atTop (𝓝 (k / 5)) := by
  refine constant_table_average (d := 4 * k / 5) ?_ x
  intro y
  rw [action_at_discount_one]
  cases y
  · rw [discounted_action_zero]; simp [profile]; ring
  · change action_value (stage k) 1 (profile (4 * k / 5)) true true = _
    rw [discounted_action_right]; simp [profile]; ring

theorem average_optimum (k : ℝ) (x : Bool) :
    IsLeast (Set.range fun π : Strategy (stage k) x => average_cost π) (average_gain k) := by
  refine ⟨?_, ?_⟩
  · rcases le_total k (10 / 3) with hk | hk
    · exact ⟨Strategy.stationary (table k true), (right_table_average k x).limsup_eq.trans (gain_of_le hk).symm⟩
    · exact ⟨Strategy.stationary (table k false), (left_table_average k x).limsup_eq.trans (gain_of_ge hk).symm⟩
  · rintro _ ⟨π, rfl⟩
    exact average_solution_le_cost (average_solution k) π

theorem immediate_choice_is_suboptimal {k : ℝ} (h₂ : 2 < k) (hk : k < 10 / 3) (x : Bool) :
    (stage k).cost true false < (stage k).cost true true ∧
      average_gain k < average_cost (Strategy.stationary (table k false) : Strategy (stage k) x) := by
  refine ⟨h₂, ?_⟩
  rw [gain_of_le hk.le, average_cost, (left_table_average k x).limsup_eq]
  linarith only [hk]

private theorem lower_value_bool (f : Bool → ℝ) : lower_value f = min (f false) (f true) := by
  refine le_antisymm (le_min (lower_value_le f false) (lower_value_le f true)) ?_
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  change lower_value f = f x at hx
  rw [hx]
  cases x
  · exact min_le_left _ _
  · exact min_le_right _ _

private theorem upper_value_bool (f : Bool → ℝ) : upper_value f = max (f false) (f true) := by
  refine le_antisymm ?_ (max_le (le_upper_value f false) (le_upper_value f true))
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  change upper_value f = f x at hx
  rw [hx]
  cases x
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem initial_bellman_values (x : Bool) : average_bellman (stage 3) 0 x = profile 2 x := by
  cases x
  · rw [average_bellman_zero]; norm_num [profile]
  · rw [average_bellman_one]; norm_num [profile]

/-- Math Workspace anchor: h-06b767d24d3e5198

The first relative iterate and its next Bellman value are exact for `k = 3`. -/
theorem first_iterate (x : Bool) : relative_bellman (stage 3) false 0 x = profile 2 x := by
  unfold relative_bellman normalize
  rw [initial_bellman_values, initial_bellman_values]
  simp [profile]

theorem next_bellman_values (x : Bool) :
    average_bellman (stage 3) (profile 2) x = if x then 3 else 1 / 2 := by
  cases x
  · rw [average_bellman_zero]; norm_num [profile]
  · rw [average_bellman_one]; norm_num [profile]

theorem first_iterate_actions_tie :
    (stage 3).action_value (profile 2) true false = 3 ∧ (stage 3).action_value (profile 2) true true = 3 := by
  constructor
  · rw [action_at_discount_one, discounted_action_left]
    norm_num [profile]
  · simpa [action_value_eq, Stage.action_value, profile] using discounted_action_right 3 1 (profile 2)

theorem first_iterate_residuals :
    lower_residual (stage 3) (profile 2) = 1 / 2 ∧ upper_residual (stage 3) (profile 2) = 1 := by
  rw [lower_residual, upper_residual, lower_value_bool, upper_value_bool]
  norm_num [Pi.sub_apply, next_bellman_values, profile]

theorem first_iterate_certificate :
    average_gain 3 ∈ Set.Icc (1 / 2) 1 ∧ span (profile 2 - average_bias 3) ≤ 1 := by
  have h := residual_brackets_solution (average_solution 3) (profile 2)
  rw [first_iterate_residuals.1, first_iterate_residuals.2] at h
  refine ⟨h, ?_⟩
  have hn : average_bias 3 false = 0 := rfl
  have he := relative_residual_error (common_minorization 3)
    (normalized_solution_is_fixed hn (average_solution 3)).1 (profile 2)
  change span (profile 2 - average_bias 3) ≤
    (upper_residual (stage 3) (profile 2) - lower_residual (stage 3) (profile 2)) / (1 / 2) at he
  rw [first_iterate_residuals.1, first_iterate_residuals.2] at he
  norm_num at he
  exact he

theorem exact_values_at_three : average_bias 3 = profile (12 / 5) ∧ average_gain 3 = 3 / 5 := by
  rw [average_bias, bias_gap_of_le (show (3 : ℝ) ≤ 10 / 3 by norm_num),
    gain_of_le (show (3 : ℝ) ≤ 10 / 3 by norm_num)]
  norm_num

theorem exact_action_at_three :
    (stage 3).action_value (average_bias 3) true true = average_bellman (stage 3) (average_bias 3) true ∧
      average_bellman (stage 3) (average_bias 3) true < (stage 3).action_value (average_bias 3) true false := by
  obtain ⟨hleft, hright⟩ := average_minimizing_actions 3
  refine ⟨hright.2 (by norm_num), lt_of_le_of_ne ((stage 3).bellman_le (average_bias 3) true false) ?_⟩
  exact fun h => (by norm_num : ¬ (10 / 3 : ℝ) ≤ 3) (hleft.1 h.symm)

theorem first_iterate_exact_error : span (profile 2 - average_bias 3) = 2 / 5 := by
  rw [exact_values_at_three.1, span, lower_value_bool, upper_value_bool]
  norm_num [Pi.sub_apply, profile]

theorem first_iterate_error_lt_certificate : span (profile 2 - average_bias 3) < 1 := by
  rw [first_iterate_exact_error]
  norm_num

def discounted_gap {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) : ℝ :=
  optimal_discount_bias (stage 3) false hβ hβ' true

def discounted_gain {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) : ℝ :=
  optimal_discount_gain (stage 3) false hβ hβ'

theorem discounted_equations {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    discounted_gain hβ hβ' = β * discounted_gap hβ hβ' / 4 ∧
      discounted_gain hβ hβ' + discounted_gap hβ hβ' = min (2 + β * discounted_gap hβ hβ' / 2) 3 := by
  let H := optimal_discount_bias (stage 3) false hβ hβ'
  have hz : H false = 0 := normalize_at _ _
  have he : average_bellman (stage 3) (fun y => β * H y) = H + fun _ => discounted_gain hβ hβ' :=
    optimal_discount_normalized_equation (stage 3) false hβ hβ'
  have ht₀ := congrFun he false
  have ht₁ := congrFun he true
  rw [average_bellman_zero] at ht₀
  rw [average_bellman_one] at ht₁
  simp only [Pi.add_apply, hz, mul_zero, zero_add, add_zero] at ht₀ ht₁
  refine ⟨?_, ?_⟩
  · change discounted_gain hβ hβ' = β * H true / 4
    linarith only [ht₀]
  · change discounted_gain hβ hβ' + H true = _
    rw [add_comm]
    exact ht₁.symm

/-- Math Workspace anchor: h-12e68f39eb0416e6

The difference of the two optimal discounted values has the two exact rational branches. -/
theorem discounted_gap_formula {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    discounted_gap hβ hβ' = if β < 4 / 5 then 2 / (1 - β / 4) else 3 / (1 + β / 4) := by
  let d := discounted_gap hβ hβ'
  obtain ⟨hg, hm⟩ := discounted_equations hβ hβ'
  change discounted_gain hβ hβ' = β * d / 4 at hg
  change discounted_gain hβ hβ' + d = min (2 + β * d / 2) 3 at hm
  change d = _
  by_cases hr : 3 ≤ 2 + β * d / 2
  · have hp : 0 < 1 + β / 4 := by linarith only [hβ]
    rw [hg, min_eq_right hr] at hm
    have hd : d = 3 / (1 + β / 4) := (eq_div_iff hp.ne').2 (by linarith only [hm])
    rw [hd, show β * (3 / (1 + β / 4)) / 2 = (3 * β / 2) / (1 + β / 4) by ring] at hr
    have hq := (le_div_iff₀ hp).1 (show 1 ≤ (3 * β / 2) / (1 + β / 4) by linarith only [hr])
    have hbound : 4 / 5 ≤ β := by linarith only [hq]
    rw [if_neg hbound.not_gt]
    exact hd
  · have hp : 0 < 1 - β / 4 := by linarith only [hβ']
    have hl : 2 + β * d / 2 < 3 := lt_of_not_ge hr
    rw [hg, min_eq_left hl.le] at hm
    have hd : d = 2 / (1 - β / 4) := (eq_div_iff hp.ne').2 (by linarith only [hm])
    rw [hd, show β * (2 / (1 - β / 4)) / 2 = β / (1 - β / 4) by ring] at hl
    have hq := (div_lt_iff₀ hp).1 (show β / (1 - β / 4) < 1 by linarith only [hl])
    have hbound : β < 4 / 5 := by linarith only [hq]
    rw [if_pos hbound]
    exact hd

private theorem discounted_action_comparisons {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    (3 ≤ 2 + β * discounted_gap hβ hβ' / 2 ↔ 4 / 5 ≤ β) ∧
      (2 + β * discounted_gap hβ hβ' / 2 ≤ 3 ↔ β ≤ 4 / 5) := by
  let r := if β < 4 / 5 then 1 - β / 4 else 1 + β / 4
  have hp : 0 < r := by unfold r; split <;> linarith only [hβ, hβ']
  have he : 2 + β * discounted_gap hβ hβ' / 2 - 3 = (5 * β / 4 - 1) / r := by
    rw [discounted_gap_formula]
    unfold r
    split
    · have hd : (1 : ℝ) - β / 4 ≠ 0 := by linarith only [hβ']
      calc
        _ = (-1 : ℝ) + β / (1 - β / 4) := by ring
        _ = _ := (eq_div_iff hd).2 (by rw [add_mul, div_mul_cancel₀ _ hd]; ring)
    · have hd : (1 : ℝ) + β / 4 ≠ 0 := by linarith only [hβ]
      calc
        _ = (-1 : ℝ) + (3 * β / 2) / (1 + β / 4) := by ring
        _ = _ := (eq_div_iff hd).2 (by rw [add_mul, div_mul_cancel₀ _ hd]; ring)
  have hR : 3 ≤ 2 + β * discounted_gap hβ hβ' / 2 ↔ 0 ≤ (5 * β / 4 - 1) / r := by
    rw [← he, sub_nonneg]
  have hL : 2 + β * discounted_gap hβ hβ' / 2 ≤ 3 ↔ (5 * β / 4 - 1) / r ≤ 0 := by
    rw [← he, sub_nonpos]
  rw [hR, hL, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> constructor <;> intro ht <;> linarith only [ht]

/-- Math Workspace anchor: h-12e68f39eb0416e6

At the second state the two actions minimize on opposite sides of `β = 4/5`, with a tie there. -/
theorem discounted_minimizing_actions {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) :
    let w := optimal_discount_value (stage 3) hβ hβ'
    (action_value (stage 3) β w true true = w true ↔ 4 / 5 ≤ β) ∧
      (action_value (stage 3) β w true false = w true ↔ β ≤ 4 / 5) := by
  let w := optimal_discount_value (stage 3) hβ hβ'
  let L := action_value (stage 3) β w true false
  let R := action_value (stage 3) β w true true
  have hmin : w true = min L R := by
    have hv := congrFun (optimal_discount_value_fixed (stage 3) hβ hβ') true
    rw [discounted_bellman_one] at hv
    rw [show L = 2 + β * (w false + w true) / 2 from discounted_action_left 3 β w,
      show R = 3 + β * w false from discounted_action_right 3 β w]
    exact hv.symm
  have hd : L - R = 2 + β * discounted_gap hβ hβ' / 2 - 3 := by
    unfold L R
    rw [discounted_action_left, discounted_action_right]
    change 2 + β * (w false + w true) / 2 - (3 + β * w false) =
      2 + β * (w true - w false) / 2 - 3
    ring
  have hR : R ≤ L ↔ 3 ≤ 2 + β * discounted_gap hβ hβ' / 2 := by
    constructor <;> intro h <;> linarith only [h, hd]
  have hL : L ≤ R ↔ 2 + β * discounted_gap hβ hβ' / 2 ≤ 3 := by
    constructor <;> intro h <;> linarith only [h, hd]
  change (R = w true ↔ 4 / 5 ≤ β) ∧ (L = w true ↔ β ≤ 4 / 5)
  rw [hmin, eq_comm (a := R), min_eq_right_iff, eq_comm (a := L), min_eq_left_iff, hR, hL]
  exact discounted_action_comparisons hβ hβ'

theorem discounted_table_optimal {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (a : Bool) :
    (∀ x, infinite_cost β (Strategy.stationary (table 3 a) : Strategy (stage 3) x) =
      optimal_discount_value (stage 3) hβ hβ' x) ↔ if a then 4 / 5 ≤ β else β ≤ 4 / 5 := by
  let w := optimal_discount_value (stage 3) hβ hβ'
  have ha : action_value (stage 3) β w true a = w true ↔ if a then 4 / 5 ≤ β else β ≤ 4 / 5 := by
    cases a
    · exact (discounted_minimizing_actions hβ hβ').2
    · exact (discounted_minimizing_actions hβ hβ').1
  change (∀ x, infinite_cost β (Strategy.stationary (table 3 a) : Strategy (stage 3) x) = w x) ↔ _
  rw [← ha]
  constructor
  · intro h
    have he := stationary_cost_fixed (stage 3) hβ hβ' (table 3 a)
    rw [funext h] at he
    exact congrFun he true
  · intro h x
    apply stationary_fixed_cost hβ hβ'
    funext y
    cases y
    · change action_value (stage 3) β w false PUnit.unit = w false
      rw [discounted_action_zero, ← discounted_bellman_zero 3 β w]
      exact congrFun (optimal_discount_value_fixed (stage 3) hβ hβ') false
    · exact h

theorem half_discount_values (p : 0 ≤ (1 / 2 : ℝ)) (q : (1 / 2 : ℝ) < 1) :
    let w := optimal_discount_value (stage 3) p q
    w false = 4 / 7 ∧ w true = 20 / 7 ∧ discounted_gain p q = 2 / 7 ∧ discounted_gap p q = 16 / 7 := by
  let w := optimal_discount_value (stage 3) p q
  have hd : discounted_gap p q = 16 / 7 := by
    rw [discounted_gap_formula p q, if_pos (show (1 / 2 : ℝ) < 4 / 5 by norm_num)]
    norm_num
  have hg := (discounted_equations p q).1
  rw [hd] at hg
  have hg' : discounted_gain p q = 2 / 7 := by norm_num at hg; exact hg
  have hg₀ : (1 - 1 / 2 : ℝ) * w false = 2 / 7 := hg'
  have hd₀ : w true - w false = 16 / 7 := hd
  exact ⟨by linarith only [hg₀], by linarith only [hg₀, hd₀], hg', hd⟩

theorem discounted_gain_gap_limit {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ β : ℝ, ∀ (hβ : 0 ≤ β) (hβ' : β < 1), 1 - β < δ →
      |discounted_gain hβ hβ' - 3 / 5| < η ∧ |discounted_gap hβ hβ' - 12 / 5| < η := by
  obtain ⟨δ, hδ, hf⟩ := optimal_discount_tends_to_average (common_minorization 3)
    (show average_bias 3 false = 0 from rfl) (average_solution 3) hη
  refine ⟨δ, hδ, fun β hβ hβ' hb => ?_⟩
  obtain ⟨hu, hg⟩ := hf β hβ hβ' hb
  rw [exact_values_at_three.2] at hg
  have hd := hu true
  rw [exact_values_at_three.1] at hd
  exact ⟨hg, hd⟩

end TwoState

namespace ThreeState

/-- `none`, `some false`, and `some true` represent states zero, one, and two. -/
abbrev State := Option Bool

abbrev Action : State → Type
  | none => PUnit
  | some _ => Bool

def first_row : Distribution State :=
  mix uniform_bool (fun b => Distribution.dirac (if b then some false else none))

def other_row : Distribution State :=
  mix uniform_bool (fun b => Distribution.dirac (if b then some true else none))

def stage : Stage State where
  Action := Action
  actionFintype x := by cases x <;> infer_instance
  actionNonempty x := by cases x <;> infer_instance
  transition
    | none, _ => first_row
    | some _, false => other_row
    | some _, true => Distribution.dirac none
  cost
    | none, _ => 0
    | some false, false => 2
    | some false, true => 4
    | some true, false => 4
    | some true, true => 3

theorem first_row_mean (v : State → ℝ) : first_row.mean v = (v none + v (some false)) / 2 := by
  rw [first_row, mean_mix, uniform_bool, Distribution.mean_bernoulli]
  simp only [Bool.false_eq_true, if_false, if_true, Distribution.mean_dirac]
  ring

theorem other_row_mean (v : State → ℝ) : other_row.mean v = (v none + v (some true)) / 2 := by
  rw [other_row, mean_mix, uniform_bool, Distribution.mean_bernoulli]
  simp only [Bool.false_eq_true, if_false, if_true, Distribution.mean_dirac]
  ring

theorem first_row_weights : first_row.weight none = 1 / 2 ∧
    first_row.weight (some false) = 1 / 2 ∧ first_row.weight (some true) = 0 := by
  classical
  rw [← mean_atom first_row none, ← mean_atom first_row (some false), ← mean_atom first_row (some true)]
  simp only [first_row_mean]
  norm_num [atom]
  decide

theorem other_row_weights : other_row.weight none = 1 / 2 ∧
    other_row.weight (some false) = 0 ∧ other_row.weight (some true) = 1 / 2 := by
  classical
  rw [← mean_atom other_row none, ← mean_atom other_row (some false), ← mean_atom other_row (some true)]
  simp only [other_row_mean]
  norm_num [atom]
  decide

/-- Math Workspace anchor: h-5eaca52d19d8b217

Every row dominates one half of the atom at state zero. -/
theorem common_minorization : CommonMinorization stage (Distribution.dirac none) (1 / 2) := by
  classical
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro x a y
  cases y with
  | none =>
      cases x with
      | none =>
          change (1 / 2) * (Distribution.dirac none).weight none ≤ first_row.weight none
          norm_num [Distribution.dirac, first_row_weights.1]
      | some b =>
          change Bool at a
          cases a
          · change (1 / 2) * (Distribution.dirac none).weight none ≤ other_row.weight none
            norm_num [Distribution.dirac, other_row_weights.1]
          · change (1 / 2) * (Distribution.dirac none : Distribution State).weight none ≤
              (Distribution.dirac none : Distribution State).weight none
            norm_num [Distribution.dirac]
  | some b => simpa [Distribution.dirac] using (stage.transition x a).nonneg (some b)

theorem action_zero (v : State → ℝ) (a : PUnit) :
    stage.action_value v none a = (v none + v (some false)) / 2 := by
  change 0 + first_row.mean v = _
  rw [zero_add, first_row_mean]

theorem action_one (v : State → ℝ) (a : Bool) :
    stage.action_value v (some false) a = if a then 4 + v none else 2 + (v none + v (some true)) / 2 := by
  cases a
  · change 2 + other_row.mean v = _
    rw [other_row_mean]
    rfl
  · change 4 + (Distribution.dirac none).mean v = _
    rw [Distribution.mean_dirac]
    rfl

theorem action_two (v : State → ℝ) (a : Bool) :
    stage.action_value v (some true) a = if a then 3 + v none else 4 + (v none + v (some true)) / 2 := by
  cases a
  · change 4 + other_row.mean v = _
    rw [other_row_mean]
    rfl
  · change 3 + (Distribution.dirac none).mean v = _
    rw [Distribution.mean_dirac]
    rfl

def bias : State → ℝ
  | none => 0
  | some _ => 2

def table : (x : State) → stage.Action x
  | none => PUnit.unit
  | some false => false
  | some true => true

theorem table_equations_unique {g : ℝ} {h : State → ℝ} (hz : h none = 0)
    (hh : ∀ x, stage.action_value h x (table x) = g + h x) : g = 1 ∧ h = bias := by
  have h₀ := hh none
  have h₁ := hh (some false)
  have h₂ := hh (some true)
  norm_num [table, action_zero, action_one, action_two, hz] at h₀ h₁ h₂
  refine ⟨by linarith only [h₀, h₁, h₂], funext fun x => ?_⟩
  cases x with
  | none => exact hz
  | some b =>
      cases b
      · change h (some false) = 2
        linarith only [h₀, h₁, h₂]
      · change h (some true) = 2
        linarith only [h₀, h₁, h₂]

theorem numerical_action_values :
    stage.action_value bias (some false) false = 3 ∧ stage.action_value bias (some false) true = 4 ∧
      stage.action_value bias (some true) false = 5 ∧ stage.action_value bias (some true) true = 3 := by
  norm_num [action_one, action_two, bias]

theorem table_action_equation (x : State) : stage.action_value bias x (table x) = 1 + bias x := by
  cases x with
  | none => norm_num [table, action_zero, bias]
  | some b => cases b <;> norm_num [table, action_one, action_two, bias]

theorem table_is_minimizing (x : State) : stage.action_value bias x (table x) = average_bellman stage bias x := by
  have hl (a : stage.Action x) : stage.action_value bias x (table x) ≤ stage.action_value bias x a := by
    cases x with
    | none => simp [table, action_zero]
    | some b =>
        change Bool at a
        cases b <;> cases a <;> norm_num [table, action_one, action_two, bias]
  obtain ⟨a, ha⟩ := stage.exists_minimizer bias x
  exact le_antisymm ((hl a).trans_eq ha) (stage.bellman_le bias x (table x))

/-- Math Workspace anchor: h-5eaca52d19d8b217

The specified table reaches average cost one at every initial state with bias `(0, 2, 2)`. -/
theorem average_solution : AverageSolution stage 1 bias :=
  fun x => (table_action_equation x).symm.trans (table_is_minimizing x)

theorem unique_solution {g : ℝ} {h : State → ℝ} (hz : h none = 0)
    (hh : AverageSolution stage g h) : g = 1 ∧ h = bias :=
  unique_normalized_pair common_minorization hz rfl hh average_solution

theorem table_optimal (x : State) :
    Tendsto (expected_average (Strategy.stationary table : Strategy stage x)) atTop (𝓝 1) ∧
      ∀ π : Strategy stage x, 1 ≤ average_cost π :=
  ⟨greedy_solution_converges average_solution (stationary_is_greedy bias table table_is_minimizing),
    average_solution_le_cost average_solution⟩

end ThreeState

end

end MathLibrary.StochasticControl.AverageCost.FiniteNumerical
