import MathLibrary.StochasticControl.RelativeValueIteration
import MathLibrary.StochasticControl.MarkovDiscountLimit
import MathLibrary.StochasticControl.PoissonExamples

/-! A common-row model and a periodic two-state model for relative value iteration. -/

open Filter Function
open scoped Topology

namespace MathLibrary.StochasticControl.AverageCost

open Discounted

universe u v

noncomputable section

variable {S : Type u} [Fintype S]

private theorem chain_stage_bellman (P : Kernel S) (c f : S → ℝ) (x : S) :
    average_bellman (chain_stage P c) f x = c x + P.expect f x := by
  obtain ⟨a, ha⟩ := (chain_stage P c).exists_minimizer f x
  exact ha.symm

namespace CommonRow

variable {m : Stage.{u, v} S} {ν : Distribution S}

/-- The smallest immediate cost at each state. -/
def immediate_min (m : Stage.{u, v} S) : S → ℝ := average_bellman m 0

theorem same_row_minorization (hr : ∀ x a, m.transition x a = ν) : CommonMinorization m ν 1 :=
  ⟨by norm_num, le_rfl, fun x a y => by rw [hr x a, one_mul]⟩

theorem bellman_same_row (hr : ∀ x a, m.transition x a = ν) (v : S → ℝ) :
    average_bellman m v = immediate_min m + fun _ => ν.mean v := by
  funext x
  have h (a : m.Action x) : m.action_value v x a = m.action_value 0 x a + ν.mean v := by
    simp only [Stage.action_value, hr x a]
    change m.cost x a + ν.mean v = m.cost x a + ν.mean (fun _ => 0) + ν.mean v
    rw [Distribution.mean_const, add_zero]
  obtain ⟨a, ha⟩ := m.exists_minimizer (0 : S → ℝ) x
  obtain ⟨b, hb⟩ := m.exists_minimizer v x
  change m.bellman v x = m.bellman 0 x + ν.mean v
  exact le_antisymm
    ((m.bellman_le v x a).trans_eq ((h a).trans (congrArg (· + ν.mean v) ha)))
    ((add_le_add (m.bellman_le 0 x b) (le_refl _)).trans_eq ((h b).symm.trans hb))

/-- Math Workspace anchor: h-a732c483997f9be7

A common transition row makes the first normalized iterate independent of the initial value. -/
theorem one_step_exact (hr : ∀ x a, m.transition x a = ν) (z : S) (v : S → ℝ) :
    relative_bellman m z v = normalize z (immediate_min m) := by
  unfold relative_bellman
  rw [bellman_same_row hr]
  funext x
  simp only [normalize, Pi.add_apply]
  ring

theorem stays_exact (hr : ∀ x a, m.transition x a = ν) (z : S) (v : S → ℝ) (n : ℕ) :
    (relative_bellman m z)^[n + 1] v = normalize z (immediate_min m) := by
  rw [iterate_succ_apply', one_step_exact hr]

theorem same_row_solution (hr : ∀ x a, m.transition x a = ν) (z : S) :
    AverageSolution m (ν.mean (immediate_min m)) (normalize z (immediate_min m)) := by
  intro x
  rw [bellman_same_row hr]
  let b := immediate_min m
  have hmean : ν.mean (normalize z b) = ν.mean b - b z := by
    change ν.mean (fun y => b y - b z) = _
    rw [ν.mean_sub, ν.mean_const]
  change ν.mean b + (b x - b z) = b x + ν.mean (normalize z b)
  rw [hmean]
  ring

theorem cheapest_actions_optimal [Nonempty S] (hr : ∀ x a, m.transition x a = ν)
    (a : (y : S) → m.Action y) (ha : ∀ y, m.cost y (a y) = immediate_min m y) (x : S) :
    Tendsto (expected_average (Strategy.stationary a : Strategy m x)) atTop (𝓝 (ν.mean (immediate_min m))) ∧
      ∀ π : Strategy m x, ν.mean (immediate_min m) ≤ average_cost π := by
  let h := normalize x (immediate_min m)
  have hg : GreedyFor (Strategy.stationary a : Strategy m x) h := by
    apply stationary_is_greedy
    intro y
    rw [Stage.action_value, hr y (a y), ha y, bellman_same_row hr]
    rfl
  exact ⟨greedy_solution_converges (same_row_solution hr x) hg,
    average_solution_le_cost (same_row_solution hr x)⟩

def toy_law : Distribution Bool := Distribution.bernoulli (3 / 4) (by norm_num) (by norm_num)

def toy_cost (x : Bool) : ℝ := if x then -1 else 2

def toy_stage : Stage.{0, 0} Bool := chain_stage (fun _ => toy_law) toy_cost

def toy_bias (x : Bool) : ℝ := if x then -3 else 0

/-- Math Workspace anchor: h-a732c483997f9be7

For the indicated two-point law and costs, the bias is `(0,-3)` and the average is `-1/4`. -/
theorem toy_exact (v : Bool → ℝ) :
    relative_bellman toy_stage false v = toy_bias ∧ AverageSolution toy_stage (-1 / 4) toy_bias := by
  have hr (x : Bool) (a : toy_stage.Action x) : toy_stage.transition x a = toy_law := rfl
  have hb : immediate_min toy_stage = toy_cost := by
    funext x
    change average_bellman (chain_stage (fun _ => toy_law) toy_cost) 0 x = _
    rw [chain_stage_bellman]
    change toy_cost x + toy_law.mean (fun _ => 0) = _
    rw [Distribution.mean_const, add_zero]
  have hnorm : normalize false (immediate_min toy_stage) = toy_bias := by
    rw [hb]
    funext x
    cases x <;> norm_num [normalize, toy_cost, toy_bias]
  have hg : toy_law.mean (immediate_min toy_stage) = -1 / 4 := by
    rw [hb, toy_law, Distribution.mean_bernoulli]
    norm_num [toy_cost]
  refine ⟨(one_step_exact hr false v).trans hnorm, ?_⟩
  simpa only [hnorm, hg] using same_row_solution hr false

end CommonRow

namespace PeriodicRelative

def periodic_cost (x : Bool) : ℝ := if x then 2 else 0

def periodic_stage : Stage.{0, 0} Bool := chain_stage swap_kernel periodic_cost

def periodic_bias (x : Bool) : ℝ := if x then 1 else 0

theorem bellman_periodic (v : Bool → ℝ) (x : Bool) :
    average_bellman periodic_stage v x = periodic_cost x + v (!x) := by
  rw [periodic_stage, chain_stage_bellman]
  change _ + (Distribution.dirac (!x)).mean v = _
  rw [Distribution.mean_dirac]

/-- Math Workspace anchor: h-a06dd5c17c7fe487

The two point-mass rows have disjoint supports and no common positive minorization. -/
theorem no_common_row (ν : Distribution Bool) (ε : ℝ) : ¬ CommonMinorization periodic_stage ν ε := by
  intro hm
  have hz (x : Bool) : ν.weight x = 0 := by
    have h := hm.weight_le x PUnit.unit x
    change ε * ν.weight x ≤ (Distribution.dirac (!x)).weight x at h
    have hzero : (Distribution.dirac (!x)).weight x = 0 := by
      classical
      cases x <;> norm_num [Distribution.dirac]
    rw [hzero] at h
    refine le_antisymm ?_ (ν.nonneg x)
    by_contra! hp
    exact (not_lt_of_ge h) (mul_pos hm.pos hp)
  have hsum := ν.sum_eq_one
  simp only [hz, Finset.sum_const_zero] at hsum
  norm_num at hsum

theorem periodic_solution : AverageSolution periodic_stage 1 periodic_bias := by
  intro x
  rw [bellman_periodic]
  cases x <;> norm_num [periodic_bias, periodic_cost]

theorem periodic_solution_unique {g : ℝ} {h : Bool → ℝ} (hz : h false = 0)
    (hh : AverageSolution periodic_stage g h) : g = 1 ∧ h = periodic_bias := by
  have hlo := hh false
  have hhi := hh true
  rw [bellman_periodic] at hlo hhi
  simp only [periodic_cost, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true,
    hz, add_zero, zero_add] at hlo hhi
  refine ⟨by linarith only [hlo, hhi], funext fun x => ?_⟩
  cases x
  · exact hz
  · change h true = 1
    linarith only [hlo, hhi]

theorem periodic_step_true (v : Bool → ℝ) :
    relative_bellman periodic_stage false v true = 2 + v false - v true := by
  simp only [relative_bellman, normalize, bellman_periodic, periodic_cost, if_true, Bool.false_eq_true,
    if_false, Bool.not_true, Bool.not_false, zero_add]

theorem periodic_iterate_false (n : ℕ) :
    ((relative_bellman periodic_stage false)^[n] 0) false = 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [iterate_succ_apply', relative_bellman_at]

theorem periodic_iterate_true (n : ℕ) :
    ((relative_bellman periodic_stage false)^[n] 0) true = if n % 2 = 0 then 0 else 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iterate_succ_apply', periodic_step_true, periodic_iterate_false, ih]
      by_cases hn : n % 2 = 0
      · have hn' : (n + 1) % 2 ≠ 0 := by omega
        simp [hn, hn']
      · have hn' : (n + 1) % 2 = 0 := by omega
        simp [hn, hn']

/-- Math Workspace anchor: h-a06dd5c17c7fe487

The normalized iterates from zero alternate and have no limit. -/
theorem periodic_iterates_no_limit : ¬ ∃ h : Bool → ℝ,
    Tendsto (fun n : ℕ => (relative_bellman periodic_stage false)^[n] 0) atTop (𝓝 h) := by
  rintro ⟨h, ht⟩
  have ht' : Tendsto (fun n => ((relative_bellman periodic_stage false)^[n] 0) true) atTop (𝓝 (h true)) :=
    ((continuous_apply true).tendsto h).comp ht
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht' (1 / 2) (by norm_num)
  have h₀ := hN (2 * N) (by omega)
  have h₁ := hN (2 * N + 1) (by omega)
  rw [periodic_iterate_true, if_pos (by omega), Real.dist_eq] at h₀
  rw [periodic_iterate_true, if_neg (by omega), Real.dist_eq] at h₁
  linarith only [(abs_lt.mp h₀).1, (abs_lt.mp h₁).2]

theorem periodic_pair_mean (n : ℕ) :
    (fun x => (((relative_bellman periodic_stage false)^[n] 0) x +
      ((relative_bellman periodic_stage false)^[n + 1] 0) x) / 2) = periodic_bias := by
  funext x
  cases x
  · rw [periodic_iterate_false, periodic_iterate_false]
    norm_num [periodic_bias]
  · rw [periodic_iterate_true, periodic_iterate_true]
    by_cases hn : n % 2 = 0
    · have hn' : (n + 1) % 2 ≠ 0 := by omega
      norm_num [periodic_bias, hn, hn']
    · have hn' : (n + 1) % 2 = 0 := by omega
      norm_num [periodic_bias, hn, hn']

end PeriodicRelative

end

end MathLibrary.StochasticControl.AverageCost
