import MathLibrary.StochasticControl.PoissonEquation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-! The undiscounted finite-history ledger and average-cost Bellman certificates. -/

open scoped Topology

namespace MathLibrary.StochasticControl.AverageCost

open Discounted Filter

universe u v

noncomputable section

variable {S : Type u} [Fintype S]
variable {m : Stage.{u, v} S} {x : S}

/-- The undiscounted expectation under the strategy's finite-history probability law. -/
def expected_ledger (π : Strategy m x) (n : ℕ) : ℝ := truncated_cost 1 π n

theorem expected_ledger_eq (π : Strategy m x) (n : ℕ) :
    expected_ledger π n = (π.tree n History.start).expected_cost (fun _ => 0) := by
  have h (k : ℕ) {t : ℕ} {y : S} (p : History m x t y)
      (q : Trajectory (List.replicate k m) y) :
      discounted_path_cost 1 (fun _ => 0) k p q = Trajectory.total_cost (fun _ => 0) _ _ q := by
    induction k generalizing t y with
    | zero => rfl
    | succ k ih =>
        change m.cost y q.1 + 1 * discounted_path_cost 1 (fun _ => 0) k (p.step q.1 q.2.1) q.2.2 = _
        rw [one_mul, ih]
        rfl
  unfold expected_ledger truncated_cost PolicyTree.expected_cost
  rw [prefix_eq_trajectory_expect]
  exact congrArg (π.tree n History.start).expect (funext (h n History.start))

def expected_average (π : Strategy m x) (n : ℕ) : ℝ := expected_ledger π n / n

/-- Math Workspace anchor: h-998e4f7559c76704

The average-cost objective is the limsup of the actual finite-horizon expected averages. -/
def average_cost (π : Strategy m x) : ℝ := limsup (expected_average π) atTop

/-- The undiscounted Bellman operator is the finite minimum of the one-stage action costs. -/
abbrev average_bellman (m : Stage.{u, v} S) : (S → ℝ) → S → ℝ := m.bellman

theorem bellman_discount_one (m : Stage.{u, v} S) (f : S → ℝ) :
    Discounted.bellman m 1 f = average_bellman m f := by
  simp only [Discounted.bellman, one_mul]

theorem average_bellman_add_const (m : Stage.{u, v} S) (f : S → ℝ) (r : ℝ) :
    average_bellman m (f + fun _ => r) = average_bellman m f + fun _ => r := by
  funext y
  have h (a : m.Action y) : m.action_value (f + fun _ => r) y a = m.action_value f y a + r := by
    change m.cost y a + (m.transition y a).mean (fun z => f z + r) = _
    rw [Discounted.mean_add_const]
    unfold Stage.action_value
    ring
  obtain ⟨a, ha⟩ := m.exists_minimizer f y
  obtain ⟨b, hb⟩ := m.exists_minimizer (f + fun _ => r) y
  change m.bellman (f + fun _ => r) y = m.bellman f y + r
  apply le_antisymm
  · exact (m.bellman_le _ _ a).trans_eq ((h a).trans (congrArg (· + r) ha))
  · exact (add_le_add (m.bellman_le f y b) (le_refl r)).trans_eq ((h b).symm.trans hb)

def AverageSolution (m : Stage.{u, v} S) (g : ℝ) (h : S → ℝ) : Prop :=
  ∀ y, g + h y = average_bellman m h y

/-- Each positive-probability action is a Bellman minimizer at its current state. -/
def GreedyFor (π : Strategy m x) (f : S → ℝ) : Prop :=
  ∀ {t y} (p : History m x t y) a, 0 < (π p).weight a → m.action_value f y a = average_bellman m f y

def minimizing_table (m : Stage.{u, v} S) (v : S → ℝ) (y : S) : m.Action y :=
  Classical.choose (m.exists_minimizer v y)

theorem table_minimizes (m : Stage.{u, v} S) (v : S → ℝ) (y : S) :
    m.action_value v y (minimizing_table m v y) = average_bellman m v y :=
  Classical.choose_spec (m.exists_minimizer v y)

theorem stationary_is_greedy (v : S → ℝ) (a : (y : S) → m.Action y)
    (ha : ∀ y, m.action_value v y (a y) = average_bellman m v y) :
    GreedyFor (Strategy.stationary a : Strategy m x) v := by
  classical
  intro t y p b hb
  have he : b = a y := by
    by_contra hne
    simp [Strategy.stationary, Distribution.dirac, hne] at hb
  rw [he, ha]

private theorem greedy_step_mean {π : Strategy m x} {v : S → ℝ} (hv : GreedyFor π v)
    {t : ℕ} {y : S} (p : History m x t y) :
    (π p).mean (m.action_value v y) = average_bellman m v y := by
  rw [← (π p).mean_const (average_bellman m v y), Distribution.mean, Distribution.mean]
  apply Finset.sum_congr rfl
  intro a _
  rcases ((π p).nonneg a).eq_or_lt with ha | ha
  · simp only [← ha, zero_mul]
  · rw [hv p a ha]

private theorem prefix_lower (π : Strategy m x) (v : S → ℝ) (r : ℝ)
    (step : ∀ {t y} (p : History m x t y), v y + r ≤ (π p).mean (m.action_value v y))
    (n : ℕ) {t : ℕ} {y : S} (p : History m x t y) :
    v y + (n : ℝ) * r ≤ prefix_value 1 π (fun {_ z} _ => v z) n p := by
  induction n generalizing t y with
  | zero => simp [prefix_value]
  | succ n ih =>
      simp only [prefix_value, one_mul, Nat.cast_succ]
      calc
        _ ≤ (π p).mean (m.action_value v y) + (n : ℝ) * r := by linarith only [step p]
        _ = (π p).mean (fun a => m.action_value v y a + (n : ℝ) * r) :=
          (Discounted.mean_add_const _ _ _).symm
        _ ≤ _ := by
          apply mean_mono
          intro a
          have hb := mean_mono (m.transition y a) fun z => ih (p.step a z)
          rw [Discounted.mean_add_const] at hb
          unfold Stage.action_value
          linarith only [hb]

private theorem prefix_upper (π : Strategy m x) (v : S → ℝ) (r : ℝ)
    (step : ∀ {t y} (p : History m x t y), (π p).mean (m.action_value v y) ≤ v y + r)
    (n : ℕ) {t : ℕ} {y : S} (p : History m x t y) :
    prefix_value 1 π (fun {_ z} _ => v z) n p ≤ v y + (n : ℝ) * r := by
  induction n generalizing t y with
  | zero => simp [prefix_value]
  | succ n ih =>
      simp only [prefix_value, one_mul, Nat.cast_succ]
      calc
        _ ≤ (π p).mean (fun a => m.action_value v y a + (n : ℝ) * r) := by
          apply mean_mono
          intro a
          have hb := mean_mono (m.transition y a) fun z => ih (p.step a z)
          rw [Discounted.mean_add_const] at hb
          unfold Stage.action_value
          linarith only [hb]
        _ = (π p).mean (m.action_value v y) + (n : ℝ) * r := Discounted.mean_add_const _ _ _
        _ ≤ _ := by linarith only [step p]

private theorem prefix_const (π : Strategy m x) (r : ℝ) (n : ℕ) :
    prefix_value 1 π (fun _ => r) n History.start = expected_ledger π n + r := by
  simpa only [zero_add, one_pow, one_mul, expected_ledger, truncated_cost] using
    prefix_add_const 1 π (fun _ => 0) r n History.start

variable [Nonempty S]

def lower_residual (m : Stage.{u, v} S) (v : S → ℝ) : ℝ := lower_value (average_bellman m v - v)

def upper_residual (m : Stage.{u, v} S) (v : S → ℝ) : ℝ := upper_value (average_bellman m v - v)

theorem residual_lower_ledger (π : Strategy m x) (v : S → ℝ) (n : ℕ) :
    (n : ℝ) * lower_residual m v + v x - upper_value v ≤ expected_ledger π n := by
  have hstep {t y} (p : History m x t y) :
      v y + lower_residual m v ≤ (π p).mean (m.action_value v y) := by
    rw [← (π p).mean_const (v y + lower_residual m v)]
    apply mean_mono
    intro a
    exact (show v y + lower_residual m v ≤ average_bellman m v y by
      have hr := lower_value_le (average_bellman m v - v) y
      change lower_residual m v ≤ average_bellman m v y - v y at hr
      linarith only [hr]).trans (m.bellman_le v y a)
  have hl := prefix_lower π v (lower_residual m v) hstep n History.start
  have hu := prefix_mono (β := 1) (by norm_num) π (fun {_ y} _ => le_upper_value v y) n History.start
  rw [prefix_const] at hu
  linarith only [hl, hu]

theorem residual_upper_ledger {π : Strategy m x} {v : S → ℝ} (hv : GreedyFor π v) (n : ℕ) :
    expected_ledger π n ≤ (n : ℝ) * upper_residual m v + v x - lower_value v := by
  have hstep {t y} (p : History m x t y) :
      (π p).mean (m.action_value v y) ≤ v y + upper_residual m v := by
    rw [greedy_step_mean hv p]
    have hr := le_upper_value (average_bellman m v - v) y
    change average_bellman m v y - v y ≤ upper_residual m v at hr
    linarith only [hr]
  have hu := prefix_upper π v (upper_residual m v) hstep n History.start
  have hl := prefix_mono (β := 1) (by norm_num) π (fun {_ y} _ => lower_value_le v y) n History.start
  rw [prefix_const] at hl
  linarith only [hu, hl]

theorem expected_average_abs_le (π : Strategy m x) (n : ℕ) : |expected_average π n| ≤ max_cost m := by
  have hl {t y} (p : History m x t y) : -max_cost m ≤ (π p).mean (m.action_value (fun _ => 0) y) := by
    rw [← (π p).mean_const (-max_cost m)]
    exact mean_mono _ fun a => by simpa [Stage.action_value] using (abs_le.mp (abs_cost_le_max m y a)).1
  have hu {t y} (p : History m x t y) : (π p).mean (m.action_value (fun _ => 0) y) ≤ max_cost m := by
    rw [← (π p).mean_const (max_cost m)]
    exact mean_mono _ fun a => by simpa [Stage.action_value] using (abs_le.mp (abs_cost_le_max m y a)).2
  cases n with
  | zero => simpa [expected_average] using max_cost_nonneg m
  | succ n =>
      have hpos : 0 < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hlo := prefix_lower π (fun _ => 0) (-max_cost m) (fun p => by simpa using hl p) (n + 1) History.start
      have hhi := prefix_upper π (fun _ => 0) (max_cost m) (fun p => by simpa using hu p) (n + 1) History.start
      have habs : |expected_ledger π (n + 1)| ≤ ((n + 1 : ℕ) : ℝ) * max_cost m := by
        exact abs_le.mpr ⟨by simpa only [zero_add, mul_neg] using hlo, by simpa only [zero_add] using hhi⟩
      rw [expected_average, abs_div, abs_of_nonneg hpos.le]
      exact (div_le_iff₀ hpos).2 (by simpa only [mul_comm] using habs)

private theorem average_bounded_above (π : Strategy m x) : atTop.IsBoundedUnder (· ≤ ·) (expected_average π) :=
  isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (abs_le.mp (expected_average_abs_le π n)).2)

private theorem average_bounded_below (π : Strategy m x) : atTop.IsBoundedUnder (· ≥ ·) (expected_average π) :=
  isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (abs_le.mp (expected_average_abs_le π n)).1)

/-- Math Workspace anchor: h-7907d1b712d4ff60

The lower residual bounds the liminf for every randomized history strategy. -/
theorem residual_le_liminf (π : Strategy m x) (v : S → ℝ) :
    lower_residual m v ≤ liminf (expected_average π) atTop := by
  let a (n : ℕ) : ℝ := lower_residual m v + (v x - upper_value v) / (n : ℝ)
  have ha : Tendsto a atTop (𝓝 (lower_residual m v)) := by
    have ht : Tendsto (fun n : ℕ => (v x - upper_value v) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [add_zero] using tendsto_const_nhds.add ht
  have he : a ≤ᶠ[atTop] expected_average π := by
    refine eventually_atTop.2 ⟨1, fun n hn => ?_⟩
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc
      a n = ((n : ℝ) * lower_residual m v + v x - upper_value v) / n := by
        unfold a
        field_simp [hn'.ne']
        ring
      _ ≤ expected_average π n := div_le_div_of_nonneg_right (residual_lower_ledger π v n) hn'.le
  rw [← ha.liminf_eq]
  exact liminf_le_liminf he ha.isBoundedUnder_ge (average_bounded_above π).isCobounded_flip

/-- Math Workspace anchor: h-7907d1b712d4ff60

The upper residual bounds the limsup under any strategy supported on minimizing actions. -/
theorem limsup_le_residual {π : Strategy m x} {v : S → ℝ} (hv : GreedyFor π v) :
    average_cost π ≤ upper_residual m v := by
  let a (n : ℕ) : ℝ := upper_residual m v + (v x - lower_value v) / (n : ℝ)
  have ha : Tendsto a atTop (𝓝 (upper_residual m v)) := by
    have ht : Tendsto (fun n : ℕ => (v x - lower_value v) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [add_zero] using tendsto_const_nhds.add ht
  have he : expected_average π ≤ᶠ[atTop] a := by
    refine eventually_atTop.2 ⟨1, fun n hn => ?_⟩
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc
      expected_average π n ≤ ((n : ℝ) * upper_residual m v + v x - lower_value v) / n :=
        div_le_div_of_nonneg_right (residual_upper_ledger hv n) hn'.le
      _ = a n := by
        unfold a
        field_simp [hn'.ne']
        ring
  rw [average_cost, ← ha.limsup_eq]
  exact limsup_le_limsup he (average_bounded_below π).isCobounded_flip ha.isBoundedUnder_le

theorem liminf_le_average_cost (π : Strategy m x) : liminf (expected_average π) atTop ≤ average_cost π :=
  liminf_le_limsup (average_bounded_above π) (average_bounded_below π)

theorem solution_residuals {g : ℝ} {v : S → ℝ} (hv : AverageSolution m g v) :
    lower_residual m v = g ∧ upper_residual m v = g := by
  have he : average_bellman m v - v = fun _ => g := by
    funext y
    change average_bellman m v y - v y = g
    rw [← hv y, add_sub_cancel_right]
  rw [lower_residual, upper_residual, he, lower_value, upper_value,
    Finset.inf'_const, Finset.sup'_const]
  exact ⟨rfl, rfl⟩

theorem average_solution_le_cost {g : ℝ} {v : S → ℝ} (hv : AverageSolution m g v) (π : Strategy m x) :
    g ≤ average_cost π :=
  ((solution_residuals hv).1 ▸ residual_le_liminf π v).trans (liminf_le_average_cost π)

/-- Math Workspace anchor: h-7907d1b712d4ff60

A policy greedy for an average Bellman solution achieves a genuine expected-average limit. -/
theorem greedy_solution_converges {g : ℝ} {v : S → ℝ} (hv : AverageSolution m g v)
    {π : Strategy m x} (hπ : GreedyFor π v) : Tendsto (expected_average π) atTop (𝓝 g) := by
  have hlo : g ≤ liminf (expected_average π) atTop :=
    (solution_residuals hv).1 ▸ residual_le_liminf π v
  have hhi : limsup (expected_average π) atTop ≤ g :=
    (solution_residuals hv).2 ▸ limsup_le_residual hπ
  have hm := liminf_le_average_cost π
  exact tendsto_of_liminf_eq_limsup (le_antisymm (hm.trans hhi) hlo) (le_antisymm hhi (hlo.trans hm))
    (average_bounded_above π) (average_bounded_below π)

theorem residual_brackets_solution {g : ℝ} {h : S → ℝ} (hh : AverageSolution m g h)
    (v : S → ℝ) : lower_residual m v ≤ g ∧ g ≤ upper_residual m v := by
  let x := Classical.arbitrary S
  let πh : Strategy m x := Strategy.stationary (minimizing_table m h)
  let πv : Strategy m x := Strategy.stationary (minimizing_table m v)
  have hπh : GreedyFor πh h := stationary_is_greedy h _ (table_minimizes m h)
  have hπv : GreedyFor πv v := stationary_is_greedy v _ (table_minimizes m v)
  refine ⟨(residual_le_liminf πh v).trans_eq (greedy_solution_converges hh hπh).liminf_eq,
    (average_solution_le_cost hh πv).trans (limsup_le_residual hπv)⟩

end

end MathLibrary.StochasticControl.AverageCost
