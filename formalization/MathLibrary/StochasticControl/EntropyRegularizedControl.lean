import MathLibrary.StochasticControl.EntropyRegularizedBellman
import Mathlib.Analysis.SpecificLimits.Basic

/-! Discounted optimality and the small-temperature value bound for entropy regularization. -/

open Filter
open scoped BigOperators Topology
open MathLibrary.StochasticControl.AverageCost (mean_add mean_scale)

namespace MathLibrary.StochasticControl.Discounted.EntropyRegularized

universe u v

noncomputable section

variable {S : Type u} [Fintype S] {m : Stage.{u, v} S}

private theorem softBellman_le_of_le_add (q : Baseline m) {β τ : ℝ}
    (hβ : 0 ≤ β) (hτ : 0 < τ) {f g : S → ℝ} {r : ℝ}
    (h : ∀ y, f y ≤ g y + r) (x : S) :
    softBellman m q β τ f x ≤ softBellman m q β τ g x + β * r := by
  let p := softRule m q β τ g x
  have haction (a : m.Action x) :
      action_value m β f x a ≤ action_value m β g x a + β * r := by
    have hmean := mean_mono (m.transition x a) h
    rw [mean_add_const] at hmean
    rw [action_value_eq, action_value_eq]
    linarith only [mul_le_mul_of_nonneg_left hmean hβ]
  have hm := mean_mono p haction
  rw [mean_add_const] at hm
  have hle := (softBellman_isLeast m q β hτ f x).2 ⟨p, rfl⟩
  have he := (softBellman_eq_of_rule_iff m q β hτ g x p).2 rfl
  unfold regularizedMean at hle he
  linarith only [hm, hle, he]

theorem softBellman_monotone (q : Baseline m) {β τ : ℝ} (hβ : 0 ≤ β) (hτ : 0 < τ) :
    Monotone (softBellman m q β τ) := by
  intro f g h x
  simpa only [mul_zero, add_zero] using
    softBellman_le_of_le_add q hβ hτ (r := 0) (fun y => by simpa only [add_zero] using h y) x

theorem softBellman_contraction [Nonempty S] (q : Baseline m) {β τ : ℝ}
    (hβ : 0 ≤ β) (hτ : 0 < τ) (f g : S → ℝ) :
    sup_norm (softBellman m q β τ f - softBellman m q β τ g) ≤ β * sup_norm (f - g) := by
  have hbound (v w : S → ℝ) (y : S) : v y ≤ w y + sup_norm (v - w) := by
    have hx := (abs_le.mp (abs_le_sup_norm (v - w) y)).2
    change v y - w y ≤ sup_norm (v - w) at hx
    linarith only [hx]
  apply sup_norm_le
  intro x
  change |softBellman m q β τ f x - softBellman m q β τ g x| ≤ _
  rw [abs_le]
  have hfg := softBellman_le_of_le_add q hβ hτ (hbound f g) x
  have hgf := softBellman_le_of_le_add q hβ hτ (hbound g f) x
  rw [sup_norm_sub_symm g f] at hgf
  exact ⟨by linarith only [hgf], by linarith only [hfg]⟩

theorem softBellman_fixed_point [Nonempty S] (q : Baseline m) {β τ : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) (hτ : 0 < τ) :
    ∃! v : S → ℝ, softBellman m q β τ v = v :=
  contracting_fixed_point _ hβ hβ' (softBellman_monotone q hβ hτ)
    (softBellman_contraction q hβ hτ)

theorem relativeEntropy_le_log_reciprocal {A : Type*} [Fintype A]
    (p : Distribution A) (q : PositiveLaw A) {η : ℝ} (hη : 0 < η) (hq : ∀ a, η ≤ q.weight a) :
    relativeEntropy p q ≤ Real.log η⁻¹ := by
  calc
    relativeEntropy p q ≤ p.mean (fun _ => Real.log η⁻¹) := by
      apply Finset.sum_le_sum
      intro a _
      by_cases hp : p.weight a = 0
      · simp [hp]
      have hweight : p.weight a ≤ 1 := by
        rw [← p.sum_eq_one]
        exact Finset.single_le_sum (fun b _ => p.nonneg b) (Finset.mem_univ a)
      have hratio : p.weight a / q.weight a ≤ η⁻¹ := by
        calc
          p.weight a / q.weight a ≤ 1 / q.weight a := div_le_div_of_nonneg_right hweight (q.pos a).le
          _ ≤ 1 / η := one_div_le_one_div_of_le hη (hq a)
          _ = η⁻¹ := one_div _
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (div_pos (lt_of_le_of_ne (p.nonneg a) (Ne.symm hp)) (q.pos a)) hratio)
        (p.nonneg a)
    _ = _ := p.mean_const _

private instance actionPairNonempty [Nonempty S] : Nonempty (Sigma m.Action) := by
  obtain ⟨x⟩ := ‹Nonempty S›
  obtain ⟨a⟩ := m.actionNonempty x
  exact ⟨⟨x, a⟩⟩

def minimumBaselineWeight [Nonempty S] (q : Baseline m) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Sigma m.Action => (q i.1).weight i.2)

theorem minimumBaselineWeight_pos [Nonempty S] (q : Baseline m) :
    0 < minimumBaselineWeight q := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Sigma m.Action => (q i.1).weight i.2)
  change minimumBaselineWeight q = _ at hi
  rw [hi]
  exact (q i.1).pos i.2

theorem minimumBaselineWeight_le [Nonempty S] (q : Baseline m) (x : S) (a : m.Action x) :
    minimumBaselineWeight q ≤ (q x).weight a :=
  Finset.inf'_le (fun i : Sigma m.Action => (q i.1).weight i.2) (Finset.mem_univ (⟨x, a⟩ : Sigma m.Action))

theorem baselineEntropy_bound [Nonempty S] (q : Baseline m) (x : S) (p : Distribution (m.Action x)) :
    relativeEntropy p (q x) ≤ Real.log (minimumBaselineWeight q)⁻¹ :=
  relativeEntropy_le_log_reciprocal p (q x) (minimumBaselineWeight_pos q) (minimumBaselineWeight_le q x)

section HistoryCost

variable {start : S}

private def terminalHistoryTest (g : HistoryValue m start) :
    (n : ℕ) → {t : ℕ} → {x : S} → History m start t x →
    Trajectory (List.replicate n m) x → ℝ
  | 0, _, _, h, _ => g h
  | n + 1, _, _, h, path => terminalHistoryTest g n (h.step path.1 path.2.1) path.2.2

/-- Expectation of a terminal history test under the strategy's finite conditional path law. -/
def historyMean (π : Strategy m start) (g : HistoryValue m start) (n : ℕ)
    {t : ℕ} {x : S} (h : History m start t x) : ℝ :=
  (π.tree n h).expect (terminalHistoryTest g n h)

private theorem historyMean_zero (π : Strategy m start) (g : HistoryValue m start)
    {t : ℕ} {x : S} (h : History m start t x) : historyMean π g 0 h = g h := rfl

private theorem historyMean_succ (π : Strategy m start) (g : HistoryValue m start) (n : ℕ)
    {t : ℕ} {x : S} (h : History m start t x) :
    historyMean π g (n + 1) h =
      (π h).mean (fun a => (m.transition x a).mean (fun y => historyMean π g n (h.step a y))) := rfl

private theorem historyMean_mono (π : Strategy m start) {f g : HistoryValue m start}
    (hfg : ∀ {t x} (h : History m start t x), f h ≤ g h) (n : ℕ)
    {t : ℕ} {x : S} (h : History m start t x) : historyMean π f n h ≤ historyMean π g n h := by
  induction n generalizing t x with
  | zero => exact hfg h
  | succ n ih =>
      rw [historyMean_succ, historyMean_succ]
      exact mean_mono _ fun a => mean_mono _ fun y => ih (h.step a y)

private theorem historyMean_const (π : Strategy m start) (c : ℝ) (n : ℕ)
    {t : ℕ} {x : S} (h : History m start t x) : historyMean π (fun _ => c) n h = c := by
  induction n generalizing t x with
  | zero => rfl
  | succ n ih => simp only [historyMean_succ, ih, Distribution.mean_const]

private theorem historyMean_abs_le (π : Strategy m start) (g : HistoryValue m start)
    {r : ℝ} (hg : ∀ {t x} (h : History m start t x), |g h| ≤ r) (n : ℕ)
    {t : ℕ} {x : S} (h : History m start t x) : |historyMean π g n h| ≤ r := by
  rw [abs_le]
  constructor
  · simpa only [historyMean_const] using historyMean_mono π
      (f := fun _ => -r) (g := g) (fun h' => (abs_le.mp (hg h')).1) n h
  · simpa only [historyMean_const] using historyMean_mono π
      (f := g) (g := fun _ => r) (fun h' => (abs_le.mp (hg h')).2) n h

private theorem historyMean_add (π : Strategy m start) (f g : HistoryValue m start) (n : ℕ)
    {t : ℕ} {x : S} (h : History m start t x) :
    historyMean π (fun h' => f h' + g h') n h = historyMean π f n h + historyMean π g n h := by
  induction n generalizing t x with
  | zero => rfl
  | succ n ih => simp only [historyMean_succ, ih, mean_add]

private theorem historyMean_scale (π : Strategy m start) (f : HistoryValue m start) (c : ℝ) (n : ℕ)
    {t : ℕ} {x : S} (h : History m start t x) :
    historyMean π (fun h' => c * f h') n h = c * historyMean π f n h := by
  induction n generalizing t x with
  | zero => rfl
  | succ n ih => simp only [historyMean_succ, ih, mean_scale]

private def nextHistoryValue (π : Strategy m start) (g : HistoryValue m start) :
    HistoryValue m start :=
  fun {_ x} h => (π h).mean (fun a => (m.transition x a).mean (fun y => g (h.step a y)))

private theorem historyMean_next (π : Strategy m start) (g : HistoryValue m start) (n : ℕ)
    {t : ℕ} {x : S} (h : History m start t x) :
    historyMean π (nextHistoryValue π g) n h = historyMean π g (n + 1) h := by
  induction n generalizing t x with
  | zero => rfl
  | succ n ih =>
      rw [historyMean_succ π (nextHistoryValue π g) n h, historyMean_succ π g (n + 1) h]
      simp only [ih]

/-- The immediate conditional action cost and entropy fee at a full history. -/
def regularizedHistoryCost (q : Baseline m) (τ : ℝ) (π : Strategy m start) :
    HistoryValue m start :=
  fun {_ x} h => regularizedMean (π h) (q x) τ (m.cost x)

def regularizedStageExpectation (q : Baseline m) (τ : ℝ) (π : Strategy m start) (n : ℕ) : ℝ :=
  historyMean π (regularizedHistoryCost q τ π) n History.start

/-- The sum of the expected discounted conditional costs of the original strategy. -/
def regularizedCost (q : Baseline m) (β τ : ℝ) (π : Strategy m start) : ℝ :=
  ∑' n : ℕ, β ^ n * regularizedStageExpectation q τ π n

private theorem regularizedHistoryCost_abs_le [Nonempty S] (q : Baseline m)
    {τ : ℝ} (hτ : 0 ≤ τ) (π : Strategy m start) {t : ℕ} {x : S} (h : History m start t x) :
    |regularizedHistoryCost q τ π h| ≤ max_cost m + τ * Real.log (minimumBaselineWeight q)⁻¹ := by
  have hc : |(π h).mean (m.cost x)| ≤ max_cost m := by
    rw [abs_le]
    constructor
    · simpa only [Distribution.mean_const] using mean_mono (π h)
        (f := fun _ => -max_cost m) (g := m.cost x)
        (fun a => (abs_le.mp (abs_cost_le_max m x a)).1)
    · simpa only [Distribution.mean_const] using mean_mono (π h)
        (f := m.cost x) (g := fun _ => max_cost m)
        (fun a => (abs_le.mp (abs_cost_le_max m x a)).2)
  unfold regularizedHistoryCost regularizedMean
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (mul_nonneg hτ (relativeEntropy_nonneg _ _))]
  exact add_le_add hc (mul_le_mul_of_nonneg_left (baselineEntropy_bound q x _) hτ)

theorem regularizedCost_summable [Nonempty S] (q : Baseline m) {β τ : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) (hτ : 0 ≤ τ) (π : Strategy m start) :
    Summable (fun n : ℕ => β ^ n * regularizedStageExpectation q τ π n) := by
  apply ((summable_geometric_of_lt_one hβ hβ').mul_right
    (max_cost m + τ * Real.log (minimumBaselineWeight q)⁻¹)).of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ n)]
  exact mul_le_mul_of_nonneg_left
    (historyMean_abs_le π _ (regularizedHistoryCost_abs_le q hτ π) n History.start) (pow_nonneg hβ n)

private def stateHistoryValue (v : S → ℝ) : HistoryValue m start :=
  fun {_ x} _ => v x

private def expectedStateValue (π : Strategy m start) (v : S → ℝ) (n : ℕ) : ℝ :=
  historyMean π (stateHistoryValue v) n History.start

private theorem regularizedMean_action_value (q : Baseline m) (β τ : ℝ) (π : Strategy m start)
    (v : S → ℝ) {t : ℕ} {x : S} (h : History m start t x) :
    regularizedMean (π h) (q x) τ (action_value m β v x) =
      regularizedHistoryCost q τ π h + β * nextHistoryValue π (stateHistoryValue v) h := by
  rw [show action_value m β v x = (fun a => m.cost x a + β * (m.transition x a).mean v)
      from funext (action_value_eq m β v x)]
  simp only [regularizedMean, regularizedHistoryCost, nextHistoryValue, stateHistoryValue,
    mean_add, mean_scale]
  ring

/-- The history strategy which uses the same Gibbs action distribution at each visit to a state. -/
def softStrategy (q : Baseline m) (β τ : ℝ) (v : S → ℝ) (x : S) : Strategy m x :=
  fun {_ y} _ => softRule m q β τ v y

private theorem fixed_value_le_history_step (q : Baseline m) {β τ : ℝ} (hτ : 0 < τ)
    {v : S → ℝ} (hv : softBellman m q β τ v = v) (π : Strategy m start)
    {t : ℕ} {x : S} (h : History m start t x) :
    v x ≤ regularizedHistoryCost q τ π h + β * nextHistoryValue π (stateHistoryValue v) h := by
  rw [← regularizedMean_action_value q β τ π v h]
  exact (congrFun hv x).symm.le.trans ((softBellman_isLeast m q β hτ v x).2 ⟨π h, rfl⟩)

private theorem expectedStateValue_le_step (q : Baseline m) {β τ : ℝ} (hτ : 0 < τ)
    {v : S → ℝ} (hv : softBellman m q β τ v = v) (π : Strategy m start) (n : ℕ) :
    expectedStateValue π v n ≤ regularizedStageExpectation q τ π n +
      β * expectedStateValue π v (n + 1) := by
  have he := historyMean_mono π (f := stateHistoryValue v)
    (g := fun h => regularizedHistoryCost q τ π h + β * nextHistoryValue π (stateHistoryValue v) h)
    (fun h => fixed_value_le_history_step q hτ hv π h) n History.start
  simpa only [historyMean_add, historyMean_scale, historyMean_next,
    expectedStateValue, regularizedStageExpectation] using he

private theorem softStrategy_expectedStateValue_step (q : Baseline m) {β τ : ℝ} (hτ : 0 < τ)
    {v : S → ℝ} (hv : softBellman m q β τ v = v) (x : S) (n : ℕ) :
    let π : Strategy m x := softStrategy q β τ v x
    expectedStateValue π v n = regularizedStageExpectation q τ π n + β * expectedStateValue π v (n + 1) := by
  let π : Strategy m x := softStrategy q β τ v x
  let g : HistoryValue m x := fun h =>
    regularizedHistoryCost q τ π h + β * nextHistoryValue π (stateHistoryValue v) h
  have hstep {t y} (h : History m x t y) : stateHistoryValue v h = g h := by
    change v y = regularizedHistoryCost q τ π h + β * nextHistoryValue π (stateHistoryValue v) h
    rw [← regularizedMean_action_value q β τ π v h]
    exact (congrFun hv y).symm.trans ((softBellman_eq_of_rule_iff m q β hτ v y (π h)).2 rfl).symm
  have he := le_antisymm
    (historyMean_mono π (f := stateHistoryValue v) (g := g) (fun h => (hstep h).le) n History.start)
    (historyMean_mono π (f := g) (g := stateHistoryValue v) (fun h => (hstep h).ge) n History.start)
  simpa only [g, historyMean_add, historyMean_scale, historyMean_next,
    expectedStateValue, regularizedStageExpectation] using he

private theorem telescoping_lower {β : ℝ} (hβ : 0 ≤ β) (c v : ℕ → ℝ)
    (h : ∀ n, v n ≤ c n + β * v (n + 1)) (n : ℕ) :
    v 0 ≤ (∑ i ∈ Finset.range n, β ^ i * c i) + β ^ n * v n := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        v 0 ≤ (∑ i ∈ Finset.range n, β ^ i * c i) + β ^ n * v n := ih
        _ ≤ (∑ i ∈ Finset.range n, β ^ i * c i) + β ^ n * (c n + β * v (n + 1)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left (h n) (pow_nonneg hβ n)) _
        _ = _ := by
          rw [Finset.sum_range_succ, pow_succ]
          ring

private theorem telescoping_eq (β : ℝ) (c v : ℕ → ℝ)
    (h : ∀ n, v n = c n + β * v (n + 1)) (n : ℕ) :
    v 0 = (∑ i ∈ Finset.range n, β ^ i * c i) + β ^ n * v n := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        v 0 = (∑ i ∈ Finset.range n, β ^ i * c i) + β ^ n * v n := ih
        _ = _ := by
          rw [h n, Finset.sum_range_succ, pow_succ]
          ring

private theorem partial_with_terminal_tendsto [Nonempty S] (q : Baseline m) {β τ : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) (hτ : 0 ≤ τ) (π : Strategy m start) (v : S → ℝ) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, β ^ i * regularizedStageExpectation q τ π i) +
      β ^ n * expectedStateValue π v n) atTop (𝓝 (regularizedCost q β τ π)) := by
  have hb (n : ℕ) : ‖β ^ n * expectedStateValue π v n‖ ≤ β ^ n * sup_norm v := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ n)]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hβ n)
    exact historyMean_abs_le π (stateHistoryValue v) (fun {_ y} _ => abs_le_sup_norm v y) n History.start
  have hgeom : Tendsto (fun n : ℕ => β ^ n * sup_norm v) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ hβ').mul
      (tendsto_const_nhds (x := sup_norm v))
  have hvanish := squeeze_zero_norm hb hgeom
  have hsum := (regularizedCost_summable q hβ hβ' hτ π).hasSum.tendsto_sum_nat
  simpa only [regularizedCost, add_zero] using hsum.add hvanish

theorem soft_fixed_le_regularizedCost [Nonempty S] (q : Baseline m) {β τ : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) (hτ : 0 < τ) {v : S → ℝ}
    (hv : softBellman m q β τ v = v) (π : Strategy m start) :
    v start ≤ regularizedCost q β τ π := by
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds (partial_with_terminal_tendsto q hβ hβ' hτ.le π v)
  intro n
  exact telescoping_lower hβ _ _ (expectedStateValue_le_step q hτ hv π) n

theorem softStrategy_regularizedCost [Nonempty S] (q : Baseline m) {β τ : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) (hτ : 0 < τ) {v : S → ℝ}
    (hv : softBellman m q β τ v = v) (x : S) :
    regularizedCost q β τ (softStrategy q β τ v x) = v x := by
  let π : Strategy m x := softStrategy q β τ v x
  have hlimit := partial_with_terminal_tendsto q hβ hβ' hτ.le π v
  have he (n : ℕ) : v x = (∑ i ∈ Finset.range n, β ^ i * regularizedStageExpectation q τ π i) +
      β ^ n * expectedStateValue π v n :=
    telescoping_eq β _ _ (softStrategy_expectedStateValue_step q hτ hv x) n
  simp_rw [← he] at hlimit
  exact tendsto_nhds_unique hlimit tendsto_const_nhds

/-- Math Workspace anchor: h-b920c90ed4515015

The soft Bellman fixed point is attained by the Gibbs strategy from every initial state. -/
theorem soft_regularized_optimality [Nonempty S] (q : Baseline m) {β τ : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) (hτ : 0 < τ) {v : S → ℝ}
    (hv : softBellman m q β τ v = v) (x : S) :
    IsLeast (Set.range fun π : Strategy m x => regularizedCost q β τ π) (v x) :=
  ⟨⟨softStrategy q β τ v x, softStrategy_regularizedCost q hβ hβ' hτ hv x⟩,
    by
      rintro _ ⟨π, rfl⟩
      exact soft_fixed_le_regularizedCost q hβ hβ' hτ hv π⟩

end HistoryCost

section ValueBound

theorem bellman_le_softBellman (q : Baseline m) (β : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (v : S → ℝ) (x : S) : bellman m β v x ≤ softBellman m q β τ v x := by
  let p := softRule m q β τ v x
  have hhard := mean_mono p (f := fun _ => bellman m β v x) (g := action_value m β v x)
    (bellman_le m β v x)
  rw [Distribution.mean_const] at hhard
  have hsoft := (softBellman_eq_of_rule_iff m q β hτ v x p).2 rfl
  rw [← hsoft, regularizedMean]
  exact hhard.trans (le_add_of_nonneg_right (mul_nonneg hτ.le (relativeEntropy_nonneg _ _)))

theorem softBellman_le_bellman_add [Nonempty S] (q : Baseline m) (β : ℝ) {τ : ℝ}
    (hτ : 0 < τ) (v : S → ℝ) (x : S) :
    softBellman m q β τ v x ≤ bellman m β v x + τ * Real.log (minimumBaselineWeight q)⁻¹ := by
  obtain ⟨a, ha⟩ := exists_minimizing_action m β v x
  calc
    softBellman m q β τ v x ≤
        regularizedMean (Distribution.dirac a) (q x) τ (action_value m β v x) :=
      (softBellman_isLeast m q β hτ v x).2 ⟨Distribution.dirac a, rfl⟩
    _ = bellman m β v x + τ * relativeEntropy (Distribution.dirac a) (q x) := by
      rw [regularizedMean, Distribution.mean_dirac, ha]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (baselineEntropy_bound q x _) hτ.le) _

private theorem finite_gap_bound [Nonempty S] (f g : S → ℝ) {β c : ℝ} (hβ' : β < 1)
    (h : ∀ r : ℝ, (∀ x, f x ≤ g x + r) → ∀ x, f x ≤ g x + c + β * r)
    (x : S) : f x - g x ≤ c / (1 - β) := by
  classical
  let r := Finset.univ.sup' Finset.univ_nonempty (fun y => f y - g y)
  have hgap (y : S) : f y - g y ≤ r := Finset.le_sup' (fun z => f z - g z) (Finset.mem_univ y)
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun z => f z - g z)
  change r = f y - g y at hy
  have hstep := h r (fun z => by linarith only [hgap z]) y
  refine (hgap x).trans ((le_div_iff₀ (sub_pos.mpr hβ')).mpr ?_)
  nlinarith only [hstep, hy]

/-- Math Workspace anchor: h-655a1c78ea157512

The soft fixed point lies above the hard value with the uniform linear temperature bound. -/
theorem soft_hard_fixed_value_bounds [Nonempty S] (q : Baseline m) {β τ : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) (hτ : 0 < τ) {v w : S → ℝ}
    (hv : bellman m β v = v) (hw : softBellman m q β τ w = w) (x : S) :
    0 ≤ w x - v x ∧
      w x - v x ≤ τ * Real.log (minimumBaselineWeight q)⁻¹ / (1 - β) := by
  constructor
  · have hl := finite_gap_bound v w (c := 0) hβ' (fun r hr y => by
      have h₁ := bellman_le_softBellman q β hτ v y
      have h₂ := softBellman_le_of_le_add q hβ hτ hr y
      rw [hv] at h₁
      rw [hw] at h₂
      linarith only [h₁, h₂]) x
    rw [zero_div] at hl
    linarith only [hl]
  · apply finite_gap_bound w v hβ' _ x
    intro r hr y
    have h₁ := softBellman_le_of_le_add q hβ hτ hr y
    have h₂ := softBellman_le_bellman_add q β hτ v y
    rw [hw] at h₁
    rw [hv] at h₂
    linarith only [h₁, h₂]

theorem soft_fixed_value_tends_to_hard [Nonempty S] (q : Baseline m) {β : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) {v : S → ℝ} (hv : bellman m β v = v)
    (soft : ℝ → S → ℝ) (hw : ∀ τ > 0, softBellman m q β τ (soft τ) = soft τ) (x : S) :
    Tendsto (fun τ : ℝ => soft τ x) (𝓝[>] 0) (𝓝 (v x)) := by
  let c := Real.log (minimumBaselineWeight q)⁻¹ / (1 - β)
  have hscale : Tendsto (fun τ : ℝ => τ * c) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using
      ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0)).mul
        (tendsto_const_nhds (x := c)))
  have hbound : ∀ᶠ τ : ℝ in 𝓝[>] 0, ‖soft τ x - v x‖ ≤ τ * c := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have ht : 0 < τ := hτ
    have h := soft_hard_fixed_value_bounds q hβ hβ' ht hv (hw τ ht) x
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    simpa only [c, mul_div_assoc] using h.2
  have hgap := squeeze_zero_norm' hbound hscale
  simpa only [sub_add_cancel, zero_add] using hgap.add (tendsto_const_nhds (x := v x))

end ValueBound

end

end MathLibrary.StochasticControl.Discounted.EntropyRegularized
