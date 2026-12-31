import MathLibrary.StochasticControl.RiskSensitiveGrowth

/-! The actual long-run risk of stationary selectors and arbitrary history policies. -/

open Filter Function
open scoped Topology

namespace MathLibrary.StochasticControl.ExponentialRisk

open AverageCost Discounted

noncomputable section

universe u v
variable {S : Type u} [Fintype S]

/-- The logarithmic one-stage cost when a stationary action table is fixed. -/
def stationaryLogarithmicBellman (θ : ℝ) (m : Stage.{u, v} S)
    (a : (x : S) → m.Action x) (f : S → ℝ) (x : S) : ℝ :=
  m.cost x (a x) + certaintyEquivalent (m.transition x (a x)) θ f

theorem stationaryLogarithmicBellman_mono {θ : ℝ} (hθ : 0 < θ) (m : Stage.{u, v} S)
    (a : (x : S) → m.Action x) : Monotone (stationaryLogarithmicBellman θ m a) :=
  fun _ _ h x => add_le_add le_rfl (certaintyEquivalent_mono (m.transition x (a x)) hθ h)

theorem stationaryLogarithmicBellman_shift {θ : ℝ} (hθ : 0 < θ) (m : Stage.{u, v} S)
    (a : (x : S) → m.Action x) (f : S → ℝ) (b : ℝ) :
    stationaryLogarithmicBellman θ m a (fun x => f x + b) =
      fun x => stationaryLogarithmicBellman θ m a f x + b := by
  funext x
  simp only [stationaryLogarithmicBellman, certaintyEquivalent_shift _ hθ, add_assoc]

theorem exists_logarithmicBellman_minimizer {θ : ℝ} (hθ : 0 < θ) (m : Stage.{u, v} S)
    (h : S → ℝ) :
    ∃ a : (x : S) → m.Action x, stationaryLogarithmicBellman θ m a h = logarithmicBellman θ m h := by
  choose a ha using fun x => (logarithmicBellman_isLeast hθ m h x).1
  exact ⟨a, funext ha⟩

private theorem exp_action_certaintyEquivalent {θ : ℝ} (hθ : 0 < θ) (p : Distribution S)
    (c : ℝ) (f : S → ℝ) :
    Real.exp (θ * (c + certaintyEquivalent p θ f)) = Real.exp (θ * c) * exponentialMoment p θ f := by
  rw [mul_add, Real.exp_add, certaintyEquivalent, ← mul_div_assoc, mul_div_cancel_left₀ _ hθ.ne',
    Real.exp_log (exponentialMoment_pos p θ f)]

private theorem stationary_pathMoment_eq {θ : ℝ} (hθ : 0 < θ) (m : Stage.{u, v} S)
    (a : (x : S) → m.Action x) (g : S → ℝ) (n : ℕ) {x y : S} {t : ℕ} (h : History m x t y) :
    pathMoment θ g (Strategy.tree (Strategy.stationary (x := x) a) n h) =
      Real.exp (θ * ((stationaryLogarithmicBellman θ m a)^[n] g) y) := by
  induction n generalizing t y with
  | zero => rfl
  | succ n ih =>
    change pathMoment θ g (show PolicyTree (m :: List.replicate n m) y from
      Strategy.tree (Strategy.stationary (x := x) a) (n + 1) h) = _
    rw [pathMoment_cons, iterate_succ_apply']
    change (Distribution.dirac (a y)).mean
      (fun b => Real.exp (θ * m.cost y b) * (m.transition y b).mean
        (fun z => pathMoment θ g (Strategy.tree (Strategy.stationary (x := x) a) n (h.step b z)))) =
      Real.exp (θ * stationaryLogarithmicBellman θ m a ((stationaryLogarithmicBellman θ m a)^[n] g) y)
    rw [Distribution.mean_dirac, stationaryLogarithmicBellman, exp_action_certaintyEquivalent hθ]
    congr 1
    unfold exponentialMoment
    congr 1
    funext z
    exact ih (h.step (a y) z)

/-- Math Workspace anchor: h-40524405368b1d38

The fixed-table iterate equals the actual finite-path certainty equivalent of the stationary strategy. -/
theorem stationary_pathCertaintyEquivalent_eq {θ : ℝ} (hθ : 0 < θ) (m : Stage.{u, v} S)
    (a : (x : S) → m.Action x) (g : S → ℝ) (n : ℕ) (x : S) :
    pathCertaintyEquivalent θ g (Strategy.tree (Strategy.stationary (x := x) a) n (History.start : History m x 0 x)) =
      ((stationaryLogarithmicBellman θ m a)^[n] g) x := by
  rw [pathCertaintyEquivalent, stationary_pathMoment_eq hθ m a, Real.log_exp, mul_div_cancel_left₀ _ hθ.ne']

/-- Math Workspace anchor: h-40524405368b1d38

The positive exponential coordinate satisfies the one-stage minimum eigenvector equation. -/
theorem logarithmicBellman_positive_eigenvector {θ rate : ℝ} (hθ : 0 < θ)
    {m : Stage.{u, v} S} {h : S → ℝ} (hh : LogBellmanSolution θ m rate h) (x : S) :
    IsLeast (Set.range fun a : m.Action x =>
      Real.exp (θ * m.cost x a) * (m.transition x a).mean (fun y => Real.exp (θ * h y)))
      (Real.exp (θ * rate) * Real.exp (θ * h x)) := by
  have h₀ : Real.exp (θ * logarithmicBellman θ m h x) =
      Real.exp (θ * rate) * Real.exp (θ * h x) := by
    unfold LogBellmanSolution at hh
    rw [hh, mul_add, Real.exp_add, mul_comm]
  have he (a : m.Action x) := exp_action_certaintyEquivalent hθ (m.transition x a) (m.cost x a) h
  have hmin := logarithmicBellman_isLeast hθ m h x
  obtain ⟨a, ha⟩ := hmin.1
  change m.cost x a + certaintyEquivalent (m.transition x a) θ h = _ at ha
  refine ⟨⟨a, (he a).symm.trans ?_⟩, ?_⟩
  · rwa [ha]
  · rintro _ ⟨b, rfl⟩
    rw [← h₀]
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmin.2 ⟨b, rfl⟩) hθ.le)).trans_eq (he b)

variable [Nonempty S]

private theorem pathMoment_replicate_le {θ : ℝ} (hθ : 0 < θ) (m : Stage.{u, v} S)
    (n : ℕ) (x : S) (p : PolicyTree (List.replicate n m) x) :
    pathMoment θ (fun _ => 0) p ≤ Real.exp (θ * ((n : ℝ) * max_cost m)) := by
  induction n generalizing x with
  | zero => simp [pathMoment, Trajectory.total_cost]
  | succ n ih =>
    change pathMoment θ (fun _ => 0) (show PolicyTree (m :: List.replicate n m) x from p) ≤ _
    rw [pathMoment_cons]
    refine (mean_mono p.1 (g := fun _ => Real.exp (θ * (((n + 1 : ℕ) : ℝ) * max_cost m))) ?_).trans ?_
    · intro a
      have hr := mean_mono (m.transition x a)
        (g := fun _ => Real.exp (θ * ((n : ℝ) * max_cost m))) (fun y => ih y (p.2 a y))
      rw [Distribution.mean_const] at hr
      have hc := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((le_abs_self (m.cost x a)).trans (abs_cost_le_max m x a)) hθ.le)
      calc
        _ ≤ Real.exp (θ * m.cost x a) * Real.exp (θ * ((n : ℝ) * max_cost m)) :=
          mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le
        _ ≤ Real.exp (θ * max_cost m) * Real.exp (θ * ((n : ℝ) * max_cost m)) :=
          mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring
    · rw [Distribution.mean_const]

/-- The actual exponential certainty equivalent per step of each history policy's finite prefix. -/
def historyRiskAverage (θ : ℝ) {m : Stage.{u, v} S} {x : S} (π : Strategy m x) (n : ℕ) : ℝ :=
  pathCertaintyEquivalent θ (fun _ => 0) (π.tree n History.start) / (n : ℝ)

theorem historyRiskAverage_le_max_cost {θ : ℝ} (hθ : 0 < θ)
    {m : Stage.{u, v} S} {x : S} (π : Strategy m x) (n : ℕ) :
    historyRiskAverage θ π n ≤ max_cost m := by
  cases n with
  | zero => simpa [historyRiskAverage] using max_cost_nonneg m
  | succ n =>
    have hn : 0 < (((n + 1 : ℕ) : ℝ)) := Nat.cast_pos.mpr (Nat.succ_pos n)
    unfold historyRiskAverage pathCertaintyEquivalent
    apply (div_le_iff₀ hn).mpr
    apply (div_le_iff₀ hθ).mpr
    have ht := Real.log_le_log (pathMoment_pos θ (fun _ => 0) (π.tree (n + 1) History.start))
      (pathMoment_replicate_le hθ m (n + 1) x (π.tree (n + 1) History.start))
    rw [Real.log_exp] at ht
    simpa only [mul_comm, mul_left_comm, mul_assoc] using ht

/-- Math Workspace anchor: h-40524405368b1d38

Every randomized history strategy has lower asymptotic risk growth at least the optimal eigenvalue. -/
theorem history_risk_liminf_ge_growth {θ rate : ℝ} (hθ : 0 < θ) {m : Stage.{u, v} S}
    {h : S → ℝ} (hh : LogBellmanSolution θ m rate h) {x : S} (π : Strategy m x) :
    rate ≤ liminf (historyRiskAverage θ π) atTop := by
  let a (n : ℕ) := riskValue θ (fun _ => 0) (List.replicate n m) x / (n : ℝ)
  have ha : Tendsto a atTop (𝓝 rate) := optimal_riskValue_growth hθ hh _ x
  have hb : atTop.IsBoundedUnder (· ≤ ·) (historyRiskAverage θ π) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall (historyRiskAverage_le_max_cost hθ π))
  have hab : a ≤ᶠ[atTop] historyRiskAverage θ π := .of_forall fun n => by
    obtain ⟨_, _, hopt⟩ := riskValue_optimal hθ (fun _ => 0) (List.replicate n m)
    exact div_le_div_of_nonneg_right ((hopt x).2.2 ⟨π.tree n History.start, rfl⟩) (Nat.cast_nonneg n)
  rw [← ha.liminf_eq]
  exact liminf_le_liminf hab ha.isBoundedUnder_ge hb.isCobounded_flip

/-- Math Workspace anchor: h-40524405368b1d38

Every minimizing stationary selector has the claimed actual risk growth limit. -/
theorem minimizing_stationary_risk_growth {θ rate : ℝ} (hθ : 0 < θ) {m : Stage.{u, v} S}
    {h : S → ℝ} (hh : LogBellmanSolution θ m rate h) (a : (x : S) → m.Action x)
    (ha : stationaryLogarithmicBellman θ m a h = logarithmicBellman θ m h) (x : S) :
    Tendsto (historyRiskAverage θ (Strategy.stationary a : Strategy m x)) atTop (𝓝 rate) := by
  have hs : stationaryLogarithmicBellman θ m a h = fun y => h y + rate := ha.trans hh
  have he : historyRiskAverage θ (Strategy.stationary a : Strategy m x) =
      fun n : ℕ => ((stationaryLogarithmicBellman θ m a)^[n] (fun _ => 0)) x / (n : ℝ) := by
    funext n
    change pathCertaintyEquivalent θ (fun _ => 0)
      (Strategy.tree (Strategy.stationary (x := x) a) n History.start) / (n : ℝ) = _
    rw [stationary_pathCertaintyEquivalent_eq hθ m a]
  rw [he]
  exact eigenpair_iterate_growth (stationaryLogarithmicBellman_mono hθ m a)
    (stationaryLogarithmicBellman_shift hθ m a) hs (fun _ => 0) x

/-- Math Workspace anchor: h-40524405368b1d38

A deterministic stationary selector attains the minimum growth rate at every initial state. -/
theorem stationary_risk_optimal {θ rate : ℝ} (hθ : 0 < θ) {m : Stage.{u, v} S}
    {h : S → ℝ} (hh : LogBellmanSolution θ m rate h) :
    ∃ a : (x : S) → m.Action x, stationaryLogarithmicBellman θ m a h = logarithmicBellman θ m h ∧
      ∀ x : S,
        Tendsto (historyRiskAverage θ (Strategy.stationary a : Strategy m x)) atTop (𝓝 rate) ∧
        ∀ π : Strategy m x, rate ≤ liminf (historyRiskAverage θ π) atTop := by
  obtain ⟨a, ha⟩ := exists_logarithmicBellman_minimizer hθ m h
  exact ⟨a, ha, fun x => ⟨minimizing_stationary_risk_growth hθ hh a ha x, history_risk_liminf_ge_growth hθ hh⟩⟩

end

end MathLibrary.StochasticControl.ExponentialRisk
