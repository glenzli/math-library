import MathLibrary.StochasticControl.RiskSensitivePolicyGrowth

/-! Residual certificates for positive stationary exponential risk. -/

open Filter
open scoped Topology

namespace MathLibrary.StochasticControl.ExponentialRisk

open AverageCost Discounted

noncomputable section

universe u v
variable {S : Type u} [Fintype S]

/-- Math Workspace anchor: h-6a95440b3fe0a4f0

The residual is the actual logarithmic Bellman output minus the trial vector. -/
def logarithmicBellman_residual (θ : ℝ) (m : Stage.{u, v} S) (f : S → ℝ) : S → ℝ :=
  logarithmicBellman θ m f - f

def fixedActionStage (m : Stage.{u, v} S) (a : (x : S) → m.Action x) : Stage.{u, 0} S where
  Action _ := Unit
  actionFintype _ := inferInstance
  actionNonempty _ := inferInstance
  transition x _ := m.transition x (a x)
  cost x _ := m.cost x (a x)

theorem stationaryLogarithmicBellman_eq_restriction {θ : ℝ} (hθ : 0 < θ) (m : Stage.{u, v} S)
    (a : (x : S) → m.Action x) (v : S → ℝ) :
    stationaryLogarithmicBellman θ m a v = logarithmicBellman θ (fixedActionStage m a) v := by
  funext x
  obtain ⟨b, hb⟩ := (logarithmicBellman_isLeast hθ (fixedActionStage m a) v x).1
  exact hb

variable [Nonempty S]

private theorem residual_brackets_eigenpair {B : (S → ℝ) → S → ℝ} {rate : ℝ} {h : S → ℝ}
    (hmono : Monotone B) (hshift : ∀ f b, B (fun x => f x + b) = fun x => B f x + b)
    (hh : B h = fun x => h x + rate) (v : S → ℝ) :
    lower_value (B v - v) ≤ rate ∧ rate ≤ upper_value (B v - v) := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (v - h)
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (v - h)
  change upper_value (v - h) = v x - h x at hx
  change lower_value (v - h) = v y - h y at hy
  have h₁ (z : S) : v z ≤ h z + upper_value (v - h) := by
    have hr := le_upper_value (v - h) z
    change v z - h z ≤ upper_value (v - h) at hr
    linarith only [hr]
  have h₂ (z : S) : h z + lower_value (v - h) ≤ v z := by
    have hr := lower_value_le (v - h) z
    change lower_value (v - h) ≤ v z - h z at hr
    linarith only [hr]
  have h₁' := hmono h₁ x
  have h₂' := hmono h₂ y
  rw [hshift, hh] at h₁' h₂'
  have hmin := lower_value_le (B v - v) x
  have hmax := le_upper_value (B v - v) y
  simp only [Pi.sub_apply] at hmin hmax
  exact ⟨by linarith only [h₁', hx, hmin], by linarith only [h₂', hy, hmax]⟩

/-- Math Workspace anchor: h-6a95440b3fe0a4f0

The residual extrema bound the optimal additive eigenvalue. -/
theorem logarithmicBellman_residual_brackets {θ rate : ℝ} (hθ : 0 < θ) {m : Stage.{u, v} S}
    {h : S → ℝ} (hh : LogBellmanSolution θ m rate h) (v : S → ℝ) :
    lower_value (logarithmicBellman_residual θ m v) ≤ rate ∧
      rate ≤ upper_value (logarithmicBellman_residual θ m v) :=
  residual_brackets_eigenpair (B := logarithmicBellman θ m)
    (fun _ _ hf => logarithmicBellman_mono hθ m hf) (logarithmicBellman_shift hθ m) hh v

/-- Math Workspace anchor: h-6a95440b3fe0a4f0

The residual span divided by the positive transition ratio controls the bias span. -/
theorem logarithmicBellman_residual_bias_bound {θ lo hi rate : ℝ} (hθ : 0 < θ)
    (hlo : 0 < lo) (hhi : 0 < hi) {m : Stage.{u, v} S} {h : S → ℝ}
    (hh : LogBellmanSolution θ m rate h)
    (hrows : ∀ (x : S) (a : m.Action x) (y : S),
      lo ≤ (m.transition x a).weight y ∧ (m.transition x a).weight y ≤ hi)
    (v : S → ℝ) :
    span (v - h) ≤ (upper_value (logarithmicBellman_residual θ m v) -
      lower_value (logarithmicBellman_residual θ m v)) / (lo / hi) := by
  let B := logarithmicBellman θ m
  have he : span (v - h) = span ((v - B v) + (B v - B h)) := by
    apply span_eq_of_differences
    intro x y
    change B h = (fun x => h x + rate) at hh
    rw [hh]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have htri := (he.trans_le (span_add_le (v - B v) (B v - B h))).trans
    (add_le_add le_rfl (logarithmicBellman_span_contracts hθ hhi m hrows v h))
  rw [span_sub_comm v (B v)] at htri
  change span (v - h) ≤ (upper_value (logarithmicBellman_residual θ m v) -
    lower_value (logarithmicBellman_residual θ m v)) + (1 - lo / hi) * span (v - h) at htri
  apply (le_div_iff₀ (div_pos hlo hhi)).mpr
  linarith only [htri]

/-- Math Workspace anchor: h-6a95440b3fe0a4f0

A fixed table inherits positive rows and has an actual common risk growth limit. -/
theorem stationaryLogarithmicBellman_exists_growth {θ : ℝ} (hθ : 0 < θ) (m : Stage.{u, v} S)
    (hrows : ∀ (x : S) (a : m.Action x) (y : S), 0 < (m.transition x a).weight y)
    (a : (x : S) → m.Action x) (z : S) :
    ∃ (h : S → ℝ) (rate : ℝ), h z = 0 ∧
      stationaryLogarithmicBellman θ m a h = (fun x => h x + rate) ∧
      ∀ x : S,
        Tendsto (historyRiskAverage θ (Strategy.stationary a : Strategy m x)) atTop (𝓝 rate) := by
  obtain ⟨⟨h, rate⟩, ⟨hz, hh⟩, _⟩ := logarithmicBellman_unique_eigenpair hθ (fixedActionStage m a)
    (fun x _ y => hrows x (a x) y) z
  have he : stationaryLogarithmicBellman θ m a h = (fun x => h x + rate) :=
    (stationaryLogarithmicBellman_eq_restriction hθ m a h).trans hh
  refine ⟨h, rate, hz, he, fun x => ?_⟩
  have hv : historyRiskAverage θ (Strategy.stationary a : Strategy m x) =
      fun n : ℕ => ((stationaryLogarithmicBellman θ m a)^[n] (fun _ => 0)) x / (n : ℝ) := by
    funext n
    change pathCertaintyEquivalent θ (fun _ => 0)
      (Strategy.tree (Strategy.stationary (x := x) a) n History.start) / (n : ℝ) = _
    rw [stationary_pathCertaintyEquivalent_eq hθ m a]
  rw [hv]
  exact eigenpair_iterate_growth (stationaryLogarithmicBellman_mono hθ m a)
    (stationaryLogarithmicBellman_shift hθ m a) he (fun _ => 0) x

/-- Math Workspace anchor: h-6a95440b3fe0a4f0

Any trial-greedy stationary table has the stated bound on its true long-run suboptimality. -/
theorem greedy_stationary_logarithmicBellman_residual_bound {θ rate : ℝ} (hθ : 0 < θ)
    {m : Stage.{u, v} S} {h : S → ℝ} (hh : LogBellmanSolution θ m rate h)
    (hrows : ∀ (x : S) (a : m.Action x) (y : S), 0 < (m.transition x a).weight y)
    (v : S → ℝ) (a : (x : S) → m.Action x)
    (ha : stationaryLogarithmicBellman θ m a v = logarithmicBellman θ m v) :
    ∃ rateA : ℝ, (∀ x : S,
      Tendsto (historyRiskAverage θ (Strategy.stationary a : Strategy m x)) atTop (𝓝 rateA)) ∧
      0 ≤ rateA - rate ∧ rateA - rate ≤ upper_value (logarithmicBellman_residual θ m v) -
        lower_value (logarithmicBellman_residual θ m v) := by
  let z := Classical.arbitrary S
  obtain ⟨hA, rateA, _, he, hlim⟩ := stationaryLogarithmicBellman_exists_growth hθ m hrows a z
  have hl := history_risk_liminf_ge_growth hθ hh (Strategy.stationary a : Strategy m z)
  rw [(hlim z).liminf_eq] at hl
  have hb := residual_brackets_eigenpair (stationaryLogarithmicBellman_mono hθ m a)
    (stationaryLogarithmicBellman_shift hθ m a) he v
  rw [ha] at hb
  have ho := logarithmicBellman_residual_brackets hθ hh v
  exact ⟨rateA, hlim, sub_nonneg.mpr hl, sub_le_sub hb.2 ho.1⟩

end

end MathLibrary.StochasticControl.ExponentialRisk
