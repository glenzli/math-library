import MathLibrary.StochasticControl.RiskSensitiveResidual

/-! The additive invariance and numerical residual exercises in Chapter 12. -/

open Filter
open scoped Topology

namespace MathLibrary.StochasticControl.ExponentialRisk

open AverageCost Discounted

noncomputable section

universe u v
variable {S : Type u} [Fintype S]

def logarithmicGreedyActions (θ : ℝ) (m : Stage.{u, v} S) (f : S → ℝ) (x : S) : Set (m.Action x) :=
  {a | m.cost x a + certaintyEquivalent (m.transition x a) θ f = logarithmicBellman θ m f x}

/-- Math Workspace anchor: h-87254fcadc3835b2

A constant shift preserves the entire residual and consequently its extrema and span bound. -/
theorem logarithmicBellman_residual_shift {θ : ℝ} (hθ : 0 < θ) (m : Stage.{u, v} S)
    (f : S → ℝ) (b : ℝ) :
    logarithmicBellman_residual θ m (fun x => f x + b) = logarithmicBellman_residual θ m f := by
  unfold logarithmicBellman_residual
  rw [logarithmicBellman_shift hθ]
  funext x
  simp only [Pi.sub_apply]
  ring

/-- Math Workspace anchor: h-87254fcadc3835b2

The entire minimizing action set, including ties, is unchanged by a constant shift. -/
theorem logarithmicGreedyActions_shift {θ : ℝ} (hθ : 0 < θ) (m : Stage.{u, v} S) (f : S → ℝ)
    (b : ℝ) (x : S) :
    logarithmicGreedyActions θ m (fun y => f y + b) x = logarithmicGreedyActions θ m f x := by
  ext a
  change m.cost x a + certaintyEquivalent (m.transition x a) θ (fun y => f y + b) =
    logarithmicBellman θ m (fun y => f y + b) x ↔
    m.cost x a + certaintyEquivalent (m.transition x a) θ f = logarithmicBellman θ m f x
  rw [certaintyEquivalent_shift _ hθ, logarithmicBellman_shift hθ, ← add_assoc]
  exact ⟨add_right_cancel, fun h => congrArg (· + b) h⟩

variable [Nonempty S]

/-- Math Workspace anchor: h-87254fcadc3835b2

A zero residual width determines the bias up to a constant and makes every greedy table optimal. -/
theorem zero_residual_width_forces_optimality {θ rate : ℝ} (hθ : 0 < θ)
    {m : Stage.{u, v} S} {h : S → ℝ} (hh : LogBellmanSolution θ m rate h)
    (hpos : ∀ (x : S) (a : m.Action x) (y : S), 0 < (m.transition x a).weight y)
    (f : S → ℝ) (hzero : upper_value (logarithmicBellman_residual θ m f) =
      lower_value (logarithmicBellman_residual θ m f)) :
    (∃ b : ℝ, f = fun x => h x + b) ∧
      ∀ a : (x : S) → m.Action x, stationaryLogarithmicBellman θ m a f = logarithmicBellman θ m f →
        ∀ x : S, Tendsto (historyRiskAverage θ (Strategy.stationary a : Strategy m x)) atTop (𝓝 rate) := by
  obtain ⟨lo, hi, hlo, hle, _, _, hrows⟩ := positiveRow_extrema m hpos
  have hspan := logarithmicBellman_residual_bias_bound hθ hlo (hlo.trans_le hle) hh hrows f
  rw [hzero, sub_self, zero_div] at hspan
  let z := Classical.arbitrary S
  refine ⟨⟨f z - h z, funext fun x => ?_⟩, fun a ha => ?_⟩
  · have hx := (coordinate_diff_le_span (f - h) x z).trans hspan
    have hz := (coordinate_diff_le_span (f - h) z x).trans hspan
    simp only [Pi.sub_apply] at hx hz
    linarith only [hx, hz]
  · obtain ⟨q, hlim, hlo', hhi'⟩ := greedy_stationary_logarithmicBellman_residual_bound hθ hh hpos f a ha
    rw [hzero, sub_self] at hhi'
    have hq : q = rate := sub_eq_zero.mp (le_antisymm hhi' hlo')
    rwa [hq] at hlim

/-- Math Workspace anchor: h-30f544ff915bf52a

The exact numerical interval, greedy suboptimality and bias-span bounds follow from the given data. -/
theorem logarithmicBellman_numeric_residual_certificate {θ lo hi rate : ℝ} (hθ : 0 < θ)
    (hlo : 0 < lo) (hhi : 0 < hi) (hε : lo / hi = 1 / 5)
    {m : Stage.{u, v} S} {h : S → ℝ} (hh : LogBellmanSolution θ m rate h)
    (hrows : ∀ (x : S) (a : m.Action x) (y : S),
      lo ≤ (m.transition x a).weight y ∧ (m.transition x a).weight y ≤ hi)
    (f : S → ℝ) (hl : lower_value (logarithmicBellman_residual θ m f) = -(2 / 100 : ℝ))
    (hu : upper_value (logarithmicBellman_residual θ m f) = 3 / 100) :
    -(2 / 100 : ℝ) ≤ rate ∧ rate ≤ 3 / 100 ∧ span (f - h) ≤ 1 / 4 ∧
      ∀ a : (x : S) → m.Action x, stationaryLogarithmicBellman θ m a f = logarithmicBellman θ m f →
        ∃ rateA : ℝ, (∀ x : S,
          Tendsto (historyRiskAverage θ (Strategy.stationary a : Strategy m x)) atTop (𝓝 rateA)) ∧
          0 ≤ rateA - rate ∧ rateA - rate ≤ 5 / 100 := by
  have hinterval := logarithmicBellman_residual_brackets hθ hh f
  have hb := logarithmicBellman_residual_bias_bound hθ hlo hhi hh hrows f
  rw [hl, hu] at hinterval
  rw [hl, hu, hε] at hb
  refine ⟨hinterval.1, hinterval.2, by linarith only [hb], fun a ha => ?_⟩
  have hpos (x : S) (a : m.Action x) (y : S) := hlo.trans_le (hrows x a y).1
  obtain ⟨r, hlim, hge, hle⟩ := greedy_stationary_logarithmicBellman_residual_bound hθ hh hpos f a ha
  rw [hl, hu] at hle
  exact ⟨r, hlim, hge, by linarith only [hle]⟩

/-- Math Workspace anchor: h-30f544ff915bf52a

Unnormalized coordinate errors can exceed an arbitrary threshold with the same residual and span. -/
theorem invariant_residual_allows_arbitrary_coordinate_error {θ : ℝ} (hθ : 0 < θ)
    (m : Stage.{u, v} S) (f h : S → ℝ) (x : S) (C : ℝ) :
    ∃ b : ℝ, logarithmicBellman_residual θ m (fun y => f y + b) = logarithmicBellman_residual θ m f ∧
      span ((fun y => f y + b) - h) = span (f - h) ∧ C < |f x + b - h x| := by
  let b := C + 1 - (f x - h x)
  refine ⟨b, logarithmicBellman_residual_shift hθ m f b, ?_, ?_⟩
  · apply span_eq_of_differences
    intro y z
    simp only [Pi.sub_apply]
    ring
  · have hb : f x + b - h x = C + 1 := by dsimp only [b]; ring
    exact (by linarith only [hb] : C < f x + b - h x).trans_le (le_abs_self _)

/-- Math Workspace anchor: h-30f544ff915bf52a

The common reference normalization converts the quarter-unit span bound to each coordinate's absolute bound. -/
theorem normalized_quarter_span_controls_coordinate (f h : S → ℝ)
    (hb : span (f - h) ≤ 1 / 4) (z x : S) : |normalize z f x - normalize z h x| ≤ 1 / 4 := by
  have hz : (normalize z f - normalize z h) z = 0 := by rw [Pi.sub_apply, normalize_at, normalize_at, sub_self]
  exact (abs_le_sup_norm (normalize z f - normalize z h) x).trans
    ((sup_norm_le_span_at_zero hz).trans ((span_normalized_difference z f h).trans_le hb))

end

end MathLibrary.StochasticControl.ExponentialRisk
