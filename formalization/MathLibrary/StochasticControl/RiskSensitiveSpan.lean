import MathLibrary.StochasticControl.ExponentialRiskEntropy
import MathLibrary.StochasticControl.ExponentialRiskWorstCase
import MathLibrary.StochasticControl.SpanBellman
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The stationary exponential-risk Bellman operator contracts the span under positive rows. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.ExponentialRisk

open AverageCost

noncomputable section

universe u v
variable {S : Type u} [Fintype S]

/-- Math Workspace anchor: h-2cd2c6ca3ae94948

The stationary logarithmic Bellman operator is the actual one-stage finite risk optimum. -/
def logarithmicBellman (θ : ℝ) (m : Stage.{u, v} S) (f : S → ℝ) : S → ℝ :=
  riskValue θ f [m]

/-- Math Workspace anchor: h-2cd2c6ca3ae94948

Each logarithmic Bellman value is the least of the original action candidates. -/
theorem logarithmicBellman_isLeast {θ : ℝ} (hθ : 0 < θ) (m : Stage.{u, v} S)
    (f : S → ℝ) (x : S) :
    IsLeast (Set.range fun a : m.Action x =>
      m.cost x a + certaintyEquivalent (m.transition x a) θ f) (logarithmicBellman θ m f x) := by
  have ht : riskValue θ f ([] : List (Stage.{u, v} S)) = f := funext (riskValue_terminal hθ f)
  simpa only [logarithmicBellman, ht] using riskValue_Bellman hθ f m [] x

/-- Math Workspace anchor: h-2cd2c6ca3ae94948

The logarithmic Bellman operator preserves the pointwise ordering. -/
theorem logarithmicBellman_mono {θ : ℝ} (hθ : 0 < θ) (m : Stage.{u, v} S) {f g : S → ℝ}
    (h : f ≤ g) : logarithmicBellman θ m f ≤ logarithmicBellman θ m g := by
  intro x
  obtain ⟨a, ha⟩ := (logarithmicBellman_isLeast hθ m g x).1
  change m.cost x a + certaintyEquivalent (m.transition x a) θ g = _ at ha
  rw [← ha]
  refine ((logarithmicBellman_isLeast hθ m f x).2 ⟨a, rfl⟩).trans ?_
  exact add_le_add le_rfl (certaintyEquivalent_mono (m.transition x a) hθ h)

/-- Math Workspace anchor: h-2cd2c6ca3ae94948

A constant perturbation changes each output coordinate by that same constant. -/
theorem logarithmicBellman_shift {θ : ℝ} (hθ : 0 < θ) (m : Stage.{u, v} S)
    (f : S → ℝ) (b : ℝ) :
    logarithmicBellman θ m (fun x => f x + b) = fun x => logarithmicBellman θ m f x + b := by
  funext x
  apply (logarithmicBellman_isLeast hθ m _ x).unique
  constructor
  · obtain ⟨a, ha⟩ := (logarithmicBellman_isLeast hθ m f x).1
    refine ⟨a, ?_⟩
    change m.cost x a + certaintyEquivalent (m.transition x a) θ f = _ at ha
    dsimp only
    rw [certaintyEquivalent_shift _ hθ, ← add_assoc, ha]
  · rintro _ ⟨a, rfl⟩
    dsimp only
    rw [certaintyEquivalent_shift _ hθ, ← add_assoc]
    exact add_le_add ((logarithmicBellman_isLeast hθ m f x).2 ⟨a, rfl⟩) le_rfl

def interpolation (f g : S → ℝ) (s : ℝ) (x : S) : ℝ :=
  g x + s * (f x - g x)

omit [Fintype S] in
private theorem interpolation_zero (f g : S → ℝ) : interpolation f g 0 = g := by
  funext x
  simp [interpolation]

omit [Fintype S] in
private theorem interpolation_one (f g : S → ℝ) : interpolation f g 1 = f := by
  funext x
  simp [interpolation]

/-- Math Workspace anchor: h-2e73ac60631af478

Along the interpolation, the derivative is the expectation of the direction under the actual tilted transition law. -/
theorem hasDerivAt_interpolated_certaintyEquivalent (p : Distribution S) {θ : ℝ}
    (hθ : 0 < θ) (f g : S → ℝ) (s : ℝ) :
    HasDerivAt (fun t => certaintyEquivalent p θ (interpolation f g t))
      ((transitionTilt p θ (interpolation f g s)).val.mean (f - g)) s := by
  let E (y : S) := Real.exp (θ * interpolation f g s y)
  let d (y : S) := f y - g y
  have hterm (y : S) :
      HasDerivAt (fun t => p.weight y * Real.exp (θ * interpolation f g t y))
        (p.weight y * (E y * (θ * d y))) s := by
    have h : HasDerivAt (fun t => interpolation f g t y) (d y) s := by
      simpa only [interpolation, d, one_mul] using ((hasDerivAt_id s).mul_const (d y)).const_add (g y)
    exact ((h.const_mul θ).exp).const_mul (p.weight y)
  have hm : HasDerivAt (fun t => exponentialMoment p θ (interpolation f g t))
      (∑ y, p.weight y * (E y * (θ * d y))) s :=
    HasDerivAt.fun_sum fun y _ => hterm y
  have hl := (hm.log (exponentialMoment_pos p θ _).ne').div_const θ
  convert hl using 1
  rw [Distribution.mean]
  simp only [transitionTilt_weight p hθ]
  rw [show (∑ y, p.weight y * (E y * (θ * d y))) = θ * ∑ y, p.weight y * E y * d y by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring]
  rw [mul_div_assoc, mul_div_cancel_left₀ _ hθ.ne']
  rw [div_eq_mul_inv (∑ y, p.weight y * E y * d y), Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  change p.weight y * E y / exponentialMoment p θ (interpolation f g s) * d y =
    (p.weight y * E y * d y) * (exponentialMoment p θ (interpolation f g s))⁻¹
  ring

variable [Nonempty S]

private theorem exponential_sum_pos (θ : ℝ) (f : S → ℝ) :
    0 < ∑ y, Real.exp (θ * f y) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- Math Workspace anchor: h-2e73ac60631af478

The normalized coordinate exponential law is independent of the choice of transition row. -/
def commonExponentialLaw (θ : ℝ) (f : S → ℝ) : Distribution S where
  weight x := Real.exp (θ * f x) / (∑ y, Real.exp (θ * f y))
  nonneg x := div_nonneg (Real.exp_pos _).le (exponential_sum_pos θ f).le
  sum_eq_one := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, mul_inv_cancel₀ (exponential_sum_pos θ f).ne']

/-- Math Workspace anchor: h-2e73ac60631af478

Every tilted row dominates the chapter's common law with the specified probability fraction. -/
theorem transitionTilt_common_mass (p : Distribution S) {θ lo hi : ℝ}
    (hθ : 0 < θ) (hhi : 0 < hi)
    (hweight : ∀ y, lo ≤ p.weight y ∧ p.weight y ≤ hi) (f : S → ℝ) (x : S) :
    (lo / hi) * (commonExponentialLaw θ f).weight x ≤ (transitionTilt p θ f).val.weight x := by
  have hmoment : exponentialMoment p θ f ≤ hi * ∑ y, Real.exp (θ * f y) := by
    rw [exponentialMoment, Distribution.mean, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hweight y).2 (Real.exp_pos _).le
  rw [transitionTilt_weight p hθ]
  change (lo / hi) * (Real.exp (θ * f x) / ∑ y, Real.exp (θ * f y)) ≤ _
  rw [div_mul_div_comm]
  calc
    _ ≤ p.weight x * Real.exp (θ * f x) / (hi * ∑ y, Real.exp (θ * f y)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hweight x).1 (Real.exp_pos _).le)
        (mul_nonneg hhi.le (exponential_sum_pos θ f).le)
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (p.nonneg x) (Real.exp_pos _).le)
      (exponentialMoment_pos p θ f) hmoment

private theorem row_difference_le {θ lo hi : ℝ} (hθ : 0 < θ) (hhi : 0 < hi)
    (p q : Distribution S) (hp : ∀ y, lo ≤ p.weight y ∧ p.weight y ≤ hi)
    (hq : ∀ y, lo ≤ q.weight y ∧ q.weight y ≤ hi) (f g : S → ℝ) :
    (certaintyEquivalent p θ f - certaintyEquivalent p θ g) -
      (certaintyEquivalent q θ f - certaintyEquivalent q θ g) ≤ (1 - lo / hi) * span (f - g) := by
  let F (s : ℝ) := certaintyEquivalent p θ (interpolation f g s) -
    certaintyEquivalent q θ (interpolation f g s)
  let F' (s : ℝ) :=
    (transitionTilt p θ (interpolation f g s)).val.mean (f - g) -
      (transitionTilt q θ (interpolation f g s)).val.mean (f - g)
  have hder (s : ℝ) : HasDerivAt F (F' s) s :=
    (hasDerivAt_interpolated_certaintyEquivalent p hθ f g s).sub
      (hasDerivAt_interpolated_certaintyEquivalent q hθ f g s)
  obtain ⟨s, _, hs⟩ := exists_hasDerivAt_eq_slope F F' (zero_lt_one : (0 : ℝ) < 1)
    (fun s _ => (hder s).continuousAt.continuousWithinAt) (fun s _ => hder s)
  simp only [sub_zero, div_one] at hs
  have hp' := minorized_expectation_bounds (transitionTilt p θ (interpolation f g s)).val
    (commonExponentialLaw θ (interpolation f g s)) (lo / hi)
    (transitionTilt_common_mass p hθ hhi hp _) (f - g)
  have hq' := minorized_expectation_bounds (transitionTilt q θ (interpolation f g s)).val
    (commonExponentialLaw θ (interpolation f g s)) (lo / hi)
    (transitionTilt_common_mass q hθ hhi hq _) (f - g)
  dsimp only [F] at hs
  rw [interpolation_zero, interpolation_one] at hs
  dsimp only [F'] at hs
  rw [span]
  linarith only [hs, hp'.2, hq'.1]

/-- Math Workspace anchor: h-2e73ac60631af478

The quantitative span bound holds for a specified valid pair of probability bounds. -/
theorem logarithmicBellman_span_contracts {θ lo hi : ℝ} (hθ : 0 < θ) (hhi : 0 < hi)
    (m : Stage.{u, v} S) (h : ∀ (x : S) (a : m.Action x) (y : S),
      lo ≤ (m.transition x a).weight y ∧ (m.transition x a).weight y ≤ hi) (f g : S → ℝ) :
    span (logarithmicBellman θ m f - logarithmicBellman θ m g) ≤ (1 - lo / hi) * span (f - g) := by
  apply span_le_iff_pairwise.mpr
  intro x y
  change (logarithmicBellman θ m f x - logarithmicBellman θ m g x) -
    (logarithmicBellman θ m f y - logarithmicBellman θ m g y) ≤ _
  obtain ⟨a, ha⟩ := (logarithmicBellman_isLeast hθ m g x).1
  obtain ⟨b, hb⟩ := (logarithmicBellman_isLeast hθ m f y).1
  have h₁ := (logarithmicBellman_isLeast hθ m f x).2 (show
    m.cost x a + certaintyEquivalent (m.transition x a) θ f ∈ _ from ⟨a, rfl⟩)
  have h₂ := (logarithmicBellman_isLeast hθ m g y).2 (show
    m.cost y b + certaintyEquivalent (m.transition y b) θ g ∈ _ from ⟨b, rfl⟩)
  have he := row_difference_le hθ hhi (m.transition x a) (m.transition y b) (h x a) (h y b) f g
  dsimp only at ha hb
  linarith only [h₁, h₂, ha, hb, he]

/-- Math Workspace anchor: h-2e73ac60631af478

The global smallest and largest masses both occur in the finite model. -/
theorem positiveRow_extrema (m : Stage.{u, v} S)
    (h : ∀ (x : S) (a : m.Action x) (y : S), 0 < (m.transition x a).weight y) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
      (∃ x a y, (m.transition x a).weight y = lo) ∧
      (∃ x a y, (m.transition x a).weight y = hi) ∧
      ∀ (x : S) (a : m.Action x) (y : S),
        lo ≤ (m.transition x a).weight y ∧ (m.transition x a).weight y ≤ hi := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  obtain ⟨a₀⟩ := m.actionNonempty x₀
  let w (i : (Σ x : S, m.Action x) × S) := (m.transition i.1.1 i.1.2).weight i.2
  have hw : (Finset.univ : Finset ((Σ x : S, m.Action x) × S)).Nonempty :=
    ⟨⟨⟨x₀, a₀⟩, x₀⟩, Finset.mem_univ _⟩
  let lo := Finset.univ.inf' hw w
  let hi := Finset.univ.sup' hw w
  obtain ⟨⟨⟨xl, al⟩, yl⟩, _, hl⟩ := Finset.exists_mem_eq_inf' hw w
  obtain ⟨⟨⟨xu, au⟩, yu⟩, _, hu⟩ := Finset.exists_mem_eq_sup' hw w
  have hlo (x : S) (a : m.Action x) (y : S) : lo ≤ (m.transition x a).weight y :=
    Finset.inf'_le w (Finset.mem_univ ⟨⟨x, a⟩, y⟩)
  have hhi (x : S) (a : m.Action x) (y : S) : (m.transition x a).weight y ≤ hi :=
    Finset.le_sup' w (Finset.mem_univ ⟨⟨x, a⟩, y⟩)
  have hlt : 0 < lo := by rw [show lo = (m.transition xl al).weight yl from hl]; exact h xl al yl
  exact ⟨lo, hi, hlt, (hlo xl al yl).trans (hhi xl al yl),
    ⟨xl, al, yl, hl.symm⟩, ⟨xu, au, yu, hu.symm⟩, fun x a y => ⟨hlo x a y, hhi x a y⟩⟩

/-- Math Workspace anchor: h-2e73ac60631af478

Fully positive rows give a strict span contraction with exactly the ratio of their attained extrema. -/
theorem logarithmicBellman_strict_span_contraction {θ : ℝ} (hθ : 0 < θ) (m : Stage.{u, v} S)
    (h : ∀ (x : S) (a : m.Action x) (y : S), 0 < (m.transition x a).weight y) :
    ∃ lo hi : ℝ, 0 < lo / hi ∧ lo / hi ≤ 1 ∧
      (∃ x a y, (m.transition x a).weight y = lo) ∧
      (∃ x a y, (m.transition x a).weight y = hi) ∧
      (∀ (x : S) (a : m.Action x) (y : S),
        lo ≤ (m.transition x a).weight y ∧ (m.transition x a).weight y ≤ hi) ∧
      ∀ f g : S → ℝ,
        span (logarithmicBellman θ m f - logarithmicBellman θ m g) ≤ (1 - lo / hi) * span (f - g) := by
  obtain ⟨lo, hi, hlo, hle, hmin, hmax, hrows⟩ := positiveRow_extrema m h
  have hhi := hlo.trans_le hle
  exact ⟨lo, hi, div_pos hlo hhi, (div_le_one₀ hhi).mpr hle, hmin, hmax, hrows,
    logarithmicBellman_span_contracts hθ hhi m hrows⟩

end

end MathLibrary.StochasticControl.ExponentialRisk
