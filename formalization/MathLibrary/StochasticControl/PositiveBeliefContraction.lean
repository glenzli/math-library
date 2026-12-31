import MathLibrary.StochasticControl.PositiveBeliefDistance
import MathLibrary.StochasticControl.RiskSensitiveSpan

/-! The sharp common-mass bound for the source's finite positive transition filter. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.PartialObservation

open AverageCost (minorized_expectation_bounds span span_le_iff_pairwise upper_value lower_value)
open ExponentialRisk (certaintyEquivalent commonExponentialLaw exponentialMoment
  hasDerivAt_interpolated_certaintyEquivalent interpolation transitionTilt transitionTilt_common_mass)

noncomputable section

universe u v w
variable {S : Type u} {A : Type v} {O : Type w} [Fintype S] [Nonempty S]

private def columnTotal (P : S → Distribution S) (y : S) : ℝ := ∑ x, (P x).weight y

private theorem columnTotal_pos (P : S → Distribution S)
    (hP : ∀ x y, 0 < (P x).weight y) (y : S) : 0 < columnTotal P y :=
  Finset.sum_pos (fun x _ => hP x y) Finset.univ_nonempty

private def columnLaw (P : S → Distribution S) (hP : ∀ x y, 0 < (P x).weight y) (y : S) :
    Distribution S where
  weight x := (P x).weight y / columnTotal P y
  nonneg x := div_nonneg ((P x).nonneg y) (columnTotal_pos P hP y).le
  sum_eq_one := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (columnTotal_pos P hP y).ne'

private def propagate (P : S → Distribution S) (f : S → ℝ) (y : S) : ℝ :=
  ∑ x, (P x).weight y * f x

private theorem propagate_pos (P : S → Distribution S) (hP : ∀ x y, 0 < (P x).weight y)
    (f : S → ℝ) (hf : ∀ x, 0 < f x) (y : S) : 0 < propagate P f y :=
  Finset.sum_pos (fun x _ => mul_pos (hP x y) (hf x)) Finset.univ_nonempty

private theorem columnCertainty_log {P : S → Distribution S} (hP : ∀ x y, 0 < (P x).weight y)
    {f : S → ℝ} (hf : ∀ x, 0 < f x) (y : S) :
    certaintyEquivalent (columnLaw P hP y) 1 (fun x => Real.log (f x)) =
      Real.log (propagate P f y) - Real.log (columnTotal P y) := by
  unfold certaintyEquivalent exponentialMoment Distribution.mean
  simp only [columnLaw, one_mul, Real.exp_log (hf _), div_one]
  have he : (∑ x, (P x).weight y / columnTotal P y * f x) = propagate P f y / columnTotal P y := by
    simp only [propagate, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [he, Real.log_div (propagate_pos P hP f hf y).ne' (columnTotal_pos P hP y).ne']

private theorem column_difference_eq_logRatio {P : S → Distribution S}
    (hP : ∀ x y, 0 < (P x).weight y) {f g : S → ℝ} (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) (y : S) :
    certaintyEquivalent (columnLaw P hP y) 1 (fun x => Real.log (f x)) -
      certaintyEquivalent (columnLaw P hP y) 1 (fun x => Real.log (g x)) =
      Real.log (propagate P f y / propagate P g y) := by
  rw [columnCertainty_log hP hf, columnCertainty_log hP hg,
    Real.log_div (propagate_pos P hP f hf y).ne' (propagate_pos P hP g hg y).ne']
  ring

private theorem tilted_column_common_mass {P : S → Distribution S}
    (hP : ∀ x y, 0 < (P x).weight y) {lo hi : ℝ} (hhi : 0 < hi)
    (hrows : ∀ x y, lo ≤ (P x).weight y ∧ (P x).weight y ≤ hi)
    (v : S → ℝ) (y x : S) :
    (lo / hi) * (commonExponentialLaw 1 v).weight x ≤ (transitionTilt (columnLaw P hP y) 1 v).val.weight x := by
  have hc := columnTotal_pos P hP y
  have hw (x : S) : lo / columnTotal P y ≤ (columnLaw P hP y).weight x ∧
      (columnLaw P hP y).weight x ≤ hi / columnTotal P y :=
    ⟨div_le_div_of_nonneg_right (hrows x y).1 hc.le, div_le_div_of_nonneg_right (hrows x y).2 hc.le⟩
  have hh := transitionTilt_common_mass (columnLaw P hP y) zero_lt_one (div_pos hhi hc) hw v x
  rwa [show (lo / columnTotal P y) / (hi / columnTotal P y) = lo / hi by
    field_simp [hc.ne', hhi.ne']] at hh

/-- Math Workspace anchor: h-924d2426ef7f0d71

The chapter's factor is nonnegative and strictly below one. -/
theorem positive_belief_contraction_factor {lo hi : ℝ} (hlo : 0 < lo) (hle : lo ≤ hi) :
    0 ≤ 1 - lo / hi ∧ 1 - lo / hi < 1 := by
  have hhi := hlo.trans_le hle
  exact ⟨sub_nonneg.mpr ((div_le_one₀ hhi).mpr hle), sub_lt_self _ (div_pos hlo hhi)⟩

/-- Math Workspace anchor: h-924d2426ef7f0d71

Actual positive prediction contracts Hilbert distance with the original lower-to-upper probability factor. -/
theorem positive_prediction_hilbert_contracts {P : S → Distribution S} {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : 0 < hi) (hrows : ∀ x y, lo ≤ (P x).weight y ∧ (P x).weight y ≤ hi)
    {f g : S → ℝ} (hf : ∀ x, 0 < f x) (hg : ∀ x, 0 < g x) :
    hilbertDistance (fun y => ∑ x, (P x).weight y * f x) (fun y => ∑ x, (P x).weight y * g x) ≤
      (1 - lo / hi) * hilbertDistance f g := by
  let F (x : S) := Real.log (f x)
  let G (x : S) := Real.log (g x)
  have hp (x y : S) := hlo.trans_le (hrows x y).1
  have hspan : span (F - G) = hilbertDistance f g := by
    congr 1
    funext x
    exact (Real.log_div (hf x).ne' (hg x).ne').symm
  apply span_le_iff_pairwise.mpr
  intro y z
  change Real.log (propagate P f y / propagate P g y) -
    Real.log (propagate P f z / propagate P g z) ≤ _
  rw [← column_difference_eq_logRatio hp hf hg y, ← column_difference_eq_logRatio hp hf hg z, ← hspan]
  let Py := columnLaw P hp y
  let Pz := columnLaw P hp z
  let L (s : ℝ) := certaintyEquivalent Py 1 (interpolation F G s) -
    certaintyEquivalent Pz 1 (interpolation F G s)
  let L' (s : ℝ) := (transitionTilt Py 1 (interpolation F G s)).val.mean (F - G) -
    (transitionTilt Pz 1 (interpolation F G s)).val.mean (F - G)
  have hder (s : ℝ) : HasDerivAt L (L' s) s :=
    (hasDerivAt_interpolated_certaintyEquivalent Py zero_lt_one F G s).sub
      (hasDerivAt_interpolated_certaintyEquivalent Pz zero_lt_one F G s)
  obtain ⟨s, _, hs⟩ := exists_hasDerivAt_eq_slope L L' (zero_lt_one : (0 : ℝ) < 1)
    (fun s _ => (hder s).continuousAt.continuousWithinAt) (fun s _ => hder s)
  have hzero : interpolation F G 0 = G := by
    funext x
    simp [interpolation]
  have hone : interpolation F G 1 = F := by
    funext x
    simp [interpolation]
  have hy := minorized_expectation_bounds (transitionTilt Py 1 (interpolation F G s)).val
    (commonExponentialLaw 1 (interpolation F G s)) (lo / hi)
    (tilted_column_common_mass hp hhi hrows _ y) (F - G)
  have hz := minorized_expectation_bounds (transitionTilt Pz 1 (interpolation F G s)).val
    (commonExponentialLaw 1 (interpolation F G s)) (lo / hi)
    (tilted_column_common_mass hp hhi hrows _ z) (F - G)
  dsimp only [L, L'] at hs
  rw [hzero, hone, sub_zero, div_one] at hs
  change (certaintyEquivalent Py 1 F - certaintyEquivalent Py 1 G) -
    (certaintyEquivalent Pz 1 F - certaintyEquivalent Pz 1 G) ≤ _
  rw [span]
  linarith only [hs, hy.2, hz.1]

variable [Fintype O]

/-- Math Workspace anchor: h-924d2426ef7f0d71

The actual posterior updates under the same action and observation satisfy the chapter's exact contraction bound. -/
theorem shared_observation_hilbert_contraction
    (P : A → S → Distribution S) (G : A → S → Distribution O) (fallback p q : Distribution S)
    (a : A) (o : O) {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi)
    (hrows : ∀ x y, lo ≤ (P a x).weight y ∧ (P a x).weight y ≤ hi)
    (hobs : ∀ y, 0 < (G a y).weight o)
    (hp : ∀ x, 0 < p.weight x) (hq : ∀ x, 0 < q.weight x) :
    let K := productObservationKernel P G
    hilbertDistance (posterior K fallback p a o).weight (posterior K fallback q a o).weight ≤
      (1 - lo / hi) * hilbertDistance p.weight q.weight := by
  let K := productObservationKernel P G
  change hilbertDistance (posterior K fallback p a o).weight (posterior K fallback q a o).weight ≤ _
  rw [productObservationKernel_posteriorHilbert_eq_prediction P G fallback p q a o hlo hrows hobs]
  have he (b : Distribution S) : (prediction K b a).weight = fun y => ∑ x, (P a x).weight y * b.weight x := by
    funext y
    rw [productObservationKernel_prediction]
    unfold Distribution.mean
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [he p, he q]
  exact positive_prediction_hilbert_contracts hlo hhi hrows hp hq

end

end MathLibrary.StochasticControl.PartialObservation
