import MathLibrary.MathematicalRelativity.SchwarzschildExteriorRadialLight
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # The regular advanced chart and its future causal cone -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Tangent pairing in the advanced Eddington–Finkelstein chart. The angular
pairing is the unit sphere metric at the angular point.
Math Workspace anchor: h-a120a5b78bb2d214 -/
def efAdvancedPairing (c rₛ r : ℝ) (angular : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (u w : ℝ × ℝ × E) : ℝ :=
  c ^ 2 * schwarzschildF rₛ r * u.1 * w.1 -
    c * (u.1 * w.2.1 + u.2.1 * w.1) - r ^ 2 * angular u.2.2 w.2.2

/-- The corresponding exterior pairing before the change of time coordinate.
Math Workspace anchor: h-a120a5b78bb2d214 -/
def schwarzschildExteriorPairing (c rₛ r : ℝ) (angular : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (u w : ℝ × ℝ × E) : ℝ :=
  c ^ 2 * schwarzschildF rₛ r * u.1 * w.1 -
    u.2.1 * w.2.1 / schwarzschildF rₛ r - r ^ 2 * angular u.2.2 w.2.2

/-- The exact differential of the advanced coordinate change, leaving radial
and angular increments fixed.
Math Workspace anchor: h-a120a5b78bb2d214 -/
def advanceSchwarzschildTangent (c rₛ r : ℝ) (u : ℝ × ℝ × E) : ℝ × ℝ × E :=
  (u.1 + u.2.1 / (c * schwarzschildF rₛ r), u.2.1, u.2.2)

private theorem schwarzschildF_exterior_ne_zero {rₛ r : ℝ} (hₛ : 0 < rₛ) (hr : rₛ < r) :
    schwarzschildF rₛ r ≠ 0 :=
  (sub_pos.mpr ((div_lt_one (hₛ.trans hr)).2 hr)).ne'

/-- On the exterior the genuine coordinate differential transports the
metric pairing to the regular advanced-coordinate expression.
Math Workspace anchor: h-a120a5b78bb2d214 -/
theorem ef_advanced_chart_metric {c rₛ r : ℝ} (hc : 0 < c) (hₛ : 0 < rₛ) (hr : rₛ < r)
    (angular : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u w : ℝ × ℝ × E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => t + u.1 * s + schwarzschildTortoise rₛ (r + u.2.1 * s) / c)
      (advanceSchwarzschildTangent c rₛ r u).1 0 ∧
    efAdvancedPairing c rₛ r angular (advanceSchwarzschildTangent c rₛ r u)
      (advanceSchwarzschildTangent c rₛ r w) = schwarzschildExteriorPairing c rₛ r angular u w := by
  have hF := schwarzschildF_exterior_ne_zero hₛ hr
  have hRadial : HasDerivAt (fun s : ℝ => r + u.2.1 * s) u.2.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul u.2.1).const_add r
  have hTime : HasDerivAt (fun s : ℝ => t + u.1 * s) u.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul u.1).const_add t
  have hTortoise : HasDerivAt (schwarzschildTortoise rₛ)
      ((schwarzschildF rₛ r)⁻¹) (r + u.2.1 * 0) := by
    simpa using schwarzschildTortoise_hasDerivAt hₛ (hₛ.trans hr) hr.ne'
  refine ⟨?_, ?_⟩
  · convert hTime.add ((hTortoise.comp 0 hRadial).div_const c) using 1
    simp only [advanceSchwarzschildTangent]
    field_simp [hF, hc.ne']
  · simp only [efAdvancedPairing, advanceSchwarzschildTangent, schwarzschildExteriorPairing]
    field_simp [hF, hc.ne']
    ring

/-- The time–radial block has constant nonzero determinant when light speed
is positive, including on the horizon.
Math Workspace anchor: h-a120a5b78bb2d214 -/
theorem ef_time_radial_determinant (c rₛ r : ℝ) :
    Matrix.det (!![c ^ 2 * schwarzschildF rₛ r, -c; -c, 0] : Matrix (Fin 2) (Fin 2) ℝ) = -c ^ 2 := by
  simp [Matrix.det_fin_two]
  ring

/-- Positive definiteness of the angular metric and the regular radial block
give a nondegenerate full tangent pairing at every positive radius.
Math Workspace anchor: h-a120a5b78bb2d214 -/
theorem ef_regular_nondegenerate {c rₛ r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (angular : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hAngular : ∀ z ≠ 0, 0 < angular z z) (u : ℝ × ℝ × E)
    (hZero : ∀ w, efAdvancedPairing c rₛ r angular u w = 0) : u = 0 := by
  have ht := hZero (0, 1, 0)
  have hTime : u.1 = 0 := by
    simp [efAdvancedPairing] at ht
    exact ht.resolve_left hc.ne'
  have hb := hZero (1, 0, 0)
  have hRadial : u.2.1 = 0 := by
    simp [efAdvancedPairing, hTime] at hb
    exact hb.resolve_left hc.ne'
  have hAng : u.2.2 = 0 := by
    by_contra hne
    have hz := hZero (0, 0, u.2.2)
    simp [efAdvancedPairing] at hz
    exact (hAngular _ hne).ne' (hz.resolve_left hr.ne')
  exact Prod.ext hTime (Prod.ext hRadial hAng)

/-- A globally available timelike vector selecting the time orientation
in which the inward radial null generator is future pointing.
Math Workspace anchor: h-a120a5b78bb2d214 -/
def efFutureTimeAxis (c rₛ r : ℝ) : ℝ × ℝ × E :=
  (1, c * schwarzschildF rₛ r / 2 - 1, 0)

/-- The chosen time orientation is timelike and extends the exterior
inward null direction.
Math Workspace anchor: h-a120a5b78bb2d214 -/
theorem ef_future_orientation (c rₛ r : ℝ) (angular : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    efAdvancedPairing c rₛ r angular (efFutureTimeAxis c rₛ r) (efFutureTimeAxis c rₛ r) = 2 * c ∧
      efAdvancedPairing c rₛ r angular (0, -1, 0) (0, -1, 0) = 0 ∧
      efAdvancedPairing c rₛ r angular (0, -1, 0) (efFutureTimeAxis c rₛ r) = c := by
  simp [efFutureTimeAxis, efAdvancedPairing]
  ring

/-- Future causal means nonnegative squared interval and strictly positive
pairing with the regular future timelike time orientation.
Math Workspace anchor: h-a120a5b78bb2d214 -/
def EFFutureCausal (c rₛ r : ℝ) (angular : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (u : ℝ × ℝ × E) : Prop :=
  0 ≤ efAdvancedPairing c rₛ r angular u u ∧
    0 < efAdvancedPairing c rₛ r angular u (efFutureTimeAxis c rₛ r)

/-- A future causal vector has nonnegative advanced-time increment. If that
increment vanishes then its radial part is strictly inward and its angular
part is zero. Otherwise it satisfies the null upper radial bound.
Math Workspace anchor: h-a120a5b78bb2d214 -/
theorem ef_future_causal_radial_bound {c rₛ r : ℝ} (hc : 0 < c) (hr : 0 < r)
    {angular : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hAngular : ∀ z ≠ 0, 0 < angular z z)
    {u : ℝ × ℝ × E} (hFuture : EFFutureCausal c rₛ r angular u) :
    0 ≤ u.1 ∧
      (u.1 = 0 → u.2.1 < 0 ∧ u.2.2 = 0) ∧
      (0 < u.1 → u.2.1 ≤ (c * schwarzschildF rₛ r / 2) * u.1) := by
  let slope := c * schwarzschildF rₛ r / 2
  have hAngularNonneg : 0 ≤ angular u.2.2 u.2.2 := by
    by_cases h : u.2.2 = 0
    · simp [h]
    · exact (hAngular _ h).le
  have hAngularTerm : 0 ≤ r ^ 2 * angular u.2.2 u.2.2 :=
    mul_nonneg (sq_nonneg r) hAngularNonneg
  have hMetric := hFuture.1
  have hMetricRadial : 0 ≤ u.1 * (slope * u.1 - u.2.1) := by
    have hRad : 0 ≤ (2 * c) * (u.1 * (slope * u.1 - u.2.1)) := by
      dsimp only [efAdvancedPairing] at hMetric
      dsimp only [slope]
      nlinarith only [hMetric, hAngularTerm]
    by_contra! hn
    exact (not_lt_of_ge hRad) (mul_neg_of_pos_of_neg (by positivity) hn)
  have hAlong : efAdvancedPairing c rₛ r angular u (efFutureTimeAxis c rₛ r) =
      c * ((slope + 1) * u.1 - u.2.1) := by
    simp [efAdvancedPairing, efFutureTimeAxis, slope]
    ring
  have hOrient : 0 < (slope + 1) * u.1 - u.2.1 :=
    pos_of_mul_pos_right (hAlong ▸ hFuture.2) hc.le
  refine ⟨?_, ?_, ?_⟩
  · by_contra! hn
    have hTerm : 0 < slope * u.1 - u.2.1 := by linarith
    exact (not_lt_of_ge hMetricRadial) (mul_neg_of_neg_of_pos hn hTerm)
  · intro h0
    have hIn : u.2.1 < 0 := by simpa [h0] using hOrient
    refine ⟨hIn, ?_⟩
    by_contra hne
    have hBad : 0 < r ^ 2 * angular u.2.2 u.2.2 :=
      mul_pos (sq_pos_of_pos hr) (hAngular _ hne)
    have hNot : 0 ≤ -(r ^ 2 * angular u.2.2 u.2.2) := by
      simpa [efAdvancedPairing, h0] using hFuture.1
    linarith
  · intro hTime
    by_contra! hbad
    exact (not_lt_of_ge hMetricRadial) (mul_neg_of_pos_of_neg hTime (sub_neg.mpr hbad))

/-- In the interior every actual nonzero future causal tangent points to
strictly decreasing radius.
Math Workspace anchor: h-a120a5b78bb2d214 -/
theorem ef_future_causal_interior {c rₛ r : ℝ} (hc : 0 < c) (hr : 0 < r) (hInside : r < rₛ)
    {angular : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hAngular : ∀ z ≠ 0, 0 < angular z z)
    {u : ℝ × ℝ × E} (hFuture : EFFutureCausal c rₛ r angular u) :
    u.2.1 < 0 := by
  obtain ⟨hTime, hIn, hBound⟩ := ef_future_causal_radial_bound hc hr hAngular hFuture
  rcases hTime.eq_or_lt with heq | hPos
  · exact (hIn heq.symm).1
  · have hF : schwarzschildF rₛ r < 0 := sub_neg.mpr ((one_lt_div hr).2 hInside)
    exact (hBound hPos).trans_lt (mul_neg_of_neg_of_pos (by
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc hF) (by norm_num)) hPos)

/-- At the horizon radius every future causal tangent has nonpositive radial
increment. The zero radial-increment case is null with vanishing angular part.
Math Workspace anchor: h-a120a5b78bb2d214 -/
theorem ef_future_causal_horizon {c rₛ : ℝ} (hc : 0 < c) (hₛ : 0 < rₛ)
    {angular : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hAngular : ∀ z ≠ 0, 0 < angular z z)
    {u : ℝ × ℝ × E} (hFuture : EFFutureCausal c rₛ rₛ angular u) :
    u.2.1 ≤ 0 ∧ (u.2.1 = 0 → u.2.2 = 0 ∧ efAdvancedPairing c rₛ rₛ angular u u = 0) := by
  have hF : schwarzschildF rₛ rₛ = 0 := by simp [schwarzschildF, hₛ.ne']
  obtain ⟨hTime, hIn, hBound⟩ := ef_future_causal_radial_bound hc hₛ hAngular hFuture
  refine ⟨?_, ?_⟩
  · rcases hTime.eq_or_lt with heq | hPos
    · exact (hIn heq.symm).1.le
    · simpa [hF] using hBound hPos
  · intro hRad
    have hScore : efAdvancedPairing c rₛ rₛ angular u u = -(rₛ ^ 2 * angular u.2.2 u.2.2) := by
      simp [efAdvancedPairing, hF, hRad]
    have hAng : u.2.2 = 0 := by
      by_contra hne
      have hPos := mul_pos (sq_pos_of_pos hₛ) (hAngular _ hne)
      linarith [hFuture.1, hScore]
    refine ⟨hAng, ?_⟩
    simp [hScore, hAng]

end

end MathLibrary.MathematicalRelativity
