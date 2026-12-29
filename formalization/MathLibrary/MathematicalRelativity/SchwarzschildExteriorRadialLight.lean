import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Exterior radial null paths and tortoise coordinate travel time -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter Set
open scoped Topology

/-- The Schwarzschild exterior metric coefficient in area-radius coordinates.
Math Workspace anchor: h-c47caaf760902ef8 -/
def schwarzschildF (rₛ r : ℝ) : ℝ := 1 - rₛ / r

/-- The exterior tortoise coordinate.
Math Workspace anchor: h-c47caaf760902ef8 -/
def schwarzschildTortoise (rₛ r : ℝ) : ℝ := r + rₛ * Real.log (r / rₛ - 1)

private theorem schwarzschildF_pos {rₛ r : ℝ} (hₛ : 0 < rₛ) (hr : rₛ < r) :
    0 < schwarzschildF rₛ r := by
  exact sub_pos.mpr ((div_lt_one (hₛ.trans hr)).mpr hr)

/-- The genuine radial derivative is the reciprocal metric coefficient away
from the horizon, in particular on the exterior chart.
Math Workspace anchor: h-c47caaf760902ef8 -/
theorem schwarzschildTortoise_hasDerivAt {rₛ r : ℝ} (hₛ : 0 < rₛ) (hr : 0 < r) (hApart : r ≠ rₛ) :
    HasDerivAt (schwarzschildTortoise rₛ) ((schwarzschildF rₛ r)⁻¹) r := by
  have hGap : r - rₛ ≠ 0 := sub_ne_zero.mpr hApart
  have hRewrite : r / rₛ - 1 = (r - rₛ) / rₛ := by field_simp
  have hInnerNe : r / rₛ - 1 ≠ 0 := by rw [hRewrite]; exact div_ne_zero hGap hₛ.ne'
  have hInner : HasDerivAt (fun x : ℝ => x / rₛ - 1) (1 / rₛ) r :=
    ((hasDerivAt_id r).div_const rₛ).sub_const 1
  have hLog := ((Real.hasDerivAt_log hInnerNe).comp r hInner).const_mul rₛ
  have h := (hasDerivAt_id r).add hLog
  change HasDerivAt (fun x => x + rₛ * Real.log (x / rₛ - 1)) _ r
  convert h using 1
  rw [show schwarzschildF rₛ r = (r - rₛ) / r by unfold schwarzschildF; field_simp, hRewrite]
  field_simp [hₛ.ne', hr.ne', hGap]
  ring

/-- The external coordinate diverges to negative infinity at the right-hand
horizon boundary.
Math Workspace anchor: h-c47caaf760902ef8 -/
theorem schwarzschildTortoise_tendsto_horizon {rₛ : ℝ} (hₛ : 0 < rₛ) :
    Tendsto (schwarzschildTortoise rₛ) (𝓝[>] rₛ) atBot := by
  let l := 𝓝[>] rₛ
  have hR : Tendsto (fun r : ℝ => r) l (𝓝 rₛ) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hNear (x : ℝ) : Tendsto (fun r : ℝ => r / rₛ - 1) (𝓝 x) (𝓝 (x / rₛ - 1)) := by
    have hC : Continuous (fun r : ℝ => r / rₛ - 1) := by fun_prop
    exact hC.continuousAt.tendsto
  have hZero : Tendsto (fun r : ℝ => r / rₛ - 1) l (𝓝 0) := by
    simpa [div_self hₛ.ne'] using (hNear rₛ).mono_left nhdsWithin_le_nhds
  have hUpper : ∀ᶠ r in l, rₛ < r := self_mem_nhdsWithin
  have hPositive : Tendsto (fun r : ℝ => r / rₛ - 1) l (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hZero, hUpper.mono fun _ hr => sub_pos.mpr ((one_lt_div hₛ).2 hr)⟩
  have hLog := Real.tendsto_log_nhdsGT_zero.comp hPositive
  refine tendsto_atBot.2 fun z => ?_
  have hB : ∀ᶠ r in l, r < rₛ + 1 := hR.eventually (Iio_mem_nhds (lt_add_one rₛ))
  filter_upwards [hB, (tendsto_atBot.1 hLog) ((z - (rₛ + 1)) / rₛ)] with r hr hSmall
  have hSmall' : Real.log (r / rₛ - 1) * rₛ ≤ z - (rₛ + 1) := (le_div_iff₀ hₛ).1 hSmall
  change r + rₛ * Real.log (r / rₛ - 1) ≤ z
  linarith

/-- The coordinate time on the actual outward radial null path through the
specified initial event, traced as a function of area radius.
Math Workspace anchor: h-c47caaf760902ef8 -/
def schwarzschildOutwardTime (c rₛ rₑ tₑ r : ℝ) : ℝ :=
  tₑ + (schwarzschildTortoise rₛ r - schwarzschildTortoise rₛ rₑ) / c

/-- The square of the actual tangent in the exterior radial metric is zero,
and its time derivative with respect to radius is strictly positive.
Math Workspace anchor: h-c47caaf760902ef8 -/
theorem schwarzschild_outward_chart_tangent {c rₛ r : ℝ} (hc : 0 < c) (hₛ : 0 < rₛ)
    (hr : rₛ < r) (rₑ tₑ : ℝ) :
    let tRate := 1 / (c * schwarzschildF rₛ r)
    HasDerivAt (schwarzschildOutwardTime c rₛ rₑ tₑ) tRate r ∧ 0 < tRate ∧
      c ^ 2 * schwarzschildF rₛ r * tRate ^ 2 - 1 / schwarzschildF rₛ r = 0 ∧
      tRate⁻¹ = c * schwarzschildF rₛ r := by
  intro tRate
  have hF := schwarzschildF_pos hₛ hr
  have hDeriv := (((schwarzschildTortoise_hasDerivAt hₛ (hₛ.trans hr) hr.ne').sub_const
      (schwarzschildTortoise rₛ rₑ)).div_const c).const_add tₑ
  have hRate : (schwarzschildF rₛ r)⁻¹ / c = tRate := by
    dsimp only [tRate]
    field_simp
  refine ⟨hRate ▸ hDeriv, div_pos zero_lt_one (mul_pos hc hF), ?_, ?_⟩
  · dsimp only [tRate]
    field_simp
    norm_num
  · simp [tRate]

/-- Between exterior radii the exact outgoing flight time has the logarithm
and linear term of Exercise 13.1.
Math Workspace anchor: h-c47caaf760902ef8 -/
theorem schwarzschild_outward_travel_time {c rₛ rₑ : ℝ} (hₛ : 0 < rₛ)
    (he : rₛ < rₑ) (tₑ : ℝ) :
    schwarzschildOutwardTime c rₛ rₑ tₑ (3 * rₛ) - tₑ =
      (3 * rₛ - rₑ) / c + rₛ / c * Real.log (2 * rₛ / (rₑ - rₛ)) := by
  have h3 : 3 * rₛ / rₛ - 1 = 2 := by field_simp; ring
  have hₑ : rₑ / rₛ - 1 = (rₑ - rₛ) / rₛ := by field_simp
  have hPos : 0 < (rₑ - rₛ) / rₛ := div_pos (sub_pos.mpr he) hₛ
  simp only [schwarzschildOutwardTime, add_sub_cancel_left, schwarzschildTortoise, h3, hₑ]
  rw [show (2 : ℝ) * rₛ / (rₑ - rₛ) = 2 / ((rₑ - rₛ) / rₛ) by rw [div_div_eq_mul_div],
    Real.log_div (by norm_num : (2 : ℝ) ≠ 0) hPos.ne']
  ring

/-- The named radii give the exact finite value, and approaching the inner
endpoint from the exterior gives logarithmically divergent coordinate time.
Math Workspace anchor: h-c47caaf760902ef8 -/
theorem schwarzschild_outward_exercise {c rₛ : ℝ} (hc : 0 < c) (hₛ : 0 < rₛ) :
    schwarzschildOutwardTime c rₛ (2 * rₛ) 0 (3 * rₛ) = (rₛ / c) * (1 + Real.log 2) ∧
      Tendsto (fun rₑ => schwarzschildOutwardTime c rₛ rₑ 0 (3 * rₛ)) (𝓝[>] rₛ) atTop := by
  constructor
  · have h := schwarzschild_outward_travel_time (c := c) (rₑ := 2 * rₛ) hₛ (by linarith) 0
    have hQuot : 2 * rₛ / (2 * rₛ - rₛ) = 2 := by field_simp; ring
    rw [hQuot, sub_zero] at h
    rw [h]
    ring
  · refine tendsto_atTop.2 fun z => ?_
    have hLimit := schwarzschildTortoise_tendsto_horizon hₛ
    filter_upwards [(tendsto_atBot.1 hLimit) (schwarzschildTortoise rₛ (3 * rₛ) - c * z)] with r he
    simp only [schwarzschildOutwardTime, zero_add]
    exact (le_div_iff₀ hc).2 (by linarith)

end

end MathLibrary.MathematicalRelativity
