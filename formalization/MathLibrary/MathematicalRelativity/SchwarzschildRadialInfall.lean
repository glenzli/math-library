import MathLibrary.MathematicalRelativity.EddingtonFinkelsteinCausalDirections
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Proper-time infall and the regular advanced-time rate -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Interval

/-- Coordinate advanced-time rate on the inward radial branch before the
removable singularity is canceled.
Math Workspace anchor: h-2a447e74e6960599 -/
def schwarzschildInwardAdvancedRate (rₛ e r : ℝ) : ℝ :=
  (e - Real.sqrt (e ^ 2 - schwarzschildF rₛ r)) / schwarzschildF rₛ r

private theorem exterior_coefficient_positive {rₛ r : ℝ} (hₛ : 0 < rₛ) (hr : rₛ < r) :
    0 < schwarzschildF rₛ r :=
  sub_pos.mpr ((div_lt_one (hₛ.trans hr)).2 hr)

/-- Proper-time normalization in the actual exterior metric gives the precise
inward speed and its true change to advanced coordinates.
Math Workspace anchor: h-2a447e74e6960599 -/
theorem schwarzschild_inward_rates_from_metric {c rₛ r e tRate rRate : ℝ}
    (hc : 0 < c) (hₛ : 0 < rₛ) (hr : rₛ < r) (hIn : rRate ≤ 0)
    (hEnergy : schwarzschildF rₛ r * tRate = e)
    (hClock : schwarzschildExteriorPairing c rₛ r (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
      (tRate,rRate,0) (tRate,rRate,0) = c ^ 2) :
    rRate ^ 2 = c ^ 2 * (e ^ 2 - schwarzschildF rₛ r) ∧
      rRate = -c * Real.sqrt (e ^ 2 - schwarzschildF rₛ r) ∧
      (advanceSchwarzschildTangent c rₛ r ((tRate,rRate,0) : ℝ × ℝ × ℝ)).1 =
        schwarzschildInwardAdvancedRate rₛ e r := by
  let F := schwarzschildF rₛ r
  have hF : 0 < F := exterior_coefficient_positive hₛ hr
  have hNorm : c ^ 2 * F * tRate * tRate - rRate * rRate / F = c ^ 2 := by
    simpa [schwarzschildExteriorPairing] using hClock
  have hE : F * tRate = e := hEnergy
  have hBalance : c ^ 2 * (F * tRate) ^ 2 - rRate ^ 2 = c ^ 2 * F := by
    calc
      _ = (c ^ 2 * F * tRate * tRate - rRate * rRate / F) * F := by
        field_simp [hF.ne']
      _ = _ := by rw [hNorm]
  rw [hE] at hBalance
  have hSquare : rRate ^ 2 = c ^ 2 * (e ^ 2 - F) := by linarith only [hBalance]
  have hRad : 0 ≤ e ^ 2 - F := by
    by_contra! hNeg
    have hn : c ^ 2 * (e ^ 2 - F) < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hc) hNeg
    linarith [sq_nonneg rRate]
  have hMag : (-rRate) ^ 2 = (c * Real.sqrt (e ^ 2 - F)) ^ 2 := by
    rw [neg_sq, hSquare, mul_pow, Real.sq_sqrt hRad]
  have hSign : rRate = -c * Real.sqrt (e ^ 2 - F) := by
    have hEq := (sq_eq_sq₀ (neg_nonneg.mpr hIn) (mul_nonneg hc.le (Real.sqrt_nonneg _))).1 hMag
    linarith
  have hT : tRate = e / F := (eq_div_iff hF.ne').2 (by simpa only [mul_comm] using hE)
  refine ⟨hSquare, hSign, ?_⟩
  change tRate + rRate / (c * F) = (e - Real.sqrt (e ^ 2 - F)) / F
  rw [hT, hSign]
  field_simp
  ring

/-- Rationalizing the actual transformed rate removes the vanishing exterior
factor under the inward branch condition.
Math Workspace anchor: h-2a447e74e6960599 -/
theorem schwarzschild_inward_rate_rationalized {rₛ e r : ℝ}
    (he : 0 < e) (hF : schwarzschildF rₛ r ≠ 0)
    (hIn : 0 ≤ e ^ 2 - schwarzschildF rₛ r) :
    schwarzschildInwardAdvancedRate rₛ e r =
      1 / (e + Real.sqrt (e ^ 2 - schwarzschildF rₛ r)) := by
  have hDen : 0 < e + Real.sqrt (e ^ 2 - schwarzschildF rₛ r) :=
    add_pos_of_pos_of_nonneg he (Real.sqrt_nonneg _)
  apply (div_eq_div_iff hF hDen.ne').2
  rw [one_mul, mul_comm, ← sq_sub_sq, Real.sq_sqrt hIn]
  ring

/-- The inward branch with any positive energy has the stated genuine
one-sided finite rate limit in the advanced chart.
Math Workspace anchor: h-2a447e74e6960599 -/
theorem schwarzschild_inward_advanced_tendsto {rₛ e : ℝ} (hₛ : 0 < rₛ) (he : 0 < e) :
    Tendsto (schwarzschildInwardAdvancedRate rₛ e) (𝓝[>] rₛ) (𝓝 (1 / (2 * e))) := by
  let l := 𝓝[>] rₛ
  have hFCont : ContinuousAt (schwarzschildF rₛ) rₛ := by
    unfold schwarzschildF
    exact continuousAt_const.sub (continuousAt_const.div continuousAt_id hₛ.ne')
  have hZero : schwarzschildF rₛ rₛ = 0 := by simp [schwarzschildF, hₛ.ne']
  have hDen : ContinuousAt (fun r => e + Real.sqrt (e ^ 2 - schwarzschildF rₛ r)) rₛ :=
    continuousAt_const.add (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub hFCont))
  have hVal : e + Real.sqrt (e ^ 2 - schwarzschildF rₛ rₛ) = 2 * e := by
    rw [hZero, sub_zero, Real.sqrt_sq he.le]
    ring
  have hReg : Tendsto (fun r => 1 / (e + Real.sqrt (e ^ 2 - schwarzschildF rₛ r))) l
      (𝓝 (1 / (2 * e))) := by
    rw [← hVal]
    exact (continuousAt_const.div hDen (by rw [hVal]; positivity)).tendsto.mono_left nhdsWithin_le_nhds
  have hRight : ∀ᶠ r in l, rₛ < r := self_mem_nhdsWithin
  have hNear : ∀ᶠ r in l, schwarzschildF rₛ r < e ^ 2 := by
    have hPos : schwarzschildF rₛ rₛ < e ^ 2 := by rw [hZero]; positivity
    exact (hFCont.eventually (Iio_mem_nhds hPos)).filter_mono nhdsWithin_le_nhds
  apply hReg.congr'
  filter_upwards [hRight, hNear] with r hr hε
  exact (schwarzschild_inward_rate_rationalized he
    (exterior_coefficient_positive hₛ hr).ne' (sub_nonneg.mpr hε.le)).symm

/-- The proper duration accumulated by an inward from-rest clock is the
integral of the reciprocal radial rate.
Math Workspace anchor: h-2a447e74e6960599 -/
def schwarzschildRestInfallProperSpan (c rₛ r₀ : ℝ) : ℝ :=
  ∫ r in rₛ..r₀, Real.sqrt (r / rₛ) / c

private theorem sqrt_primitive_hasDerivAt {c rₛ r : ℝ} (hc : 0 < c) (hₛ : 0 < rₛ) (hr : 0 < r) :
    HasDerivAt (fun u => (2 / (3 * c * Real.sqrt rₛ)) * (u * Real.sqrt u))
      (Real.sqrt r / (c * Real.sqrt rₛ)) r := by
  have hS := Real.sqrt_pos.mpr hr
  have hRho := Real.sqrt_pos.mpr hₛ
  have h := ((hasDerivAt_id r).mul (Real.hasDerivAt_sqrt hr.ne')).const_mul
    (2 / (3 * c * Real.sqrt rₛ))
  convert h using 1
  simp only [id_eq, one_mul, mul_one_div]
  have hDiv : r / (2 * Real.sqrt r) = Real.sqrt r / 2 := by
    apply (div_eq_div_iff (by positivity) (by norm_num : (2 : ℝ) ≠ 0)).2
    nlinarith only [Real.sq_sqrt hr.le]
  rw [hDiv]
  field_simp
  ring

/-- Evaluate the actual proper-duration integral in the exterior-to-horizon
range, with a continuous endpoint integrand.
Math Workspace anchor: h-2a447e74e6960599 -/
theorem schwarzschild_rest_infall_span_eq {c rₛ r₀ : ℝ} (hc : 0 < c) (hₛ : 0 < rₛ) (h₀ : rₛ ≤ r₀) :
    schwarzschildRestInfallProperSpan c rₛ r₀ =
      (2 / (3 * c * Real.sqrt rₛ)) * (r₀ * Real.sqrt r₀ - rₛ * Real.sqrt rₛ) := by
  have hIntegrand (r : ℝ) : Real.sqrt (r / rₛ) / c = Real.sqrt r / (c * Real.sqrt rₛ) := by
    rw [Real.sqrt_div' r hₛ.le]
    ring
  have hCont : Continuous (fun r : ℝ => Real.sqrt r / (c * Real.sqrt rₛ)) := Real.continuous_sqrt.div_const _
  have hDeriv (r : ℝ) (hr : r ∈ uIcc rₛ r₀) :
      HasDerivAt (fun u => (2 / (3 * c * Real.sqrt rₛ)) * (u * Real.sqrt u))
        (Real.sqrt r / (c * Real.sqrt rₛ)) r := by
    rw [uIcc_of_le h₀] at hr
    exact sqrt_primitive_hasDerivAt hc hₛ (hₛ.trans_le hr.1)
  have hFormula := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
    (hCont.intervalIntegrable rₛ r₀)
  unfold schwarzschildRestInfallProperSpan
  simp_rw [hIntegrand]
  rw [hFormula]
  ring

/-- An inward normalized coordinate worldline of energy one has the
computed proper duration when it reaches the horizon.
Math Workspace anchor: h-2a447e74e6960599 -/
theorem schwarzschild_rest_infall_elapsed {c rₛ r₀ a b : ℝ}
    (hc : 0 < c) (hₛ : 0 < rₛ) (h₀ : rₛ ≤ r₀) (hab : a ≤ b)
    (radius time : ℝ → ℝ) (hCont : ContinuousOn radius (Icc a b))
    (hStart : radius a = r₀) (hFinish : radius b = rₛ)
    (hPath : ∀ s ∈ Ioo a b, rₛ < radius s ∧ ∃ tRate rRate,
      HasDerivAt time tRate s ∧ HasDerivAt radius rRate s ∧ rRate ≤ 0 ∧
      schwarzschildF rₛ (radius s) * tRate = 1 ∧
      schwarzschildExteriorPairing c rₛ (radius s) (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
        (tRate,rRate,0) (tRate,rRate,0) = c ^ 2) :
    b - a = schwarzschildRestInfallProperSpan c rₛ r₀ := by
  let primitive := fun r : ℝ => (2 / (3 * c * Real.sqrt rₛ)) * (r * Real.sqrt r)
  have hPrimitiveCont : Continuous primitive := by dsimp only [primitive]; fun_prop
  have hDerivative (s : ℝ) (hs : s ∈ Ioo a b) :
      HasDerivAt (fun u => primitive (radius u)) (-1) s := by
    obtain ⟨hr, tRate, rRate, _, hRD, hNeg, hE, hClock⟩ := hPath s hs
    have hPos := hₛ.trans hr
    have hSpeed := (schwarzschild_inward_rates_from_metric hc hₛ hr hNeg hE hClock).2.1
    have hRate : rRate = -c * Real.sqrt (rₛ / radius s) := by
      simpa [schwarzschildF] using hSpeed
    have hD := (sqrt_primitive_hasDerivAt hc hₛ hPos).comp s hRD
    change HasDerivAt (fun u => primitive (radius u))
      (Real.sqrt (radius s) / (c * Real.sqrt rₛ) * rRate) s at hD
    have hProd : Real.sqrt (radius s) / (c * Real.sqrt rₛ) * rRate = -1 := by
      rw [hRate, Real.sqrt_div hₛ.le]
      have hS := Real.sqrt_pos.mpr hₛ
      have hS' := Real.sqrt_pos.mpr hPos
      field_simp
    simpa only [hProd] using hD
  have hFtc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hPrimitiveCont.comp_continuousOn hCont) hDerivative
    (intervalIntegrable_const (c := (-1 : ℝ)) (μ := volume) (a := a) (b := b))
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_neg, mul_one] at hFtc
  change -(b - a) = primitive (radius b) - primitive (radius a) at hFtc
  rw [hStart, hFinish] at hFtc
  rw [schwarzschild_rest_infall_span_eq hc hₛ h₀]
  dsimp only [primitive] at hFtc
  linear_combination -hFtc

/-- The concrete proper duration from four Schwarzschild radii to the horizon,
together with the inward advanced-time rate limit at general positive energy.
Math Workspace anchor: h-2a447e74e6960599 -/
theorem schwarzschild_infall_exercise {c rₛ e : ℝ} (hc : 0 < c) (hₛ : 0 < rₛ) (he : 0 < e) :
    schwarzschildRestInfallProperSpan c rₛ (4 * rₛ) = 14 * rₛ / (3 * c) ∧
      Tendsto (schwarzschildInwardAdvancedRate rₛ e) (𝓝[>] rₛ) (𝓝 (1 / (2 * e))) := by
  refine ⟨?_, schwarzschild_inward_advanced_tendsto hₛ he⟩
  have hFour : Real.sqrt (4 : ℝ) = 2 := calc
    _ = Real.sqrt ((2 : ℝ) ^ 2) := by norm_num
    _ = _ := Real.sqrt_sq (by norm_num)
  rw [schwarzschild_rest_infall_span_eq hc hₛ (by linarith), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hFour]
  have hS := Real.sqrt_pos.mpr hₛ
  field_simp
  ring

end

end MathLibrary.MathematicalRelativity
