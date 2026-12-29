import MathLibrary.MathematicalRelativity.SchwarzschildPhotonPotential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Critical null travel and the divergent affine duration -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Interval

/-- Exact polynomial factorization for the critical impact parameter.
Math Workspace anchor: h-b1a98a211f08835c -/
theorem schwarzschild_critical_impact_factorization (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    1 - (3 * Real.sqrt 3 * M) ^ 2 * schwarzschildF (2 * M) r / r ^ 2 =
      (r - 3 * M) ^ 2 * (r + 6 * M) / r ^ 3 := by
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  unfold schwarzschildF
  field_simp
  ring

/-- Factorization of the actual critical radial energy deficit.
Math Workspace anchor: h-b1a98a211f08835c -/
theorem schwarzschild_critical_radial_deficit {M e ℓ r : ℝ} (he : 0 < e) (hr : r ≠ 0)
    (hCritical : schwarzschildImpactParameter e ℓ = 3 * Real.sqrt 3 * M) :
    e ^ 2 - schwarzschildEffectivePotential M 0 ℓ r =
      e ^ 2 * ((r - 3 * M) ^ 2 * (r + 6 * M) / r ^ 3) := by
  have h := congrArg (fun b : ℝ => b ^ 2) hCritical
  change (|ℓ| / e) ^ 2 = _ at h
  rw [div_pow, sq_abs] at h
  have hL := (div_eq_iff (pow_ne_zero 2 he.ne')).1 h
  rw [← schwarzschild_critical_impact_factorization M hr]
  unfold schwarzschildEffectivePotential
  rw [zero_add,hL]
  ring

/-- The sign of the inward branch fixes the actual radial speed and its
reciprocal as functions of the exterior radius.
Math Workspace anchor: h-b1a98a211f08835c -/
theorem schwarzschild_critical_inward_radial_speed {M e ℓ r speed : ℝ} (hM : 0 < M)
    (he : 0 < e) (hr : 3 * M < r)
    (hCritical : schwarzschildImpactParameter e ℓ = 3 * Real.sqrt 3 * M)
    (hIn : speed ≤ 0)
    (hEnergy : speed ^ 2 + schwarzschildEffectivePotential M 0 ℓ r = e ^ 2) :
    speed = -(e * (r - 3 * M) * Real.sqrt ((r + 6 * M) / r ^ 3)) ∧
      |speed|⁻¹ = (e * (r - 3 * M))⁻¹ * Real.sqrt (r ^ 3 / (r + 6 * M)) := by
  have hr' : 0 < r := (show 0 < 3 * M by positivity).trans hr
  have hPlus : 0 < r + 6 * M := by positivity
  have hRate : 0 < e * (r - 3 * M) := mul_pos he (sub_pos.mpr hr)
  have hRad : 0 < (r + 6 * M) / r ^ 3 := by positivity
  have h := schwarzschild_critical_radial_deficit he hr'.ne' hCritical
  have hSquare : (-speed) ^ 2 =
      (e * (r - 3 * M) * Real.sqrt ((r + 6 * M) / r ^ 3)) ^ 2 := by
    rw [neg_sq, mul_pow, mul_pow, Real.sq_sqrt hRad.le]
    calc
      _ = e ^ 2 - schwarzschildEffectivePotential M 0 ℓ r := by linarith only [hEnergy]
      _ = _ := by rw [h]; ring
  have hMag := (sq_eq_sq₀ (neg_nonneg.mpr hIn)
    (mul_nonneg hRate.le (Real.sqrt_nonneg _))).1 hSquare
  refine ⟨neg_eq_iff_eq_neg.mp hMag, ?_⟩
  rw [abs_of_nonpos hIn,hMag, mul_inv_rev, Real.sqrt_div hPlus.le, Real.sqrt_div (by positivity : 0 ≤ r ^ 3)]
  have hp := Real.sqrt_pos.mpr hPlus
  have hq := Real.sqrt_pos.mpr (by positivity : 0 < r ^ 3)
  field_simp

/-- The integral of the reciprocal speed from radius r to the exterior
starting radius is the critical affine duration.
Math Workspace anchor: h-b1a98a211f08835c -/
def schwarzschildCriticalNullDuration (M e initial r : ℝ) : ℝ :=
  ∫ u in r..initial, (e * (u - 3 * M))⁻¹ * Real.sqrt (u ^ 3 / (u + 6 * M))

private theorem critical_radius_comparison {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) :
    M ^ 2 * (r + 6 * M) ≤ r ^ 3 := by
  have hr' : 0 < r := (show 0 < 3 * M by positivity).trans hr
  have hSq := (sq_le_sq₀ (show 0 ≤ 3 * M by positivity) hr'.le).2 hr.le
  calc
    M ^ 2 * (r + 6 * M) ≤ M ^ 2 * (3 * r) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg M)
    _ = (3 * M) ^ 2 * r / 3 := by ring
    _ ≤ r ^ 2 * r / 3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hSq hr'.le) (by norm_num)
    _ ≤ r ^ 3 := by
      have hp : 0 ≤ r ^ 3 := by positivity
      rw [← pow_succ]
      linarith

private theorem critical_reciprocal_speed_lower {M e r : ℝ} (hM : 0 < M)
    (he : 0 < e) (hr : 3 * M < r) :
    (M / e) * (r - 3 * M)⁻¹ ≤
      (e * (r - 3 * M))⁻¹ * Real.sqrt (r ^ 3 / (r + 6 * M)) := by
  have hr' : 0 < r := (show 0 < 3 * M by positivity).trans hr
  have hPos : 0 < r + 6 * M := by positivity
  have hRoot : M ≤ Real.sqrt (r ^ 3 / (r + 6 * M)) := by
    apply (Real.le_sqrt hM.le (by positivity)).2
    exact (le_div_iff₀ hPos).2 (critical_radius_comparison hM hr)
  have hRate : 0 < e * (r - 3 * M) := mul_pos he (sub_pos.mpr hr)
  calc
    _ = (e * (r - 3 * M))⁻¹ * M := by rw [mul_inv_rev]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hRoot (inv_nonneg.mpr hRate.le)

/-- The reciprocal speed integral is bounded below by the actual logarithmic
primitive of the comparison kernel.
Math Workspace anchor: h-b1a98a211f08835c -/
theorem schwarzschild_critical_duration_log_lower {M e r initial : ℝ} (hM : 0 < M)
    (he : 0 < e) (hr : 3 * M < r) (hrInit : r ≤ initial) :
    (M / e) * (Real.log (initial - 3 * M) - Real.log (r - 3 * M)) ≤
      schwarzschildCriticalNullDuration M e initial r := by
  let g := fun u : ℝ => (M / e) * (u - 3 * M)⁻¹
  let f := fun u : ℝ => (e * (u - 3 * M))⁻¹ * Real.sqrt (u ^ 3 / (u + 6 * M))
  have vg : ContinuousOn g (Icc r initial) := by
    intro u hu
    have hGap := sub_pos.mpr (hr.trans_le hu.1)
    exact (continuousAt_const.mul
      ((continuousAt_id.sub continuousAt_const).inv₀ hGap.ne')).continuousWithinAt
  have vf : ContinuousOn f (Icc r initial) := by
    intro u hu
    have hGap := sub_pos.mpr (hr.trans_le hu.1)
    have hp : 0 < u := (show 0 < 3 * M by positivity).trans (hr.trans_le hu.1)
    have hSum : 0 < u + 6 * M := by positivity
    exact ((((continuousAt_id.sub continuousAt_const).const_mul e).inv₀
      (mul_ne_zero he.ne' hGap.ne')).mul
      (Real.continuous_sqrt.continuousAt.comp ((continuousAt_id.pow 3).div
        (continuousAt_id.add continuousAt_const) hSum.ne'))).continuousWithinAt
  have hG : IntervalIntegrable g volume r initial := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hrInit]
  have hF : IntervalIntegrable f volume r initial := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hrInit]
  have hCompare := intervalIntegral.integral_mono_on hrInit hG hF
    (fun u hu => critical_reciprocal_speed_lower hM he (hr.trans_le hu.1))
  have hGint : (∫ u in r..initial, g u) =
      (M / e) * (Real.log (initial - 3 * M) - Real.log (r - 3 * M)) := by
    dsimp only [g]
    rw [intervalIntegral.integral_const_mul]
    have hShift := intervalIntegral.integral_comp_add_right
      (a := r) (b := initial) (f := fun u : ℝ => u⁻¹) (-3 * M)
    have hNeg : -3 * M = -(3 * M) := by ring
    rw [hNeg] at hShift
    simp_rw [← sub_eq_add_neg] at hShift
    rw [hShift, integral_inv_of_pos (sub_pos.mpr hr) (sub_pos.mpr (hr.trans_le hrInit))]
    rw [Real.log_div (sub_pos.mpr (hr.trans_le hrInit)).ne' (sub_pos.mpr hr).ne']
  rw [← hGint]
  exact hCompare

/-- A critical ingoing trajectory has infinite affine duration at the
photon radius, with an actual one-sided limit of the integral.
Math Workspace anchor: h-b1a98a211f08835c -/
theorem schwarzschild_critical_duration_tendsto {M e initial : ℝ} (hM : 0 < M)
    (he : 0 < e) (hInitial : 3 * M < initial) :
    Tendsto (schwarzschildCriticalNullDuration M e initial) (𝓝[>] (3 * M)) atTop := by
  have hShift : Tendsto (fun r : ℝ => r - 3 * M) (𝓝[>] (3 * M)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous (fun r : ℝ => r - 3 * M) := continuous_id.sub continuous_const
      simpa only [sub_self] using (h.continuousAt (x := 3 * M)).tendsto.mono_left nhdsWithin_le_nhds
    · have hSide : ∀ᶠ r in 𝓝[>] (3 * M), 3 * M < r := self_mem_nhdsWithin
      exact hSide.mono fun _ hr => sub_pos.mpr hr
  have hLog := Real.tendsto_log_nhdsGT_zero.comp hShift
  have hCoeff : 0 < M / e := div_pos hM he
  refine tendsto_atTop.2 (fun bound => ?_)
  have hLow := (tendsto_atBot.1 hLog) (Real.log (initial - 3 * M) - bound / (M / e))
  have hSide : ∀ᶠ r in 𝓝[>] (3 * M), 3 * M < r := self_mem_nhdsWithin
  have hBefore : ∀ᶠ r in 𝓝[>] (3 * M), r < initial := by
    have h : ∀ᶠ r in 𝓝 (3 * M), r < initial := Iio_mem_nhds hInitial
    exact h.filter_mono nhdsWithin_le_nhds
  filter_upwards [hSide,hBefore,hLow] with r hr hi hl
  apply le_trans _ (schwarzschild_critical_duration_log_lower hM he hr hi.le)
  have hCmp : bound / (M / e) ≤ Real.log (initial - 3 * M) - Real.log (r - 3 * M) := by
    change Real.log (r - 3 * M) ≤ _ at hl
    linarith
  exact ((div_le_iff₀ hCoeff).1 hCmp).trans_eq (mul_comm _ _)

/-- For a genuine critical inbound equatorial null geodesic, the end of
any finite parameter interval with continuous radius is still strictly
outside the photon radius.
Math Workspace anchor: h-b1a98a211f08835c -/
theorem schwarzschild_critical_no_finite_arrival {M a b : ℝ} (hM : 0 < M) (hab : a < b)
    (X : SchwarzschildEquatorialCurve)
    (hGeodesic : ∀ s ∈ Ico a b, IsSchwarzschildEquatorialAffineAt M X s)
    (hNull : ∀ s ∈ Ico a b,
      schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 0)
    (he : 0 < schwarzschildEquatorialEnergy M X a)
    (hCritical : schwarzschildImpactParameter (schwarzschildEquatorialEnergy M X a)
      (schwarzschildEquatorialAngularMomentum X a) = 3 * Real.sqrt 3 * M)
    (hOut : ∀ s ∈ Ico a b, 3 * M < X.radius s)
    (hIn : ∀ s ∈ Ico a b, deriv X.radius s ≤ 0)
    (hCont : ContinuousOn X.radius (Icc a b)) :
    3 * M < X.radius b := by
  let e := schwarzschildEquatorialEnergy M X a
  let c := e / M
  let z := fun s => Real.exp (c * (s - a)) * (X.radius s - 3 * M)
  have hExp : Continuous (fun s => Real.exp (c * (s - a))) := by fun_prop
  have hZ : ContinuousOn z (Icc a b) := hExp.continuousOn.mul (hCont.sub continuousOn_const)
  have hDerivative (s : ℝ) (hs : s ∈ Ioo a b) : 0 ≤ deriv z s := by
    have hSeg (u : ℝ) (hu : u ∈ Icc a s) : u ∈ Ico a b := ⟨hu.1,hu.2.trans_lt hs.2⟩
    have hs' : s ∈ Ico a b := ⟨hs.1.le,hs.2⟩
    have hV := (schwarzschild_equatorial_radial_equations (a := a) (b := s) hM X
      (fun u hu => hGeodesic u (hSeg u hu)) (fun u hu => hNull u (hSeg u hu))
      s ⟨hs.1.le,le_rfl⟩).2.2.1
    let r := X.radius s
    have hr := hOut s hs'
    have hR : 0 < r := (show 0 < 3 * M by positivity).trans hr
    have hRate := (schwarzschild_critical_inward_radial_speed hM he hr hCritical (hIn s hs') hV).1
    have hRoot : Real.sqrt ((r + 6 * M) / r ^ 3) ≤ M⁻¹ := by
      apply (Real.sqrt_le_left (inv_nonneg.mpr hM.le)).2
      have hCompare := critical_radius_comparison hM hr
      apply (div_le_iff₀ (by positivity : 0 < r ^ 3)).2
      rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hM)]
      simpa only [mul_comm] using hCompare
    have hBound : -(c * (r - 3 * M)) ≤ deriv X.radius s := by
      rw [hRate]
      apply neg_le_neg
      simpa only [c, div_eq_mul_inv, mul_right_comm] using
        (mul_le_mul_of_nonneg_left hRoot (mul_nonneg he.le (sub_nonneg.mpr hr.le)))
    have hD := (((hasDerivAt_id s).sub_const a).const_mul c).exp.mul
      ((hGeodesic s hs').radius_diff.hasDerivAt.sub_const (3 * M))
    change HasDerivAt z _ s at hD
    rw [hD.deriv]
    simp only [id_eq, mul_one]
    calc
      0 ≤ Real.exp (c * (s - a)) * (c * (r - 3 * M) + deriv X.radius s) :=
        mul_nonneg (Real.exp_nonneg _) (by linarith only [hBound])
      _ = _ := by dsimp only [r]; ring
  have hDiff (s : ℝ) (hs : s ∈ interior (Icc a b)) :
      DifferentiableWithinAt ℝ z (interior (Icc a b)) s := by
    rw [interior_Icc] at hs ⊢
    have hXR := (hGeodesic s ⟨hs.1.le,hs.2⟩).radius_diff
    have hExpDiff : DifferentiableAt ℝ (fun s => Real.exp (c * (s - a))) s := by fun_prop
    exact (hExpDiff.mul (hXR.sub_const (3 * M))).differentiableWithinAt
  have hMono := monotoneOn_of_deriv_nonneg (convex_Icc a b) hZ
    (fun s hs => hDiff s hs) (fun s hs => hDerivative s (by simpa [interior_Icc] using hs))
  have hOrder := hMono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  have hPositive : 0 < z a := by
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr (hOut a ⟨le_rfl,hab⟩))
  have hEnd : 0 < z b := hPositive.trans_le hOrder
  have hp : 0 < Real.exp (c * (b - a)) * (X.radius b - 3 * M) := hEnd
  exact sub_pos.mp (pos_of_mul_pos_right hp (Real.exp_nonneg _))

end

end MathLibrary.MathematicalRelativity
