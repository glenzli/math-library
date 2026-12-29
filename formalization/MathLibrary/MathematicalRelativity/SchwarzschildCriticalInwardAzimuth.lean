import MathLibrary.MathematicalRelativity.SchwarzschildCriticalNullGeodesics
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # The incoming critical ray in unwrapped azimuth -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter Set MeasureTheory
open scoped Interval Topology

/-- The coefficient in the critical radial equation in azimuth time.
Math Workspace anchor: h-f7158431145cbf92 -/
def schwarzschildCriticalAzimuthRate (M r : ℝ) : ℝ := Real.sqrt (r * (r + 6 * M)) / (3 * Real.sqrt 3 * M)

private theorem critical_affine_azimuth_rates {M e ℓ s : ℝ} (hM : 0 < M) (he : 0 < e)
    (hℓ : 0 < ℓ) (hCrit : schwarzschildImpactParameter e ℓ = 3 * Real.sqrt 3 * M)
    (X : SchwarzschildEquatorialCurve) (hr : 3 * M < X.radius s)
    (hGeo : IsSchwarzschildEquatorialAffineAt M X s)
    (hN : schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 0)
    (hE : schwarzschildEquatorialEnergy M X s = e)
    (hL : schwarzschildEquatorialAngularMomentum X s = ℓ) (hIn : deriv X.radius s < 0) :
    HasDerivAt X.azimuth (ℓ / (X.radius s) ^ 2) s ∧
      deriv X.radius s = -(ℓ / (X.radius s) ^ 2 * ((X.radius s - 3 * M) *
        schwarzschildCriticalAzimuthRate M (X.radius s))) := by
  let r := X.radius s
  let bc := 3 * Real.sqrt 3 * M
  have hr0 : 0 < r := (show 0 < 3 * M by positivity).trans hr
  have hbc : 0 < bc := by dsimp only [bc]; positivity
  have hℓE : ℓ = e * bc := by
    change |ℓ| / e = bc at hCrit
    rw [abs_of_pos hℓ] at hCrit
    exact ((div_eq_iff he.ne').1 hCrit).trans (mul_comm _ _)
  have hEq := (schwarzschild_equatorial_radial_motion hM X hGeo.exterior hGeo.radius_diff hN).1
  rw [hE,hL] at hEq
  have hInward := (schwarzschild_critical_inward_radial_speed hM he hr hCrit hIn.le hEq).1
  have hAngular : deriv X.azimuth s = ℓ / r ^ 2 :=
    (eq_div_iff (pow_ne_zero 2 hr0.ne')).2 (by rw [mul_comm]; exact hL)
  refine ⟨by rw [← hAngular]; exact hGeo.azimuth_diff.hasDerivAt,?_⟩
  have hz : 0 < (r + 6 * M) / r ^ 3 := by positivity
  have hSqrt : Real.sqrt ((r + 6 * M) / r ^ 3) = Real.sqrt (r * (r + 6 * M)) / r ^ 2 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))).1
    rw [Real.sq_sqrt hz.le,div_pow,Real.sq_sqrt (by positivity : 0 ≤ r * (r + 6 * M))]
    field_simp [hr0.ne']
  rw [hInward]
  change -(e * (r - 3 * M) * Real.sqrt ((r + 6 * M) / r ^ 3)) =
    -(ℓ / r ^ 2 * ((r - 3 * M) * (Real.sqrt (r * (r + 6 * M)) / bc)))
  rw [hSqrt,hℓE]
  field_simp [hr0.ne',hbc.ne']

/-- The local inverse of the actual future azimuth produces the critical
radial equation with the physical coefficient and ingoing sign.
Math Workspace anchor: h-f7158431145cbf92 -/
theorem schwarzschild_critical_inward_local_azimuth_derivative {M e ℓ s : ℝ} (hM : 0 < M)
    (he : 0 < e) (hℓ : 0 < ℓ) (hCrit : schwarzschildImpactParameter e ℓ = 3 * Real.sqrt 3 * M)
    (X : SchwarzschildEquatorialCurve) (hs : 0 < s)
    (hGeo : ∀ u ≥ 0, 3 * M < X.radius u ∧ IsSchwarzschildEquatorialAffineAt M X u ∧
      schwarzschildEquatorialMetric M (X.radius u) (X.tangent u) (X.tangent u) = 0 ∧
      schwarzschildEquatorialEnergy M X u = e ∧ schwarzschildEquatorialAngularMomentum X u = ℓ ∧
      deriv X.radius u < 0) :
    ∃ inverse : ℝ → ℝ, inverse (X.azimuth s) = s ∧
      (∀ᶠ φ in 𝓝 (X.azimuth s), X.azimuth (inverse φ) = φ) ∧
      HasDerivAt (fun φ => X.radius (inverse φ) - 3 * M)
        (-(schwarzschildCriticalAzimuthRate M (X.radius s) * (X.radius s - 3 * M))) (X.azimuth s) := by
  let rate := fun u => ℓ / X.radius u ^ 2
  have hRates (u : ℝ) (hu : 0 ≤ u) := by
    obtain ⟨hr,hG,hN,hE,hL,hIn⟩ := hGeo u hu
    exact critical_affine_azimuth_rates hM he hℓ hCrit X hr hG hN hE hL hIn
  obtain ⟨hr,hG,_,_,_,_⟩ := hGeo s hs.le
  have hR : 0 < X.radius s := (show 0 < 3 * M by positivity).trans hr
  have hRate : 0 < rate s := div_pos hℓ (sq_pos_of_pos hR)
  have hCont : ContinuousAt rate s :=
    continuousAt_const.div (hG.radius_diff.continuousAt.pow 2) (pow_ne_zero 2 hR.ne')
  have hStrict : HasStrictDerivAt X.azimuth (rate s) s := by
    refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := rate) ?_ hCont
    filter_upwards [Ioi_mem_nhds hs] with u hu
    exact (hRates u hu.le).1
  let change := (hStrict.hasStrictFDerivAt_equiv hRate.ne').toOpenPartialHomeomorph X.azimuth
  have hMap : (change : ℝ → ℝ) = X.azimuth :=
    (hStrict.hasStrictFDerivAt_equiv hRate.ne').toOpenPartialHomeomorph_coe
  have hSource : s ∈ change.source :=
    (hStrict.hasStrictFDerivAt_equiv hRate.ne').mem_toOpenPartialHomeomorph_source
  have hTarget : X.azimuth s ∈ change.target := by rw [← congrFun hMap s]; exact change.map_source hSource
  have h0 : change.symm (X.azimuth s) = s := by rw [← congrFun hMap s]; exact change.left_inv hSource
  have hRight : ∀ᶠ t in 𝓝 (X.azimuth s), X.azimuth (change.symm t) = t := by
    filter_upwards [change.open_target.mem_nhds hTarget] with t ht
    rw [← hMap]
    exact change.right_inv ht
  have hAt : HasDerivAt (change : ℝ → ℝ) (rate s) (change.symm (X.azimuth s)) := by
    rw [h0,hMap]
    exact (hRates s hs.le).1
  have hInv := change.hasDerivAt_symm hTarget hRate.ne' hAt
  have hRadAt : HasDerivAt X.radius (deriv X.radius s) (change.symm (X.azimuth s)) := by
    rw [h0]
    exact hG.radius_diff.hasDerivAt
  refine ⟨change.symm,h0,hRight,?_⟩
  have hd := (hRadAt.comp _ hInv).sub_const (3 * M)
  convert hd using 1
  rw [(hRates s hs.le).2]
  change _ = -(rate s * ((X.radius s - 3 * M) * schwarzschildCriticalAzimuthRate M (X.radius s))) * (rate s)⁻¹
  field_simp [hRate.ne']

/-- The critical incoming ray has infinite future azimuth. The normalized
radial displacement tends to a finite strictly positive constant. The proof
integrates the continuous extension of its logarithmic radial derivative.
Math Workspace anchor: h-f7158431145cbf92 -/
theorem schwarzschild_critical_inward_azimuth_asymptotic {M e ℓ : ℝ} (hM : 0 < M)
    (he : 0 < e) (hℓ : 0 < ℓ) (hCrit : schwarzschildImpactParameter e ℓ = 3 * Real.sqrt 3 * M)
    (X : SchwarzschildEquatorialCurve)
    (hGeo : ∀ s ≥ 0, 3 * M < X.radius s ∧ IsSchwarzschildEquatorialAffineAt M X s ∧
      schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 0 ∧
      schwarzschildEquatorialEnergy M X s = e ∧ schwarzschildEquatorialAngularMomentum X s = ℓ ∧
      deriv X.radius s < 0) (hClose : Tendsto X.radius atTop (𝓝 (3 * M))) :
    Tendsto X.azimuth atTop atTop ∧ ∃ c > 0,
      Tendsto (fun s => (X.radius s - 3 * M) * Real.exp (X.azimuth s)) atTop (𝓝 c) := by
  let R := 3 * M
  let bc := 3 * Real.sqrt 3 * M
  let A := fun r => Real.sqrt (r * (r + 6 * M))
  let q := fun r => (r + 9 * M) / (A r * (bc + A r))
  let P := fun r => ∫ u in R..r, q u
  let ρ := fun s => X.radius s - R
  let L := fun s => Real.log (ρ s) + X.azimuth s
  let G := fun s => L s - P (X.radius s)
  have hR : 0 < R := by dsimp [R]; positivity
  have hbc : 0 < bc := by dsimp [bc]; positivity
  have hA (r : ℝ) (hr : 0 < r) : 0 < A r := Real.sqrt_pos.mpr (by positivity)
  have hASq (r : ℝ) (hr : 0 < r) : A r ^ 2 = r * (r + 6 * M) := Real.sq_sqrt (by positivity)
  have hBcSq : bc ^ 2 = 27 * M ^ 2 := by
    dsimp only [bc]
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  have hReg (r : ℝ) (hr : 0 < r) : (A r / bc - 1) = (r - R) * q r * (A r / bc) := by
    have hD : 0 < bc + A r := add_pos hbc (hA r hr)
    unfold q
    field_simp [hbc.ne',(hA r hr).ne',hD.ne']
    dsimp only [R]
    nlinarith only [hASq r hr,hBcSq]
  have hC : Continuous A := by unfold A; fun_prop
  have hCM : ContinuousOn q (Ioi 0) := by
    unfold q
    exact (continuous_id.add continuous_const).continuousOn.div
      ((hC.mul (continuous_const.add hC)).continuousOn)
      (fun r hr => mul_ne_zero (hA r hr).ne' (add_pos hbc (hA r hr)).ne')
  have hMeas : Measurable q := by unfold q; fun_prop
  have hP (r : ℝ) (hr : 0 < r) : HasDerivAt P (q r) r := by
    have hCint : ContinuousOn q (uIcc R r) := hCM.mono ((ordConnected_Ioi : OrdConnected (Ioi (0 : ℝ))).uIcc_subset hR hr)
    exact intervalIntegral.integral_hasDerivAt_right hCint.intervalIntegrable
      hMeas.aestronglyMeasurable.stronglyMeasurableAtFilter ((hCM r hr).continuousAt (Ioi_mem_nhds hr))
  have hG (s : ℝ) (hs : 0 ≤ s) : HasDerivAt G 0 s := by
    obtain ⟨hr,hGeoS,hN,hE,hL,hIn⟩ := hGeo s hs
    have hr0 : 0 < X.radius s := hR.trans hr
    have hρ : 0 < ρ s := sub_pos.mpr hr
    obtain ⟨hAz,hRad⟩ := critical_affine_azimuth_rates hM he hℓ hCrit X hr hGeoS hN hE hL hIn
    have hRadius := hGeoS.radius_diff.hasDerivAt
    have hLog := (Real.hasDerivAt_log hρ.ne').comp s (hRadius.sub_const R)
    have hPrimitive := (hP _ hr0).comp s hRadius
    have hDeriv := (hLog.add hAz).sub hPrimitive
    convert hDeriv using 1
    change 0 = (ρ s)⁻¹ * deriv X.radius s + ℓ / X.radius s ^ 2 - q (X.radius s) * deriv X.radius s
    have hId := hReg _ hr0
    change (A (X.radius s) / bc - 1) = (ρ s) * q (X.radius s) * (A (X.radius s) / bc) at hId
    change deriv X.radius s = -(ℓ / X.radius s ^ 2 * (ρ s * (A (X.radius s) / bc))) at hRad
    rw [hRad]
    let w := ℓ / X.radius s ^ 2
    let K := A (X.radius s) / bc
    change 0 = (ρ s)⁻¹ * (-(w * (ρ s * K))) + w - q (X.radius s) * (-(w * (ρ s * K)))
    have hCancel : (ρ s)⁻¹ * (-(w * (ρ s * K))) = -(w * K) := by
      calc
        _ = -(w * K) * ((ρ s)⁻¹ * ρ s) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hρ.ne',mul_one]
    rw [hCancel]
    linear_combination w * hId
  have hConst (s : ℝ) (hs : 0 ≤ s) : G s = G 0 :=
    constant_of_has_deriv_right_zero
      (fun t ht => (hG t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hG t ht.1).hasDerivWithinAt) s ⟨hs,le_rfl⟩
  have hPLim : Tendsto (fun s => P (X.radius s)) atTop (𝓝 0) := by
    have hP0 : P R = 0 := intervalIntegral.integral_same
    have hCont := (hP R hR).continuousAt.tendsto.comp hClose
    simpa only [hP0] using hCont
  have hGLim : Tendsto L atTop (𝓝 (G 0)) := by
    have hCst : Tendsto (fun _ : ℝ => G 0) atTop (𝓝 (G 0)) := tendsto_const_nhds
    have hAdd : Tendsto (fun s => G 0 + P (X.radius s)) atTop (𝓝 (G 0)) := by
      simpa only [add_zero] using hCst.add hPLim
    apply hAdd.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have hEq := hConst s hs
    change L s - P (X.radius s) = G 0 at hEq
    linarith only [hEq]
  have hρNear : Tendsto ρ atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have hClose' : Tendsto X.radius atTop (𝓝 R) := hClose
      simpa only [sub_self] using hClose'.sub_const R
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      exact sub_pos.mpr (hGeo s hs).1
  have hLog := Real.tendsto_log_nhdsGT_zero.comp hρNear
  constructor
  · apply tendsto_atTop.2
    intro n
    filter_upwards [hGLim.eventually (Ioi_mem_nhds (show G 0 - 1 < G 0 by linarith)),
      (tendsto_atBot.1 hLog (G 0 - 1 - n))] with s h₁ h₂
    change G 0 - 1 < Real.log (ρ s) + X.azimuth s at h₁
    change Real.log (ρ s) ≤ G 0 - 1 - n at h₂
    linarith only [h₁,h₂]
  · refine ⟨Real.exp (G 0),Real.exp_pos _,?_⟩
    apply (Real.continuous_exp.continuousAt.tendsto.comp hGLim).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    change Real.exp (Real.log (ρ s) + X.azimuth s) = _
    rw [Real.exp_add,Real.exp_log (sub_pos.mpr (hGeo s hs).1)]

end

end MathLibrary.MathematicalRelativity
