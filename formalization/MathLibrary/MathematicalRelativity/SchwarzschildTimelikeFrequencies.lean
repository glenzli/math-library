import MathLibrary.MathematicalRelativity.SchwarzschildTimelikeCircularData
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # Proper-time and exterior-coordinate-time circular frequencies -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter Set
open scoped Topology

/-- The coefficient of the second-order radial equation in coordinate
time. The velocity argument is the proper-time radial velocity.
Math Workspace anchor: h-816d7f373ad9519c -/
def schwarzschildTimelikeCoordinateAcceleration (M e ℓ r v : ℝ) : ℝ :=
  (schwarzschildF (2 * M) r / e) ^ 2 *
      (-deriv (schwarzschildEffectivePotential M 1 ℓ) r / 2) +
    schwarzschildF (2 * M) r * (2 * M / r ^ 2) / e ^ 2 * v ^ 2

/-- The proper-to-coordinate-time scale on the actual circular data.
Math Workspace anchor: h-816d7f373ad9519c -/
theorem schwarzschild_timelike_circular_clock_scale {M e r : ℝ} (hM : 0 < M)
    (he : 0 < e) (hr : 3 * M < r)
    (hE : e ^ 2 = (r - 2 * M) ^ 2 / (r * (r - 3 * M))) :
    schwarzschildF (2 * M) r / e = Real.sqrt (1 - 3 * M / r) := by
  have hR : 0 < r := (show 0 < 3 * M by positivity).trans hr
  have h2 : 2 * M < r := (show 2 * M < 3 * M by linarith).trans hr
  have hF := schwarzschild_equatorial_F_pos hM h2
  have hD : 0 < r - 3 * M := sub_pos.mpr hr
  have hNumerator : r - 2 * M ≠ 0 := (sub_pos.mpr h2).ne'
  have hRadicand : 0 ≤ 1 - 3 * M / r := sub_nonneg.mpr ((div_le_one hR).2 hr.le)
  have hS : schwarzschildF (2 * M) r = (r - 2 * M) / r := by
    unfold schwarzschildF
    rw [sub_div,div_self hR.ne']
  apply (sq_eq_sq₀ (div_nonneg hF.le he.le) (Real.sqrt_nonneg _)).1
  rw [Real.sq_sqrt hRadicand,hS,div_pow,hE]
  generalize hd : r - 3 * M = d
  generalize hn : r - 2 * M = n
  have hd0 : d ≠ 0 := hd ▸ hD.ne'
  have hn0 : n ≠ 0 := hn ▸ hNumerator
  field_simp [hR.ne',hd0,hn0]
  rw [← hd]

/-- The local radial and azimuthal frequencies, their proper-time ratio,
and their conversion to the exterior clock at the circular point.
Math Workspace anchor: h-816d7f373ad9519c -/
theorem schwarzschild_timelike_circular_frequencies {M r e ℓ : ℝ} (hM : 0 < M)
    (he : 0 < e) (hℓ : 0 < ℓ) (hr : 6 * M < r)
    (hStationary : deriv (schwarzschildEffectivePotential M 1 ℓ) r = 0)
    (hEnergy : schwarzschildEffectivePotential M 1 ℓ r = e ^ 2) :
    let ωφ := ℓ / r ^ 2
    let ωr := Real.sqrt (deriv (deriv (schwarzschildEffectivePotential M 1 ℓ)) r / 2)
    let factor := schwarzschildF (2 * M) r / e
    0 < ωr ∧ ωr / ωφ = Real.sqrt (1 - 6 * M / r) ∧
      factor * ωφ = Real.sqrt (M / r ^ 3) ∧
      factor * ωr = Real.sqrt (M / r ^ 3) * Real.sqrt (1 - 6 * M / r) := by
  intro ωφ ωr factor
  have h3 : 3 * M < r := (show 3 * M < 6 * M by linarith).trans hr
  have h2 : 2 * M < r := (show 2 * M < 3 * M by linarith).trans h3
  have hR : 0 < r := (show 0 < 6 * M by positivity).trans hr
  have hD : 0 < r - 3 * M := sub_pos.mpr h3
  have hFrequency : 0 < 1 - 6 * M / r := sub_pos.mpr ((div_lt_one hR).2 hr)
  obtain ⟨_,hLs,hEs⟩ := (schwarzschild_timelike_circular_conditions hM h2).1 ⟨hStationary,hEnergy⟩
  have hC := schwarzschild_timelike_circular_curvature hM h3 hLs
  have hCurv : 0 < deriv (deriv (schwarzschildEffectivePotential M 1 ℓ)) r / 2 := by
    rw [hC]
    exact div_pos (div_pos (mul_pos (by positivity) (sub_pos.mpr hr)) (by positivity)) (by norm_num)
  have hωφ : 0 < ωφ := div_pos hℓ (sq_pos_of_pos hR)
  have hωr : 0 < ωr := Real.sqrt_pos.mpr hCurv
  have hωRsq : ωr ^ 2 = deriv (deriv (schwarzschildEffectivePotential M 1 ℓ)) r / 2 :=
    Real.sq_sqrt hCurv.le
  have hRatio : ωr / ωφ = Real.sqrt (1 - 6 * M / r) := by
    apply (sq_eq_sq₀ (div_nonneg hωr.le hωφ.le) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt hFrequency.le,div_pow,hωRsq,hC]
    dsimp only [ωφ]
    rw [div_pow,hLs]
    generalize hd : r - 3 * M = d
    have hd0 : d ≠ 0 := hd ▸ hD.ne'
    field_simp [hR.ne',hd0,hM.ne']
  have hClock := schwarzschild_timelike_circular_clock_scale hM he h3 hEs
  have hFactor : factor = Real.sqrt (1 - 3 * M / r) := hClock
  have hClockRad : 0 ≤ 1 - 3 * M / r := sub_nonneg.mpr ((div_le_one hR).2 h3.le)
  have hOmega : factor * ωφ = Real.sqrt (M / r ^ 3) := by
    rw [hFactor]
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hωφ.le) (Real.sqrt_nonneg _)).1
    rw [mul_pow, Real.sq_sqrt hClockRad, Real.sq_sqrt (by positivity : 0 ≤ M / r ^ 3)]
    dsimp only [ωφ]
    rw [div_pow,hLs]
    generalize hd : r - 3 * M = d
    have hd0 : d ≠ 0 := hd ▸ hD.ne'
    field_simp [hR.ne',hd0]
    rw [← hd]
  refine ⟨hωr,hRatio,hOmega,?_⟩
  have hω : ωr = Real.sqrt (1 - 6 * M / r) * ωφ := (div_eq_iff hωφ.ne').1 hRatio
  rw [← hOmega,hω]
  ring

/-- The actual local coordinate-time radius and its second derivative
are obtained by reparametrizing a genuine affine timelike geodesic.
Math Workspace anchor: h-816d7f373ad9519c -/
theorem schwarzschild_timelike_local_time_radial_derivatives {M a b s : ℝ} (hM : 0 < M)
    (X : SchwarzschildEquatorialCurve)
    (hGeo : ∀ u ∈ Icc a b, IsSchwarzschildEquatorialAffineAt M X u)
    (hClock : ∀ u ∈ Icc a b, schwarzschildEquatorialMetric M (X.radius u) (X.tangent u) (X.tangent u) = 1)
    (he : 0 < schwarzschildEquatorialEnergy M X a) (hs : s ∈ Ioo a b) :
    let e := schwarzschildEquatorialEnergy M X a
    let ℓ := schwarzschildEquatorialAngularMomentum X a
    let r := X.radius s
    let v := deriv X.radius s
    ∃ inverse : ℝ → ℝ, inverse (X.time s) = s ∧
      (∀ᶠ t in 𝓝 (X.time s), X.time (inverse t) = t) ∧
      HasDerivAt (X.radius ∘ inverse) (schwarzschildF (2 * M) r / e * v) (X.time s) ∧
      HasDerivAt (deriv (X.radius ∘ inverse))
        (schwarzschildTimelikeCoordinateAcceleration M e ℓ r v) (X.time s) := by
  intro e ℓ r v
  let F := fun u => schwarzschildF (2 * M) (X.radius u)
  let rate := fun u => F u / e * deriv X.radius u
  let V := schwarzschildEffectivePotential M 1 ℓ
  have hMem : s ∈ Icc a b := Ioo_subset_Icc_self hs
  have hEq := schwarzschild_equatorial_radial_equations hM X hGeo hClock
  have hF (u : ℝ) (hu : u ∈ Icc a b) : 0 < F u :=
    schwarzschild_equatorial_F_pos hM (hGeo u hu).exterior
  have hT (u : ℝ) (hu : u ∈ Icc a b) : HasDerivAt X.time (e / F u) u := by
    have h := (hEq u hu).1
    change F u * deriv X.time u = e at h
    have hDerivative : deriv X.time u = e / F u :=
      (eq_div_iff (hF u hu).ne').2 (by rw [mul_comm]; exact h)
    rw [← hDerivative]
    exact (hGeo u hu).time_diff.hasDerivAt
  have hR : 0 < r := (show 0 < 2 * M by positivity).trans (hGeo s hMem).exterior
  have hFD : HasDerivAt F (2 * M / r ^ 2 * v) s :=
    (schwarzschildF_hasDerivAt (2 * M) hR.ne').comp s (hGeo s hMem).radius_diff.hasDerivAt
  have hTimeStrict : HasStrictDerivAt X.time (e / F s) s := by
    refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun u => e / F u) ?_ ?_
    · filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      exact hT u (Ioo_subset_Icc_self hu)
    · exact continuousAt_const.div hFD.continuousAt (hF s hMem).ne'
  have hTD : e / F s ≠ 0 := (div_pos he (hF s hMem)).ne'
  let changeTime := (hTimeStrict.hasStrictFDerivAt_equiv hTD).toOpenPartialHomeomorph X.time
  have hChange : (changeTime : ℝ → ℝ) = X.time :=
    (hTimeStrict.hasStrictFDerivAt_equiv hTD).toOpenPartialHomeomorph_coe
  have hSource : s ∈ changeTime.source :=
    (hTimeStrict.hasStrictFDerivAt_equiv hTD).mem_toOpenPartialHomeomorph_source
  have hTarget : X.time s ∈ changeTime.target := by
    rw [← congrFun hChange s]
    exact changeTime.map_source hSource
  let inverse := changeTime.symm
  have hInv0 : inverse (X.time s) = s := by
    rw [← congrFun hChange s]
    exact changeTime.left_inv hSource
  have hRight : ∀ᶠ t in 𝓝 (X.time s), X.time (inverse t) = t := by
    filter_upwards [changeTime.open_target.mem_nhds hTarget] with t ht
    rw [← hChange]
    exact changeTime.right_inv ht
  have hInvCont : ContinuousAt inverse (X.time s) := changeTime.symm.continuousAt hTarget
  have hInvDomain : ∀ᶠ t in 𝓝 (X.time s), inverse t ∈ Ioo a b := by
    have h : inverse (X.time s) ∈ Ioo a b := by rwa [hInv0]
    exact hInvCont.eventually (isOpen_Ioo.mem_nhds h)
  have hInvDeriv (t : ℝ) (ht : t ∈ changeTime.target) (hu : inverse t ∈ Icc a b) :
      HasDerivAt inverse (F (inverse t) / e) t := by
    have hN : e / F (inverse t) ≠ 0 := (div_pos he (hF _ hu)).ne'
    have hd : HasDerivAt (changeTime : ℝ → ℝ) (e / F (inverse t)) (inverse t) := by
      rw [hChange]
      exact hT _ hu
    simpa only [inv_div] using changeTime.hasDerivAt_symm ht hN hd
  have hRadiusDeriv (t : ℝ) (ht : t ∈ changeTime.target) (hu : inverse t ∈ Icc a b) :
      HasDerivAt (X.radius ∘ inverse) (rate (inverse t)) t := by
    have h := (hGeo _ hu).radius_diff.hasDerivAt.comp t (hInvDeriv t ht hu)
    simpa only [rate,mul_comm (deriv X.radius (inverse t))] using h
  have hDomain0 : inverse (X.time s) ∈ Icc a b := by rwa [hInv0]
  have hVel := hRadiusDeriv (X.time s) hTarget hDomain0
  rw [hInv0] at hVel
  refine ⟨inverse,hInv0,hRight,hVel,?_⟩
  have hActualRate : deriv (X.radius ∘ inverse) =ᶠ[𝓝 (X.time s)] rate ∘ inverse := by
    filter_upwards [changeTime.open_target.mem_nhds hTarget,hInvDomain] with t ht hu
    exact (hRadiusDeriv t ht (Ioo_subset_Icc_self hu)).deriv
  have hA : HasDerivAt (deriv X.radius) (-deriv V r / 2) s := (hEq s hMem).2.2.2
  have hRProper := (hFD.div_const e).mul hA
  have hAt : HasDerivAt rate
      ((2 * M / r ^ 2 * v / e) * v + F s / e * (-deriv V r / 2)) (inverse (X.time s)) := by
    rw [hInv0]
    exact hRProper
  have hInverse := hInvDeriv (X.time s) hTarget hDomain0
  rw [hInv0] at hInverse
  have hActual := (hAt.comp (X.time s) hInverse).congr_of_eventuallyEq hActualRate
  convert hActual using 1
  unfold schwarzschildTimelikeCoordinateAcceleration
  change (F s / e) ^ 2 * (-deriv V r / 2) + F s * (2 * M / r ^ 2) / e ^ 2 * v ^ 2 = _
  ring

/-- The actual velocity-square term has zero first-order contribution at
the circular point, and the radial linearization carries the squared
clock scale.
Math Workspace anchor: h-816d7f373ad9519c -/
theorem schwarzschild_timelike_coordinate_linearization {M r e ℓ : ℝ} (hM : 0 < M)
    (hr : 2 * M < r) (hStat : deriv (schwarzschildEffectivePotential M 1 ℓ) r = 0) :
    HasDerivAt (fun u => schwarzschildTimelikeCoordinateAcceleration M e ℓ u 0)
      (-(schwarzschildF (2 * M) r / e) ^ 2 *
        (deriv (deriv (schwarzschildEffectivePotential M 1 ℓ)) r / 2)) r ∧
    HasDerivAt (schwarzschildTimelikeCoordinateAcceleration M e ℓ r) 0 0 := by
  let V := schwarzschildEffectivePotential M 1 ℓ
  have hR : 0 < r := (show 0 < 2 * M by positivity).trans hr
  have hF := ((schwarzschildF_hasDerivAt (2 * M) hR.ne').div_const e).pow 2
  have hV := ((schwarzschild_timelike_potential_second_hasDerivAt M ℓ hR.ne').differentiableAt.hasDerivAt
    (f := deriv V)).neg.div_const 2
  constructor
  · have hD := hF.mul hV
    have hBase : deriv V r = 0 := hStat
    change HasDerivAt (fun u => (schwarzschildF (2 * M) u / e) ^ 2 * (-deriv V u / 2)) _ r at hD
    have hD' : HasDerivAt (fun u => (schwarzschildF (2 * M) u / e) ^ 2 * (-deriv V u / 2))
        (-(schwarzschildF (2 * M) r / e) ^ 2 * (deriv (deriv V) r / 2)) r := by
      convert hD using 1
      simp only [Pi.neg_apply, Pi.pow_apply, hBase, neg_zero, zero_div, mul_zero, zero_add]; ring
    simpa only [schwarzschildTimelikeCoordinateAcceleration,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,add_zero]
      using hD'
  · have h := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul
      (schwarzschildF (2 * M) r * (2 * M / r ^ 2) / e ^ 2)).const_add
      ((schwarzschildF (2 * M) r / e) ^ 2 * (-deriv V r / 2))
    change HasDerivAt (fun v => (schwarzschildF (2 * M) r / e) ^ 2 * (-deriv V r / 2) +
      schwarzschildF (2 * M) r * (2 * M / r ^ 2) / e ^ 2 * v ^ 2) 0 0
    convert h using 1; norm_num

end

end MathLibrary.MathematicalRelativity
