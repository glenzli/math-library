import MathLibrary.MathematicalRelativity.SchwarzschildNullQuadrature
import MathLibrary.MathematicalRelativity.SchwarzschildCriticalNullTravel

/-! # Actual asymptotic and escaping critical null trajectories -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter Set
open scoped Topology Interval

private theorem critical_deficit_positive {M e ℓ r : ℝ} (hM : 0 < M) (he : 0 < e)
    (hCrit : schwarzschildImpactParameter e ℓ = 3 * Real.sqrt 3 * M) (hr : 3 * M < r) :
    0 < e ^ 2 - schwarzschildEffectivePotential M 0 ℓ r := by
  have hR : 0 < r := (show 0 < 3 * M by positivity).trans hr
  rw [schwarzschild_critical_radial_deficit he hR.ne' hCrit]
  have hGap : 0 < r - 3 * M := sub_pos.mpr hr
  positivity

/-- A critical inward future null trajectory exists for all positive affine
times, remains strictly exterior to the circle and tends to its radius.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_critical_incoming_geodesic {M e ℓ initial : ℝ} (hM : 0 < M)
    (he : 0 < e) (hInitial : 3 * M < initial)
    (hCrit : schwarzschildImpactParameter e ℓ = 3 * Real.sqrt 3 * M) :
    ∃ X : SchwarzschildEquatorialCurve, X.radius 0 = initial ∧
      (∀ s ≥ 0, 3 * M < X.radius s ∧
        IsSchwarzschildEquatorialAffineAt M X s ∧
        schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 0 ∧
        schwarzschildEquatorialEnergy M X s = e ∧ schwarzschildEquatorialAngularMomentum X s = ℓ ∧
        deriv X.radius s < 0) ∧ Tendsto X.radius atTop (𝓝 (3 * M)) := by
  let R := 3 * M
  let radius : ℝ → ℝ := fun q => 1 * q
  let D := Ioi R
  let speed := schwarzschildNullPositiveSpeed M e ℓ ∘ radius
  let clock := schwarzschildNullAffineClock speed initial
  let X := schwarzschildNullQuadratureCurve M e ℓ initial radius speed D
  have hGap (q : ℝ) (hq : q ∈ D) :
      0 < e ^ 2 - schwarzschildEffectivePotential M 0 ℓ (1 * q) := by
    rw [one_mul]
    exact critical_deficit_positive hM he hCrit hq
  have hData := schwarzschild_null_signed_radius_geodesic hM (sign := 1)
    (q₀ := initial) (D := D) (exterior := D) (by norm_num)
    isOpen_Ioi (convex_Ioi _) isOpen_Ioi (convex_Ioi _) Subset.rfl hInitial
    (fun q hq => by rw [one_mul]; exact (show 0 < 3 * M by positivity).trans hq)
    (fun q hq => by rw [one_mul]; exact (show 2 * M < 3 * M by linarith).trans hq) hGap
  have hZero : clock initial = 0 := hData.1
  have hR (q : ℝ) (hq : q ∈ D) : X.radius (clock q) = q :=
    (hData.2.2.2.1 q hq).1.trans (one_mul _)
  have hClockDuration (q : ℝ) (hq : 3 * M < q) (hi : q ≤ initial) :
      clock q = schwarzschildCriticalNullDuration M e initial q := by
    unfold clock schwarzschildNullAffineClock schwarzschildCriticalNullDuration
    rw [← intervalIntegral.integral_symm]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hi] at hr
    have hRext : 3 * M < r := hq.trans_le hr.1
    have hs : 0 ≤ speed r := Real.sqrt_nonneg _
    have hSq : (-speed r) ^ 2 + schwarzschildEffectivePotential M 0 ℓ r = e ^ 2 := by
      change (-(Real.sqrt (e ^ 2 - schwarzschildEffectivePotential M 0 ℓ (1 * r)))) ^ 2 + _ = _
      rw [one_mul,neg_sq,Real.sq_sqrt (critical_deficit_positive hM he hCrit hRext).le,sub_add_cancel]
    simpa only [abs_neg,abs_of_nonneg hs] using
      (schwarzschild_critical_inward_radial_speed hM he hRext hCrit (neg_nonpos.mpr hs) hSq).2
  have hClockLimit : Tendsto clock (𝓝[>] R) atTop := by
    apply (schwarzschild_critical_duration_tendsto hM he hInitial).congr'
    have hRad : ∀ᶠ q in 𝓝[>] R, R < q := self_mem_nhdsWithin
    have hBefore : ∀ᶠ q in 𝓝 R, q < initial := Iio_mem_nhds hInitial
    filter_upwards [hRad,hBefore.filter_mono nhdsWithin_le_nhds] with q hq hi
    exact (hClockDuration q hq hi.le).symm
  have hReach (s : ℝ) (hs : 0 ≤ s) : ∃ q ∈ D, clock q = s := by
    have hNear := tendsto_atTop.1 hClockLimit s
    have hRad : ∀ᶠ q in 𝓝[>] R, R < q := self_mem_nhdsWithin
    have hBefore : ∀ᶠ q in 𝓝 R, q < initial := Iio_mem_nhds hInitial
    obtain ⟨left,hsLeft,hl,hi⟩ := (hNear.and (hRad.and (hBefore.filter_mono nhdsWithin_le_nhds))).exists
    have hSet : Icc left initial ⊆ D := fun _ h => hl.trans_le h.1
    have hsDomain : s ∈ Icc (clock initial) (clock left) := ⟨hZero.symm ▸ hs,hsLeft⟩
    obtain ⟨q,hq,hTime⟩ := intermediate_value_Icc' hi.le (hData.2.2.1.mono hSet) hsDomain
    exact ⟨q,hSet hq,hTime⟩
  refine ⟨X,?_,?_,?_⟩
  · rw [← hZero]
    exact hR initial hInitial
  · intro s hs
    obtain ⟨q,hq,hTime⟩ := hReach s hs
    rw [← hTime]
    obtain ⟨hd,hRest⟩ := hData.2.2.2.2 q hq
    refine ⟨?_,hRest.1,hRest.2.1,hRest.2.2.1,hRest.2.2.2,?_⟩
    · rw [hR q hq]
      exact hq
    · rw [hd.deriv,mul_one]
      exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (hGap q hq))
  · refine tendsto_order.2 ⟨?_,?_⟩
    · intro lower hl
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      obtain ⟨q,hq,hTime⟩ := hReach s hs
      rw [← hTime,hR q hq]
      exact hl.trans hq
    · intro upper hu
      filter_upwards [eventually_ge_atTop (0 : ℝ),eventually_gt_atTop (clock upper)] with s hs ht
      obtain ⟨q,hq,hTime⟩ := hReach s hs
      rw [← hTime,hR q hq]
      by_contra! hBad
      exact ht.not_ge (hTime ▸ (hData.2.1.antitoneOn (show upper ∈ D from hu) hq hBad))

/-- At the same critical energy and angular momentum there are genuine
outbound null geodesics arbitrarily close to the circle in radius and
radial speed which leave a fixed radial neighborhood.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_photon_circle_nonlinear_escape {M e ℓ : ℝ} (hM : 0 < M) (he : 0 < e)
    (hCrit : schwarzschildImpactParameter e ℓ = 3 * Real.sqrt 3 * M) (ε : ℝ) (hε : 0 < ε) :
    ∃ X : SchwarzschildEquatorialCurve, ∃ exit > 0,
      3 * M < X.radius 0 ∧ X.radius 0 < 3 * M + ε ∧
      0 < deriv X.radius 0 ∧ deriv X.radius 0 < ε ∧ X.radius exit = 4 * M ∧
      ∀ s ∈ Icc 0 exit,
        IsSchwarzschildEquatorialAffineAt M X s ∧
        schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 0 ∧
        schwarzschildEquatorialEnergy M X s = e ∧ schwarzschildEquatorialAngularMomentum X s = ℓ ∧
        0 < deriv X.radius s := by
  let R := 3 * M
  let V := schwarzschildEffectivePotential M 0 ℓ
  let positiveSpeed := schwarzschildNullPositiveSpeed M e ℓ
  have hR₀ : 0 < R := by positivity
  have hp : e ^ 2 = V R := (schwarzschild_photon_threshold_iff hM he).2.2.1 hCrit
  have hSpeedZero : positiveSpeed R = 0 := by
    change Real.sqrt (e ^ 2 - V R) = 0
    rw [hp,sub_self,Real.sqrt_zero]
  have hSpeedCont : ContinuousAt positiveSpeed R :=
    Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.sub (schwarzschild_null_potential_hasDerivAt M ℓ hR₀.ne').continuousAt)
  have hNear : ∀ᶠ r in 𝓝 R, positiveSpeed r < ε :=
    hSpeedCont.eventually (Iio_mem_nhds (by rw [hSpeedZero]; exact hε))
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let d := min δ (min ε M) / 2
  have hd : 0 < d := half_pos (lt_min hδ (lt_min hε hM))
  have hdδ : d < δ := (half_lt_self (lt_min hδ (lt_min hε hM))).trans_le (min_le_left _ _)
  have hdM : d < M := (half_lt_self (lt_min hδ (lt_min hε hM))).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  have hdε : d < ε := (half_lt_self (lt_min hδ (lt_min hε hM))).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hSmall : positiveSpeed (R + d) < ε := hBall (by
    rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos hd]
    exact hdδ)
  let initial := -(R + d)
  let last := -(4 * M)
  let D := Iio (-R)
  let radius : ℝ → ℝ := fun q => (-1) * q
  let speed := positiveSpeed ∘ radius
  let clock := schwarzschildNullAffineClock speed initial
  let X := schwarzschildNullQuadratureCurve M e ℓ initial radius speed D
  let exit := clock last
  have ha : initial ∈ D := by change -(R + d) < -R; linarith
  have hb : last ∈ D := by
    change -(4 * M) < -(3 * M)
    linarith
  have hEarlier : last < initial := by
    change -(4 * M) < -(3 * M + d)
    linarith
  have hRpos (q : ℝ) (hq : q ∈ D) : R < (-1 : ℝ) * q := by
    change q < -R at hq
    linarith
  have hGap (q : ℝ) (hq : q ∈ D) :
      0 < e ^ 2 - schwarzschildEffectivePotential M 0 ℓ ((-1) * q) :=
    critical_deficit_positive hM he hCrit (hRpos q hq)
  have hData := schwarzschild_null_signed_radius_geodesic hM (sign := -1)
    (q₀ := initial) (D := D) (exterior := D) (by norm_num)
    isOpen_Iio (convex_Iio _) isOpen_Iio (convex_Iio _) Subset.rfl ha
    (fun q hq => hR₀.trans (hRpos q hq))
    (fun q hq => (show 2 * M < R by dsimp [R]; linarith).trans (hRpos q hq)) hGap
  have hz : clock initial = 0 := hData.1
  have hExit : 0 < exit := by
    rw [← hz]
    exact hData.2.1 hb ha hEarlier
  have hStartRadius : X.radius 0 = R + d := by
    rw [← hz]
    have h : X.radius (clock initial) = (-1) * initial := (hData.2.2.2.1 initial ha).1
    rw [h]
    dsimp only [initial]
    ring
  have hEndRadius : X.radius exit = 4 * M := by
    have h : X.radius exit = (-1) * last := (hData.2.2.2.1 last hb).1
    rw [h]
    dsimp only [last]
    ring
  have hSpeed (q : ℝ) (hq : q ∈ D) : deriv X.radius (clock q) = speed q := by
    have h : HasDerivAt X.radius (-(speed q) * (-1)) (clock q) := (hData.2.2.2.2 q hq).1
    rw [h.deriv]
    ring
  have hStartSpeed : deriv X.radius 0 = positiveSpeed (R + d) := by
    rw [← hz,hSpeed initial ha]
    dsimp only [speed,Function.comp_apply,radius,initial]
    congr 1
    ring
  have hSign (q : ℝ) (hq : q ∈ D) : 0 < speed q := Real.sqrt_pos.mpr (hGap q hq)
  refine ⟨X,exit,hExit,?_,?_,?_,?_,hEndRadius,?_⟩
  · rw [hStartRadius]; linarith
  · rw [hStartRadius]; linarith
  · rw [← hz,hSpeed initial ha,hz]
    exact hSign initial ha
  · rw [hStartSpeed]
    exact hSmall
  · intro s hs
    have hs' : s ∈ Icc (clock initial) (clock last) := by rw [hz]; exact hs
    have hSubset : Icc last initial ⊆ D := fun _ hq => hq.2.trans_lt ha
    obtain ⟨q,hq,hTime⟩ := intermediate_value_Icc' hEarlier.le (hData.2.2.1.mono hSubset) hs'
    rw [← hTime]
    have h := (hData.2.2.2.2 q (hSubset hq)).2
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
    rw [hSpeed q (hSubset hq)]
    exact hSign q (hSubset hq)

end

end MathLibrary.MathematicalRelativity
