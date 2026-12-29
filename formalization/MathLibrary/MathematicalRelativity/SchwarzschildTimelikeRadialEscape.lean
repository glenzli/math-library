import MathLibrary.MathematicalRelativity.SchwarzschildNullQuadrature
import MathLibrary.MathematicalRelativity.SchwarzschildTimelikeCircularData

/-! # Timelike radial escape in the exterior chart -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Interval

private theorem hasDerivAt_integral_on_open_interval {f : ℝ → ℝ} {D : Set ℝ}
    (hD : IsOpen D) (hInterval : OrdConnected D) (hMeas : Measurable f)
    (hCont : ContinuousOn f D) {q₀ q : ℝ} (h₀ : q₀ ∈ D) (hq : q ∈ D) :
    HasDerivAt (fun x => ∫ u in q₀..x, f u) (f q) q := by
  have hInt : IntervalIntegrable f volume q₀ q :=
    (hCont.mono (hInterval.uIcc_subset h₀ hq)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hInt
    hMeas.aestronglyMeasurable.stronglyMeasurableAtFilter
    ((hCont q hq).continuousAt (hD.mem_nhds hq))

private theorem equatorial_metric_of_radial_energy {M κ e ℓ r v : ℝ}
    (hr : r ≠ 0) (hF : schwarzschildF (2 * M) r ≠ 0)
    (hEnergy : v ^ 2 + schwarzschildEffectivePotential M κ ℓ r = e ^ 2) :
    let u := (e / schwarzschildF (2 * M) r,v,ℓ / r ^ 2)
    schwarzschildEquatorialMetric M r u u = κ := by
  let F := schwarzschildF (2 * M) r
  change F ≠ 0 at hF
  dsimp only
  simp [schwarzschildEquatorialMetric, schwarzschildExteriorPairing]
  change F * (e / F) * (e / F) - v * v / F - r ^ 2 * (ℓ / r ^ 2 * (ℓ / r ^ 2)) = κ
  calc
    _ = (e ^ 2 - (v ^ 2 + schwarzschildEffectivePotential M κ ℓ r)) / F + κ := by
      unfold schwarzschildEffectivePotential
      change _ = (e ^ 2 - (v ^ 2 + F * (κ + ℓ ^ 2 / r ^ 2))) / F + κ
      field_simp [hF,hr]
      ring
    _ = _ := by rw [hEnergy, sub_self, zero_div,zero_add]

/-- The actual quadrature curve obeys the equatorial variational equation.
The radial data enter through their genuine first and second derivatives,
while the time and angular momenta are built by integration.
Math Workspace anchor: h-7c7653851280a155 -/
theorem schwarzschild_equatorial_quadrature_geodesic {M κ e ℓ q₀ : ℝ} (hM : 0 < M)
    {D exterior : Set ℝ} (hD : IsOpen D) (hConvex : Convex ℝ D)
    (hExterior : IsOpen exterior) (hConvexExterior : Convex ℝ exterior)
    (hSubset : exterior ⊆ D) (h₀ : q₀ ∈ exterior)
    {radius speed : ℝ → ℝ} (hRadiusMeas : Measurable radius) (hSpeedMeas : Measurable speed)
    (hSpeedCont : ContinuousOn speed D) (hSpeed : ∀ q ∈ D, 0 < speed q)
    (hOutside : ∀ q ∈ exterior, 2 * M < radius q)
    (hRadius : ∀ q ∈ exterior, DifferentiableAt ℝ radius q)
    (hEnergy : ∀ q ∈ exterior, ((-speed q) * deriv radius q) ^ 2 +
      schwarzschildEffectivePotential M κ ℓ (radius q) = e ^ 2)
    (hAcceleration : ∀ q ∈ exterior, HasDerivAt (fun u => (-speed u) * deriv radius u)
      (deriv (schwarzschildEffectivePotential M κ ℓ) (radius q) / (2 * speed q)) q) :
    let clock := schwarzschildNullAffineClock speed q₀
    let X := schwarzschildNullQuadratureCurve M e ℓ q₀ radius speed D
    ∀ q ∈ exterior, X.radius (clock q) = radius q ∧
      HasDerivAt X.radius ((-speed q) * deriv radius q) (clock q) ∧
      IsSchwarzschildEquatorialAffineAt M X (clock q) ∧
      schwarzschildEquatorialMetric M (X.radius (clock q)) (X.tangent (clock q)) (X.tangent (clock q)) = κ ∧
      schwarzschildEquatorialEnergy M X (clock q) = e ∧
      schwarzschildEquatorialAngularMomentum X (clock q) = ℓ := by
  intro clock X
  let param := Function.invFunOn clock D
  let F := fun q => schwarzschildF (2 * M) (radius q)
  let W := fun q => (-speed q) * deriv radius q
  let integrandT := fun q => (e / F q) / speed q
  let integrandA := fun q => (ℓ / (radius q) ^ 2) / speed q
  let tPrimitive := fun q => -(∫ u in q₀..q, integrandT u)
  let aPrimitive := fun q => -(∫ u in q₀..q, integrandA u)
  have hClock := schwarzschild_null_affine_clock_inverse hD hConvex (hSubset h₀)
    hSpeedMeas hSpeedCont hSpeed
  have hImage : IsOpen (clock '' exterior) :=
    (schwarzschild_null_affine_clock_inverse hExterior hConvexExterior h₀ hSpeedMeas
      (hSpeedCont.mono hSubset) (fun q hq => hSpeed q (hSubset hq))).2.1
  have hRadCont : ContinuousOn radius exterior := fun q hq =>
    (hRadius q hq).continuousAt.continuousWithinAt
  have hFMeas : Measurable F :=
    measurable_const.sub (measurable_const.div hRadiusMeas)
  have hFCont : ContinuousOn F exterior :=
    continuousOn_const.sub (continuousOn_const.div hRadCont
      (fun q hq => ((show 0 < 2 * M by positivity).trans (hOutside q hq)).ne'))
  have hFpos (q : ℝ) (hq : q ∈ exterior) : 0 < F q :=
    schwarzschild_equatorial_F_pos hM (hOutside q hq)
  have hM1 : Measurable integrandT := (measurable_const.div hFMeas).div hSpeedMeas
  have hM2 : Measurable integrandA :=
    (measurable_const.div (hRadiusMeas.pow_const 2)).div hSpeedMeas
  have hC1 : ContinuousOn integrandT exterior :=
    (continuousOn_const.div hFCont (fun q hq => (hFpos q hq).ne')).div
      (hSpeedCont.mono hSubset) (fun q hq => (hSpeed q (hSubset hq)).ne')
  have hC2 : ContinuousOn integrandA exterior :=
    (continuousOn_const.div (hRadCont.pow 2) (fun q hq =>
      pow_ne_zero 2 ((show 0 < 2 * M by positivity).trans (hOutside q hq)).ne')).div
      (hSpeedCont.mono hSubset) (fun q hq => (hSpeed q (hSubset hq)).ne')
  have hApply (q : ℝ) (hq : q ∈ exterior) :
      X.radius (clock q) = radius q ∧ HasDerivAt X.radius (W q) (clock q) ∧
        HasDerivAt X.time (e / F q) (clock q) ∧
        HasDerivAt X.azimuth (ℓ / (radius q) ^ 2) (clock q) := by
    have hQ := hClock.2.2.2 q (hSubset hq)
    have hDeriv (f : ℝ → ℝ) (df : ℝ) (hd : HasDerivAt f df q) :
        HasDerivAt (f ∘ param) (df * (-speed q)) (clock q) := by
      rw [← hQ.1] at hd
      exact hd.comp (clock q) hQ.2
    have hRT := hDeriv radius (deriv radius q) (hRadius q hq).hasDerivAt
    have hTP : HasDerivAt tPrimitive (-integrandT q) q :=
      (hasDerivAt_integral_on_open_interval hExterior hConvexExterior.ordConnected hM1 hC1 h₀ hq).neg
    have hAP : HasDerivAt aPrimitive (-integrandA q) q :=
      (hasDerivAt_integral_on_open_interval hExterior hConvexExterior.ordConnected hM2 hC2 h₀ hq).neg
    refine ⟨congrArg radius hQ.1,?_,?_,?_⟩
    · simpa only [W,mul_comm (deriv radius q)] using hRT
    · have ht := hDeriv tPrimitive (-integrandT q) hTP
      change HasDerivAt X.time ((-(e / F q / speed q)) * (-speed q)) (clock q) at ht
      rw [neg_mul_neg,div_mul_cancel₀ _ (hSpeed q (hSubset hq)).ne'] at ht
      exact ht
    · have ha := hDeriv aPrimitive (-integrandA q) hAP
      change HasDerivAt X.azimuth ((-(ℓ / (radius q) ^ 2 / speed q)) * (-speed q)) (clock q) at ha
      rw [neg_mul_neg,div_mul_cancel₀ _ (hSpeed q (hSubset hq)).ne'] at ha
      exact ha
  have hMomentum (q : ℝ) (hq : q ∈ exterior) :
      schwarzschildEquatorialEnergy M X (clock q) = e ∧
        schwarzschildEquatorialAngularMomentum X (clock q) = ℓ := by
    obtain ⟨hr,_,hT,hA⟩ := hApply q hq
    have hr₀ : radius q ≠ 0 := ((show 0 < 2 * M by positivity).trans (hOutside q hq)).ne'
    constructor
    · unfold schwarzschildEquatorialEnergy
      rw [hr,hT.deriv]
      change F q * (e / F q) = e
      have := (hFpos q hq).ne'
      field_simp
    · unfold schwarzschildEquatorialAngularMomentum
      rw [hr,hA.deriv]
      field_simp
  intro q hq
  obtain ⟨hr,hRd,hTd,hAz⟩ := hApply q hq
  have hQ := hClock.2.2.2 q (hSubset hq)
  have hEv : ∀ᶠ t in 𝓝 (clock q), t ∈ clock '' exterior :=
    hImage.mem_nhds (mem_image_of_mem clock hq)
  have hEnergyRate : HasDerivAt (schwarzschildEquatorialEnergy M X) 0 (clock q) := by
    apply (hasDerivAt_const (clock q) e).congr_of_eventuallyEq
    filter_upwards [hEv] with t ⟨u,hu,hSame⟩
    rw [← hSame]
    exact (hMomentum u hu).1
  have hAngularRate : HasDerivAt (schwarzschildEquatorialAngularMomentum X) 0 (clock q) := by
    apply (hasDerivAt_const (clock q) ℓ).congr_of_eventuallyEq
    filter_upwards [hEv] with t ⟨u,hu,hSame⟩
    rw [← hSame]
    exact (hMomentum u hu).2
  have hRateEq : deriv X.radius =ᶠ[𝓝 (clock q)] W ∘ param := by
    filter_upwards [hEv] with t ⟨u,hu,hSame⟩
    rw [← hSame]
    rw [Function.comp_apply,show param (clock u) = u from (hClock.2.2.2 u (hSubset hu)).1]
    exact (hApply u hu).2.1.deriv
  have hAccel := hAcceleration q hq
  have hAtParam : HasDerivAt W (deriv (schwarzschildEffectivePotential M κ ℓ) (radius q) / (2 * speed q))
      (param (clock q)) := by
    rw [show param (clock q) = q from hQ.1]
    exact hAccel
  have hSecond := (hAtParam.comp (clock q) hQ.2).congr_of_eventuallyEq hRateEq
  have hV : HasDerivAt (deriv X.radius)
      (-deriv (schwarzschildEffectivePotential M κ ℓ) (radius q) / 2) (clock q) := by
    convert hSecond using 1
    have hSP := (hSpeed q (hSubset hq)).ne'
    field_simp
  have hex : 2 * M < X.radius (clock q) := hr ▸ hOutside q hq
  have hNorm :
      schwarzschildEquatorialMetric M (X.radius (clock q)) (X.tangent (clock q)) (X.tangent (clock q)) = κ := by
    unfold SchwarzschildEquatorialCurve.tangent
    rw [hr,hRd.deriv,hTd.deriv,hAz.deriv]
    exact equatorial_metric_of_radial_energy ((show 0 < 2 * M by positivity).trans (hOutside q hq)).ne'
      (hFpos q hq).ne' (hEnergy q hq)
  have hRad := (schwarzschild_equatorial_radial_motion hM X hex hRd.differentiableAt hNorm).2.2
    (by simpa only [(hMomentum q hq).2,hr] using hV)
  have hEL := (schwarzschild_equatorial_euler_lagrange_iff hM X hex).2 ⟨hEnergyRate,hAngularRate,hRad⟩
  exact ⟨hr,hRd,⟨hex,hTd.differentiableAt,hRd.differentiableAt,hAz.differentiableAt,
    hV.differentiableAt,hEL⟩,hNorm,hMomentum q hq⟩


/-- The positive radial speed determined by the conserved energy and the
effective potential. It is used only on regions of strictly positive deficit.
Math Workspace anchor: h-7c7653851280a155 -/
def schwarzschildEquatorialPositiveSpeed (M κ e ℓ r : ℝ) : ℝ :=
  Real.sqrt (e ^ 2 - schwarzschildEffectivePotential M κ ℓ r)

private theorem equatorial_potential_measurable (M κ ℓ : ℝ) :
    Measurable (schwarzschildEffectivePotential M κ ℓ) := by
  exact (measurable_const.sub (measurable_const.div measurable_id)).mul
    (measurable_const.add (measurable_const.div (measurable_id.pow_const 2)))

/-- In the absence of a turning point, affine integration of the positive
radial speed constructs the incoming or outgoing actual equatorial geodesic.
The sign change uses the coordinate parameter, with future energy fixed.
Math Workspace anchor: h-7c7653851280a155 -/
theorem schwarzschild_equatorial_signed_radius_geodesic {M κ e ℓ q₀ sign : ℝ} (hM : 0 < M)
    (hSign : sign ^ 2 = 1)
    {D exterior : Set ℝ} (hD : IsOpen D) (hConvex : Convex ℝ D)
    (hExterior : IsOpen exterior) (hConvexExterior : Convex ℝ exterior)
    (hSubset : exterior ⊆ D) (h₀ : q₀ ∈ exterior)
    (hRadiusPos : ∀ q ∈ D, 0 < sign * q)
    (hOutside : ∀ q ∈ exterior, 2 * M < sign * q)
    (hAllowed : ∀ q ∈ D, 0 < e ^ 2 - schwarzschildEffectivePotential M κ ℓ (sign * q)) :
    let radius := fun q => sign * q
    let speed := schwarzschildEquatorialPositiveSpeed M κ e ℓ ∘ radius
    let clock := schwarzschildNullAffineClock speed q₀
    let X := schwarzschildNullQuadratureCurve M e ℓ q₀ radius speed D
    clock q₀ = 0 ∧ StrictAntiOn clock D ∧ ContinuousOn clock D ∧
      (∀ q ∈ D, X.radius (clock q) = sign * q ∧ ContinuousAt X.radius (clock q)) ∧
      ∀ q ∈ exterior, HasDerivAt X.radius (-(speed q) * sign) (clock q) ∧
        IsSchwarzschildEquatorialAffineAt M X (clock q) ∧
        schwarzschildEquatorialMetric M (X.radius (clock q)) (X.tangent (clock q)) (X.tangent (clock q)) = κ ∧
        schwarzschildEquatorialEnergy M X (clock q) = e ∧
        schwarzschildEquatorialAngularMomentum X (clock q) = ℓ := by
  intro radius speed clock X
  let V := schwarzschildEffectivePotential M κ ℓ
  have hR (q : ℝ) : HasDerivAt radius sign q := by
    simpa only [radius,id_eq,mul_one] using ((hasDerivAt_id q).const_mul sign)
  have hVR (q : ℝ) (hq : q ∈ D) :
      HasDerivAt (V ∘ radius) (deriv V (radius q) * sign) q := by
    have hV := schwarzschild_effective_potential_hasDerivAt M κ ℓ (hRadiusPos q hq).ne'
    rw [← hV.deriv] at hV
    exact hV.comp q (hR q)
  have hGap (q : ℝ) (hq : q ∈ D) :
      HasDerivAt (fun u => e ^ 2 - V (radius u)) (-(deriv V (radius q) * sign)) q := by
    simpa only [Function.comp_apply] using (hVR q hq).const_sub (e ^ 2)
  have hMeasR : Measurable radius := measurable_const.mul measurable_id
  have hMeasG : Measurable speed :=
    Real.continuous_sqrt.measurable.comp
      (measurable_const.sub ((equatorial_potential_measurable M κ ℓ).comp hMeasR))
  have hCont : ContinuousOn speed D := fun q hq =>
    (Real.continuous_sqrt.continuousAt.comp (hGap q hq).continuousAt).continuousWithinAt
  have hPos (q : ℝ) (hq : q ∈ D) : 0 < speed q := Real.sqrt_pos.mpr (hAllowed q hq)
  have hFirst (q : ℝ) (hq : q ∈ exterior) :
      ((-speed q) * deriv radius q) ^ 2 + V (radius q) = e ^ 2 := by
    rw [(hR q).deriv,mul_pow,neg_sq,hSign,mul_one]
    change (Real.sqrt (e ^ 2 - V (radius q))) ^ 2 + V (radius q) = e ^ 2
    rw [Real.sq_sqrt (hAllowed q (hSubset hq)).le, sub_add_cancel]
  have hSecond (q : ℝ) (hq : q ∈ exterior) :
      HasDerivAt (fun u => (-speed u) * deriv radius u)
        (deriv V (radius q) / (2 * speed q)) q := by
    have hS := (Real.hasDerivAt_sqrt (hAllowed q (hSubset hq)).ne').comp q (hGap q (hSubset hq))
    have hVel := hS.neg.mul_const sign
    have hDeriv : deriv radius = fun _ => sign := funext fun u => (hR u).deriv
    rw [hDeriv]
    convert hVel using 1
    change deriv V (radius q) / (2 * speed q) =
      -((1 / (2 * speed q)) * (-(deriv V (radius q) * sign))) * sign
    calc
      _ = (1 / (2 * speed q)) * deriv V (radius q) * sign ^ 2 := by
        rw [hSign,mul_one,div_eq_mul_inv,mul_comm]
        ring
      _ = _ := by ring
  have hData := schwarzschild_equatorial_quadrature_geodesic hM hD hConvex hExterior hConvexExterior
    hSubset h₀ hMeasR hMeasG hCont hPos hOutside (fun q _ => (hR q).differentiableAt) hFirst hSecond
  have hClock := schwarzschild_null_affine_clock_inverse hD hConvex (hSubset h₀) hMeasG hCont hPos
  have hClockC : ContinuousOn clock D := by
    intro q hq
    exact ((hasDerivAt_integral_on_open_interval hD hConvex.ordConnected hMeasG.inv
      (hCont.inv₀ (fun u hu => (hPos u hu).ne')) (hSubset h₀) hq).neg).continuousAt.continuousWithinAt
  refine ⟨hClock.1,hClock.2.2.1,hClockC,?_,?_⟩
  · intro q hq
    let param := Function.invFunOn clock D
    have hParam := hClock.2.2.2 q hq
    exact ⟨congrArg radius hParam.1,(hR (param (clock q))).continuousAt.comp hParam.2.continuousAt⟩
  · intro q hq
    have h := hData q hq
    rw [(hR q).deriv] at h
    exact h.2


/-- A peak timelike circle has genuine outward perturbations of the same
conserved energy and angular momentum which leave a fixed radial
neighborhood, with arbitrarily small initial radial phase displacement.
Math Workspace anchor: h-7c7653851280a155 -/
theorem schwarzschild_timelike_peak_nonlinear_escape {M e ℓ r₀ : ℝ} (hM : 0 < M)
    (hR : 3 * M < r₀) (hSix : r₀ < 6 * M)
    (hStat : deriv (schwarzschildEffectivePotential M 1 ℓ) r₀ = 0)
    (hEnergy : schwarzschildEffectivePotential M 1 ℓ r₀ = e ^ 2) :
    ∃ fixed > 0, ∀ ε > 0, ∃ X : SchwarzschildEquatorialCurve, ∃ exit > 0,
      r₀ < X.radius 0 ∧ X.radius 0 < r₀ + ε ∧
      0 < deriv X.radius 0 ∧ deriv X.radius 0 < ε ∧ X.radius exit = r₀ + fixed ∧
      ∀ s ∈ Icc 0 exit,
        IsSchwarzschildEquatorialAffineAt M X s ∧
        schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 1 ∧
        schwarzschildEquatorialEnergy M X s = e ∧ schwarzschildEquatorialAngularMomentum X s = ℓ ∧
        0 < deriv X.radius s := by
  let V := schwarzschildEffectivePotential M 1 ℓ
  let positiveSpeed := schwarzschildEquatorialPositiveSpeed M 1 e ℓ
  have hEx : 2 * M < r₀ := (show 2 * M < 3 * M by linarith).trans hR
  have hR₀ : 0 < r₀ := (show 0 < 2 * M by positivity).trans hEx
  have hL := ((schwarzschild_timelike_circular_conditions hM hEx).1 ⟨hStat,hEnergy⟩).2.1
  obtain ⟨width,hWidth,_,hMax⟩ := (schwarzschild_timelike_circular_extrema hM hR hL hStat).2 hSix
  let fixed := width / 2
  have hFixed : 0 < fixed := half_pos hWidth
  refine ⟨fixed,hFixed,?_⟩
  intro ε hε
  have hSpeedZero : positiveSpeed r₀ = 0 := by
    change Real.sqrt (e ^ 2 - V r₀) = 0
    rw [show V r₀ = e ^ 2 from hEnergy,sub_self,Real.sqrt_zero]
  have hSpeedCont : ContinuousAt positiveSpeed r₀ :=
    Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.sub (schwarzschild_timelike_potential_hasDerivAt M ℓ hR₀.ne').continuousAt)
  have hNear : ∀ᶠ r in 𝓝 r₀, positiveSpeed r < ε :=
    hSpeedCont.eventually (Iio_mem_nhds (by rw [hSpeedZero]; exact hε))
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let d := min δ (min ε fixed) / 2
  have hd : 0 < d := half_pos (lt_min hδ (lt_min hε hFixed))
  have hdδ : d < δ := (half_lt_self (lt_min hδ (lt_min hε hFixed))).trans_le (min_le_left _ _)
  have hdFixed : d < fixed := (half_lt_self (lt_min hδ (lt_min hε hFixed))).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  have hdε : d < ε := (half_lt_self (lt_min hδ (lt_min hε hFixed))).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hSmall : positiveSpeed (r₀ + d) < ε := hBall (by
    rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos hd]
    exact hdδ)
  let initial := -(r₀ + d)
  let last := -(r₀ + fixed)
  let D := Ioo (-(r₀ + width)) (-r₀)
  let radius : ℝ → ℝ := fun q => (-1) * q
  let speed := positiveSpeed ∘ radius
  let clock := schwarzschildNullAffineClock speed initial
  let X := schwarzschildNullQuadratureCurve M e ℓ initial radius speed D
  let exit := clock last
  have hFixedWidth : fixed < width := half_lt_self hWidth
  have ha : initial ∈ D := by
    change -(r₀ + width) < -(r₀ + d) ∧ -(r₀ + d) < -r₀
    constructor <;> linarith [hdFixed,hFixedWidth]
  have hb : last ∈ D := by
    change -(r₀ + width) < -(r₀ + fixed) ∧ -(r₀ + fixed) < -r₀
    constructor <;> linarith
  have hEarlier : last < initial := by
    change -(r₀ + fixed) < -(r₀ + d)
    linarith
  have hRpos (q : ℝ) (hq : q ∈ D) : r₀ < (-1 : ℝ) * q := by
    change -(r₀ + width) < q ∧ q < -r₀ at hq
    linarith [hq.2]
  have hGap (q : ℝ) (hq : q ∈ D) :
      0 < e ^ 2 - schwarzschildEffectivePotential M 1 ℓ ((-1) * q) := by
    rw [← hEnergy]
    apply sub_pos.mpr (hMax ((-1 : ℝ) * q) _ (hRpos q hq).ne')
    change -(r₀ + width) < q ∧ q < -r₀ at hq
    constructor <;> linarith [hq.1,hq.2]
  have hData := schwarzschild_equatorial_signed_radius_geodesic hM (κ := 1) (sign := -1)
    (q₀ := initial) (D := D) (exterior := D) (by norm_num)
    isOpen_Ioo (convex_Ioo _ _) isOpen_Ioo (convex_Ioo _ _) Subset.rfl ha
    (fun q hq => hR₀.trans (hRpos q hq))
    (fun q hq => hEx.trans (hRpos q hq)) hGap
  have hz : clock initial = 0 := hData.1
  have hExit : 0 < exit := by
    rw [← hz]
    exact hData.2.1 hb ha hEarlier
  have hStartRadius : X.radius 0 = r₀ + d := by
    rw [← hz]
    have h : X.radius (clock initial) = (-1) * initial := (hData.2.2.2.1 initial ha).1
    rw [h]
    dsimp only [initial]
    ring
  have hEndRadius : X.radius exit = r₀ + fixed := by
    have h : X.radius exit = (-1) * last := (hData.2.2.2.1 last hb).1
    rw [h]
    dsimp only [last]
    ring
  have hSpeed (q : ℝ) (hq : q ∈ D) : deriv X.radius (clock q) = speed q := by
    have h : HasDerivAt X.radius (-(speed q) * (-1)) (clock q) := (hData.2.2.2.2 q hq).1
    rw [h.deriv]
    ring
  have hStartSpeed : deriv X.radius 0 = positiveSpeed (r₀ + d) := by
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
    have hSubset : Icc last initial ⊆ D := fun _ hq => ⟨hb.1.trans_le hq.1,hq.2.trans_lt ha.2⟩
    obtain ⟨q,hq,hTime⟩ := intermediate_value_Icc' hEarlier.le (hData.2.2.1.mono hSubset) hs'
    rw [← hTime]
    have h := (hData.2.2.2.2 q (hSubset hq)).2
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
    rw [hSpeed q (hSubset hq)]
    exact hSign q (hSubset hq)

private def timelikeReleaseFactor (M e ℓ release r : ℝ) : ℝ :=
  ((1 - e ^ 2) * (r ^ 2 + release * r + release ^ 2) -
    2 * M * (r + release) + ℓ ^ 2) / r ^ 3

private theorem timelike_release_energy_factor {M e ℓ release r : ℝ}
    (hRel : release ≠ 0) (hr : r ≠ 0)
    (hRoot : schwarzschildEffectivePotential M 1 ℓ release = e ^ 2) :
    e ^ 2 - schwarzschildEffectivePotential M 1 ℓ r =
      (release - r) * timelikeReleaseFactor M e ℓ release r := by
  have hEq : e ^ 2 * release ^ 3 = (release - 2 * M) * (release ^ 2 + ℓ ^ 2) := by
    calc
      _ = schwarzschildEffectivePotential M 1 ℓ release * release ^ 3 := by rw [hRoot]
      _ = _ := by
        unfold schwarzschildEffectivePotential schwarzschildF
        field_simp
  unfold schwarzschildEffectivePotential schwarzschildF timelikeReleaseFactor
  field_simp
  linear_combination hEq

private theorem timelike_release_factor_diff {M e ℓ release r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (timelikeReleaseFactor M e ℓ release) r := by
  have hDen : r ^ 3 ≠ 0 := pow_ne_zero 3 hr
  unfold timelikeReleaseFactor
  fun_prop (disch := assumption)

private theorem timelike_release_factor_at_root {M e ℓ release : ℝ} (hRel : release ≠ 0)
    (hRoot : schwarzschildEffectivePotential M 1 ℓ release = e ^ 2) :
    timelikeReleaseFactor M e ℓ release release =
      deriv (schwarzschildEffectivePotential M 1 ℓ) release := by
  let V := schwarzschildEffectivePotential M 1 ℓ
  let H := timelikeReleaseFactor M e ℓ release
  have hH : DifferentiableAt ℝ H release := timelike_release_factor_diff hRel
  have hRight : HasDerivAt (fun r => (release - r) * H r) (-H release) release := by
    simpa only [id_eq,sub_self,zero_mul,add_zero,neg_one_mul] using
      (((hasDerivAt_id release).const_sub release).mul hH.hasDerivAt)
  have hV : DifferentiableAt ℝ V release :=
    (schwarzschild_timelike_potential_hasDerivAt M ℓ hRel).differentiableAt
  have hLeft : HasDerivAt (fun r => e ^ 2 - V r) (-deriv V release) release :=
    hV.hasDerivAt.const_sub (e ^ 2)
  have hAlmost : (fun r => e ^ 2 - V r) =ᶠ[𝓝 release] (fun r => (release - r) * H r) := by
    filter_upwards [continuousAt_id.eventually_ne hRel] with r hr
    exact timelike_release_energy_factor hRel hr hRoot
  exact neg_inj.mp ((hRight.congr_of_eventuallyEq hAlmost).unique hLeft)

private theorem timelike_marginal_strict_slope {M ℓ : ℝ} (hM : 0 < M)
    (hMoment : ℓ ^ 2 = 12 * M ^ 2) :
    StrictMonoOn (schwarzschildEffectivePotential M 1 ℓ) (Ioo (2 * M) (6 * M)) := by
  have hPositive (r : ℝ) (hr : r ∈ Ioo (2 * M) (6 * M)) : 0 < r :=
    (show 0 < 2 * M by positivity).trans hr.1
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun r hr => (schwarzschild_timelike_potential_hasDerivAt M ℓ
      (hPositive r hr).ne').continuousAt.continuousWithinAt)
  intro r hr
  rw [interior_Ioo] at hr
  rw [schwarzschild_timelike_marginal_derivative (hPositive r hr).ne' hMoment]
  exact div_pos (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hr.2.ne)))
    (pow_pos (hPositive r hr) 4)

private theorem timelike_marginal_release_factor_positive {M e ℓ release r : ℝ}
    (hM : 0 < M) (hMoment : ℓ ^ 2 = 12 * M ^ 2) (hRel : release ∈ Ioo (2 * M) (6 * M))
    (hr : 2 * M < r) (hOrder : r ≤ release)
    (hRoot : schwarzschildEffectivePotential M 1 ℓ release = e ^ 2) :
    0 < timelikeReleaseFactor M e ℓ release r := by
  have hR : 0 < r := (show 0 < 2 * M by positivity).trans hr
  have hP : 0 < release := hR.trans_le hOrder
  rcases hOrder.lt_or_eq with h | rfl
  · have hDif := timelike_release_energy_factor hP.ne' hR.ne' hRoot
    have hp : 0 < e ^ 2 - schwarzschildEffectivePotential M 1 ℓ r := by
      rw [← hRoot]
      exact sub_pos.mpr (timelike_marginal_strict_slope hM hMoment ⟨hr,h.trans hRel.2⟩ hRel h)
    rw [hDif] at hp
    exact pos_of_mul_pos_right hp (sub_nonneg.mpr h.le)
  · rw [timelike_release_factor_at_root hP.ne' hRoot,
      schwarzschild_timelike_marginal_derivative hP.ne' hMoment]
    exact div_pos (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hRel.2.ne)))
      (pow_pos hP 4)

/-- With the marginal angular momentum, an arbitrarily close release
from rest on the inside has inward acceleration and leaves the fixed
neighborhood in a genuine proper-time geodesic.
Math Workspace anchor: h-7c7653851280a155 -/
theorem schwarzschild_timelike_marginal_nonlinear_escape {M ℓ : ℝ} (hM : 0 < M)
    (hMoment : ℓ ^ 2 = 12 * M ^ 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ X : SchwarzschildEquatorialCurve, ∃ e > 0, ∃ exit > 0,
      6 * M - ε < X.radius 0 ∧ X.radius 0 < 6 * M ∧ deriv X.radius 0 = 0 ∧
      deriv (deriv X.radius) 0 < 0 ∧ X.radius exit = 5 * M ∧
      (∀ s ∈ Icc 0 exit,
        IsSchwarzschildEquatorialAffineAt M X s ∧
        schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 1 ∧
        schwarzschildEquatorialEnergy M X s = e ∧ schwarzschildEquatorialAngularMomentum X s = ℓ) ∧
      ∀ s ∈ Ioc 0 exit, deriv X.radius s < 0 := by
  let d := min ε M / 2
  have hd : 0 < d := half_pos (lt_min hε hM)
  have hdM : d < M := (half_lt_self (lt_min hε hM)).trans_le (min_le_right _ _)
  have hdε : d < ε := (half_lt_self (lt_min hε hM)).trans_le (min_le_left _ _)
  let release := 6 * M - d
  have hFive : 5 * M < release := by dsimp [release]; linarith
  have hSix : release < 6 * M := by dsimp [release]; linarith
  have hOutside : 2 * M < release := (show 2 * M < 5 * M by linarith).trans hFive
  have hRelease : 0 < release := (show 0 < 2 * M by positivity).trans hOutside
  let V := schwarzschildEffectivePotential M 1 ℓ
  let e := Real.sqrt (V release)
  have hVPos : 0 < V release :=
    mul_pos (schwarzschild_equatorial_F_pos hM hOutside) (by positivity)
  have he : 0 < e := Real.sqrt_pos.mpr hVPos
  have hRoot : V release = e ^ 2 := (Real.sq_sqrt hVPos.le).symm
  let maximum := Real.sqrt (release - 2 * M)
  have hMaximum : 0 < maximum := Real.sqrt_pos.mpr (sub_pos.mpr hOutside)
  let D := Ioo (-maximum) maximum
  let radius := fun q : ℝ => release - q ^ 2
  let H := timelikeReleaseFactor M e ℓ release
  let speed := fun q => Real.sqrt (H (radius q)) / 2
  let W := fun q => speed q * (2 * q)
  let clock := schwarzschildNullAffineClock speed 0
  let X := schwarzschildNullQuadratureCurve M e ℓ 0 radius speed D
  let last := -Real.sqrt (release - 5 * M)
  let exit := clock last
  have hZeroD : (0 : ℝ) ∈ D := ⟨neg_lt_zero.mpr hMaximum,hMaximum⟩
  have hLastNeg : last < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hFive))
  have hLastD : last ∈ D := by
    have hCompare : Real.sqrt (release - 5 * M) < maximum :=
      Real.sqrt_lt_sqrt (sub_nonneg.mpr hFive.le) (by linarith)
    exact ⟨neg_lt_neg hCompare,hLastNeg.trans hMaximum⟩
  have hRadius (q : ℝ) (hq : q ∈ D) : 2 * M < radius q := by
    have ha : |q| < maximum := abs_lt.2 hq
    have hSq := (sq_lt_sq₀ (abs_nonneg q) hMaximum.le).2 ha
    change |q| ^ 2 < (Real.sqrt (release - 2 * M)) ^ 2 at hSq
    rw [sq_abs,Real.sq_sqrt (sub_nonneg.mpr hOutside.le)] at hSq
    dsimp only [radius]
    linarith
  have hRpos (q : ℝ) (hq : q ∈ D) : 0 < radius q :=
    (show 0 < 2 * M by positivity).trans (hRadius q hq)
  have hHP (q : ℝ) (hq : q ∈ D) : 0 < H (radius q) :=
    timelike_marginal_release_factor_positive hM hMoment ⟨hOutside,hSix⟩ (hRadius q hq)
      (sub_le_self _ (sq_nonneg q)) hRoot
  have hG (q : ℝ) (hq : q ∈ D) : 0 < speed q := half_pos (Real.sqrt_pos.mpr (hHP q hq))
  have hRd (q : ℝ) : HasDerivAt radius (-(2 * q)) q := by
    simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,radius] using
      ((hasDerivAt_pow 2 q).const_sub release)
  have hMeasR : Measurable radius := by dsimp only [radius]; fun_prop
  have hMeasH : Measurable H := by
    change Measurable (fun r =>
      ((1 - e ^ 2) * (r ^ 2 + release * r + release ^ 2) - 2 * M * (r + release) + ℓ ^ 2) / r ^ 3)
    fun_prop
  have hMeasG : Measurable speed :=
    (Real.continuous_sqrt.measurable.comp (hMeasH.comp hMeasR)).div_const 2
  have hGD (q : ℝ) (hq : q ∈ D) : DifferentiableAt ℝ speed q := by
    have hD : DifferentiableAt ℝ H (radius q) := timelike_release_factor_diff (hRpos q hq).ne'
    exact (((Real.hasDerivAt_sqrt (hHP q hq).ne').differentiableAt).comp q
      (hD.comp q (hRd q).differentiableAt)).div_const 2
  have hGCont : ContinuousOn speed D := fun q hq => (hGD q hq).continuousAt.continuousWithinAt
  have hW (q : ℝ) : (-speed q) * deriv radius q = W q := by
    rw [(hRd q).deriv]
    dsimp only [W]
    ring
  have hEnergy (q : ℝ) (hq : q ∈ D) : W q ^ 2 + V (radius q) = e ^ 2 := by
    have hF := timelike_release_energy_factor hRelease.ne' (hRpos q hq).ne' hRoot
    change e ^ 2 - V (radius q) = (release - radius q) * H (radius q) at hF
    have hsq : W q ^ 2 = (release - radius q) * H (radius q) := by
      have hr : release - radius q = q ^ 2 := by dsimp [radius]; ring
      rw [hr]
      change (Real.sqrt (H (radius q)) / 2 * (2 * q)) ^ 2 = _
      rw [mul_pow,div_pow,Real.sq_sqrt (hHP q hq).le]
      ring
    linarith only [hF,hsq]
  have hA (q : ℝ) (hq : q ∈ D) : HasDerivAt W (deriv V (radius q) / (2 * speed q)) q := by
    have hWdiff : DifferentiableAt ℝ W q :=
      (hGD q hq).mul (((hasDerivAt_id q).const_mul 2).differentiableAt)
    have hD : DifferentiableAt ℝ V (radius q) :=
      (schwarzschild_timelike_potential_hasDerivAt M ℓ (hRpos q hq).ne').differentiableAt
    have hRadial := hD.hasDerivAt.comp q (hRd q)
    have hBalance := (hWdiff.hasDerivAt.pow 2).add hRadial
    have hBalance' : HasDerivAt (fun x => W x ^ 2 + V (radius x))
        (2 * W q * deriv W q + deriv V (radius q) * (-(2 * q))) q := by
      simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one] using hBalance
    have hEv : (fun _ : ℝ => e ^ 2) =ᶠ[𝓝 q] (fun u => W u ^ 2 + V (radius u)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hq] with u hu
      exact (hEnergy u hu).symm
    have hz := (hBalance'.congr_of_eventuallyEq hEv).unique (hasDerivAt_const q (e ^ 2))
    by_cases hq0 : q = 0
    · subst q
      have hAtZero := ((hGD 0 hq).hasDerivAt.mul ((hasDerivAt_id (0 : ℝ)).const_mul 2))
      have hW0 : HasDerivAt W (speed 0 * 2) 0 := by
        simpa only [W,id_eq,mul_zero,zero_mul,mul_one,zero_add] using hAtZero
      have hr0 : radius 0 = release := by simp [radius]
      have hDer := timelike_release_factor_at_root hRelease.ne' hRoot
      have hs : (speed 0) ^ 2 = H release / 4 := by
        change (Real.sqrt (H (radius 0)) / 2) ^ 2 = _
        rw [hr0,div_pow,Real.sq_sqrt (hr0 ▸ (hHP 0 hq)).le]
        norm_num
      convert hW0 using 1
      rw [hr0,← hDer]
      apply (div_eq_iff (mul_ne_zero (by norm_num) (hG 0 hq).ne')).2
      nlinarith only [hs]
    · have hZero : (2 * q) * (2 * speed q * deriv W q - deriv V (radius q)) = 0 := by
        dsimp only [W] at hz
        linear_combination hz
      have hEq := (mul_eq_zero.mp hZero).resolve_left (mul_ne_zero (by norm_num) hq0)
      have hDer : deriv W q = deriv V (radius q) / (2 * speed q) := by
        apply (eq_div_iff (mul_ne_zero (by norm_num) (hG q hq).ne')).2
        linarith only [hEq]
      rw [← hDer]
      exact hWdiff.hasDerivAt
  have hData := schwarzschild_equatorial_quadrature_geodesic hM (κ := 1)
    (D := D) (exterior := D) isOpen_Ioo (convex_Ioo _ _) isOpen_Ioo (convex_Ioo _ _) Subset.rfl
    hZeroD hMeasR hMeasG hGCont hG hRadius (fun q _ => (hRd q).differentiableAt)
    (fun q hq => by rw [hW]; exact hEnergy q hq)
    (by intro q hq; simp_rw [hW]; exact hA q hq)
  have hClock := schwarzschild_null_affine_clock_inverse isOpen_Ioo (convex_Ioo _ _)
    hZeroD hMeasG hGCont hG
  have hClockC : ContinuousOn clock D := by
    intro q hq
    exact ((hasDerivAt_integral_on_open_interval isOpen_Ioo (convex_Ioo _ _).ordConnected hMeasG.inv
      (hGCont.inv₀ fun q hq => (hG q hq).ne') hZeroD hq).neg).continuousAt.continuousWithinAt
  have hz0 : clock 0 = 0 := hClock.1
  have hExit : 0 < exit := by
    rw [← hz0]
    exact hClock.2.2.1 hLastD hZeroD hLastNeg
  have hStart : X.radius 0 = release := by
    rw [← hz0]
    have hx : X.radius (clock 0) = release - (0 : ℝ) ^ 2 := (hData 0 hZeroD).1
    simpa using hx
  have hFinish : X.radius exit = 5 * M := by
    have hx : X.radius exit = release - last ^ 2 := (hData last hLastD).1
    rw [hx]
    dsimp only [last]
    rw [neg_sq,Real.sq_sqrt (sub_nonneg.mpr hFive.le)]
    ring
  have hZeroVel : deriv X.radius 0 = 0 := by
    have hd := (hData 0 hZeroD).2.1.deriv
    rw [hW] at hd
    change deriv X.radius (clock 0) = W 0 at hd
    simpa only [hz0,W,mul_zero] using hd
  have hReach (s : ℝ) (hs : s ∈ Icc 0 exit) : ∃ q ∈ Icc last 0, clock q = s := by
    have hSet : Icc last 0 ⊆ D := fun _ h => ⟨hLastD.1.trans_le h.1,h.2.trans_lt hMaximum⟩
    have hI : s ∈ Icc (clock 0) (clock last) := ⟨hz0.symm ▸ hs.1,hs.2⟩
    exact intermediate_value_Icc' hLastNeg.le (hClockC.mono hSet) hI
  have hSet : Icc last 0 ⊆ D := fun _ h => ⟨hLastD.1.trans_le h.1,h.2.trans_lt hMaximum⟩
  have hAt (s : ℝ) (hs : s ∈ Icc 0 exit) :
      IsSchwarzschildEquatorialAffineAt M X s ∧
      schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 1 ∧
      schwarzschildEquatorialEnergy M X s = e ∧ schwarzschildEquatorialAngularMomentum X s = ℓ := by
    obtain ⟨q,hq,ht⟩ := hReach s hs
    rw [← ht]
    exact (hData q (hSet hq)).2.2
  have hAcc : deriv (deriv X.radius) 0 < 0 := by
    have ha : (0 : ℝ) ∈ Icc 0 exit := ⟨le_rfl,hExit.le⟩
    have hEq := schwarzschild_equatorial_radial_equations (a := 0) (b := exit) hM X
      (fun s hs => (hAt s hs).1) (fun s hs => (hAt s hs).2.1) 0 ha
    rw [hEq.2.2.2.deriv,(hAt 0 ha).2.2.2,hStart,schwarzschild_timelike_marginal_derivative hRelease.ne' hMoment]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos
      (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hSix.ne))) (pow_pos hRelease 4))) (by norm_num)
  refine ⟨X,e,he,exit,hExit,?_,?_,hZeroVel,hAcc,hFinish,hAt,?_⟩
  · rw [hStart]; dsimp only [release]; linarith
  · rw [hStart]; exact hSix
  · intro s hs
    obtain ⟨q,hq,ht⟩ := hReach s ⟨hs.1.le,hs.2⟩
    have hq0 : q < 0 := by
      refine lt_of_le_of_ne hq.2 ?_
      intro heq
      rw [heq,hz0] at ht
      exact hs.1.ne' ht.symm
    rw [← ht,(hData q (hSet hq)).2.1.deriv,hW]
    exact mul_neg_of_pos_of_neg (hG q (hSet hq)) (mul_neg_of_pos_of_neg (by norm_num) hq0)

end

end MathLibrary.MathematicalRelativity
