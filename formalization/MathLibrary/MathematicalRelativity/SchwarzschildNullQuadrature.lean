import MathLibrary.MathematicalRelativity.SchwarzschildPhotonPotential
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Affine parametrization of Schwarzschild null trajectories -/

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

/-- Integrate the reciprocal of the positive inward parameter speed, with
the initial coordinate at affine time zero.
Math Workspace anchor: h-11485d8099523af4 -/
def schwarzschildNullAffineClock (speed : ℝ → ℝ) (q₀ q : ℝ) : ℝ :=
  -(∫ x in q₀..q, (speed x)⁻¹)

private theorem clock_open_interval_in_image {D : Set ℝ} {clock : ℝ → ℝ}
    (hInterval : OrdConnected D) (hC : ContinuousOn clock D) {a b : ℝ}
    (ha : a ∈ D) (hb : b ∈ D) (hab : a ≤ b) :
    Icc (clock b) (clock a) ⊆ clock '' D := by
  intro time ht
  obtain ⟨q,hq,heq⟩ :=
    intermediate_value_Icc' hab (hC.mono (hInterval.out ha hb)) ht
  exact ⟨q,hInterval.out ha hb hq,heq⟩

private theorem real_interval_around_point {D : Set ℝ} (hD : IsOpen D) {x : ℝ} (hx : x ∈ D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ D, ∃ b ∈ D, x - ε < a ∧ a < x ∧ x < b ∧ b < x + ε := by
  obtain ⟨δ,hδ,hBall⟩ := Metric.isOpen_iff.mp hD x hx
  let d := min δ ε / 2
  have hd : 0 < d := half_pos (lt_min hδ hε)
  have hd₁ : d < δ := (half_lt_self (lt_min hδ hε)).trans_le (min_le_left _ _)
  have hd₂ : d < ε := (half_lt_self (lt_min hδ hε)).trans_le (min_le_right _ _)
  refine ⟨x - d, hBall ?_, x + d, hBall ?_, by linarith, by linarith, by linarith, by linarith⟩
  · rw [Metric.mem_ball, Real.dist_eq, show x - d - x = -d by ring, abs_neg, abs_of_pos hd]
    exact hd₁
  · rw [Metric.mem_ball, Real.dist_eq, show x + d - x = d by ring, abs_of_pos hd]
    exact hd₁

/-- Inverting the integrated affine clock produces the actual affine
parameter derivative. Its image is open and the inverse has the correct
initial value and local relation to the original parameter.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_null_affine_clock_inverse {D : Set ℝ} {speed : ℝ → ℝ} {q₀ : ℝ}
    (hD : IsOpen D) (hConvex : Convex ℝ D) (h₀ : q₀ ∈ D) (hMeas : Measurable speed)
    (hCont : ContinuousOn speed D) (hPos : ∀ q ∈ D, 0 < speed q) :
    let clock := schwarzschildNullAffineClock speed q₀
    let param := Function.invFunOn clock D
    (clock q₀ = 0) ∧ IsOpen (clock '' D) ∧
      StrictAntiOn clock D ∧
      ∀ q ∈ D, param (clock q) = q ∧ HasDerivAt param (-speed q) (clock q) := by
  intro clock param
  have hOrd := hConvex.ordConnected
  have hClock (q : ℝ) (hq : q ∈ D) : HasDerivAt clock (-(speed q)⁻¹) q :=
    (hasDerivAt_integral_on_open_interval hD hOrd hMeas.inv
      (hCont.inv₀ (fun t ht => (hPos t ht).ne')) h₀ hq).neg
  have hC : ContinuousOn clock D := fun q hq => (hClock q hq).continuousAt.continuousWithinAt
  have hAnti : StrictAntiOn clock D := strictAntiOn_of_deriv_neg hConvex hC (fun q hq => by
    have hq' := interior_subset hq
    rw [(hClock q hq').deriv]
    exact neg_lt_zero.mpr (inv_pos.mpr (hPos q hq')))
  have hLeft : LeftInvOn param clock D := hAnti.injOn.leftInvOn_invFunOn
  have hRight (time : ℝ) (ht : time ∈ clock '' D) : clock (param time) = time :=
    Function.invFunOn_eq ht
  have hImage : IsOpen (clock '' D) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨a,ha,b,hb,_,haq,hqb,_⟩ := real_interval_around_point hD hq (show (0 : ℝ) < 1 by norm_num)
    have hab := haq.trans hqb
    have hSubset := clock_open_interval_in_image hOrd hC ha hb hab.le
    exact Filter.mem_of_superset (Ioo_mem_nhds (hAnti hq hb hqb) (hAnti ha hq haq))
      (Ioo_subset_Icc_self.trans hSubset)
  refine ⟨by simp [clock,schwarzschildNullAffineClock],hImage,hAnti,?_⟩
  intro q hq
  have hAt : ContinuousAt param (clock q) := by
    refine Metric.continuousAt_iff.2 (fun ε hε => ?_)
    obtain ⟨a,ha,b,hb,hLow,haq,hqb,hHigh⟩ := real_interval_around_point hD hq hε
    have hab := haq.trans hqb
    have hl := hAnti hq hb hqb
    have hh := hAnti ha hq haq
    have hIn : Ioo (clock b) (clock a) ∈ 𝓝 (clock q) := Ioo_mem_nhds hl hh
    obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp hIn
    refine ⟨δ,hδ,fun time ht => ?_⟩
    have hX := hBall (show time ∈ Metric.ball (clock q) δ from ht)
    obtain ⟨q', hq', hVal⟩ := intermediate_value_Icc' hab.le (hC.mono (hOrd.out ha hb))
      (Ioo_subset_Icc_self hX)
    have hEq : param time = q' := by rw [← hVal, hLeft (hOrd.out ha hb hq')]
    rw [hEq,hLeft hq,Real.dist_eq,abs_lt]
    exact ⟨by linarith only [hLow,hq'.1],by linarith only [hHigh,hq'.2]⟩
  refine ⟨hLeft hq, ?_⟩
  have hDeriv : HasDerivAt clock (-(speed q)⁻¹) (param (clock q)) := by
    rw [hLeft hq]
    exact hClock q hq
  have hInv := hDeriv.of_local_left_inverse hAt (neg_ne_zero.mpr (inv_ne_zero (hPos q hq).ne'))
    (by filter_upwards [hImage.mem_nhds (mem_image_of_mem clock hq)] with time ht
        exact hRight time ht)
  simpa using hInv

/-- The actual time, radius and azimuth functions in the affine parameter
obtained by inverting the quadrature clock.
Math Workspace anchor: h-11485d8099523af4 -/
def schwarzschildNullQuadratureCurve (M e ℓ q₀ : ℝ) (radius speed : ℝ → ℝ)
    (D : Set ℝ) : SchwarzschildEquatorialCurve :=
  let q := Function.invFunOn (schwarzschildNullAffineClock speed q₀) D
  ⟨fun s => -(∫ u in q₀..q s, (e / schwarzschildF (2 * M) (radius u)) / speed u),
    radius ∘ q,
    fun s => -(∫ u in q₀..q s, (ℓ / (radius u) ^ 2) / speed u)⟩

private theorem null_metric_of_radial_energy {M e ℓ r v : ℝ}
    (hr : r ≠ 0) (hF : schwarzschildF (2 * M) r ≠ 0)
    (hEnergy : v ^ 2 + schwarzschildEffectivePotential M 0 ℓ r = e ^ 2) :
    let u := (e / schwarzschildF (2 * M) r,v,ℓ / r ^ 2)
    schwarzschildEquatorialMetric M r u u = 0 := by
  let F := schwarzschildF (2 * M) r
  change F ≠ 0 at hF
  dsimp only
  simp [schwarzschildEquatorialMetric, schwarzschildExteriorPairing]
  change F * (e / F) * (e / F) - v * v / F - r ^ 2 * (ℓ / r ^ 2 * (ℓ / r ^ 2)) = 0
  calc
    _ = (e ^ 2 - (v ^ 2 + schwarzschildEffectivePotential M 0 ℓ r)) / F := by
      unfold schwarzschildEffectivePotential
      change _ = (e ^ 2 - (v ^ 2 + F * (0 + ℓ ^ 2 / r ^ 2))) / F
      field_simp [hF,hr]
      ring
    _ = _ := by rw [hEnergy, sub_self, zero_div]

/-- The actual quadrature curve obeys the equatorial variational equation.
The radial data enter through their genuine first and second derivatives,
while the time and angular momenta are built by integration.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_null_quadrature_geodesic {M e ℓ q₀ : ℝ} (hM : 0 < M)
    {D exterior : Set ℝ} (hD : IsOpen D) (hConvex : Convex ℝ D)
    (hExterior : IsOpen exterior) (hConvexExterior : Convex ℝ exterior)
    (hSubset : exterior ⊆ D) (h₀ : q₀ ∈ exterior)
    {radius speed : ℝ → ℝ} (hRadiusMeas : Measurable radius) (hSpeedMeas : Measurable speed)
    (hSpeedCont : ContinuousOn speed D) (hSpeed : ∀ q ∈ D, 0 < speed q)
    (hOutside : ∀ q ∈ exterior, 2 * M < radius q)
    (hRadius : ∀ q ∈ exterior, DifferentiableAt ℝ radius q)
    (hEnergy : ∀ q ∈ exterior, ((-speed q) * deriv radius q) ^ 2 +
      schwarzschildEffectivePotential M 0 ℓ (radius q) = e ^ 2)
    (hAcceleration : ∀ q ∈ exterior, HasDerivAt (fun u => (-speed u) * deriv radius u)
      (deriv (schwarzschildEffectivePotential M 0 ℓ) (radius q) / (2 * speed q)) q) :
    let clock := schwarzschildNullAffineClock speed q₀
    let X := schwarzschildNullQuadratureCurve M e ℓ q₀ radius speed D
    ∀ q ∈ exterior, X.radius (clock q) = radius q ∧
      HasDerivAt X.radius ((-speed q) * deriv radius q) (clock q) ∧
      IsSchwarzschildEquatorialAffineAt M X (clock q) ∧
      schwarzschildEquatorialMetric M (X.radius (clock q)) (X.tangent (clock q)) (X.tangent (clock q)) = 0 ∧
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
  have hAtParam : HasDerivAt W (deriv (schwarzschildEffectivePotential M 0 ℓ) (radius q) / (2 * speed q))
      (param (clock q)) := by
    rw [show param (clock q) = q from hQ.1]
    exact hAccel
  have hSecond := (hAtParam.comp (clock q) hQ.2).congr_of_eventuallyEq hRateEq
  have hV : HasDerivAt (deriv X.radius)
      (-deriv (schwarzschildEffectivePotential M 0 ℓ) (radius q) / 2) (clock q) := by
    convert hSecond using 1
    have hSP := (hSpeed q (hSubset hq)).ne'
    field_simp
  have hex : 2 * M < X.radius (clock q) := hr ▸ hOutside q hq
  have hNorm :
      schwarzschildEquatorialMetric M (X.radius (clock q)) (X.tangent (clock q)) (X.tangent (clock q)) = 0 := by
    unfold SchwarzschildEquatorialCurve.tangent
    rw [hr,hRd.deriv,hTd.deriv,hAz.deriv]
    exact null_metric_of_radial_energy ((show 0 < 2 * M by positivity).trans (hOutside q hq)).ne'
      (hFpos q hq).ne' (hEnergy q hq)
  have hRad := (schwarzschild_equatorial_radial_motion hM X hex hRd.differentiableAt hNorm).2.2
    (by simpa only [(hMomentum q hq).2,hr] using hV)
  have hEL := (schwarzschild_equatorial_euler_lagrange_iff hM X hex).2 ⟨hEnergyRate,hAngularRate,hRad⟩
  exact ⟨hr,hRd,⟨hex,hTd.differentiableAt,hRd.differentiableAt,hAz.differentiableAt,
    hV.differentiableAt,hEL⟩,hNorm,hMomentum q hq⟩

/-- The positive radial speed determined by the conserved energy and the
null potential. It is used only on regions of strictly positive deficit.
Math Workspace anchor: h-11485d8099523af4 -/
def schwarzschildNullPositiveSpeed (M e ℓ r : ℝ) : ℝ :=
  Real.sqrt (e ^ 2 - schwarzschildEffectivePotential M 0 ℓ r)

private theorem schwarzschild_effective_potential_measurable (M κ ℓ : ℝ) :
    Measurable (schwarzschildEffectivePotential M κ ℓ) := by
  exact (measurable_const.sub (measurable_const.div measurable_id)).mul
    (measurable_const.add (measurable_const.div (measurable_id.pow_const 2)))

/-- In the absence of a turning point, affine integration of the positive
radial speed constructs the incoming or outgoing actual null geodesic.
The sign change uses the coordinate parameter, with future energy fixed.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_null_signed_radius_geodesic {M e ℓ q₀ sign : ℝ} (hM : 0 < M)
    (hSign : sign ^ 2 = 1)
    {D exterior : Set ℝ} (hD : IsOpen D) (hConvex : Convex ℝ D)
    (hExterior : IsOpen exterior) (hConvexExterior : Convex ℝ exterior)
    (hSubset : exterior ⊆ D) (h₀ : q₀ ∈ exterior)
    (hRadiusPos : ∀ q ∈ D, 0 < sign * q)
    (hOutside : ∀ q ∈ exterior, 2 * M < sign * q)
    (hAllowed : ∀ q ∈ D, 0 < e ^ 2 - schwarzschildEffectivePotential M 0 ℓ (sign * q)) :
    let radius := fun q => sign * q
    let speed := schwarzschildNullPositiveSpeed M e ℓ ∘ radius
    let clock := schwarzschildNullAffineClock speed q₀
    let X := schwarzschildNullQuadratureCurve M e ℓ q₀ radius speed D
    clock q₀ = 0 ∧ StrictAntiOn clock D ∧ ContinuousOn clock D ∧
      (∀ q ∈ D, X.radius (clock q) = sign * q ∧ ContinuousAt X.radius (clock q)) ∧
      ∀ q ∈ exterior, HasDerivAt X.radius (-(speed q) * sign) (clock q) ∧
        IsSchwarzschildEquatorialAffineAt M X (clock q) ∧
        schwarzschildEquatorialMetric M (X.radius (clock q)) (X.tangent (clock q)) (X.tangent (clock q)) = 0 ∧
        schwarzschildEquatorialEnergy M X (clock q) = e ∧
        schwarzschildEquatorialAngularMomentum X (clock q) = ℓ := by
  intro radius speed clock X
  let V := schwarzschildEffectivePotential M 0 ℓ
  have hR (q : ℝ) : HasDerivAt radius sign q := by
    simpa only [radius,id_eq,mul_one] using ((hasDerivAt_id q).const_mul sign)
  have hVR (q : ℝ) (hq : q ∈ D) :
      HasDerivAt (V ∘ radius) (deriv V (radius q) * sign) q := by
    have hV := schwarzschild_effective_potential_hasDerivAt M 0 ℓ (hRadiusPos q hq).ne'
    rw [← hV.deriv] at hV
    exact hV.comp q (hR q)
  have hGap (q : ℝ) (hq : q ∈ D) :
      HasDerivAt (fun u => e ^ 2 - V (radius u)) (-(deriv V (radius q) * sign)) q := by
    simpa only [Function.comp_apply] using (hVR q hq).const_sub (e ^ 2)
  have hMeasR : Measurable radius := measurable_const.mul measurable_id
  have hMeasG : Measurable speed :=
    Real.continuous_sqrt.measurable.comp
      (measurable_const.sub ((schwarzschild_effective_potential_measurable M 0 ℓ).comp hMeasR))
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
  have hData := schwarzschild_null_quadrature_geodesic hM hD hConvex hExterior hConvexExterior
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

/-- A subcritical ingoing affine null geodesic from any exterior radius
reaches the horizon radius at finite affine parameter, with no exterior
turning point and continuous radius at the endpoint.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_subcritical_incoming_geodesic {M e ℓ initial : ℝ} (hM : 0 < M)
    (he : 0 < e) (hℓ : ℓ ≠ 0) (hInitial : 2 * M < initial)
    (hSub : schwarzschildImpactParameter e ℓ < 3 * Real.sqrt 3 * M) :
    ∃ X : SchwarzschildEquatorialCurve, ∃ arrival > 0,
      X.radius 0 = initial ∧ X.radius arrival = 2 * M ∧ ContinuousAt X.radius arrival ∧
      (∀ s ∈ Ico 0 arrival,
        IsSchwarzschildEquatorialAffineAt M X s ∧
        schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 0 ∧
        schwarzschildEquatorialEnergy M X s = e ∧ schwarzschildEquatorialAngularMomentum X s = ℓ ∧
        deriv X.radius s < 0) ∧
      Tendsto X.radius (𝓝[<] arrival) (𝓝[>] (2 * M)) := by
  let radius : ℝ → ℝ := fun q => 1 * q
  let D := Ioi (0 : ℝ)
  let speed := schwarzschildNullPositiveSpeed M e ℓ ∘ radius
  let clock := schwarzschildNullAffineClock speed initial
  let X := schwarzschildNullQuadratureCurve M e ℓ initial radius speed D
  let arrival := clock (2 * M)
  have hGap (q : ℝ) (hq : q ∈ D) :
      0 < e ^ 2 - schwarzschildEffectivePotential M 0 ℓ (1 * q) := by
    rw [one_mul]
    by_cases hq' : 2 * M ≤ q
    · exact sub_pos.mpr ((schwarzschild_null_potential_peak hM hℓ hq').1.trans_lt
        ((schwarzschild_photon_threshold_iff hM he).1.mp hSub))
    · have hqPos : 0 < q := hq
      have hF : schwarzschildF (2 * M) q ≤ 0 := by
        unfold schwarzschildF
        exact sub_nonpos.mpr ((one_le_div hqPos).2 (le_of_not_ge hq'))
      have hV : schwarzschildEffectivePotential M 0 ℓ q ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hF (by positivity)
      exact sub_pos.mpr (hV.trans_lt (sq_pos_of_pos he))
  have hData := schwarzschild_null_signed_radius_geodesic hM (sign := 1)
    (q₀ := initial) (D := D) (exterior := Ioi (2 * M)) (by norm_num)
    isOpen_Ioi (convex_Ioi _) isOpen_Ioi (convex_Ioi _)
    (fun _ h => (show 0 < 2 * M by positivity).trans h) hInitial
    (fun q hq => by simpa only [one_mul] using hq)
    (fun q hq => by simpa only [one_mul] using hq) hGap
  have hZero : clock initial = 0 := hData.1
  have hFirst := hData.2.2.2.1 initial ((show 0 < 2 * M by positivity).trans hInitial)
  have hLast := hData.2.2.2.1 (2 * M) (by show 0 < 2 * M; positivity)
  have hStartRadius : X.radius (clock initial) = initial := hFirst.1.trans (one_mul _)
  have hEndRadius : X.radius arrival = 2 * M := hLast.1.trans (one_mul _)
  have hPos : 0 < arrival := by
    rw [← hZero]
    exact hData.2.1 (show 2 * M ∈ D by show 0 < 2 * M; positivity)
      ((show 0 < 2 * M by positivity).trans hInitial) hInitial
  have hAt (s : ℝ) (hs : s ∈ Ico 0 arrival) :
      IsSchwarzschildEquatorialAffineAt M X s ∧
        schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 0 ∧
        schwarzschildEquatorialEnergy M X s = e ∧ schwarzschildEquatorialAngularMomentum X s = ℓ ∧
        deriv X.radius s < 0 := by
    have hSet : Icc (2 * M) initial ⊆ D := fun _ h => (show 0 < 2 * M by positivity).trans_le h.1
    have hRange : s ∈ Icc (clock initial) (clock (2 * M)) := by rw [hZero]; exact ⟨hs.1,hs.2.le⟩
    obtain ⟨q,hq,hτ⟩ := intermediate_value_Icc' hInitial.le (hData.2.2.1.mono hSet) hRange
    have hqExt : 2 * M < q := by
      refine lt_of_le_of_ne hq.1 ?_
      intro heq
      rw [← heq] at hτ
      exact hs.2.ne hτ.symm
    rw [← hτ]
    obtain ⟨hDerivative,hRest⟩ := hData.2.2.2.2 q hqExt
    have hVel : deriv X.radius (clock q) < 0 := by
      rw [hDerivative.deriv,mul_one]
      exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (hGap q (hSet hq)))
    exact ⟨hRest.1,hRest.2.1,hRest.2.2.1,hRest.2.2.2,hVel⟩
  refine ⟨X,arrival,hPos,?_,hEndRadius,hLast.2,hAt,?_⟩
  · rw [← hZero]
    exact hStartRadius
  · refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have hl : Tendsto X.radius (𝓝 arrival) (𝓝 (X.radius arrival)) := hLast.2.tendsto
      rw [hEndRadius] at hl
      exact hl.mono_left nhdsWithin_le_nhds
    · have hLeft : ∀ᶠ s in 𝓝[<] arrival, s < arrival := self_mem_nhdsWithin
      have hAfter0 : ∀ᶠ s in 𝓝 arrival, 0 < s := Ioi_mem_nhds hPos
      filter_upwards [hLeft,hAfter0.filter_mono nhdsWithin_le_nhds] with s hs hs0
      exact (hAt s ⟨hs0.le,hs⟩).1.exterior

end

end MathLibrary.MathematicalRelativity
