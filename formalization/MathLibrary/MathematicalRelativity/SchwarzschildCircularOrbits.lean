import MathLibrary.MathematicalRelativity.SchwarzschildPhotonPotential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Actual equatorial circular geodesics and photon angular time -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter
open scoped Topology

/-- A constant radius and the affine coordinate functions determined by
the two cyclic momenta.
Math Workspace anchor: h-11485d8099523af4 -/
def schwarzschildConstantRadiusCurve (M r e ℓ t₀ φ₀ : ℝ) : SchwarzschildEquatorialCurve where
  time s := t₀ + (e / schwarzschildF (2 * M) r) * s
  radius _ := r
  azimuth s := φ₀ + (ℓ / r ^ 2) * s

/-- The circular initial data give actual affinely parametrized geodesics
with the chosen normalization when the potential and its derivative satisfy
the circular equations.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_constant_radius_geodesic {M κ e ℓ r : ℝ} (hM : 0 < M)
    (hr : 2 * M < r)
    (hPotential : schwarzschildEffectivePotential M κ ℓ r = e ^ 2)
    (hStationary : deriv (schwarzschildEffectivePotential M κ ℓ) r = 0)
    (t₀ φ₀ : ℝ) :
    let X := schwarzschildConstantRadiusCurve M r e ℓ t₀ φ₀
    ∀ s, IsSchwarzschildEquatorialAffineAt M X s ∧
      schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = κ ∧
      schwarzschildEquatorialEnergy M X s = e ∧ schwarzschildEquatorialAngularMomentum X s = ℓ := by
  intro X
  let F := schwarzschildF (2 * M) r
  have hF : 0 < F := schwarzschild_equatorial_F_pos hM hr
  have hr' : 0 < r := (show 0 < 2 * M by positivity).trans hr
  have hT (s : ℝ) : HasDerivAt X.time (e / F) s := by
    simpa [X,schwarzschildConstantRadiusCurve,F] using
      (((hasDerivAt_id s).const_mul (e / F)).const_add t₀)
  have hAz (s : ℝ) : HasDerivAt X.azimuth (ℓ / r ^ 2) s := by
    simpa [X,schwarzschildConstantRadiusCurve] using
      (((hasDerivAt_id s).const_mul (ℓ / r ^ 2)).const_add φ₀)
  have hR (s : ℝ) : HasDerivAt X.radius 0 s := hasDerivAt_const s r
  have hRd : deriv X.radius = fun _ => 0 := funext fun s => (hR s).deriv
  have hE : schwarzschildEquatorialEnergy M X = fun _ => e := by
    funext s
    unfold schwarzschildEquatorialEnergy
    rw [(hT s).deriv]
    change F * (e / F) = e
    field_simp
  have hL : schwarzschildEquatorialAngularMomentum X = fun _ => ℓ := by
    funext s
    unfold schwarzschildEquatorialAngularMomentum
    rw [(hAz s).deriv]
    change r ^ 2 * (ℓ / r ^ 2) = ℓ
    field_simp
  intro s
  have hN : schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = κ := by
    unfold SchwarzschildEquatorialCurve.tangent
    rw [(hT s).deriv,(hR s).deriv,(hAz s).deriv]
    simp [schwarzschildEquatorialMetric,schwarzschildExteriorPairing, X, schwarzschildConstantRadiusCurve, F]
    change F * (e / F) * (e / F) - r ^ 2 * ((ℓ / r ^ 2) * (ℓ / r ^ 2)) = κ
    have hIdentity : e ^ 2 / F = κ + ℓ ^ 2 / r ^ 2 := by
      apply (div_eq_iff hF.ne').2
      rw [mul_comm]
      exact hPotential.symm
    calc
      _ = e ^ 2 / F - ℓ ^ 2 / r ^ 2 := by field_simp
      _ = _ := by rw [hIdentity, add_sub_cancel_right]
  have hA : HasDerivAt (deriv X.radius)
      (-deriv (schwarzschildEffectivePotential M κ (schwarzschildEquatorialAngularMomentum X s))
        (X.radius s) / 2) s := by
    rw [hL,hRd]
    change HasDerivAt (fun _ : ℝ => (0 : ℝ))
      (-deriv (schwarzschildEffectivePotential M κ ℓ) r / 2) s
    rw [hStationary, neg_zero, zero_div]
    exact hasDerivAt_const s _
  have hMom := (schwarzschild_equatorial_radial_motion hM X hr (hR s).differentiableAt hN).2.2 hA
  have hTmom : HasDerivAt (schwarzschildEquatorialEnergy M X) 0 s := by
    rw [hE]
    exact hasDerivAt_const s _
  have hAmom : HasDerivAt (schwarzschildEquatorialAngularMomentum X) 0 s := by
    rw [hL]
    exact hasDerivAt_const s _
  refine ⟨⟨hr,(hT s).differentiableAt,(hR s).differentiableAt,(hAz s).differentiableAt,
    hA.differentiableAt,(schwarzschild_equatorial_euler_lagrange_iff hM X hr).2 ⟨hTmom,hAmom,hMom⟩⟩,
    hN, ?_, ?_⟩
  · rw [hE]
  · rw [hL]

/-- The radius of a constant-radius exterior nonradial null geodesic
is forced by its actual radial acceleration equation.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_photon_circle_unique_radius {M s : ℝ} (hM : 0 < M)
    (X : SchwarzschildEquatorialCurve) (hGeo : IsSchwarzschildEquatorialAffineAt M X s)
    (hNull : schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 0)
    (hℓ : schwarzschildEquatorialAngularMomentum X s ≠ 0)
    (hV : deriv X.radius s = 0) (hA : HasDerivAt (deriv X.radius) 0 s) :
    X.radius s = 3 * M ∧
      schwarzschildEquatorialEnergy M X s ^ 2 =
        schwarzschildEffectivePotential M 0 (schwarzschildEquatorialAngularMomentum X s) (3 * M) := by
  let r := X.radius s
  let ℓ := schwarzschildEquatorialAngularMomentum X s
  have hr : 0 < r := (show 0 < 2 * M by positivity).trans hGeo.exterior
  have hMom := (schwarzschild_equatorial_euler_lagrange_iff hM X hGeo.exterior).1 hGeo.euler_lagrange
  have hMotion := schwarzschild_equatorial_radial_motion hM X hGeo.exterior hGeo.radius_diff hNull
  have hAcc := hMotion.2.1 hMom.2.2
  have hZero := hAcc.unique hA
  change -deriv (schwarzschildEffectivePotential M 0 ℓ) r / 2 = 0 at hZero
  rw [(schwarzschild_null_potential_hasDerivAt M ℓ hr.ne').deriv] at hZero
  have hProd : 2 * ℓ ^ 2 * (3 * M - r) = 0 := by
    have hDerivativeZero : 2 * ℓ ^ 2 * (3 * M - r) / r ^ 4 = 0 := by linarith only [hZero]
    exact (div_eq_zero_iff.mp hDerivativeZero).resolve_right (pow_ne_zero 4 hr.ne')
  have hRadius : X.radius s = 3 * M := by
    have hC : (2 : ℝ) * ℓ ^ 2 ≠ 0 := by positivity
    have hGap := (mul_eq_zero.mp hProd).resolve_left hC
    exact (sub_eq_zero.mp hGap).symm
  refine ⟨hRadius, ?_⟩
  simpa [hV,hRadius] using hMotion.1.symm

/-- At the critical parameter the circular path is a genuine future
equatorial null geodesic, with its actual time and angular momenta.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_photon_circle_geodesic {M e ℓ : ℝ} (hM : 0 < M) (he : 0 < e)
    (hCritical : schwarzschildImpactParameter e ℓ = 3 * Real.sqrt 3 * M)
    (t₀ φ₀ : ℝ) :
    let X := schwarzschildConstantRadiusCurve M (3 * M) e ℓ t₀ φ₀
    ∀ s, IsSchwarzschildEquatorialAffineAt M X s ∧
      schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 0 ∧
      schwarzschildEquatorialEnergy M X s = e ∧ schwarzschildEquatorialAngularMomentum X s = ℓ := by
  have hR : (3 * M : ℝ) ≠ 0 := by positivity
  have hShape := (schwarzschild_null_potential_hasDerivAt M ℓ hR).deriv
  rw [sub_self, mul_zero, zero_div] at hShape
  exact schwarzschild_constant_radius_geodesic hM (by linarith)
    ((schwarzschild_photon_threshold_iff hM he).2.2.1 hCritical).symm hShape t₀ φ₀

/-- For every positive mass there is a genuine nonradial future affine
circular null curve at the photon radius.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_photon_circle_exists {M : ℝ} (hM : 0 < M) :
    ∃ X : SchwarzschildEquatorialCurve, (∀ s, X.radius s = 3 * M) ∧
      ∀ s, IsSchwarzschildEquatorialAffineAt M X s ∧
        schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 0 ∧
        0 < schwarzschildEquatorialEnergy M X s ∧ schwarzschildEquatorialAngularMomentum X s ≠ 0 := by
  let ℓ := 3 * Real.sqrt 3 * M
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have hCrit : schwarzschildImpactParameter 1 ℓ = 3 * Real.sqrt 3 * M := by
    simp [schwarzschildImpactParameter,abs_of_pos hℓ,ℓ]
  refine ⟨schwarzschildConstantRadiusCurve M (3 * M) 1 ℓ 0 0, fun _ => rfl, fun s => ?_⟩
  obtain ⟨hGeo,hNull,hE,hA⟩ := schwarzschild_photon_circle_geodesic hM zero_lt_one hCrit 0 0 s
  exact ⟨hGeo,hNull,by rw [hE]; exact zero_lt_one,by rw [hA]; exact hℓ.ne'⟩

private theorem photon_circle_coordinate_F {M : ℝ} (hM : 0 < M) :
    schwarzschildF (2 * M) (3 * M) = 1 / 3 := by
  unfold schwarzschildF
  field_simp
  ring

/-- The angular rate divided by the genuine external time rate, evaluated
on the photon circle.
Math Workspace anchor: h-711305438c00d9c8 -/
theorem schwarzschild_photon_circle_angular_speed {M e ℓ : ℝ} (hM : 0 < M) (he : 0 < e)
    (hCritical : schwarzschildImpactParameter e ℓ = 3 * Real.sqrt 3 * M) :
    |(ℓ / (3 * M) ^ 2) / (e / schwarzschildF (2 * M) (3 * M))| =
      1 / (3 * Real.sqrt 3 * M) := by
  have hR : (3 * M : ℝ) ≠ 0 := by positivity
  have h : |ℓ| = (3 * Real.sqrt 3 * M) * e :=
    (div_eq_iff he.ne').1 hCritical
  have hS : Real.sqrt (3 : ℝ) ≠ 0 := by positivity
  rw [abs_div, abs_div, abs_of_pos (sq_pos_of_ne_zero hR), abs_of_pos
    (div_pos he (schwarzschild_equatorial_F_pos hM (by linarith))),
    h, photon_circle_coordinate_F hM]
  field_simp
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- The computed angular rate is the ratio of the actual two derivatives
of the constructed geodesic.
Math Workspace anchor: h-711305438c00d9c8 -/
theorem schwarzschild_photon_circle_angular_derivative {M e ℓ : ℝ} (hM : 0 < M) (he : 0 < e)
    (hCritical : schwarzschildImpactParameter e ℓ = 3 * Real.sqrt 3 * M)
    (t₀ φ₀ s : ℝ) :
    let X := schwarzschildConstantRadiusCurve M (3 * M) e ℓ t₀ φ₀
    |deriv X.azimuth s / deriv X.time s| = 1 / (3 * Real.sqrt 3 * M) := by
  intro X
  have hT : HasDerivAt X.time (e / schwarzschildF (2 * M) (3 * M)) s := by
    simpa [X,schwarzschildConstantRadiusCurve] using
      (((hasDerivAt_id s).const_mul (e / schwarzschildF (2 * M) (3 * M))).const_add t₀)
  have hAz : HasDerivAt X.azimuth (ℓ / (3 * M) ^ 2) s := by
    simpa [X,schwarzschildConstantRadiusCurve] using
      (((hasDerivAt_id s).const_mul (ℓ / (3 * M) ^ 2)).const_add φ₀)
  rw [hT.deriv,hAz.deriv]
  exact schwarzschild_photon_circle_angular_speed hM he hCritical

/-- One winding of the actual circular path takes exactly the stated
coordinate-time interval. The conclusion uses the real azimuth lift,
and applies to either sign of angular momentum.
Math Workspace anchor: h-711305438c00d9c8 -/
theorem schwarzschild_photon_circle_period {M e ℓ s : ℝ} (hM : 0 < M) (he : 0 < e)
    (hCritical : schwarzschildImpactParameter e ℓ = 3 * Real.sqrt 3 * M) (hs : 0 ≤ s)
    (t₀ φ₀ : ℝ) :
    let X := schwarzschildConstantRadiusCurve M (3 * M) e ℓ t₀ φ₀
    (|X.azimuth s - X.azimuth 0| = 2 * Real.pi ↔
      X.time s - X.time 0 = 6 * Real.pi * Real.sqrt 3 * M) := by
  intro X
  let F := schwarzschildF (2 * M) (3 * M)
  have hF : 0 < F := schwarzschild_equatorial_F_pos hM (by linarith)
  have hRate : 0 < e / F := div_pos he hF
  have hA : X.azimuth s - X.azimuth 0 = (ℓ / (3 * M) ^ 2) * s := by
    dsimp only [X, schwarzschildConstantRadiusCurve]
    ring
  have hT : X.time s - X.time 0 = (e / F) * s := by
    dsimp only [X, schwarzschildConstantRadiusCurve, F]
    ring
  have hAngular := schwarzschild_photon_circle_angular_speed hM he hCritical
  change |(ℓ / (3 * M) ^ 2) / (e / F)| = _ at hAngular
  rw [abs_div, abs_of_pos hRate] at hAngular
  have hScale : 0 < 3 * Real.sqrt 3 * M := by positivity
  have hRatio : |ℓ / (3 * M) ^ 2| = (e / F) / (3 * Real.sqrt 3 * M) := by
    have h' := (div_eq_iff hRate.ne').1 hAngular
    rw [h', one_div, mul_comm]
    rfl
  rw [hA,hT,abs_mul,abs_of_nonneg hs,hRatio,div_mul_eq_mul_div]
  rw [div_eq_iff hScale.ne']
  ring_nf

/-- The stated one-winding time is attained by a genuine future circular
null geodesic segment starting at arbitrary coordinates.
Math Workspace anchor: h-711305438c00d9c8 -/
theorem schwarzschild_photon_circle_one_winding {M e ℓ : ℝ} (hM : 0 < M) (he : 0 < e)
    (hCritical : schwarzschildImpactParameter e ℓ = 3 * Real.sqrt 3 * M)
    (t₀ φ₀ : ℝ) :
    let X := schwarzschildConstantRadiusCurve M (3 * M) e ℓ t₀ φ₀
    ∃ s > 0, |X.azimuth s - X.azimuth 0| = 2 * Real.pi ∧
      X.time s - X.time 0 = 6 * Real.pi * Real.sqrt 3 * M := by
  intro X
  let F := schwarzschildF (2 * M) (3 * M)
  let T := 6 * Real.pi * Real.sqrt 3 * M
  have hT : 0 < T := by dsimp [T]; positivity
  have hRate : 0 < e / F := div_pos he (schwarzschild_equatorial_F_pos hM (by linarith))
  let s := T / (e / F)
  have hs : 0 < s := div_pos hT hRate
  have ht : X.time s - X.time 0 = T := by
    dsimp only [X,schwarzschildConstantRadiusCurve]
    change t₀ + e / F * s - (t₀ + e / F * 0) = T
    rw [mul_zero,add_zero,add_sub_cancel_left]
    dsimp only [s]
    rw [mul_comm (e / F)]
    exact div_mul_cancel₀ _ hRate.ne'
  exact ⟨s,hs,(schwarzschild_photon_circle_period hM he hCritical hs.le t₀ φ₀).2 ht,ht⟩

/-- A growing solution of the radial linearization about the photon
circle, with growth coefficient given by the actual second derivative
of the exterior potential.
Math Workspace anchor: h-11485d8099523af4 -/
theorem schwarzschild_photon_radial_linear_growth {M ℓ : ℝ} (hM : 0 < M) (hℓ : ℓ ≠ 0) :
    ∃ rate > 0, ∃ displacement : ℝ → ℝ,
      (∀ s, HasDerivAt displacement (rate * displacement s) s) ∧
      (∀ s, HasDerivAt (deriv displacement)
        (-deriv (deriv (schwarzschildEffectivePotential M 0 ℓ)) (3 * M) / 2 * displacement s) s) ∧
      Tendsto displacement atTop atTop := by
  obtain ⟨hD,hNegative⟩ := schwarzschild_null_peak_second_derivative hM hℓ
  let k := -deriv (deriv (schwarzschildEffectivePotential M 0 ℓ)) (3 * M) / 2
  have hk : 0 < k := by
    dsimp only [k]
    rw [hD.deriv]
    linarith
  let rate := Real.sqrt k
  have hRate : 0 < rate := Real.sqrt_pos.mpr hk
  let displacement := fun s : ℝ => Real.exp (rate * s)
  have hV (s : ℝ) : HasDerivAt displacement (rate * displacement s) s := by
    simpa only [displacement,id_eq,mul_one,mul_comm (Real.exp _)] using
      (((hasDerivAt_id s).const_mul rate).exp)
  have hVD : deriv displacement = fun s => rate * displacement s :=
    funext fun s => (hV s).deriv
  refine ⟨rate,hRate,displacement,hV,?_,?_⟩
  · intro s
    rw [hVD]
    have h := (hV s).const_mul rate
    change HasDerivAt (fun t => rate * displacement t) (k * displacement s) s
    have hRateSq : rate * rate = k := by simpa [pow_two,rate] using Real.sq_sqrt hk.le
    simpa only [← mul_assoc,hRateSq] using h
  · exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hRate)


end

end MathLibrary.MathematicalRelativity
