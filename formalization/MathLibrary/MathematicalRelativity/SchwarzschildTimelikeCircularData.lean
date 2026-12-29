import MathLibrary.MathematicalRelativity.SchwarzschildCircularOrbits
import Mathlib.Analysis.Calculus.DerivativeTest

/-! # The actual timelike circular geodesic data -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter Set
open scoped Topology

/-- Radial differentiation at fixed angular momentum for the timelike
normalization of the equatorial metric.
Math Workspace anchor: h-7c7653851280a155 -/
theorem schwarzschild_timelike_potential_hasDerivAt (M ℓ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (schwarzschildEffectivePotential M 1 ℓ)
      (2 * M / r ^ 2 + 2 * ℓ ^ 2 * (3 * M - r) / r ^ 4) r := by
  convert schwarzschild_effective_potential_hasDerivAt M 1 ℓ hr using 1
  unfold schwarzschildF
  field_simp
  ring

/-- The two circular equations give exactly the stated timelike parameters
and make the lower radius condition necessary.
Math Workspace anchor: h-7c7653851280a155 -/
theorem schwarzschild_timelike_circular_conditions {M r e ℓ : ℝ} (hM : 0 < M)
    (hr : 2 * M < r) :
    (deriv (schwarzschildEffectivePotential M 1 ℓ) r = 0 ∧
      schwarzschildEffectivePotential M 1 ℓ r = e ^ 2) ↔
    3 * M < r ∧ ℓ ^ 2 = M * r ^ 2 / (r - 3 * M) ∧
      e ^ 2 = (r - 2 * M) ^ 2 / (r * (r - 3 * M)) := by
  let V := schwarzschildEffectivePotential M 1 ℓ
  have hR : 0 < r := (show 0 < 2 * M by positivity).trans hr
  have hD := (schwarzschild_timelike_potential_hasDerivAt M ℓ hR.ne').deriv
  have hDerivative :
      deriv V r = 0 ↔ ℓ ^ 2 * (r - 3 * M) = M * r ^ 2 := by
    constructor
    · intro h
      rw [hD] at h
      field_simp at h
      linarith only [h]
    · intro h
      rw [hD]
      field_simp
      linarith only [h]
  have hValue (hGap : 3 * M < r) (hL : ℓ ^ 2 = M * r ^ 2 / (r - 3 * M)) :
      V r = (r - 2 * M) ^ 2 / (r * (r - 3 * M)) := by
    change schwarzschildEffectivePotential M 1 ℓ r = _
    unfold schwarzschildEffectivePotential schwarzschildF
    rw [hL]
    generalize hd : r - 3 * M = d
    have hDen : d ≠ 0 := hd ▸ (sub_pos.mpr hGap).ne'
    field_simp [hR.ne',hDen]
    rw [← hd]
    ring
  constructor
  · rintro ⟨h0,hE⟩
    have hEq := hDerivative.1 h0
    have hGap : 3 * M < r := by
      by_contra! ht
      have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ℓ) (sub_nonpos.mpr ht)
      have hp : 0 < M * r ^ 2 := by positivity
      linarith only [hEq,hn,hp]
    have hL := (eq_div_iff (sub_pos.mpr hGap).ne').2 hEq
    exact ⟨hGap,hL,hE.symm.trans (hValue hGap hL)⟩
  · rintro ⟨hGap,hL,hE⟩
    exact ⟨hDerivative.2 ((eq_div_iff (sub_pos.mpr hGap).ne').1 hL),
      (hValue hGap hL).trans hE.symm⟩

/-- A genuine exterior timelike geodesic with zero radial velocity and
acceleration has the circular radius and parameters.
Math Workspace anchor: h-7c7653851280a155 -/
theorem schwarzschild_timelike_circle_actual_data {M s : ℝ} (hM : 0 < M)
    (X : SchwarzschildEquatorialCurve) (hGeo : IsSchwarzschildEquatorialAffineAt M X s)
    (hClock : schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 1)
    (hRest : deriv X.radius s = 0) (hNoAccel : HasDerivAt (deriv X.radius) 0 s) :
    let r := X.radius s
    let e := schwarzschildEquatorialEnergy M X s
    let ℓ := schwarzschildEquatorialAngularMomentum X s
    3 * M < r ∧ ℓ ^ 2 = M * r ^ 2 / (r - 3 * M) ∧
      e ^ 2 = (r - 2 * M) ^ 2 / (r * (r - 3 * M)) := by
  intro r e ℓ
  have hMom := (schwarzschild_equatorial_euler_lagrange_iff hM X hGeo.exterior).1 hGeo.euler_lagrange
  have hEq := schwarzschild_equatorial_radial_motion hM X hGeo.exterior hGeo.radius_diff hClock
  have hAcc := (hEq.2.1 hMom.2.2).unique hNoAccel
  apply (schwarzschild_timelike_circular_conditions hM hGeo.exterior).1
  refine ⟨by linarith only [hAcc],?_⟩
  simpa only [hRest,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_add] using hEq.1

/-- The circular timelike parameters yield a real future affine path
parametrized in unit proper time.
Math Workspace anchor: h-7c7653851280a155 -/
theorem schwarzschild_timelike_circle_exists {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) :
    ∃ X : SchwarzschildEquatorialCurve, (∀ s, X.radius s = r) ∧
      ∀ s, IsSchwarzschildEquatorialAffineAt M X s ∧
        schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 1 ∧
        0 < schwarzschildEquatorialEnergy M X s := by
  let e := Real.sqrt ((r - 2 * M) ^ 2 / (r * (r - 3 * M)))
  let ℓ := Real.sqrt (M * r ^ 2 / (r - 3 * M))
  have hR : 0 < r := (show 0 < 3 * M by positivity).trans hr
  have hE : 0 < 2 * M := by positivity
  have hExterior : 2 * M < r := (show 2 * M < 3 * M by linarith).trans hr
  have hGap : 0 < r - 3 * M := sub_pos.mpr hr
  have hF : 0 < r - 2 * M := sub_pos.mpr hExterior
  have he : 0 < e := Real.sqrt_pos.mpr (by positivity)
  have hℓ : ℓ ^ 2 = M * r ^ 2 / (r - 3 * M) := Real.sq_sqrt (by positivity)
  have hE2 : e ^ 2 = (r - 2 * M) ^ 2 / (r * (r - 3 * M)) := Real.sq_sqrt (by positivity)
  obtain ⟨hStationary,hEnergy⟩ := (schwarzschild_timelike_circular_conditions hM hExterior).2 ⟨hr,hℓ,hE2⟩
  refine ⟨schwarzschildConstantRadiusCurve M r e ℓ 0 0,fun _ => rfl,fun s => ?_⟩
  obtain ⟨hGeo,hNorm,hRead,_⟩ := schwarzschild_constant_radius_geodesic hM hExterior hEnergy hStationary 0 0 s
  exact ⟨hGeo,hNorm,by rw [hRead]; exact he⟩

/-- The second derivative at fixed angular momentum, computed before
using the circular data.
Math Workspace anchor: h-7c7653851280a155 -/
theorem schwarzschild_timelike_potential_second_hasDerivAt (M ℓ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv (schwarzschildEffectivePotential M 1 ℓ))
      (-(4 * M / r ^ 3) + 6 * ℓ ^ 2 * (r - 4 * M) / r ^ 5) r := by
  let f := fun u : ℝ => 2 * M / u ^ 2 + 2 * ℓ ^ 2 * (3 * M - u) / u ^ 4
  have hMass := (hasDerivAt_const r (2 * M)).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr)
  have hNumerator := ((hasDerivAt_id r).const_sub (3 * M)).const_mul (2 * ℓ ^ 2)
  have hRotation := hNumerator.div (hasDerivAt_pow 4 r) (pow_ne_zero 4 hr)
  have hF : HasDerivAt f (-(4 * M / r ^ 3) + 6 * ℓ ^ 2 * (r - 4 * M) / r ^ 5) r := by
    convert hMass.add hRotation using 1
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul, zero_sub]
    field_simp
    ring
  apply hF.congr_of_eventuallyEq
  filter_upwards [continuousAt_id.eventually_ne hr] with u hu
  exact (schwarzschild_timelike_potential_hasDerivAt M ℓ hu).deriv

/-- On the actual circular parameters the timelike curvature has the
announced change of sign at six masses.
Math Workspace anchor: h-7c7653851280a155 -/
theorem schwarzschild_timelike_circular_curvature {M ℓ r : ℝ} (hM : 0 < M)
    (hr : 3 * M < r) (hL : ℓ ^ 2 = M * r ^ 2 / (r - 3 * M)) :
    deriv (deriv (schwarzschildEffectivePotential M 1 ℓ)) r =
      2 * M * (r - 6 * M) / (r ^ 3 * (r - 3 * M)) := by
  have hR : 0 < r := (show 0 < 3 * M by positivity).trans hr
  have hGap : 0 < r - 3 * M := sub_pos.mpr hr
  rw [(schwarzschild_timelike_potential_second_hasDerivAt M ℓ hR.ne').deriv,hL]
  generalize hd : r - 3 * M = d
  have hd0 : d ≠ 0 := hd ▸ hGap.ne'
  field_simp [hR.ne',hd0]
  rw [← hd]
  ring

/-- For the marginal angular momentum the first derivative has the
exact double zero of the source calculation.
Math Workspace anchor: h-7c7653851280a155 -/
theorem schwarzschild_timelike_marginal_derivative {M ℓ r : ℝ} (hr : r ≠ 0)
    (hL : ℓ ^ 2 = 12 * M ^ 2) :
    deriv (schwarzschildEffectivePotential M 1 ℓ) r =
      2 * M * (r - 6 * M) ^ 2 / r ^ 4 := by
  rw [(schwarzschild_timelike_potential_hasDerivAt M ℓ hr).deriv,hL]
  field_simp
  ring

/-- The marginal circular potential is increasing through its stationary
point at six masses.
Math Workspace anchor: h-7c7653851280a155 -/
theorem schwarzschild_timelike_marginal_crosses {M ℓ : ℝ} (hM : 0 < M)
    (hL : ℓ ^ 2 = 12 * M ^ 2) :
    (∀ r ∈ Ioo (2 * M) (6 * M), schwarzschildEffectivePotential M 1 ℓ r <
      schwarzschildEffectivePotential M 1 ℓ (6 * M)) ∧
      ∀ r > 6 * M, schwarzschildEffectivePotential M 1 ℓ (6 * M) <
        schwarzschildEffectivePotential M 1 ℓ r := by
  let V := schwarzschildEffectivePotential M 1 ℓ
  have hC (r : ℝ) (hr : 0 < r) : ContinuousAt V r :=
    (schwarzschild_timelike_potential_hasDerivAt M ℓ hr.ne').continuousAt
  have hPos (r : ℝ) (hr : 0 < r) (hApart : r ≠ 6 * M) : 0 < deriv V r := by
    rw [show deriv V r = _ from schwarzschild_timelike_marginal_derivative hr.ne' hL]
    exact div_pos (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hApart))) (by positivity)
  have hSix : 0 < 6 * M := by positivity
  constructor
  · intro r hr
    have hr' : 0 < r := (show 0 < 2 * M by positivity).trans hr.1
    have hMono : StrictMonoOn V (Icc r (6 * M)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun u hu => (hC u (hr'.trans_le hu.1)).continuousWithinAt)
      intro u hu
      rw [interior_Icc] at hu
      exact hPos u (hr'.trans hu.1) hu.2.ne
    exact hMono ⟨le_rfl,hr.2.le⟩ ⟨hr.2.le,le_rfl⟩ hr.2
  · intro r hr
    have hMono : StrictMonoOn V (Icc (6 * M) r) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun u hu => (hC u (hSix.trans_le hu.1)).continuousWithinAt)
      intro u hu
      rw [interior_Icc] at hu
      exact hPos u (hSix.trans hu.1) hu.1.ne'
    exact hMono ⟨le_rfl,hr.le⟩ ⟨hr.le,le_rfl⟩ hr

/-- The unit proper-time marginal orbit has the stated energy and absolute
angular momentum, with zero radial linearized frequency.
Math Workspace anchor: h-361d0907dc289b9e -/
theorem schwarzschild_timelike_six_mass_readouts {M e ℓ : ℝ} (hM : 0 < M) (he : 0 < e)
    (hStationary : deriv (schwarzschildEffectivePotential M 1 ℓ) (6 * M) = 0)
    (hEnergy : schwarzschildEffectivePotential M 1 ℓ (6 * M) = e ^ 2) :
    e = 2 * Real.sqrt 2 / 3 ∧ |ℓ| = 2 * Real.sqrt 3 * M ∧
      Real.sqrt (deriv (deriv (schwarzschildEffectivePotential M 1 ℓ)) (6 * M) / 2) = 0 := by
  obtain ⟨hr,hL,hE⟩ := (schwarzschild_timelike_circular_conditions hM (r := 6 * M) (by linarith)).1
    ⟨hStationary,hEnergy⟩
  have hLSq : ℓ ^ 2 = 12 * M ^ 2 := by
    rw [hL]
    field_simp
    ring
  have hESq : e ^ 2 = 8 / 9 := by
    rw [hE]
    field_simp
    ring
  have hEVal : (2 * Real.sqrt 2 / 3) ^ 2 = (8 / 9 : ℝ) := by
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hLVal : (2 * Real.sqrt 3 * M) ^ 2 = 12 * M ^ 2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  refine ⟨(sq_eq_sq₀ he.le (by positivity)).1 (hESq.trans hEVal.symm),
    (sq_eq_sq₀ (abs_nonneg _) (by positivity)).1 (by rw [sq_abs,hLSq,hLVal]),?_⟩
  rw [schwarzschild_timelike_circular_curvature hM hr hL,sub_self,mul_zero,zero_div,zero_div,Real.sqrt_zero]

/-- The radial acceleration of the actual marginal effective potential
has zero linearization at the circular radius.
Math Workspace anchor: h-361d0907dc289b9e -/
theorem schwarzschild_timelike_marginal_radial_linearization {M ℓ : ℝ} (hM : 0 < M)
    (hMoment : ℓ ^ 2 = 12 * M ^ 2) :
    HasDerivAt (fun r => -deriv (schwarzschildEffectivePotential M 1 ℓ) r / 2) 0 (6 * M) := by
  have hR : 0 < 6 * M := by positivity
  have hD := schwarzschild_timelike_potential_second_hasDerivAt M ℓ hR.ne'
  have hCurv : -(4 * M / (6 * M) ^ 3) + 6 * ℓ ^ 2 * (6 * M - 4 * M) / (6 * M) ^ 5 = 0 := by
    rw [hMoment]
    field_simp
    ring
  rw [hCurv] at hD
  simpa only [neg_zero,zero_div] using hD.neg.div_const 2

/-- The exact energy-minus-one rule for every true candidate circular
timelike orbit.
Math Workspace anchor: h-5669c453b1658600 -/
theorem schwarzschild_timelike_circular_energy_difference {M e r : ℝ} (hM : 0 < M) (hr : 3 * M < r)
    (he : e ^ 2 = (r - 2 * M) ^ 2 / (r * (r - 3 * M))) :
    e ^ 2 - 1 = M * (4 * M - r) / (r * (r - 3 * M)) ∧
      (e ^ 2 < 1 ↔ 4 * M < r) ∧ (e ^ 2 = 1 ↔ r = 4 * M) ∧ (1 < e ^ 2 ↔ r < 4 * M) := by
  have hR : 0 < r := (show 0 < 3 * M by positivity).trans hr
  have hGap : 0 < r - 3 * M := sub_pos.mpr hr
  have hDen : 0 < r * (r - 3 * M) := mul_pos hR hGap
  have hEq : e ^ 2 - 1 = M * (4 * M - r) / (r * (r - 3 * M)) := by
    rw [he]
    generalize hd : r - 3 * M = d
    have hd0 : d ≠ 0 := hd ▸ hGap.ne'
    field_simp [hR.ne',hd0]
    rw [← hd]
    ring
  refine ⟨hEq,?_,?_,?_⟩
  · rw [← sub_neg, hEq, div_lt_iff₀ hDen, zero_mul]
    constructor
    · intro h
      have h' : 4 * M - r < 0 := (mul_lt_mul_iff_right₀ hM).1 (by simpa only [mul_zero] using h)
      exact sub_neg.mp h'
    · intro h
      simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hM).2 (sub_neg.mpr h)
  · constructor
    · intro h
      have hn : M * (4 * M - r) / (r * (r - 3 * M)) = 0 := by rw [← hEq,h,sub_self]
      have hNum := (div_eq_zero_iff.mp hn).resolve_right hDen.ne'
      have hGapZero := (mul_eq_zero.mp hNum).resolve_left hM.ne'
      linarith only [hGapZero]
    · intro h
      have hZero : M * (4 * M - r) / (r * (r - 3 * M)) = 0 := by rw [h,sub_self,mul_zero,zero_div]
      linarith only [hEq,hZero]
  · rw [← sub_pos, hEq, lt_div_iff₀ hDen, zero_mul]
    constructor
    · intro h
      have h' : 0 < 4 * M - r := (mul_lt_mul_iff_right₀ hM).1 (by simpa only [mul_zero] using h)
      exact sub_pos.mp h'
    · intro h
      exact mul_pos hM (sub_pos.mpr h)

/-- The timelike radial potential approaches one at arbitrarily large
exterior radii.
Math Workspace anchor: h-5669c453b1658600 -/
theorem schwarzschild_timelike_potential_at_infinity {M : ℝ} (hM : 0 < M) (ℓ : ℝ) :
    Tendsto (schwarzschildEffectivePotential M 1 ℓ) atTop (𝓝 1) := by
  have hInv : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hF : Tendsto (schwarzschildF (2 * M)) atTop (𝓝 1) := by
    simpa only [mul_zero,sub_zero,schwarzschildF,div_eq_mul_inv] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := 2 * M)).mul hInv)
  have hZero := (schwarzschild_null_potential_endpoints hM ℓ).2.2.2
  have hEq : schwarzschildEffectivePotential M 1 ℓ =
      fun r => schwarzschildF (2 * M) r + schwarzschildEffectivePotential M 0 ℓ r := by
    funext r
    simp [schwarzschildEffectivePotential]
    ring
  rw [hEq]
  simpa only [add_zero] using hF.add hZero

/-- A fixed timelike energy strictly below one excludes all sufficiently
large radii from any trajectory satisfying the genuine radial equation.
Math Workspace anchor: h-5669c453b1658600 -/
theorem schwarzschild_timelike_far_radius_forbidden {M e : ℝ} (hM : 0 < M)
    (hBound : e ^ 2 < 1) (ℓ : ℝ) :
    ∃ R > 2 * M, ∀ r ≥ R, e ^ 2 < schwarzschildEffectivePotential M 1 ℓ r := by
  have hNear : ∀ᶠ r in atTop, e ^ 2 < schwarzschildEffectivePotential M 1 ℓ r :=
    (schwarzschild_timelike_potential_at_infinity hM ℓ).eventually (Ioi_mem_nhds hBound)
  obtain ⟨A,hA⟩ := eventually_atTop.1 hNear
  let R := max (2 * M + 1) A
  exact ⟨R,(show 2 * M < 2 * M + 1 by linarith).trans_le (le_max_left _ _),
    fun r hr => hA r ((le_max_right _ _).trans hr)⟩

private theorem strict_timelike_well_from_derivatives {f : ℝ → ℝ} {lower r₀ : ℝ}
    (hExterior : lower < r₀) (hCont : ContinuousOn f (Ioi lower))
    (hStat : deriv f r₀ = 0) (hCurv : 0 < deriv (deriv f) r₀) :
    ∃ d > 0, lower < r₀ - d ∧ ∀ r ∈ Icc (r₀ - d) (r₀ + d), r ≠ r₀ → f r₀ < f r := by
  have hSigns := eventually_nhdsWithin_sign_eq_of_deriv_pos hCurv hStat
  have hFinite : ∀ᶠ r in 𝓝 r₀, lower < r := Ioi_mem_nhds hExterior
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (hFinite.and hSigns)
  let d := δ / 2
  have hd : 0 < d := half_pos hδ
  have hdδ : d < δ := half_lt_self hδ
  have hLocal (r : ℝ) (hr : r ∈ Icc (r₀ - d) (r₀ + d)) :=
    hBall (show r ∈ Metric.ball r₀ δ by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [hr.1,hr.2])
  have hAbove : lower < r₀ - d := (hLocal (r₀ - d) ⟨le_rfl,by linarith⟩).1
  have hNeg (r : ℝ) (hr : r ∈ Ioo (r₀ - d) r₀) : deriv f r < 0 := by
    have h := (hLocal r ⟨hr.1.le,by linarith [hr.2]⟩).2
    rw [sign_neg (sub_neg.mpr hr.2)] at h
    exact sign_eq_neg_one_iff.mp h
  have hPos (r : ℝ) (hr : r ∈ Ioo r₀ (r₀ + d)) : 0 < deriv f r := by
    have h := (hLocal r ⟨by linarith [hr.1],hr.2.le⟩).2
    rw [sign_pos (sub_pos.mpr hr.1)] at h
    exact sign_eq_one_iff.mp h
  have hLo : StrictAntiOn f (Icc (r₀ - d) r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hCont.mono fun r hr => hAbove.trans_le hr.1)
    simpa only [interior_Icc] using hNeg
  have hHi : StrictMonoOn f (Icc r₀ (r₀ + d)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hCont.mono fun r hr => hExterior.trans_le hr.1)
    simpa only [interior_Icc] using hPos
  refine ⟨d,hd,hAbove,?_⟩
  intro r hr hne
  rcases hne.lt_or_gt with h | h
  · exact hLo ⟨hr.1,h.le⟩ ⟨by linarith,le_rfl⟩ h
  · exact hHi ⟨le_rfl,by linarith⟩ ⟨h.le,hr.2⟩ h

/-- At the circular timelike momenta there is a strict local well above
six masses and a strict local maximum between three and six masses.
Math Workspace anchor: h-7c7653851280a155 -/
theorem schwarzschild_timelike_circular_extrema {M r₀ ℓ : ℝ} (hM : 0 < M) (hr : 3 * M < r₀)
    (hL : ℓ ^ 2 = M * r₀ ^ 2 / (r₀ - 3 * M))
    (hStat : deriv (schwarzschildEffectivePotential M 1 ℓ) r₀ = 0) :
    let V := schwarzschildEffectivePotential M 1 ℓ
    (6 * M < r₀ → ∃ d > 0, 2 * M < r₀ - d ∧
      ∀ r ∈ Icc (r₀ - d) (r₀ + d), r ≠ r₀ → V r₀ < V r) ∧
    (r₀ < 6 * M → ∃ d > 0, 2 * M < r₀ - d ∧
      ∀ r ∈ Icc (r₀ - d) (r₀ + d), r ≠ r₀ → V r < V r₀) := by
  intro V
  have hEx : 2 * M < r₀ := (show 2 * M < 3 * M by linarith).trans hr
  have hR : 0 < r₀ := (show 0 < 3 * M by positivity).trans hr
  have hGap : 0 < r₀ - 3 * M := sub_pos.mpr hr
  have hCont : ContinuousOn V (Ioi (2 * M)) := by
    intro r hr
    have h : 0 < r := (show 0 < 2 * M by positivity).trans hr
    exact (schwarzschild_timelike_potential_hasDerivAt M ℓ h.ne').continuousAt.continuousWithinAt
  have hCurv : deriv (deriv V) r₀ = 2 * M * (r₀ - 6 * M) / (r₀ ^ 3 * (r₀ - 3 * M)) :=
    schwarzschild_timelike_circular_curvature hM hr hL
  constructor
  · intro h
    have hv : 0 < deriv (deriv V) r₀ := by
      rw [hCurv]
      exact div_pos (mul_pos (by positivity) (sub_pos.mpr h)) (by positivity)
    exact strict_timelike_well_from_derivatives hEx hCont hStat hv
  · intro h
    have hv : deriv (deriv V) r₀ < 0 := by
      rw [hCurv]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr h)) (by positivity)
    have hN : deriv (-V) r₀ = 0 := by
      rw [deriv.neg]
      change -deriv (schwarzschildEffectivePotential M 1 ℓ) r₀ = 0
      rw [hStat,neg_zero]
    have hDNeg : deriv (deriv (-V)) r₀ = -deriv (deriv V) r₀ := by
      have hEq : deriv (-V) = -deriv V := funext fun _ => deriv.neg
      rw [hEq,deriv.neg]
    have hNegCurv : 0 < deriv (deriv (-V)) r₀ := by rw [hDNeg]; exact neg_pos.mpr hv
    obtain ⟨d,hd,hDomain,hWell⟩ :=
      strict_timelike_well_from_derivatives (f := -V) hEx hCont.neg hN hNegCurv
    exact ⟨d,hd,hDomain,fun r hr hne => neg_lt_neg_iff.mp (hWell r hr hne)⟩

/-- The true radial equation traps all sufficiently near data of fixed
angular momentum and small conserved energy in an arbitrary radius
neighborhood of a stable circle.
Math Workspace anchor: h-7c7653851280a155 -/
theorem schwarzschild_timelike_well_traps {M r₀ ℓ : ℝ} (hM : 0 < M) (hr₀ : 6 * M < r₀)
    (hL : ℓ ^ 2 = M * r₀ ^ 2 / (r₀ - 3 * M))
    (hStat : deriv (schwarzschildEffectivePotential M 1 ℓ) r₀ = 0)
    (ε : ℝ) (hε : 0 < ε) :
    let V := schwarzschildEffectivePotential M 1 ℓ
    ∃ d > 0, ∃ bound > V r₀, ∀ (X : SchwarzschildEquatorialCurve) (a b : ℝ),
      a ≤ b →
      (∀ s ∈ Icc a b, IsSchwarzschildEquatorialAffineAt M X s) →
      (∀ s ∈ Icc a b, schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 1) →
      schwarzschildEquatorialAngularMomentum X a = ℓ →
      |X.radius a - r₀| < d → schwarzschildEquatorialEnergy M X a ^ 2 < bound →
      ∀ s ∈ Icc a b, |X.radius s - r₀| < ε := by
  intro V
  have hR : 3 * M < r₀ := (show 3 * M < 6 * M by linarith).trans hr₀
  obtain ⟨δ,hδ,_,hWell⟩ := (schwarzschild_timelike_circular_extrema hM hR hL hStat).1 hr₀
  let d := min δ ε / 2
  have hd : 0 < d := half_pos (lt_min hδ hε)
  have hdδ : d < δ := (half_lt_self (lt_min hδ hε)).trans_le (min_le_left _ _)
  have hdε : d < ε := (half_lt_self (lt_min hδ hε)).trans_le (min_le_right _ _)
  let left := r₀ - d
  let right := r₀ + d
  have hLeft : V r₀ < V left := hWell left (by dsimp [left]; constructor <;> linarith) (by dsimp [left]; linarith)
  have hRight : V r₀ < V right := hWell right (by dsimp [right]; constructor <;> linarith) (by dsimp [right]; linarith)
  let bound := min (V left) (V right)
  refine ⟨d,hd,bound,lt_min hLeft hRight,?_⟩
  intro X a b _ hGeo hClock hMoment hNear hEnergy s hs
  have hNearPair := abs_lt.mp hNear
  have hStartLeft : left < X.radius a := by dsimp [left]; linarith only [hNearPair.1]
  have hStartRight : X.radius a < right := by dsimp [right]; linarith only [hNearPair.2]
  have h₀ (u : ℝ) (hu : u ∈ Icc a b) : V (X.radius u) < bound := by
    have hx := (schwarzschild_equatorial_radial_equations hM X hGeo hClock u hu).2.2.1
    rw [hMoment] at hx
    change deriv X.radius u ^ 2 + V (X.radius u) = schwarzschildEquatorialEnergy M X a ^ 2 at hx
    linarith only [hx,hEnergy,sq_nonneg (deriv X.radius u)]
  have hClosed : ContinuousOn X.radius (Icc a s) := fun u hu =>
    (hGeo u (Icc_subset_Icc_right hs.2 hu)).radius_diff.continuousAt.continuousWithinAt
  have hLower : left < X.radius s := by
    by_contra! h
    obtain ⟨u,hu,hVal⟩ := intermediate_value_Icc' hs.1 hClosed
      (show left ∈ Icc (X.radius s) (X.radius a) from ⟨h,hStartLeft.le⟩)
    have ex := h₀ u (Icc_subset_Icc_right hs.2 hu)
    rw [hVal] at ex
    exact ex.not_ge (min_le_left _ _)
  have hUpper : X.radius s < right := by
    by_contra! h
    obtain ⟨u,hu,hVal⟩ := intermediate_value_Icc hs.1 hClosed
      (show right ∈ Icc (X.radius a) (X.radius s) from ⟨hStartRight.le,h⟩)
    have ex := h₀ u (Icc_subset_Icc_right hs.2 hu)
    rw [hVal] at ex
    exact ex.not_ge (min_le_right _ _)
  dsimp only [left,right] at hLower hUpper
  exact abs_lt.2 ⟨by linarith,by linarith⟩

/-- An energy below the asymptotic threshold restricts the actual radius
of every timelike geodesic segment with the same conserved data.
Math Workspace anchor: h-5669c453b1658600 -/
theorem schwarzschild_timelike_subunit_energy_bounded_radius {M a b : ℝ} (hM : 0 < M)
    (X : SchwarzschildEquatorialCurve)
    (hGeo : ∀ s ∈ Icc a b, IsSchwarzschildEquatorialAffineAt M X s)
    (hClock : ∀ s ∈ Icc a b,
      schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 1)
    (hBound : schwarzschildEquatorialEnergy M X a ^ 2 < 1) :
    ∃ R > 2 * M, ∀ s ∈ Icc a b, X.radius s < R := by
  obtain ⟨R,hR,hOuter⟩ := schwarzschild_timelike_far_radius_forbidden hM hBound
    (schwarzschildEquatorialAngularMomentum X a)
  refine ⟨R,hR,?_⟩
  intro s hs
  by_contra! h
  have hV := (schwarzschild_equatorial_radial_equations hM X hGeo hClock s hs).2.2.1
  linarith only [hV,hOuter (X.radius s) h,sq_nonneg (deriv X.radius s)]

/-- Between four and six masses the energy lies below its asymptotic
threshold while the constant-radius solution is at a strict radial
maximum of the fixed-angular-momentum potential.
Math Workspace anchor: h-5669c453b1658600 -/
theorem schwarzschild_timelike_subunit_circle_peak {M e ℓ r : ℝ} (hM : 0 < M)
    (hFour : 4 * M < r) (hSix : r < 6 * M)
    (hStat : deriv (schwarzschildEffectivePotential M 1 ℓ) r = 0)
    (hEnergy : schwarzschildEffectivePotential M 1 ℓ r = e ^ 2) :
    e ^ 2 < 1 ∧ ∃ d > 0, 2 * M < r - d ∧
      ∀ u ∈ Icc (r - d) (r + d), u ≠ r →
        schwarzschildEffectivePotential M 1 ℓ u < schwarzschildEffectivePotential M 1 ℓ r := by
  have hEx : 2 * M < r := (show 2 * M < 4 * M by linarith).trans hFour
  obtain ⟨hR,hL,hE⟩ := (schwarzschild_timelike_circular_conditions hM hEx).1 ⟨hStat,hEnergy⟩
  exact ⟨(schwarzschild_timelike_circular_energy_difference hM hR hE).2.1.mpr hFour,
    (schwarzschild_timelike_circular_extrema hM hR hL hStat).2 hSix⟩


end

end MathLibrary.MathematicalRelativity
