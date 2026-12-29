import MathLibrary.MathematicalRelativity.SchwarzschildDeflectionIntegral
import MathLibrary.MathematicalRelativity.SchwarzschildNullTurning

/-! # Actual null scattering at an exterior turning radius -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval

/-- The conserved impact parameter determined by an exterior turning radius.
Math Workspace anchor: h-1cf6daef4bd6b77c -/
def schwarzschildScatteringImpact (M r : ℝ) : ℝ := r / Real.sqrt (schwarzschildF (2 * M) r)

/-- The physical turning condition is equivalent to the exact positive
impact parameter at that radius.
Math Workspace anchor: h-1cf6daef4bd6b77c -/
theorem schwarzschild_scattering_impact_iff {M r e ℓ : ℝ} (hM : 0 < M)
    (hr : 3 * M < r) (he : 0 < e) (hℓ : 0 < ℓ) :
    schwarzschildEffectivePotential M 0 ℓ r = e ^ 2 ↔
      ℓ / e = schwarzschildScatteringImpact M r := by
  let F := schwarzschildF (2 * M) r
  have hF : 0 < F := schwarzschild_equatorial_F_pos hM (by linarith)
  have hR : 0 < r := (show 0 < 3 * M by positivity).trans hr
  have hs : 0 < Real.sqrt F := Real.sqrt_pos.mpr hF
  have hSq : (Real.sqrt F) ^ 2 = F := Real.sq_sqrt hF.le
  change F * (0 + ℓ ^ 2 / r ^ 2) = e ^ 2 ↔ ℓ / e = r / Real.sqrt F
  rw [zero_add]
  constructor
  · intro h
    apply (sq_eq_sq₀ (div_nonneg hℓ.le he.le) (div_nonneg hR.le hs.le)).1
    rw [div_pow,div_pow,hSq]
    field_simp [hF.ne',he.ne']
    field_simp [hR.ne'] at h
    linarith only [h]
  · intro h
    have hSqImpact := congrArg (fun u : ℝ => u ^ 2) h
    change (ℓ / e) ^ 2 = (r / Real.sqrt F) ^ 2 at hSqImpact
    rw [div_pow,div_pow,hSq] at hSqImpact
    field_simp [he.ne',hF.ne'] at hSqImpact
    field_simp [hR.ne']
    linarith only [hSqImpact]

/-- At exterior scattering roots an increasing closest radius increases the
impact parameter and decreases the total azimuth and deflection.
Math Workspace anchor: h-1cf6daef4bd6b77c -/
theorem schwarzschild_scattering_impact_monotonicity {M : ℝ} (hM : 0 < M) :
    (∀ r > 3 * M, HasDerivAt (schwarzschildScatteringImpact M)
      ((1 - 3 * M / r) / (Real.sqrt (schwarzschildF (2 * M) r)) ^ 3) r) ∧
    StrictMonoOn (schwarzschildScatteringImpact M) (Ioi (3 * M)) ∧
    StrictAntiOn (fun r => schwarzschildDeflectionAngle (2 * M / r)) (Ioi (3 * M)) := by
  have hDeriv (r : ℝ) (hr : 3 * M < r) : HasDerivAt (schwarzschildScatteringImpact M)
      ((1 - 3 * M / r) / (Real.sqrt (schwarzschildF (2 * M) r)) ^ 3) r := by
    let F := schwarzschildF (2 * M) r
    let S := Real.sqrt F
    have hR : 0 < r := (show 0 < 3 * M by positivity).trans hr
    have hF : 0 < F := schwarzschild_equatorial_F_pos hM (by linarith)
    have hS : 0 < S := Real.sqrt_pos.mpr hF
    have hD := (Real.hasDerivAt_sqrt hF.ne').comp r (schwarzschildF_hasDerivAt (2 * M) hR.ne')
    have hQuot := (hasDerivAt_id r).div hD hS.ne'
    change HasDerivAt (schwarzschildScatteringImpact M) _ r at hQuot
    convert hQuot using 1
    change (1 - 3 * M / r) / S ^ 3 = (1 * S - r * (1 / (2 * S) * (2 * M / r ^ 2))) / S ^ 2
    have hS2 : S ^ 2 = F := Real.sq_sqrt hF.le
    field_simp [hR.ne',hS.ne']
    unfold F schwarzschildF at hS2
    field_simp [hR.ne'] at hS2
    nlinarith only [hS2]
  refine ⟨hDeriv,?_,?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Ioi _)
    · exact fun r hr => (hDeriv r hr).continuousAt.continuousWithinAt
    · intro r hr
      have hr' := interior_subset hr
      have hR : 0 < r := (show 0 < 3 * M by positivity).trans hr'
      have hF := schwarzschild_equatorial_F_pos hM (show 2 * M < r by linarith [show 3 * M < r from hr'])
      rw [(hDeriv r hr').deriv]
      exact div_pos (sub_pos.mpr ((div_lt_one hR).2 hr')) (pow_pos (Real.sqrt_pos.mpr hF) 3)
  · intro r hr s hs hrs
    have hPos (u : ℝ) (hu : u ∈ Ioi (3 * M)) : 0 < u :=
      (show 0 < 3 * M by positivity).trans hu
    have hH (u : ℝ) (hu : u ∈ Ioi (3 * M)) : 2 * M / u ∈ Ico (0 : ℝ) (2 / 3) := by
      refine ⟨div_nonneg (by positivity) (hPos u hu).le, (div_lt_iff₀ (hPos u hu)).2 ?_⟩
      linarith [show 3 * M < u from hu]
    have hLt := div_lt_div_of_pos_left (show 0 < 2 * M by positivity) (hPos r hr) hrs
    have hA := schwarzschild_deflection_azimuth_strict_mono (hH s hs) (hH r hr) hLt
    exact sub_lt_sub_right hA _

/-- The actual scattering ray in the signed square-root coordinate, with
clock zero at its closest approach.
Math Workspace anchor: h-1cf6daef4bd6b77c -/
def schwarzschildNullScatteringOrbit (M e ℓ outer : ℝ) : SchwarzschildEquatorialCurve :=
  let radius := fun q : ℝ => outer + q ^ 2
  let speed := fun q => Real.sqrt (schwarzschildNullTurningFactor e ℓ outer (radius q)) / 2
  schwarzschildNullQuadratureCurve M e ℓ 0 radius speed univ

/-- The affine clock associated with the signed square-root radial coordinate.
Math Workspace anchor: h-1cf6daef4bd6b77c -/
def schwarzschildNullScatteringClock (e ℓ outer q : ℝ) : ℝ :=
  schwarzschildNullAffineClock
    (fun u => Real.sqrt (schwarzschildNullTurningFactor e ℓ outer (outer + u ^ 2)) / 2) 0 q

/-- The azimuthal increment on the real exterior ray between finite incoming
and outgoing radii equals the two truncated fixed-endpoint integrals.
Math Workspace anchor: h-1cf6daef4bd6b77c -/
theorem schwarzschild_scattering_finite_azimuth {M e ℓ outer R₁ R₂ : ℝ} (hM : 0 < M)
    (he : 0 < e) (hℓ : 0 < ℓ) (hOuter : 3 * M < outer)
    (hRoot : schwarzschildEffectivePotential M 0 ℓ outer = e ^ 2)
    (h₁ : outer < R₁) (h₂ : outer < R₂) :
    let h := 2 * M / outer
    let X := schwarzschildNullScatteringOrbit M e ℓ outer
    let clock := schwarzschildNullScatteringClock e ℓ outer
    let start := clock (Real.sqrt (R₁ - outer))
    let finish := clock (-Real.sqrt (R₂ - outer))
    let g := fun z => (Real.sqrt (schwarzschildDeflectionRadicand h z))⁻¹
    start < 0 ∧ 0 < finish ∧ X.radius start = R₁ ∧ X.radius 0 = outer ∧ X.radius finish = R₂ ∧
      deriv X.radius start < 0 ∧ deriv X.radius 0 = 0 ∧ 0 < deriv X.radius finish ∧
      (∀ s ∈ Icc start finish, IsSchwarzschildEquatorialAffineAt M X s ∧
        schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 0 ∧
        schwarzschildEquatorialEnergy M X s = e ∧ schwarzschildEquatorialAngularMomentum X s = ℓ) ∧
      X.azimuth finish - X.azimuth start =
        (∫ z in (outer / R₁)..1, g z) + ∫ z in (outer / R₂)..1, g z := by
  intro h X clock start finish g
  let q₁ := Real.sqrt (R₁ - outer)
  let q₂ := Real.sqrt (R₂ - outer)
  let radius := fun q : ℝ => outer + q ^ 2
  let H := schwarzschildNullTurningFactor e ℓ outer
  let speed := fun q => Real.sqrt (H (radius q)) / 2
  let density := fun q => (ℓ / radius q ^ 2) / speed q
  let z := fun q => outer / radius q
  let F := 1 - h
  have hO : 0 < outer := (show 0 < 3 * M by positivity).trans hOuter
  have hF : 0 < F := schwarzschild_equatorial_F_pos hM (by linarith)
  have hS : 0 < Real.sqrt F := Real.sqrt_pos.mpr hF
  have hR (q : ℝ) : 0 < radius q := by dsimp [radius]; positivity
  have hH (q : ℝ) : 0 < H (radius q) := schwarzschild_null_turning_factor_positive hM hℓ.ne' hOuter
    (by dsimp [radius]; linarith only [sq_nonneg q]) hRoot
  have hSpeed (q : ℝ) : 0 < speed q := half_pos (Real.sqrt_pos.mpr (hH q))
  have hQ₁ : 0 < q₁ := Real.sqrt_pos.mpr (sub_pos.mpr h₁)
  have hQ₂ : 0 < q₂ := Real.sqrt_pos.mpr (sub_pos.mpr h₂)
  have hImpact := (schwarzschild_scattering_impact_iff hM hOuter he hℓ).1 hRoot
  have hL : ℓ = e * outer / Real.sqrt F := by
    change ℓ / e = outer / Real.sqrt F at hImpact
    rw [eq_div_iff hS.ne']
    field_simp [he.ne'] at hImpact
    linarith only [hImpact]
  have hLSq : ℓ ^ 2 = e ^ 2 * outer ^ 2 / F := by rw [hL,div_pow,mul_pow,Real.sq_sqrt hF.le]
  have hRootFactor (q : ℝ) : e ^ 2 * schwarzschildDeflectionRadicand h (z q) =
      F * (q ^ 2 * H (radius q)) := by
    have hEnergy := schwarzschild_null_turning_factorization (r := radius q) hO.ne' (hR q).ne' hRoot
    have hDisp : radius q - outer = q ^ 2 := by dsimp [radius]; ring
    rw [hDisp] at hEnergy
    rw [← hEnergy]
    unfold schwarzschildDeflectionRadicand schwarzschildEffectivePotential schwarzschildF
    rw [zero_add,hLSq]
    dsimp only [z]
    generalize hr : radius q = r
    have hrne : r ≠ 0 := hr ▸ (hR q).ne'
    field_simp [hF.ne',hrne,hO.ne']
    dsimp [F,h]
    field_simp [hO.ne']
    ring
  have hSqrt (q : ℝ) (hq : 0 < q) :
      Real.sqrt (schwarzschildDeflectionRadicand h (z q)) = Real.sqrt F * q * Real.sqrt (H (radius q)) / e := by
    have hRad : schwarzschildDeflectionRadicand h (z q) = F * (q ^ 2 * H (radius q)) / e ^ 2 :=
      (eq_div_iff (pow_ne_zero 2 he.ne')).2 (by rw [mul_comm]; exact hRootFactor q)
    rw [hRad,Real.sqrt_div (mul_nonneg hF.le (mul_nonneg (sq_nonneg q) (hH q).le)),
      Real.sqrt_mul hF.le,Real.sqrt_mul (sq_nonneg q),
      Real.sqrt_sq hq.le,Real.sqrt_sq he.le,mul_assoc]
  have hDerivZ (q : ℝ) : HasDerivAt z (-(2 * outer * q) / radius q ^ 2) q := by
    have hRadius : HasDerivAt radius (2 * q) q := by
      simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,radius] using (hasDerivAt_pow 2 q).const_add outer
    have hZ := (hasDerivAt_const q outer).div hRadius (hR q).ne'
    convert hZ using 1
    ring
  have hSubstitution (v : ℝ) (hv : 0 < v) :
      (∫ q in (0 : ℝ)..v, density q) = ∫ u in (z v)..1, g u := by
    have hAt0 : z 0 = 1 := by simp [z,radius,hO.ne']
    have hZCont := continuous_iff_continuousAt.2 (fun q => (hDerivZ q).continuousAt)
    have hG := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (a := 0) (b := v) (g := g)
      hZCont.continuousOn (fun q _ => hDerivZ q) (by
        intro q hq
        rw [min_eq_left hv.le,max_eq_right hv.le] at hq
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (by positivity) hq.1.le)) (sq_nonneg _))
    rw [hAt0,intervalIntegral.integral_symm (a := z v) (b := 1)] at hG
    have hAE : (fun q => (g ∘ z) q * (-(2 * outer * q) / radius q ^ 2)) =ᵐ[volume.restrict (Ι 0 v)]
        fun q => -density q := by
      rw [uIoc_of_le hv.le]
      apply (ae_restrict_iff' measurableSet_Ioc).2
      apply ae_of_all volume
      intro q hq
      change (Real.sqrt (schwarzschildDeflectionRadicand h (z q)))⁻¹ * (-(2 * outer * q) / radius q ^ 2) =
        -(ℓ / radius q ^ 2 / (Real.sqrt (H (radius q)) / 2))
      rw [hSqrt q hq.1,hL]
      field_simp [he.ne',hS.ne',hq.1.ne',(hR q).ne',(Real.sqrt_pos.mpr (hH q)).ne']
    rw [intervalIntegral.integral_congr_ae_restrict hAE,intervalIntegral.integral_neg] at hG
    exact neg_inj.mp hG
  have hTurning := schwarzschild_null_turning_quadrature (q₀ := 0) hM hℓ.ne' hOuter hRoot
  have hAt0 : clock 0 = 0 := hTurning.1
  have hGeo (q : ℝ) : X.radius (clock q) = radius q ∧
      HasDerivAt X.radius (-speed q * (2 * q)) (clock q) ∧
      IsSchwarzschildEquatorialAffineAt M X (clock q) ∧
      schwarzschildEquatorialMetric M (X.radius (clock q)) (X.tangent (clock q)) (X.tangent (clock q)) = 0 ∧
      schwarzschildEquatorialEnergy M X (clock q) = e ∧ schwarzschildEquatorialAngularMomentum X (clock q) = ℓ :=
    hTurning.2.2.2 q
  have hR₁ : radius q₁ = R₁ := by dsimp [radius,q₁]; rw [Real.sq_sqrt (sub_nonneg.mpr h₁.le)]; ring
  have hR₂ : radius (-q₂) = R₂ := by dsimp [radius,q₂]; rw [neg_sq,Real.sq_sqrt (sub_nonneg.mpr h₂.le)]; ring
  have hR₂' : radius q₂ = R₂ := by simpa [radius,neg_sq] using hR₂
  have hSpeedC : Continuous speed := by
    have hC : Continuous radius := by dsimp [radius]; fun_prop
    have hN : Continuous (fun q => e ^ 2 * ((radius q) ^ 2 + outer * radius q + outer ^ 2) - ℓ ^ 2) := by
      fun_prop
    have hHr : Continuous (H ∘ radius) := hN.div (hC.pow 3) (fun q => pow_ne_zero 3 (hR q).ne')
    exact (Real.continuous_sqrt.comp hHr).div_const 2
  have hClock := schwarzschild_null_affine_clock_inverse (q₀ := 0) isOpen_univ
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ 0) hSpeedC.measurable hSpeedC.continuousOn (fun q _ => hSpeed q)
  have hInv (q : ℝ) : Function.invFunOn clock univ (clock q) = q := (hClock.2.2.2 q (mem_univ q)).1
  have hAz (q : ℝ) : X.azimuth (clock q) = -(∫ p in (0 : ℝ)..q, density p) := by
    change -(∫ p in (0 : ℝ)..Function.invFunOn clock univ (clock q), density p) = _
    rw [hInv]
  have hIncoming (q : ℝ) (hq : 0 < q) : deriv X.radius (clock q) < 0 := by
    rw [(hGeo q).2.1.deriv]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (hSpeed q)) (mul_pos (by norm_num) hq)
  have hOutgoing (q : ℝ) (hq : q < 0) : 0 < deriv X.radius (clock q) := by
    rw [(hGeo q).2.1.deriv]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (hSpeed q)) (by linarith)
  have hRest : deriv X.radius 0 = 0 := by
    have hv := (hGeo 0).2.1.deriv
    simpa only [hAt0,mul_zero] using hv
  have hEven (q : ℝ) : density (-q) = density q := by simp [density,speed,radius]
  have hSecond : (∫ p in (-q₂)..0, density p) = ∫ p in (0 : ℝ)..q₂, density p := by
    simpa only [zero_sub,hEven,sub_zero] using
      (intervalIntegral.integral_comp_sub_left (a := 0) (b := q₂) density 0).symm
  have hStart : start < 0 := by
    rw [← hAt0]
    exact hTurning.2.1 hQ₁
  have hFinish : 0 < finish := by
    rw [← hAt0]
    exact hTurning.2.1 (neg_lt_zero.mpr hQ₂)
  refine ⟨hStart,hFinish,(hGeo q₁).1.trans hR₁,?_,(hGeo (-q₂)).1.trans hR₂,hIncoming q₁ hQ₁,
    hRest,hOutgoing (-q₂) (neg_lt_zero.mpr hQ₂),?_,?_⟩
  · rw [← hAt0]
    simpa [radius] using (hGeo 0).1
  · intro s hs
    change s ∈ Icc (clock q₁) (clock (-q₂)) at hs
    obtain ⟨q,_,rfl⟩ := intermediate_value_Icc' (show -q₂ ≤ q₁ by linarith)
      (hTurning.2.2.1.continuousOn) hs
    exact (hGeo q).2.2
  · change X.azimuth (clock (-q₂)) - X.azimuth (clock q₁) = _
    rw [hAz,hAz,intervalIntegral.integral_symm (a := -q₂) (b := 0),neg_neg,sub_neg_eq_add,hSecond,add_comm,
      hSubstitution q₁ hQ₁,hSubstitution q₂ hQ₂]
    change (∫ u in (outer / radius q₁)..1, g u) + (∫ u in (outer / radius q₂)..1, g u) = _
    rw [hR₁,hR₂']

/-- The two radii can go independently to infinity. The finite null-ray
increments converge to the exact fixed-endpoint integral and deflection.
Math Workspace anchor: h-1cf6daef4bd6b77c -/
theorem schwarzschild_scattering_azimuth_at_infinity {ι : Type*} {l : Filter ι} {M e ℓ outer : ℝ}
    (hM : 0 < M) (he : 0 < e) (hℓ : 0 < ℓ) (hOuter : 3 * M < outer)
    (hRoot : schwarzschildEffectivePotential M 0 ℓ outer = e ^ 2)
    (R₁ R₂ : ι → ℝ) (h₁ : Tendsto R₁ l atTop) (h₂ : Tendsto R₂ l atTop) :
    let h := 2 * M / outer
    let X := schwarzschildNullScatteringOrbit M e ℓ outer
    let clock := schwarzschildNullScatteringClock e ℓ outer
    let azimuth := fun i => X.azimuth (clock (-Real.sqrt (R₂ i - outer))) -
      X.azimuth (clock (Real.sqrt (R₁ i - outer)))
    Tendsto azimuth l (𝓝 (schwarzschildDeflectionAzimuth h)) ∧
      Tendsto (fun i => azimuth i - Real.pi) l (𝓝 (schwarzschildDeflectionAngle h)) := by
  intro h X clock azimuth
  let g := fun z => (Real.sqrt (schwarzschildDeflectionRadicand h z))⁻¹
  let primitive := fun x => ∫ z in x..(1 : ℝ), g z
  have hO : 0 < outer := (show 0 < 3 * M by positivity).trans hOuter
  have hUpper : h < 2 / 3 := (div_lt_iff₀ hO).2 (by linarith only [hOuter])
  have hInt : IntegrableOn g (uIcc 0 1) volume := (intervalIntegrable_iff' (by finiteness)).1
    (schwarzschild_deflection_sine_substitution hUpper).1
  have hPrim : ContinuousOn primitive (uIcc 0 1) := intervalIntegral.continuousOn_primitive_interval_left hInt
  have hPrim0 := (hPrim 0 (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 1)).tendsto
  have hLeg (R : ι → ℝ) (hR : Tendsto R l atTop) :
      Tendsto (fun i => primitive (outer / R i)) l (𝓝 (primitive 0)) := by
    have hInv : Tendsto (fun r : ℝ => outer / r) atTop (𝓝 (0 : ℝ)) := by
      simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.const_mul outer)
    have hWidth : Tendsto (fun i => outer / R i) l (𝓝[(uIcc (0 : ℝ) 1)] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hInv.comp hR,?_⟩
      filter_upwards [hR.eventually (eventually_gt_atTop outer)] with i hi
      have hp : 0 < R i := hO.trans hi
      rw [uIcc_of_le zero_le_one]
      exact ⟨div_nonneg hO.le hp.le,(div_le_one hp).2 hi.le⟩
    exact hPrim0.comp hWidth
  have hEq : (fun i => primitive (outer / R₁ i) + primitive (outer / R₂ i)) =ᶠ[l] azimuth := by
    filter_upwards [h₁.eventually (eventually_gt_atTop outer), h₂.eventually (eventually_gt_atTop outer)] with i hi₁ hi₂
    have hFinite := schwarzschild_scattering_finite_azimuth hM he hℓ hOuter hRoot hi₁ hi₂
    rcases hFinite with ⟨_,_,_,_,_,_,_,_,_,hRead⟩
    exact hRead.symm
  have hTarget : primitive 0 + primitive 0 = schwarzschildDeflectionAzimuth h := by
    change (∫ z in (0 : ℝ)..1, g z) + (∫ z in (0 : ℝ)..1, g z) = 2 * ∫ z in (0 : ℝ)..1, g z
    ring
  have hLimit := ((hLeg R₁ h₁).add (hLeg R₂ h₂)).congr' hEq
  rw [hTarget] at hLimit
  have hπ : Tendsto (fun _ : ι => Real.pi) l (𝓝 Real.pi) := tendsto_const_nhds
  exact ⟨hLimit,hLimit.sub hπ⟩

/-- At four and six masses the physical impact parameters are the two
stated positive values. Both actual null rays turn and escape, and the
ray with closest approach at four masses has the greater deflection.
Math Workspace anchor: h-9436ef827cfda443 -/
theorem schwarzschild_four_six_mass_scattering {M : ℝ} (hM : 0 < M) :
    let b₄ := schwarzschildScatteringImpact M (4 * M)
    let b₆ := schwarzschildScatteringImpact M (6 * M)
    b₄ = 4 * Real.sqrt 2 * M ∧ b₆ = 3 * Real.sqrt 6 * M ∧
      3 * Real.sqrt 3 * M < b₄ ∧ 3 * Real.sqrt 3 * M < b₆ ∧ b₄ < b₆ ∧
      schwarzschildDeflectionAzimuth (2 * M / (6 * M)) < schwarzschildDeflectionAzimuth (2 * M / (4 * M)) ∧
      schwarzschildDeflectionAngle (2 * M / (6 * M)) < schwarzschildDeflectionAngle (2 * M / (4 * M)) ∧
      ∀ r ∈ ({4 * M, 6 * M} : Set ℝ), ∀ R₁ R₂, r < R₁ → r < R₂ →
        ∃ X : SchwarzschildEquatorialCurve, ∃ start finish : ℝ,
          start < 0 ∧ 0 < finish ∧ X.radius start = R₁ ∧ X.radius 0 = r ∧ X.radius finish = R₂ ∧
            deriv X.radius start < 0 ∧ deriv X.radius 0 = 0 ∧ 0 < deriv X.radius finish ∧
              ∀ s ∈ Icc start finish, IsSchwarzschildEquatorialAffineAt M X s ∧
                schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 0 := by
  intro b₄ b₆
  have h4 : 3 * M < 4 * M := by linarith
  have h6 : 3 * M < 6 * M := by linarith
  have h4F : schwarzschildF (2 * M) (4 * M) = (1 : ℝ) / 2 := by
    unfold schwarzschildF
    field_simp [hM.ne']
    norm_num
  have h6F : schwarzschildF (2 * M) (6 * M) = (2 : ℝ) / 3 := by
    unfold schwarzschildF
    field_simp [hM.ne']
    norm_num
  have hb₄ : b₄ = 4 * Real.sqrt 2 * M := by
    change 4 * M / Real.sqrt (schwarzschildF (2 * M) (4 * M)) = _
    rw [h4F,show (1 : ℝ) / 2 = 2⁻¹ by norm_num,Real.sqrt_inv,div_inv_eq_mul]
    ring
  have hb₆ : b₆ = 3 * Real.sqrt 6 * M := by
    change 6 * M / Real.sqrt (schwarzschildF (2 * M) (6 * M)) = _
    rw [h6F]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).1
    simp only [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    ring
  have hb₄sq : b₄ ^ 2 = 32 * M ^ 2 := by
    rw [hb₄,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hb₆sq : b₆ ^ 2 = 54 * M ^ 2 := by
    rw [hb₆,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    ring
  have hTc : (3 * Real.sqrt 3 * M) ^ 2 = 27 * M ^ 2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  have hPos4 : 0 < b₄ := by rw [hb₄]; positivity
  have hPos6 : 0 < b₆ := by rw [hb₆]; positivity
  have hTcPos : 0 ≤ 3 * Real.sqrt 3 * M := by positivity
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
  have hB4 : 3 * Real.sqrt 3 * M < b₄ := (sq_lt_sq₀ hTcPos hPos4.le).1 (by rw [hTc,hb₄sq]; linarith)
  have hB6 : 3 * Real.sqrt 3 * M < b₆ := (sq_lt_sq₀ hTcPos hPos6.le).1 (by rw [hTc,hb₆sq]; linarith)
  have hBlt : b₄ < b₆ := (sq_lt_sq₀ hPos4.le hPos6.le).1 (by rw [hb₄sq,hb₆sq]; linarith)
  have hCompare := (schwarzschild_scattering_impact_monotonicity hM).2.2 h4 h6 (by linarith : 4 * M < 6 * M)
  have hAngle : schwarzschildDeflectionAngle (2 * M / (6 * M)) <
      schwarzschildDeflectionAngle (2 * M / (4 * M)) := hCompare
  have hAzimuth : schwarzschildDeflectionAzimuth (2 * M / (6 * M)) <
      schwarzschildDeflectionAzimuth (2 * M / (4 * M)) := by
    simpa only [schwarzschildDeflectionAngle,sub_lt_sub_iff_right] using hAngle
  refine ⟨hb₄,hb₆,hB4,hB6,hBlt,hAzimuth,hAngle,?_⟩
  intro r hr R₁ R₂ h₁ h₂
  have hr3 : 3 * M < r := by
    simp only [mem_insert_iff,mem_singleton_iff] at hr
    rcases hr with rfl | rfl <;> assumption
  let b := schwarzschildScatteringImpact M r
  have hb : 0 < b := div_pos ((show 0 < 3 * M by positivity).trans hr3)
    (Real.sqrt_pos.mpr (schwarzschild_equatorial_F_pos hM (by linarith)))
  have hRoot := (schwarzschild_scattering_impact_iff hM hr3 (by norm_num : (0 : ℝ) < 1) hb).2 (by
    change b / 1 = b
    rw [div_one])
  have hFinite := schwarzschild_scattering_finite_azimuth hM (by norm_num : (0 : ℝ) < 1) hb hr3 hRoot h₁ h₂
  obtain ⟨hs,hf,hR₁,hR,hR₂,hVs,hV,hVf,hGeo,_⟩ := hFinite
  exact ⟨_,_,_,hs,hf,hR₁,hR,hR₂,hVs,hV,hVf,fun s hs => ⟨(hGeo s hs).1,(hGeo s hs).2.1⟩⟩

end

end MathLibrary.MathematicalRelativity
