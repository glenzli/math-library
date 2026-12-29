import MathLibrary.MathematicalRelativity.FLRWRedshiftCoordinate
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Actual cosmic-time and redshift readouts for the expanding FLRW two-thirds power law. -/

open Set MeasureTheory
open scoped Interval

namespace MathLibrary.MathematicalRelativity

/-- The scale factor in exercise 19.2, normalized at the observation epoch.
Math Workspace anchor: h-b5b03e1509f8ff83 -/
noncomputable def flrwPowerLawScale (obs t : ℝ) : ℝ := (t/obs) ^ (2/3 : ℝ)

/-- The actual cosmic-time Hubble rate of this scale factor.
Math Workspace anchor: h-b5b03e1509f8ff83 -/
theorem flrw_power_law_hubble {obs t : ℝ} (ho : 0 < obs) (ht : 0 < t) :
    flrwCosmicHubble (flrwPowerLawScale obs) t = 2/(3*t) := by
  have hx : 0 < t/obs := div_pos ht ho
  have hD := (Real.hasDerivAt_rpow_const (p := 2/3) (Or.inl hx.ne')).comp t
    ((hasDerivAt_id t).div_const obs)
  have hDer : HasDerivAt (flrwPowerLawScale obs)
      ((2/3) * (t/obs)^((2/3 : ℝ)-1) * (1/obs)) t := hD
  rw [flrwCosmicHubble, hDer.deriv, flrwPowerLawScale, Real.rpow_sub_one hx.ne']
  field_simp [(Real.rpow_pos_of_pos hx (2/3)).ne', hx.ne', ht.ne', ho.ne']

private theorem power_law_normalization {obs : ℝ} (ho : 0 < obs) :
    flrwPowerLawScale obs obs = 1 := by simp [flrwPowerLawScale, div_self ho.ne']

private theorem power_law_pos {obs t : ℝ} (ho : 0 < obs) (ht : 0 < t) :
    0 < flrwPowerLawScale obs t := Real.rpow_pos_of_pos (div_pos ht ho) _

private theorem power_law_smooth {obs t : ℝ} (ho : 0 < obs) (ht : 0 < t) :
    ContDiffAt ℝ 1 (flrwPowerLawScale obs) t := by
  exact (Real.contDiffAt_rpow_const_of_ne (p := 2/3) (div_pos ht ho).ne').comp t
    (contDiff_id.div_const obs).contDiffAt

private theorem power_law_cube (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (1/3 : ℝ))^3 = x := by
  calc
    (x ^ (1/3 : ℝ))^3 = (x ^ (1/3 : ℝ)) ^ (3 : ℝ) :=
      (Real.rpow_natCast _ 3).symm
    _ = x := by rw [← Real.rpow_mul hx]; norm_num

private theorem power_law_square (x : ℝ) (hx : 0 ≤ x) :
    x ^ (2/3 : ℝ) = (x ^ (1/3 : ℝ))^2 := by
  calc
    x ^ (2/3 : ℝ) = x ^ ((1/3 : ℝ)*2) := by norm_num
    _ = (x ^ (1/3 : ℝ))^2 := by rw [Real.rpow_mul hx, Real.rpow_two]

/-- The same Hubble rate expressed through the genuine redshift of the power-law scale.
Math Workspace anchor: h-b5b03e1509f8ff83 -/
theorem flrw_power_law_hubble_redshift {obs t : ℝ} (ho : 0 < obs) (ht : 0 < t) :
    flrwCosmicHubble (flrwPowerLawScale obs) t =
      (2/(3*obs)) * (Real.sqrt (1+flrwTemporalRedshift (flrwPowerLawScale obs) obs t))^3 := by
  let y : ℝ := (t/obs) ^ (1/3 : ℝ)
  have hx : 0 < t/obs := div_pos ht ho
  have hy : 0 < y := Real.rpow_pos_of_pos hx _
  have hc : y^3 = t/obs := power_law_cube _ hx.le
  have hs : flrwPowerLawScale obs t = y^2 := power_law_square _ hx.le
  have hz : 1+flrwTemporalRedshift (flrwPowerLawScale obs) obs t = 1/y^2 := by
    rw [flrwTemporalRedshift, power_law_normalization ho, hs]
    ring
  have hrt : Real.sqrt (1+flrwTemporalRedshift (flrwPowerLawScale obs) obs t) = y⁻¹ := by
    rw [hz, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, Real.sqrt_sq hy.le, one_div]
  rw [flrw_power_law_hubble ho ht, hrt, inv_pow, hc]
  field_simp [ho.ne', ht.ne']

/-- The explicit angular diameter distance as a function of measured redshift.
Math Workspace anchor: h-b5b03e1509f8ff83 -/
noncomputable def flrwPowerLawAngularDistance (H₀ z : ℝ) : ℝ :=
  2/(H₀*(1+z)) * (1-(Real.sqrt (1+z))⁻¹)

private theorem power_law_integral {H₀ z : ℝ} (hH : 0 < H₀) (hz : 0 ≤ z) :
    (∫ w in (0 : ℝ)..z, (H₀*(Real.sqrt (1+w))^3)⁻¹) =
      2/H₀ * (1-(Real.sqrt (1+z))⁻¹) := by
  let F : ℝ → ℝ := fun w => -(2/H₀) * (Real.sqrt (1+w))⁻¹
  have hDelta (w : ℝ) : HasDerivAt (fun v : ℝ => 1+v) 1 w := (hasDerivAt_id w).const_add 1
  have hDer (w : ℝ) (hw : w ∈ [[(0 : ℝ), z]]) :
      HasDerivAt F ((H₀*(Real.sqrt (1+w))^3)⁻¹) w := by
    have hw0 := (uIcc_of_le hz ▸ hw).1
    have hw1 : 0 < 1+w := by linarith
    have hS := Real.sqrt_pos.mpr hw1
    have hSd : HasDerivAt (fun v : ℝ => Real.sqrt (1+v)) (1/(2*Real.sqrt (1+w))) w := by
      simpa only [Function.comp_apply, mul_one] using
        (Real.hasDerivAt_sqrt hw1.ne').comp w (hDelta w)
    have h := (hSd.inv hS.ne').const_mul (-(2/H₀))
    convert h using 1
    field_simp [hH.ne', hS.ne']
  have hc : ContinuousOn (fun w => (H₀*(Real.sqrt (1+w))^3)⁻¹) [[(0 : ℝ), z]] := by
    apply (continuousOn_const.mul ((Real.continuous_sqrt.comp
      (continuous_const.add continuous_id)).continuousOn.pow 3)).inv₀
    intro w hw
    have hw0 := (uIcc_of_le hz ▸ hw).1
    change H₀ * (Real.sqrt (1+w))^3 ≠ 0
    exact (mul_pos hH (pow_pos (Real.sqrt_pos.mpr (by linarith)) 3)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDer hc.intervalIntegrable]
  simp [F]
  ring

/-- Starting from the actual redshift coordinate of equation 19.4, the physical flat angular
diameter distance of this scale reduces to the textbook closed form.
Math Workspace anchor: h-b5b03e1509f8ff83 -/
theorem flrw_power_law_distance {obs em : ℝ} (he : 0 < em) (h : em < obs)
    {sky : OpticalScreenMatrix} (hSky : sky.det ≠ 0) :
    let a := flrwPowerLawScale obs
    let z := flrwTemporalRedshift a obs em
    let χ := ∫ t in em..obs, (a t)⁻¹
    0 < z ∧ flrwAngularDiameterDistance (a em * flrwSpatialRadius .zero χ) sky =
      flrwPowerLawAngularDistance (2/(3*obs)) z := by
  let a := flrwPowerLawScale obs
  let z := flrwTemporalRedshift a obs
  let H₀ := 2/(3*obs)
  have ho := he.trans h
  have hH : 0 < H₀ := by dsimp [H₀]; positivity
  have hNorm : a obs = 1 := power_law_normalization ho
  have hA (t : ℝ) (ht : t ∈ Icc em obs) : 0 < a t ∧ 0 < deriv a t ∧ ContDiffAt ℝ 1 a t := by
    have ht0 := lt_of_lt_of_le he ht.1
    have ha := power_law_pos ho ht0
    have hRate := flrw_power_law_hubble ho ht0
    change deriv a t / a t = 2/(3*t) at hRate
    refine ⟨ha, ?_, power_law_smooth ho ht0⟩
    rw [div_eq_iff ha.ne'] at hRate
    rw [hRate]
    exact mul_pos (by positivity) ha
  obtain ⟨hzero, hanti, hmap, _⟩ := flrw_temporal_redshift_inverse h hA
  have hEm : em ∈ Icc em obs := ⟨le_rfl, h.le⟩
  have hObs : obs ∈ Icc em obs := ⟨h.le, le_rfl⟩
  have hz : 0 < z em := hzero ▸ hanti hEm hObs h
  obtain ⟨k, _, hkMap, hkLeft, hRead⟩ := flrw_distance_as_redshift h hA
  change MapsTo k (Icc 0 (z em)) (Icc em obs) at hkMap
  change ∀ t ∈ Icc em obs, k (z t) = t at hkLeft
  have hk := hkLeft em hEm
  have hR := hRead (z em) (hmap hEm)
  have hRewrite :
      (∫ w in (0 : ℝ)..z em, (flrwCosmicHubble a (k w))⁻¹) =
      ∫ w in (0 : ℝ)..z em, (H₀*(Real.sqrt (1+w))^3)⁻¹ := by
    apply intervalIntegral.integral_congr
    intro w hw
    have hm : w ∈ Icc 0 (z em) := uIcc_of_le hz.le ▸ hw
    change (flrwCosmicHubble (flrwPowerLawScale obs) (k w))⁻¹ = _
    rw [flrw_power_law_hubble_redshift ho (lt_of_lt_of_le he (hkMap hm).1)]
    have hkw : z (k w) = w := (hRead w hm).1
    change (H₀*(Real.sqrt (1+z (k w)))^3)⁻¹ = _
    rw [hkw]
  have hχeq := hR.2.1
  change (∫ t in k (z em)..obs, (a t)⁻¹) = (1/a obs) *
    (∫ w in 0..z em, (flrwCosmicHubble a (k w))⁻¹) at hχeq
  rw [hk, hNorm, one_div_one, one_mul, hRewrite, power_law_integral hH hz.le] at hχeq
  have hχpos : 0 < ∫ t in em..obs, (a t)⁻¹ := by
    rw [hχeq]
    have hs : 1 < Real.sqrt (1+z em) :=
      (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by nlinarith)
    have hi : (Real.sqrt (1+z em))⁻¹ < 1 := by
      simpa only [one_div, inv_one] using one_div_lt_one_div_of_lt zero_lt_one hs
    exact mul_pos (div_pos (by norm_num) hH) (sub_pos.mpr hi)
  have hPos : 0 < flrwSpatialRadius .zero (∫ t in k (z em)..obs, (a t)⁻¹) := by
    rw [hk, (flrw_spatial_profiles _).2.1]
    exact hχpos
  have hDA := hR.2.2 .zero sky hSky hPos
  rw [hk, hNorm, (flrw_spatial_profiles _).2.1] at hDA
  refine ⟨hz, ?_⟩
  rw [(flrw_spatial_profiles _).2.1]
  refine hDA.trans ?_
  change 1/(1+z em) * (∫ t in em..obs, (a t)⁻¹) = flrwPowerLawAngularDistance H₀ (z em)
  rw [hχeq]
  unfold flrwPowerLawAngularDistance
  field_simp [hH.ne', (by linarith : 0 < 1+z em).ne']

/-- The derivative used in the textbook after the change of variable x = √(1+z).
Math Workspace anchor: h-b5b03e1509f8ff83 -/
theorem flrw_power_law_shape_derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun w : ℝ => w⁻¹^2 - w⁻¹^3) ((3-2*x)/x^4) x := by
  have hi : HasDerivAt (fun w : ℝ => w⁻¹) (-1/x^2) x := (hasDerivAt_id x).inv hx.ne'
  convert (hi.pow 2).sub (hi.pow 3) using 1
  simp only [inv_eq_one_div]
  field_simp [hx.ne']
  have hInv₁ : x^2*x⁻¹ = x := by rw [pow_two, mul_assoc, mul_inv_cancel₀ hx.ne', mul_one]
  have hInv₂ : x^2*x⁻¹^2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx.ne', one_pow]
  calc
    3 - 2*x = -(x^2*x⁻¹*2) + x^2*x⁻¹^2*3 := by rw [hInv₁, hInv₂]; ring
    _ = _ := by ring

private theorem power_law_distance_shape {H₀ z : ℝ} (hH : 0 < H₀) (hz : 0 < z) :
    let x := Real.sqrt (1+z)
    flrwPowerLawAngularDistance H₀ z = (2/H₀) * ((x-1)/x^3) := by
  let x := Real.sqrt (1+z)
  have hs : x^2 = 1+z := Real.sq_sqrt (by linarith)
  have hx : 0 < x := Real.sqrt_pos.mpr (by linarith)
  change 2/(H₀*(1+z)) * (1-x⁻¹) = (2/H₀) * ((x-1)/x^3)
  rw [← hs]
  field_simp [hH.ne', hx.ne']

/-- Every positive redshift occurs at a positive emission time before the observer in this
model, so the optimizing redshift represents an actual distance.
Math Workspace anchor: h-b5b03e1509f8ff83 -/
theorem flrw_power_law_attains_redshift {obs z : ℝ} (ho : 0 < obs) (hz : 0 < z) :
    ∃ em ∈ Ioo 0 obs, flrwTemporalRedshift (flrwPowerLawScale obs) obs em = z := by
  let x := Real.sqrt (1+z)
  have hx : 1 < x := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by nlinarith)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hc : 1 < x^3 := one_lt_pow₀ hx (by decide)
  have hs : x^2 = 1+z := Real.sq_sqrt (by linarith)
  let em := obs / x^3
  have he0 : 0 < em := div_pos ho (pow_pos hx0 _)
  have he : em < obs := div_lt_self ho hc
  have hRatio : em/obs = (x^3)⁻¹ := by
    dsimp [em]
    field_simp [ho.ne', hx0.ne']
  have hY : (em/obs)^(1/3 : ℝ) = x⁻¹ := by
    rw [hRatio, Real.inv_rpow (pow_nonneg hx0.le _), ← Real.rpow_natCast x 3,
      ← Real.rpow_mul hx0.le]
    norm_num
  have hAs : flrwPowerLawScale obs em = (x⁻¹)^2 := by
    rw [flrwPowerLawScale, power_law_square _ (div_nonneg he0.le ho.le), hY]
  refine ⟨em, ⟨he0, he⟩, ?_⟩
  rw [flrwTemporalRedshift, power_law_normalization ho, hAs, one_div, inv_pow, inv_inv, hs]
  ring

/-- The angular distance has its unique positive-redshift maximum at z = 5/4, where a
fixed positive transverse size subtends its smallest linear angular scale.
Math Workspace anchor: h-b5b03e1509f8ff83 -/
theorem flrw_power_law_distance_maximum {H₀ z size : ℝ} (hH : 0 < H₀) (hz : 0 < z)
    (hSize : 0 < size) :
    let D := flrwPowerLawAngularDistance H₀
    0 < D z ∧ D z ≤ D (5/4) ∧ (D z = D (5/4) ↔ z = 5/4) ∧
      size / D (5/4) ≤ size / D z := by
  let D := flrwPowerLawAngularDistance H₀
  let x := Real.sqrt (1+z)
  have hx : 1 < x := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by nlinarith)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hs : x^2 = 1+z := Real.sq_sqrt (by linarith)
  have hD : D z = (2/H₀) * ((x-1)/x^3) := power_law_distance_shape hH hz
  have hOpt : Real.sqrt (1+5/4 : ℝ) = 3/2 := by
    rw [show (1+5/4 : ℝ) = (3/2 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hM := power_law_distance_shape hH (z := 5/4) (by norm_num)
  change D (5/4) = (2/H₀) * ((Real.sqrt (1+5/4)-1)/(Real.sqrt (1+5/4))^3) at hM
  rw [hOpt] at hM
  have hGap : D (5/4) - D z = (2/H₀) * ((2*x-3)^2 * (x+3)/(27*x^3)) := by
    rw [hM, hD]
    field_simp [hH.ne', hx0.ne']
    ring
  have hd0 : 0 < D z := by
    rw [hD]
    exact mul_pos (by positivity) (div_pos (sub_pos.mpr hx) (pow_pos hx0 _))
  have hGap0 : 0 ≤ D (5/4) - D z := hGap.symm ▸ (by positivity)
  have hLe := sub_nonneg.mp hGap0
  refine ⟨hd0, hLe, ?_, div_le_div_of_nonneg_left hSize.le hd0 hLe⟩
  constructor
  · intro hEq
    change D z = D (5/4) at hEq
    have hStar : 2*x-3 = 0 := by
      by_contra hn
      have hg : 0 < (2/H₀) * ((2*x-3)^2 * (x+3)/(27*x^3)) := by
        exact mul_pos (by positivity) (div_pos
          (mul_pos (sq_pos_of_ne_zero hn) (by positivity)) (by positivity))
      rw [hEq, sub_self] at hGap
      linarith
    have hx' : x = 3/2 := by linarith
    rw [hx'] at hs
    linarith
  · intro he
    rw [he]

end MathLibrary.MathematicalRelativity
