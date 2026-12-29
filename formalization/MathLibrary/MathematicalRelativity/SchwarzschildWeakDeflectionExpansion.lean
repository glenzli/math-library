import MathLibrary.MathematicalRelativity.SchwarzschildDeflectionMoments
import MathLibrary.MathematicalRelativity.SchwarzschildDeflectionTurning

/-! # Uniform second-order weak-field expansion and radius inversion -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval

/-- A quantified remainder for the inverse square root on the entire
weak-field interval, obtained by factoring its difference from the polynomial.
Math Workspace anchor: h-ee8fa992982abb95 -/
theorem schwarzschild_inverse_sqrt_cubic_remainder {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    |(Real.sqrt (1 - x))⁻¹ - (1 + x / 2 + 3 * x ^ 2 / 8)| ≤ 5 * x ^ 3 := by
  let S := Real.sqrt (1 - x)
  have hS : 0 < S := Real.sqrt_pos.mpr (by linarith [hx.2])
  have hSq : S ^ 2 = 1 - x := Real.sq_sqrt (by linarith [hx.2])
  have hLo : (1 : ℝ) / 2 ≤ S := (sq_le_sq₀ (by norm_num) hS.le).1 (by rw [hSq]; linarith [hx.2])
  have hHi : S ≤ 1 := (sq_le_sq₀ hS.le (by norm_num)).1 (by rw [hSq]; nlinarith [hx.1])
  have hS1 : 0 < 1 + S := by positivity
  have hX : x = 1 - S ^ 2 := by linarith only [hSq]
  have hN : 1 - S = x / (1 + S) := (eq_div_iff hS1.ne').2 (by nlinarith only [hSq])
  let numerator := 8 + 9 * S + 3 * S ^ 2
  let denominator := 8 * S * (1 + S) ^ 3
  have hEx : S⁻¹ - (1 + x / 2 + 3 * x ^ 2 / 8) = (1 - S) ^ 3 * numerator / (8 * S) := by
    rw [hX]
    dsimp only [numerator]
    field_simp [hS.ne']
    ring
  have hExact : S⁻¹ - (1 + x / 2 + 3 * x ^ 2 / 8) = x ^ 3 * numerator / denominator := by
    rw [hEx,hN,div_pow]
    unfold denominator
    field_simp [hS.ne',hS1.ne']
  have hNum : 0 ≤ numerator := by dsimp [numerator]; positivity
  have hDen : 0 < denominator := by dsimp [denominator]; positivity
  have hNumHi : numerator ≤ 20 := by
    have hSqLe : S ^ 2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ hS.le (by norm_num)).2 hHi
    dsimp [numerator]
    linarith only [hHi,hSqLe]
  have hDenLo : 4 ≤ denominator := by
    have hCube : (1 : ℝ) ≤ (1 + S) ^ 3 := by
      simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) (show 1 ≤ 1 + S by linarith) 3
    calc
      _ ≤ 8 * S := by linarith only [hLo]
      _ ≤ denominator := le_mul_of_one_le_right (by positivity) hCube
  change |S⁻¹ - (1 + x / 2 + 3 * x ^ 2 / 8)| ≤ _
  rw [hExact,abs_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg hx.1 3) hNum) hDen.le)]
  apply (div_le_iff₀ hDen).2
  have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx.1 3
  calc
    _ ≤ x ^ 3 * 20 := mul_le_mul_of_nonneg_left hNumHi hx3
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hDenLo (show 0 ≤ 5 * x ^ 3 by positivity)]

/-- The uniform Taylor remainder can be integrated with the exact weighted
coefficients. The error bound is cubic in the original dimensionless h.
Math Workspace anchor: h-ee8fa992982abb95 -/
theorem schwarzschild_deflection_h_expansion {h : ℝ} (hh : h ∈ Icc (0 : ℝ) (1 / 3)) :
    |schwarzschildDeflectionAngle h - (2 * h + (15 * Real.pi / 16 - 1) * h ^ 2)| ≤
      20 * Real.pi * h ^ 3 := by
  let b := Real.pi / 2
  let w := fun t => schwarzschildDeflectionWeight (Real.sin t)
  let f := fun t => schwarzschildDeflectionSmooth h (Real.sin t)
  let p := fun t => 1 + (h / 2) * w t + (3 * h ^ 2 / 8) * w t ^ 2
  have h₀ : 0 ≤ h := hh.1
  have hb : 0 < b := half_pos Real.pi_pos
  have hRange (t : ℝ) (ht : t ∈ Icc 0 b) : Real.sin t ∈ Icc (0 : ℝ) 1 := by
    have hTop : b ≤ Real.pi := by dsimp [b]; linarith [Real.pi_pos]
    exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hTop),Real.sin_le_one t⟩
  have hw : ContinuousOn w (Icc 0 b) := by
    have hDen : ContinuousOn (fun t => 1 + Real.sin t) (Icc 0 b) :=
      continuousOn_const.add Real.continuous_sin.continuousOn
    exact Real.continuous_sin.continuousOn.add
      (hDen.inv₀ (fun t ht => (show 0 < 1 + Real.sin t by linarith [(hRange t ht).1]).ne'))
  have hA : h < 2 / 3 := hh.2.trans_lt (by norm_num)
  have hf : ContinuousOn f (Icc 0 b) :=
    (schwarzschild_deflection_smooth_continuous hA).2.comp Real.continuous_sin.continuousOn hRange
  have hp : ContinuousOn p (Icc 0 b) :=
    (continuousOn_const.add (continuousOn_const.mul hw)).add (continuousOn_const.mul (hw.pow 2))
  have hI : IntervalIntegrable w volume 0 b := hw.intervalIntegrable_of_Icc hb.le
  have hII : IntervalIntegrable (fun t => w t ^ 2) volume 0 b := (hw.pow 2).intervalIntegrable_of_Icc hb.le
  have hPInt : (∫ t in (0 : ℝ)..b, p t) =
      b + h / 2 * schwarzschildDeflectionMoment 1 + 3 * h ^ 2 / 8 * schwarzschildDeflectionMoment 2 := by
    change (∫ t in (0 : ℝ)..b, (1 + h / 2 * w t) + 3 * h ^ 2 / 8 * w t ^ 2) = _
    have hConst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 b := intervalIntegrable_const
    rw [intervalIntegral.integral_add (hConst.add (hI.const_mul _)) (hII.const_mul _),
      intervalIntegral.integral_add intervalIntegrable_const (hI.const_mul _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    have h1 : (∫ t in (0 : ℝ)..b, w t) = schwarzschildDeflectionMoment 1 := by
      simpa only [pow_one] using (schwarzschild_deflection_moment_substitution 1).2.symm
    rw [h1,← (schwarzschild_deflection_moment_substitution 2).2,sub_zero,smul_eq_mul,mul_one]
  have hErrEq : schwarzschildDeflectionAngle h - (2 * h + (15 * Real.pi / 16 - 1) * h ^ 2) =
      2 * (∫ t in (0 : ℝ)..b, f t - p t) := by
    unfold schwarzschildDeflectionAngle
    rw [(schwarzschild_deflection_sine_substitution hA).2,
      intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc hb.le) (hp.intervalIntegrable_of_Icc hb.le),
      hPInt,schwarzschild_deflection_moments.1,schwarzschild_deflection_moments.2]
    change 2 * (∫ t in (0 : ℝ)..b, f t) - Real.pi - _ = _
    dsimp only [b]
    ring
  have hPoint (t : ℝ) (ht : t ∈ Icc 0 b) : ‖f t - p t‖ ≤ 20 * h ^ 3 := by
    obtain ⟨hLo,hHi,_⟩ := schwarzschild_deflection_weight_bounds (hRange t ht)
    have hw0 : 0 ≤ w t := zero_le_one.trans hLo
    have hX : h * w t ∈ Icc (0 : ℝ) (1 / 2) := by
      refine ⟨mul_nonneg h₀ hw0,?_⟩
      have hProd := mul_le_mul_of_nonneg_left hHi h₀
      change h * w t ≤ (1 : ℝ) / 2
      change h * w t ≤ h * (3 / 2) at hProd
      linarith only [hProd,hh.2]
    have hpEq : p t = 1 + (h * w t) / 2 + 3 * (h * w t) ^ 2 / 8 := by dsimp only [p]; ring
    rw [Real.norm_eq_abs,hpEq]
    exact (schwarzschild_inverse_sqrt_cubic_remainder hX).trans (by
      rw [mul_pow]
      have hWCube := pow_le_pow_left₀ hw0 hHi 3
      have hWCube4 : w t ^ 3 ≤ 4 := hWCube.trans (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_left hWCube4 (show 0 ≤ 5 * h ^ 3 by positivity)])
  have hEst := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => f t - p t) (a := 0) (b := b) (C := 20 * h ^ 3) (by
      intro t ht
      rw [uIoc_of_le hb.le] at ht
      exact hPoint t (Ioc_subset_Icc_self ht))
  rw [hErrEq,abs_mul,abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),← Real.norm_eq_abs]
  rw [sub_zero,abs_of_pos hb] at hEst
  have hEst' := mul_le_mul_of_nonneg_left hEst (show (0 : ℝ) ≤ 2 by norm_num)
  exact hEst'.trans_eq (by dsimp only [b]; ring)

/-- The two physically defined weak-field parameters are comparable, with
an exact relation through the conserved impact parameter.
Math Workspace anchor: h-ee8fa992982abb95 -/
theorem schwarzschild_scattering_weak_parameters {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) :
    let h := 2 * M / r
    let y := M / schwarzschildScatteringImpact M r
    0 < h ∧ h < 2 / 3 ∧ y = h * Real.sqrt (1 - h) / 2 ∧ h / 4 ≤ y ∧ y ≤ h / 2 := by
  intro h y
  have hr0 : 0 < r := (show 0 < 3 * M by positivity).trans hr
  have hh0 : 0 < h := by dsimp [h]; positivity
  have hh1 : h < 2 / 3 := (div_lt_iff₀ hr0).2 (by linarith only [hr])
  let S := Real.sqrt (1 - h)
  have hS : 0 < S := Real.sqrt_pos.mpr (by linarith)
  have hS2 : S ^ 2 = 1 - h := Real.sq_sqrt (by linarith)
  have hSLo : (1 : ℝ) / 2 ≤ S := (sq_le_sq₀ (by norm_num) hS.le).1 (by rw [hS2]; linarith)
  have hSHi : S ≤ 1 := (sq_le_sq₀ hS.le (by norm_num)).1 (by rw [hS2]; nlinarith)
  have hy : y = h * S / 2 := by
    change M / (r / S) = (2 * M / r) * S / 2
    field_simp [hr0.ne',hS.ne']
  refine ⟨hh0,hh1,hy,?_,?_⟩
  · rw [hy]
    linarith only [mul_le_mul_of_nonneg_left hSLo hh0.le]
  · rw [hy]
    linarith only [mul_le_mul_of_nonneg_left hSHi hh0.le]

/-- Inverting the impact-parameter relation has a controlled cubic error.
Math Workspace anchor: h-ee8fa992982abb95 -/
theorem schwarzschild_scattering_h_inverse_bound {h y : ℝ} (h0 : 0 ≤ h) (h1 : h < 2 / 3)
    (hy : y = h * Real.sqrt (1 - h) / 2) :
    |h - 2 * y - 2 * y ^ 2| ≤ h ^ 3 ∧ h ^ 2 - 4 * y ^ 2 = h ^ 3 := by
  let S := Real.sqrt (1 - h)
  have hs : 0 < S := Real.sqrt_pos.mpr (by linarith)
  have hS2 : S ^ 2 = 1 - h := Real.sq_sqrt (by linarith)
  have hD : 0 < 1 + S := by positivity
  have hZ : 1 - S = h / (1 + S) := (eq_div_iff hD.ne').2 (by nlinarith only [hS2])
  have hId : h - 2 * y - 2 * y ^ 2 = h ^ 3 * (1 / 2 + 1 / (2 * (1 + S) ^ 2)) := by
    change y = h * S / 2 at hy
    rw [hy]
    calc
      _ = h * (1 - S) - h ^ 2 / 2 * S ^ 2 := by ring
      _ = h * (h / (1 + S)) - h ^ 2 / 2 * (1 - h) := by rw [hS2,hZ]
      _ = h ^ 3 * (1 / 2 + 1 / (2 * (1 + S) ^ 2)) := by
        field_simp [hD.ne']
        linear_combination -(h ^ 2) * hS2
  have hFactor : 0 ≤ 1 / 2 + 1 / (2 * (1 + S) ^ 2) := by positivity
  have hSquare : (1 : ℝ) ≤ (1 + S) ^ 2 := by nlinarith only [hs, sq_nonneg S]
  have hFactorLe : 1 / 2 + 1 / (2 * (1 + S) ^ 2) ≤ 1 := by
    have hHalf : 1 / (2 * (1 + S) ^ 2) ≤ (1 : ℝ) / 2 :=
      (div_le_iff₀ (by positivity)).2 (by nlinarith only [hSquare])
    linarith only [hHalf]
  refine ⟨?_,?_⟩
  · rw [hId,abs_of_nonneg (mul_nonneg (pow_nonneg h0 3) hFactor)]
    exact mul_le_of_le_one_right (pow_nonneg h0 3) hFactorLe
  · change y = h * S / 2 at hy
    rw [hy]
    linear_combination -h ^ 2 * hS2

/-- The weak-field expansion in both physical parameters, with constants
uniform over all allowed positive masses and exterior radii in the regime.
Math Workspace anchor: h-ee8fa992982abb95 -/
theorem schwarzschild_weak_deflection_two_expansions {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r)
    (hWeak : 2 * M / r ≤ 1 / 3) :
    let x := M / r
    let y := M / schwarzschildScatteringImpact M r
    let α := schwarzschildDeflectionAngle (2 * M / r)
    |α - (4 * x + (15 * Real.pi / 4 - 4) * x ^ 2)| ≤ 160 * Real.pi * x ^ 3 ∧
    |α - (4 * y + (15 * Real.pi / 4) * y ^ 2)| ≤
      (64 * (20 * Real.pi + 2 + |15 * Real.pi / 16 - 1|)) * y ^ 3 := by
  intro x y α
  let h := 2 * M / r
  let A := 15 * Real.pi / 16 - 1
  obtain ⟨h0,h1,hy,hLo,_⟩ := schwarzschild_scattering_weak_parameters hM hr
  change 0 < h at h0
  have hh : h ∈ Icc 0 (1 / 3) := ⟨h0.le,hWeak⟩
  have hBase := schwarzschild_deflection_h_expansion hh
  change |α - (2 * h + A * h ^ 2)| ≤ _ at hBase
  refine ⟨?_,?_⟩
  · have hEq : h = 2 * x := by dsimp only [h,x]; ring
    rw [hEq] at hBase
    dsimp only [A] at hBase
    convert hBase using 1 <;> ring_nf
  · obtain ⟨hInv,hSq⟩ := schwarzschild_scattering_h_inverse_bound h0.le h1 hy
    change |h - 2 * y - 2 * y ^ 2| ≤ h ^ 3 at hInv
    change h ^ 2 - 4 * y ^ 2 = h ^ 3 at hSq
    have hSum : α - (4 * y + (15 * Real.pi / 4) * y ^ 2) =
        (α - (2 * h + A * h ^ 2)) + (2 * (h - 2 * y - 2 * y ^ 2) + A * (h ^ 2 - 4 * y ^ 2)) := by
      dsimp only [A]
      ring
    have hCube : h ^ 3 ≤ (4 * y) ^ 3 := pow_le_pow_left₀ h0.le (by linarith only [hLo]) 3
    have hCoeff : 0 ≤ 20 * Real.pi + 2 + |A| := by positivity
    rw [hSum]
    calc
      _ ≤ |α - (2 * h + A * h ^ 2)| + |2 * (h - 2 * y - 2 * y ^ 2) + A * (h ^ 2 - 4 * y ^ 2)| := abs_add_le _ _
      _ ≤ |α - (2 * h + A * h ^ 2)| + (|2 * (h - 2 * y - 2 * y ^ 2)| + |A * (h ^ 2 - 4 * y ^ 2)|) :=
        add_le_add le_rfl (abs_add_le _ _)
      _ ≤ 20 * Real.pi * h ^ 3 + (2 * h ^ 3 + |A| * h ^ 3) := by
        rw [abs_mul,abs_mul,abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),hSq,abs_of_nonneg (pow_nonneg h0.le 3)]
        exact add_le_add hBase (add_le_add (mul_le_mul_of_nonneg_left hInv (by norm_num : (0 : ℝ) ≤ 2)) le_rfl)
      _ = (20 * Real.pi + 2 + |A|) * h ^ 3 := by ring
      _ ≤ (20 * Real.pi + 2 + |A|) * (4 * y) ^ 3 := mul_le_mul_of_nonneg_left hCube hCoeff
      _ = _ := by ring

/-- The two physical weak-field limits are equivalent even when the mass
and exterior closest radius vary together along an arbitrary filter.
Math Workspace anchor: h-ee8fa992982abb95 -/
theorem schwarzschild_scattering_weak_parameter_limits {ι : Type*} {l : Filter ι}
    (mass radius : ι → ℝ) (h : ∀ᶠ i in l, 0 < mass i ∧ 3 * mass i < radius i) :
    Tendsto (fun i => mass i / radius i) l (𝓝 0) ↔
      Tendsto (fun i => mass i / schwarzschildScatteringImpact (mass i) (radius i)) l (𝓝 0) := by
  let x := fun i => mass i / radius i
  let y := fun i => mass i / schwarzschildScatteringImpact (mass i) (radius i)
  have hCompare : ∀ᶠ i in l, 0 ≤ x i ∧ 0 ≤ y i ∧ x i ≤ 2 * y i ∧ y i ≤ x i := by
    filter_upwards [h] with i hi
    obtain ⟨hp,_,_,hLo,hHi⟩ := schwarzschild_scattering_weak_parameters hi.1 hi.2
    change 2 * mass i / radius i / 4 ≤ y i at hLo
    change y i ≤ 2 * mass i / radius i / 2 at hHi
    change 0 ≤ mass i / radius i ∧ 0 ≤ mass i / schwarzschildScatteringImpact (mass i) (radius i) ∧ _
    have hRad : 0 < radius i := (mul_pos (by norm_num : (0 : ℝ) < 3) hi.1).trans hi.2
    have hRat : 2 * mass i / radius i = 2 * (mass i / radius i) := by ring
    rw [hRat] at hLo hHi
    have hx : 0 ≤ mass i / radius i := div_nonneg hi.1.le hRad.le
    refine ⟨hx,?_,?_,?_⟩
    · linarith only [hx,hLo]
    · dsimp [x,y]
      linarith only [hLo]
    · dsimp [x,y]
      linarith only [hHi]
  constructor
  · exact fun hX => squeeze_zero' (hCompare.mono (fun _ hi => hi.2.1))
      (hCompare.mono (fun _ hi => hi.2.2.2)) hX
  · intro hY
    have hUpper : Tendsto (fun i => 2 * y i) l (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using hY.const_mul 2
    exact squeeze_zero' (hCompare.mono (fun _ hi => hi.1)) (hCompare.mono (fun _ hi => hi.2.2.1)) hUpper

/-- The closest radius and the rewritten leading deflection have their own
controlled expansions in the physical impact parameter.
Math Workspace anchor: h-721b79bbd201faba -/
theorem schwarzschild_scattering_closest_radius_inversion {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) :
    let b := schwarzschildScatteringImpact M r
    let y := M / b
    |r - (b - M - 3 * M ^ 2 / (2 * b))| ≤ 320 * (M ^ 3 / b ^ 2) ∧
      |4 * M / r - (4 * y + 4 * y ^ 2)| ≤ 128 * y ^ 3 := by
  intro b y
  let h := 2 * M / r
  let S := Real.sqrt (1 - h)
  let u := 1 - S
  obtain ⟨h0,h1,hy,hLo,_⟩ := schwarzschild_scattering_weak_parameters hM hr
  change 0 < h at h0
  change h < 2 / 3 at h1
  change y = h * S / 2 at hy
  change h / 4 ≤ y at hLo
  have hS : 0 < S := Real.sqrt_pos.mpr (by linarith)
  have hS2 : S ^ 2 = 1 - h := Real.sq_sqrt (by linarith)
  have hSLo : (1 : ℝ) / 2 ≤ S := (sq_le_sq₀ (by norm_num) hS.le).1 (by rw [hS2]; linarith)
  have hSHi : S ≤ 1 := (sq_le_sq₀ hS.le (by norm_num)).1 (by rw [hS2]; nlinarith)
  have hu0 : 0 ≤ u := sub_nonneg.mpr hSHi
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith only [hS]
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hyU : y = u - 3 / 2 * u ^ 2 + 1 / 2 * u ^ 3 := by
    rw [hy]
    dsimp only [u]
    linear_combination (S / 2) * hS2
  have hyU' : y = u * S * (1 + S) / 2 := by
    rw [hy]
    dsimp only [u]
    linear_combination (S / 2) * hS2
  have hyLe : y ≤ u := by
    rw [hyU]
    have hu3 : u ^ 3 ≤ u ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hu1 (sq_nonneg u)]
    nlinarith only [hu3,sq_nonneg u]
  have huLe : u ≤ 4 * y := by
    have hProduct : (1 : ℝ) / 2 ≤ S * (1 + S) := by nlinarith only [hSLo,sq_nonneg S]
    rw [hyU']
    nlinarith only [mul_le_mul_of_nonneg_left hProduct hu0]
  have hDiff : |y - u| ≤ 3 / 2 * u ^ 2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hyLe),hyU]
    linarith only [pow_nonneg hu0 3]
  have hSqDiff : |y ^ 2 - u ^ 2| ≤ 3 * u ^ 3 := by
    rw [show y ^ 2 - u ^ 2 = (y - u) * (y + u) by ring,abs_mul,abs_of_nonneg (add_nonneg hy0 hu0)]
    calc
      _ ≤ (3 / 2 * u ^ 2) * (y + u) := mul_le_mul_of_nonneg_right hDiff (add_nonneg hy0 hu0)
      _ ≤ (3 / 2 * u ^ 2) * (u + u) := mul_le_mul_of_nonneg_left (add_le_add hyLe le_rfl) (by positivity)
      _ = _ := by ring
  have hErr : |S - (1 - y - 3 / 2 * y ^ 2)| ≤ 320 * y ^ 3 := by
    have hId : S - (1 - y - 3 / 2 * y ^ 2) = (1 / 2) * u ^ 3 + (3 / 2) * (y ^ 2 - u ^ 2) := by
      rw [show S = 1 - u by dsimp only [u]; ring]
      linarith only [hyU]
    rw [hId]
    calc
      _ ≤ |(1 / 2) * u ^ 3| + |(3 / 2) * (y ^ 2 - u ^ 2)| := abs_add_le _ _
      _ ≤ 5 * u ^ 3 := by
        rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2) * u ^ 3),abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        linarith only [hSqDiff]
      _ ≤ 5 * (4 * y) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 huLe 3) (by norm_num)
      _ = _ := by ring
  have hb : 0 < b := div_pos ((show 0 < 3 * M by positivity).trans hr) hS
  have hBS : b * S = r := div_mul_cancel₀ _ hS.ne'
  have hBY : b * y = M := by dsimp only [y]; rw [mul_comm,div_mul_cancel₀ _ hb.ne']
  have hBY2 : b * ((3 / 2) * y ^ 2) = 3 * M ^ 2 / (2 * b) := by
    dsimp only [y]
    field_simp [hb.ne']
  have hBY3 : b * y ^ 3 = M ^ 3 / b ^ 2 := by
    dsimp only [y]
    field_simp [hb.ne']
  refine ⟨?_,?_⟩
  · have hIdentity : r - (b - M - 3 * M ^ 2 / (2 * b)) = b * (S - (1 - y - 3 / 2 * y ^ 2)) := by
      rw [mul_sub,mul_sub,mul_sub,hBS,mul_one,hBY,hBY2]
    rw [hIdentity,abs_mul,abs_of_pos hb]
    have hEst := mul_le_mul_of_nonneg_left hErr hb.le
    exact hEst.trans_eq (by rw [← hBY3]; ring)
  · change |4 * M / r - (4 * y + 4 * y ^ 2)| ≤ _
    have hEq : 4 * M / r - (4 * y + 4 * y ^ 2) = 2 * (h - 2 * y - 2 * y ^ 2) := by
      dsimp only [h]
      ring
    rw [hEq,abs_mul,abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    have hBound := (schwarzschild_scattering_h_inverse_bound h0.le h1 hy).1
    have hCube := pow_le_pow_left₀ h0.le (show h ≤ 4 * y by linarith only [hLo]) 3
    have hBoth : 2 * h ^ 3 ≤ 128 * y ^ 3 := by nlinarith only [hCube]
    exact (mul_le_mul_of_nonneg_left hBound (by norm_num)).trans hBoth

end

end MathLibrary.MathematicalRelativity
