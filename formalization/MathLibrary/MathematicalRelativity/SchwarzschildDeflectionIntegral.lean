import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # The fixed-endpoint Schwarzschild deflection integral -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set MeasureTheory
open scoped Interval

/-- The regular factor of the ratio of the two vanishing polynomials.
Math Workspace anchor: h-1cf6daef4bd6b77c -/
def schwarzschildDeflectionWeight (z : ℝ) : ℝ := z + (1 + z)⁻¹

/-- The radicand in the original fixed-endpoint angular integral.
Math Workspace anchor: h-1cf6daef4bd6b77c -/
def schwarzschildDeflectionRadicand (h z : ℝ) : ℝ := (1 - z ^ 2) - h * (1 - z ^ 3)

/-- The coordinate-azimuth integral over both branches at infinity.
Math Workspace anchor: h-1cf6daef4bd6b77c -/
def schwarzschildDeflectionAzimuth (h : ℝ) : ℝ :=
  2 * ∫ z in (0 : ℝ)..1, (Real.sqrt (schwarzschildDeflectionRadicand h z))⁻¹

/-- The unwrapped azimuth measured relative to the flat ray.
Math Workspace anchor: h-1cf6daef4bd6b77c -/
def schwarzschildDeflectionAngle (h : ℝ) : ℝ := schwarzschildDeflectionAzimuth h - Real.pi

/-- The smooth factor after taking out the flat singular weight.
Math Workspace anchor: h-1cf6daef4bd6b77c -/
def schwarzschildDeflectionSmooth (h z : ℝ) : ℝ := (Real.sqrt (1 - h * schwarzschildDeflectionWeight z))⁻¹

/-- The disappearing factor at the outer turning point is explicit.
Math Workspace anchor: h-1cf6daef4bd6b77c -/
theorem schwarzschild_deflection_radicand_factor {h z : ℝ} (hz : 1 + z ≠ 0) :
    schwarzschildDeflectionRadicand h z = (1 - z ^ 2) * (1 - h * schwarzschildDeflectionWeight z) := by
  unfold schwarzschildDeflectionRadicand schwarzschildDeflectionWeight
  field_simp
  ring

/-- At the physical endpoint the vanishing radicand has a simple root.
Math Workspace anchor: h-1cf6daef4bd6b77c -/
theorem schwarzschild_deflection_radicand_simple_root {h : ℝ} (hh : h < 2 / 3) :
    schwarzschildDeflectionRadicand h 1 = 0 ∧
      HasDerivAt (schwarzschildDeflectionRadicand h) (-2 + 3 * h) 1 ∧ -2 + 3 * h < 0 := by
  refine ⟨by simp [schwarzschildDeflectionRadicand],?_,by linarith⟩
  have h₂ := (hasDerivAt_pow 2 (1 : ℝ)).const_sub 1
  have h₃ := ((hasDerivAt_pow 3 (1 : ℝ)).const_sub 1).const_mul h
  convert h₂.sub h₃ using 1
  norm_num
  ring

/-- The original ratio extends to both endpoints with the stated values and
positive derivative at every interior point.
Math Workspace anchor: h-3f2819c172af9e88 -/
theorem schwarzschild_deflection_weight_monotone :
    schwarzschildDeflectionWeight 0 = 1 ∧ schwarzschildDeflectionWeight 1 = 3 / 2 ∧
      StrictMonoOn schwarzschildDeflectionWeight (Icc 0 1) := by
  have hd (z : ℝ) (hz : 0 ≤ z) : HasDerivAt schwarzschildDeflectionWeight (1 - (1 + z)⁻¹ ^ 2) z := by
    have hP : 1 + z ≠ 0 := (show 0 < 1 + z by positivity).ne'
    have hArg : HasDerivAt (fun u : ℝ => 1 + u) 1 z := by
      simpa only [id_eq,add_comm] using (hasDerivAt_id z).const_add 1
    unfold schwarzschildDeflectionWeight
    simpa only [id_eq,neg_div,one_div,inv_pow,sub_eq_add_neg] using (hasDerivAt_id z).add (hArg.inv hP)
  refine ⟨by norm_num [schwarzschildDeflectionWeight],by norm_num [schwarzschildDeflectionWeight],?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun z hz => (hd z hz.1).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Icc] at hz
    rw [(hd z hz.1.le).deriv]
    have h0 : 0 < 1 + z := by linarith [hz.1]
    have hLt : (1 + z)⁻¹ < 1 := (inv_lt_one₀ h0).2 (by linarith [hz.1])
    exact sub_pos.mpr (by nlinarith [inv_pos.mpr h0])

/-- Weak and strict bounds for the regular factor on the closed and open
unit intervals, respectively.
Math Workspace anchor: h-3f2819c172af9e88 -/
theorem schwarzschild_deflection_weight_bounds {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    1 ≤ schwarzschildDeflectionWeight z ∧ schwarzschildDeflectionWeight z ≤ 3 / 2 ∧
      (z ∈ Ioo (0 : ℝ) 1 → 1 < schwarzschildDeflectionWeight z ∧ schwarzschildDeflectionWeight z < 3 / 2) := by
  obtain ⟨h0,h1,hm⟩ := schwarzschild_deflection_weight_monotone
  have hz0 : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hz1 : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  refine ⟨h0 ▸ hm.monotoneOn hz0 hz hz.1,h1 ▸ hm.monotoneOn hz hz1 hz.2,?_⟩
  exact fun h => ⟨h0 ▸ hm hz0 hz h.1,h1 ▸ hm hz hz1 h.2⟩

/-- The regularized density is positive and continuous below the photon
threshold, including a two-sided neighborhood of the flat limit.
Math Workspace anchor: h-1cf6daef4bd6b77c -/
theorem schwarzschild_deflection_smooth_continuous {h : ℝ} (hh : h < 2 / 3) :
    (∀ z ∈ Icc (0 : ℝ) 1, 0 < 1 - h * schwarzschildDeflectionWeight z) ∧
      ContinuousOn (schwarzschildDeflectionSmooth h) (Icc 0 1) := by
  have hPos (z : ℝ) (hz : z ∈ Icc 0 1) : 0 < 1 - h * schwarzschildDeflectionWeight z := by
    obtain ⟨hLo,hHi,_⟩ := schwarzschild_deflection_weight_bounds hz
    rcases le_or_gt 0 h with hnon | hneg
    · have hB := mul_le_mul_of_nonneg_left hHi hnon
      linarith only [hB,hh]
    · have hB := mul_nonpos_of_nonpos_of_nonneg hneg.le (zero_le_one.trans hLo)
      linarith only [hB]
  have hW : ContinuousOn schwarzschildDeflectionWeight (Icc 0 1) := continuous_id.continuousOn.add
    ((continuousOn_const.add continuous_id.continuousOn).inv₀ (fun z hz =>
      (show 0 < 1 + z by linarith [hz.1]).ne'))
  have hArg : ContinuousOn (fun z => 1 - h * schwarzschildDeflectionWeight z) (Icc 0 1) :=
    continuousOn_const.sub (continuousOn_const.mul hW)
  exact ⟨hPos, (Real.continuous_sqrt.comp_continuousOn hArg).inv₀
    (fun z hz => (Real.sqrt_pos.mpr (hPos z hz)).ne')⟩

private theorem sin_mem_closed_quarter {t : ℝ} (ht : t ∈ Icc 0 (Real.pi / 2)) : Real.sin t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,Real.pi_pos]), Real.sin_le_one t⟩

private theorem sin_mem_open_quarter {t : ℝ} (ht : t ∈ Ioo 0 (Real.pi / 2)) : Real.sin t ∈ Ioo (0 : ℝ) 1 := by
  have hC : t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [ht.1,Real.pi_pos],ht.2.le⟩
  have hEnd : Real.pi / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [Real.pi_pos],le_rfl⟩
  exact ⟨Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2,Real.pi_pos]),
    Real.sin_pi_div_two ▸ Real.strictMonoOn_sin hC hEnd ht.2⟩

private theorem continuous_sine_density {h : ℝ} (hh : h < 2 / 3) :
    ContinuousOn (fun t => schwarzschildDeflectionSmooth h (Real.sin t)) (Icc 0 (Real.pi / 2)) :=
  (schwarzschild_deflection_smooth_continuous hh).2.comp Real.continuous_sin.continuousOn
    (fun _ ht => sin_mem_closed_quarter ht)

/-- The singular endpoint integral is integrable, and the sine substitution
removes its flat square-root factor over the genuine fixed interval.
Math Workspace anchor: h-1cf6daef4bd6b77c -/
theorem schwarzschild_deflection_sine_substitution {h : ℝ} (hh : h < 2 / 3) :
    IntervalIntegrable (fun z => (Real.sqrt (schwarzschildDeflectionRadicand h z))⁻¹) volume 0 1 ∧
      schwarzschildDeflectionAzimuth h = 2 * ∫ t in (0 : ℝ)..(Real.pi / 2),
        schwarzschildDeflectionSmooth h (Real.sin t) := by
  let b := Real.pi / 2
  let g := fun z => (Real.sqrt (schwarzschildDeflectionRadicand h z))⁻¹
  let f := fun t => schwarzschildDeflectionSmooth h (Real.sin t)
  have hb : 0 < b := half_pos Real.pi_pos
  have hC : ContinuousOn f (Icc 0 b) := continuous_sine_density hh
  have hEq (t : ℝ) (ht : t ∈ Ioo 0 b) : (g ∘ Real.sin) t * Real.cos t = f t := by
    have hz := sin_mem_open_quarter ht
    have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩
    have hRoot := (schwarzschild_deflection_smooth_continuous hh).1 _ (Ioo_subset_Icc_self hz)
    have hSq : 1 - Real.sin t ^ 2 = Real.cos t ^ 2 := by linarith only [Real.sin_sq_add_cos_sq t]
    have hDen : 1 + Real.sin t ≠ 0 := (show 0 < 1 + Real.sin t by linarith [hz.1]).ne'
    change (Real.sqrt (schwarzschildDeflectionRadicand h (Real.sin t)))⁻¹ * Real.cos t =
      (Real.sqrt (1 - h * schwarzschildDeflectionWeight (Real.sin t)))⁻¹
    rw [schwarzschild_deflection_radicand_factor hDen,hSq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc.le]
    field_simp [hc.ne',(Real.sqrt_pos.mpr hRoot).ne']
  have hAE : (fun t => (g ∘ Real.sin) t * Real.cos t) =ᵐ[volume.restrict (Ι 0 b)] f := by
    rw [uIoc_of_le hb.le,← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
    exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all volume hEq)
  have hDeriv (t : ℝ) (_ : t ∈ Ioo (min 0 b) (max 0 b)) : HasDerivAt Real.sin (Real.cos t) t :=
    Real.hasDerivAt_sin t
  have hCos (t : ℝ) (ht : t ∈ Ioo (min 0 b) (max 0 b)) : 0 ≤ Real.cos t := by
    rw [min_eq_left hb.le,max_eq_right hb.le] at ht
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩).le
  have hSinCont : ContinuousOn Real.sin (uIcc 0 b) := Real.continuous_sin.continuousOn
  have hSub := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (g := g) hSinCont hDeriv hCos
  have hFin := hSub.1 ((intervalIntegrable_congr_ae hAE).2 (hC.intervalIntegrable_of_Icc hb.le))
  have hChange := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g) hSinCont hDeriv hCos
  have hCon := intervalIntegral.integral_congr_ae_restrict hAE
  have hSinB : Real.sin b = 1 := Real.sin_pi_div_two
  rw [Real.sin_zero,hSinB] at hFin hChange
  refine ⟨hFin,?_⟩
  change 2 * (∫ z in (0 : ℝ)..1, g z) = 2 * (∫ t in (0 : ℝ)..b, f t)
  rw [← hChange,hCon]

/-- The unwrapped deflection strictly increases with inverse closest radius.
Math Workspace anchor: h-1cf6daef4bd6b77c -/
theorem schwarzschild_deflection_azimuth_strict_mono :
    StrictMonoOn schwarzschildDeflectionAzimuth (Ico 0 (2 / 3)) := by
  intro x hx y hy hxy
  rw [(schwarzschild_deflection_sine_substitution hx.2).2,(schwarzschild_deflection_sine_substitution hy.2).2]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  have hPoint (t : ℝ) (ht : t ∈ Icc 0 (Real.pi / 2)) :
      schwarzschildDeflectionSmooth x (Real.sin t) < schwarzschildDeflectionSmooth y (Real.sin t) := by
    have hz := sin_mem_closed_quarter ht
    have hW := (schwarzschild_deflection_weight_bounds hz).1
    have hA := (schwarzschild_deflection_smooth_continuous hx.2).1 _ hz
    have hB := (schwarzschild_deflection_smooth_continuous hy.2).1 _ hz
    have hLT : 1 - y * schwarzschildDeflectionWeight (Real.sin t) <
        1 - x * schwarzschildDeflectionWeight (Real.sin t) :=
      sub_lt_sub_left (mul_lt_mul_of_pos_right hxy (zero_lt_one.trans_le hW)) 1
    unfold schwarzschildDeflectionSmooth
    exact inv_lt_inv₀ (Real.sqrt_pos.mpr hA) (Real.sqrt_pos.mpr hB) |>.2
      (Real.sqrt_lt_sqrt hB.le hLT)
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (half_pos Real.pi_pos) (continuous_sine_density hx.2) (continuous_sine_density hy.2)
  · exact fun t ht => (hPoint t (Ioc_subset_Icc_self ht)).le
  · exact ⟨0,⟨le_rfl,(half_pos Real.pi_pos).le⟩,hPoint 0 ⟨le_rfl,(half_pos Real.pi_pos).le⟩⟩

/-- The singular flat-ray weight integrates to a half-turn across the two
legs, so the zero-parameter deflection vanishes.
Math Workspace anchor: h-1cf6daef4bd6b77c -/
theorem schwarzschild_deflection_flat_angle :
    schwarzschildDeflectionAzimuth 0 = Real.pi ∧ schwarzschildDeflectionAngle 0 = 0 := by
  have hEq := (schwarzschild_deflection_sine_substitution (h := 0) (by norm_num)).2
  simp [schwarzschildDeflectionSmooth,intervalIntegral.integral_const,smul_eq_mul] at hEq
  have hΦ : schwarzschildDeflectionAzimuth 0 = Real.pi := hEq.trans (by ring)
  exact ⟨hΦ,by simp [schwarzschildDeflectionAngle,hΦ]⟩

/-- The two sharp comparison bounds are strict for every physical positive
parameter. The flat endpoint makes the two bounds agree.
Math Workspace anchor: h-3f2819c172af9e88 -/
theorem schwarzschild_deflection_strict_bounds {h : ℝ} (h0 : 0 < h) (hh : h < 2 / 3) :
    Real.pi / Real.sqrt (1 - h) < schwarzschildDeflectionAzimuth h ∧
      schwarzschildDeflectionAzimuth h < Real.pi / Real.sqrt (1 - 3 * h / 2) := by
  let lo := (Real.sqrt (1 - h))⁻¹
  let hi := (Real.sqrt (1 - 3 * h / 2))⁻¹
  let f := fun t => schwarzschildDeflectionSmooth h (Real.sin t)
  let b := Real.pi / 2
  have hb : 0 < b := half_pos Real.pi_pos
  have hLo : 0 < 1 - h := by linarith
  have hHi : 0 < 1 - 3 * h / 2 := by linarith
  have hPos (z : ℝ) (hz : z ∈ Icc 0 1) := (schwarzschild_deflection_smooth_continuous hh).1 z hz
  have hComp (z : ℝ) (hz : z ∈ Icc 0 1) : lo ≤ schwarzschildDeflectionSmooth h z ∧
      schwarzschildDeflectionSmooth h z ≤ hi := by
    obtain ⟨hWL,hWH,_⟩ := schwarzschild_deflection_weight_bounds hz
    have hL := mul_le_mul_of_nonneg_left hWL h0.le
    have hH := mul_le_mul_of_nonneg_left hWH h0.le
    have hLE : 1 - h * schwarzschildDeflectionWeight z ≤ 1 - h := by linarith only [hL]
    have hGE : 1 - 3 * h / 2 ≤ 1 - h * schwarzschildDeflectionWeight z := by linarith only [hH]
    exact ⟨(inv_le_inv₀ (Real.sqrt_pos.mpr hLo) (Real.sqrt_pos.mpr (hPos z hz))).2 (Real.sqrt_le_sqrt hLE),
      (inv_le_inv₀ (Real.sqrt_pos.mpr (hPos z hz)) (Real.sqrt_pos.mpr hHi)).2 (Real.sqrt_le_sqrt hGE)⟩
  have hInside (z : ℝ) (hz : z ∈ Ioo 0 1) : lo < schwarzschildDeflectionSmooth h z ∧
      schwarzschildDeflectionSmooth h z < hi := by
    have hz' := Ioo_subset_Icc_self hz
    obtain ⟨hWL,hWH⟩ := (schwarzschild_deflection_weight_bounds hz').2.2 hz
    have hL := mul_lt_mul_of_pos_left hWL h0
    have hH := mul_lt_mul_of_pos_left hWH h0
    have hLT : 1 - h * schwarzschildDeflectionWeight z < 1 - h := by linarith only [hL]
    have hGT : 1 - 3 * h / 2 < 1 - h * schwarzschildDeflectionWeight z := by linarith only [hH]
    exact ⟨(inv_lt_inv₀ (Real.sqrt_pos.mpr hLo) (Real.sqrt_pos.mpr (hPos z hz'))).2
        (Real.sqrt_lt_sqrt (hPos z hz').le hLT),
      (inv_lt_inv₀ (Real.sqrt_pos.mpr (hPos z hz')) (Real.sqrt_pos.mpr hHi)).2
        (Real.sqrt_lt_sqrt hHi.le hGT)⟩
  have ht : Real.pi / 4 ∈ Ioo 0 b := by dsimp [b]; constructor <;> linarith [Real.pi_pos]
  have hPoint := hInside _ (sin_mem_open_quarter ht)
  have hLower : (∫ _ in (0 : ℝ)..b, lo) < ∫ t in (0 : ℝ)..b, f t :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hb continuousOn_const
      (continuous_sine_density hh) (fun t ht => (hComp _ (sin_mem_closed_quarter (Ioc_subset_Icc_self ht))).1)
      ⟨_,Ioo_subset_Icc_self ht,hPoint.1⟩
  have hUpper : (∫ t in (0 : ℝ)..b, f t) < ∫ _ in (0 : ℝ)..b, hi :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hb (continuous_sine_density hh)
      continuousOn_const (fun t ht => (hComp _ (sin_mem_closed_quarter (Ioc_subset_Icc_self ht))).2)
      ⟨_,Ioo_subset_Icc_self ht,hPoint.2⟩
  have hLower' := mul_lt_mul_of_pos_left hLower (show (0 : ℝ) < 2 by norm_num)
  have hUpper' := mul_lt_mul_of_pos_left hUpper (show (0 : ℝ) < 2 by norm_num)
  have hLeft : 2 * (∫ _ in (0 : ℝ)..b, lo) = Real.pi / Real.sqrt (1 - h) := by
    simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,b,lo,div_eq_mul_inv]
    ring
  have hRight : 2 * (∫ _ in (0 : ℝ)..b, hi) = Real.pi / Real.sqrt (1 - 3 * h / 2) := by
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    simp only [b,div_eq_mul_inv]
    rw [show 2 * (Real.pi * (2 : ℝ)⁻¹ * hi) = Real.pi * hi by ring]
    rfl
  rw [(schwarzschild_deflection_sine_substitution hh).2]
  exact ⟨hLeft ▸ hLower',hRight ▸ hUpper'⟩

end

end MathLibrary.MathematicalRelativity
