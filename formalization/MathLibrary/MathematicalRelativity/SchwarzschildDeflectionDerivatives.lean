import MathLibrary.MathematicalRelativity.SchwarzschildDeflectionMoments
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Two differentiations of the Schwarzschild deflection integral -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval

/-- The first h derivative after removing the common flat-ray weight.
Math Workspace anchor: h-8e2a2410fda59c95 -/
def schwarzschildDeflectionFirst (h z : ℝ) : ℝ :=
  schwarzschildDeflectionWeight z / (2 * Real.sqrt (1 - h * schwarzschildDeflectionWeight z) ^ 3)

/-- The second h derivative after removing the common flat-ray weight.
Math Workspace anchor: h-8e2a2410fda59c95 -/
def schwarzschildDeflectionSecond (h z : ℝ) : ℝ :=
  3 * schwarzschildDeflectionWeight z ^ 2 / (4 * Real.sqrt (1 - h * schwarzschildDeflectionWeight z) ^ 5)

/-- Actual first and second h derivatives of the regular factor.
Math Workspace anchor: h-8e2a2410fda59c95 -/
theorem schwarzschild_deflection_smooth_derivatives {h z : ℝ}
    (hPos : 0 < 1 - h * schwarzschildDeflectionWeight z) :
    HasDerivAt (fun k => schwarzschildDeflectionSmooth k z) (schwarzschildDeflectionFirst h z) h ∧
    HasDerivAt (fun k => schwarzschildDeflectionFirst k z) (schwarzschildDeflectionSecond h z) h := by
  let W := schwarzschildDeflectionWeight z
  let S := fun k => Real.sqrt (1 - k * W)
  have hS : 0 < S h := Real.sqrt_pos.mpr hPos
  have hArg : HasDerivAt (fun k => 1 - k * W) (-W) h := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id h).mul_const W).const_sub 1
  have hSd : HasDerivAt S (-W / (2 * S h)) h := by
    have hd := (Real.hasDerivAt_sqrt hPos.ne').comp h hArg
    convert hd using 1
    ring
  constructor
  · have hd := hSd.inv hS.ne'
    change HasDerivAt (fun k => (S k)⁻¹) (W / (2 * S h ^ 3)) h
    convert hd using 1
    field_simp [hS.ne']
  · have hd := (hasDerivAt_const h W).div ((hSd.pow 3).const_mul (2 : ℝ))
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 hS.ne'))
    change HasDerivAt (fun k => W / (2 * S k ^ 3)) (3 * W ^ 2 / (4 * S h ^ 5)) h
    convert hd using 1
    simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,zero_mul,zero_sub]
    field_simp [hS.ne']
    ring

private theorem weak_deflection_derivative_bounds {h z : ℝ}
    (hh : h ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) (hz : z ∈ Icc (0 : ℝ) 1) :
    0 < 1 - h * schwarzschildDeflectionWeight z ∧
      ‖schwarzschildDeflectionSmooth h z‖ ≤ 2 ∧
      ‖schwarzschildDeflectionFirst h z‖ ≤ 6 ∧
      ‖schwarzschildDeflectionSecond h z‖ ≤ 54 := by
  let W := schwarzschildDeflectionWeight z
  let S := Real.sqrt (1 - h * W)
  obtain ⟨hW1,hW2,_⟩ := schwarzschild_deflection_weight_bounds hz
  have hW0 : 0 ≤ W := zero_le_one.trans hW1
  have hH : h * W ≤ 3 / 4 := by
    have ha := mul_le_mul_of_nonneg_right hh.2.le hW0
    have hb := mul_le_mul_of_nonneg_left hW2 (by norm_num : 0 ≤ (1 : ℝ) / 2)
    change h * W ≤ (1 / 2) * W at ha
    change (1 : ℝ) / 2 * W ≤ _ at hb
    linarith only [ha,hb]
  have hPos : 0 < 1 - h * W := by linarith only [hH]
  have hS : 0 < S := Real.sqrt_pos.mpr hPos
  have hSsq : S ^ 2 = 1 - h * W := Real.sq_sqrt hPos.le
  have hSLo : (1 : ℝ) / 2 ≤ S := (sq_le_sq₀ (by norm_num) hS.le).1 (by rw [hSsq]; linarith only [hH])
  refine ⟨hPos,?_,?_,?_⟩
  · change ‖S⁻¹‖ ≤ 2
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hS)]
    exact (inv_le_iff_one_le_mul₀ hS).2 (by linarith only [hSLo])
  · have hCube := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 / 2 by norm_num) hSLo 3
    change ‖W / (2 * S ^ 3)‖ ≤ 6
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ (by positivity)).2 (by linarith only [hCube,show W ≤ 3 / 2 from hW2])
  · have hPower := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 / 2 by norm_num) hSLo 5
    have hWSq := pow_le_pow_left₀ hW0 hW2 2
    change ‖3 * W ^ 2 / (4 * S ^ 5)‖ ≤ 54
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ (by positivity)).2 (by linarith only [hPower,hWSq])

/-- The bounds before the angular substitution retain exactly the flat
integrable weight. They are uniform in a two-sided neighborhood of zero.
Math Workspace anchor: h-8e2a2410fda59c95 -/
theorem schwarzschild_deflection_derivatives_dominated {h z : ℝ}
    (hh : h ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) (hz : z ∈ Ioo (0 : ℝ) 1) :
    ‖schwarzschildDeflectionFirst h z / Real.sqrt (1 - z ^ 2)‖ ≤ 6 / Real.sqrt (1 - z ^ 2) ∧
      ‖schwarzschildDeflectionSecond h z / Real.sqrt (1 - z ^ 2)‖ ≤ 54 / Real.sqrt (1 - z ^ 2) := by
  have hSq : z ^ 2 < 1 := by simpa only [one_pow] using (sq_lt_sq₀ hz.1.le (by norm_num)).2 hz.2
  have ha : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hSq)
  obtain ⟨_,_,h1,h2⟩ := weak_deflection_derivative_bounds hh (Ioo_subset_Icc_self hz)
  simp only [norm_div,Real.norm_eq_abs,abs_of_pos ha]
  exact ⟨div_le_div_of_nonneg_right h1 ha.le,div_le_div_of_nonneg_right h2 ha.le⟩

/-- Dominated differentiation applies twice to the exact deflection angle
throughout the open weak-field interval.
Math Workspace anchor: h-8e2a2410fda59c95 -/
theorem schwarzschild_deflection_differentiate_integral {h : ℝ} (hh : h ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    HasDerivAt schwarzschildDeflectionAngle (2 * ∫ t in (0 : ℝ)..(Real.pi / 2),
      schwarzschildDeflectionFirst h (Real.sin t)) h ∧
    HasDerivAt (deriv schwarzschildDeflectionAngle) (2 * ∫ t in (0 : ℝ)..(Real.pi / 2),
      schwarzschildDeflectionSecond h (Real.sin t)) h := by
  let b := Real.pi / 2
  let S := Ioo (-(1 / 2 : ℝ)) (1 / 2)
  let μ := volume.restrict (Ioc (0 : ℝ) b)
  let p := fun k t => schwarzschildDeflectionSmooth k (Real.sin t)
  let p₁ := fun k t => schwarzschildDeflectionFirst k (Real.sin t)
  let p₂ := fun k t => schwarzschildDeflectionSecond k (Real.sin t)
  let I := fun k => ∫ t, p k t ∂μ
  let I₁ := fun k => ∫ t, p₁ k t ∂μ
  let I₂ := fun k => ∫ t, p₂ k t ∂μ
  have hb : 0 < b := half_pos Real.pi_pos
  letI : IsFiniteMeasure μ := ⟨by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ]
    exact measure_Ioc_lt_top⟩
  have hPhase : ∀ᵐ t ∂μ, Real.sin t ∈ Icc (0 : ℝ) 1 := by
    apply (ae_restrict_mem measurableSet_Ioc).mono
    intro t ht
    have hTop : b ≤ Real.pi := by dsimp only [b]; linarith [Real.pi_pos]
    exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.trans hTop),Real.sin_le_one t⟩
  have hW : Measurable (fun t => schwarzschildDeflectionWeight (Real.sin t)) := by
    unfold schwarzschildDeflectionWeight
    exact Real.continuous_sin.measurable.add ((measurable_const.add Real.continuous_sin.measurable).inv)
  have hSqrt (k : ℝ) : Measurable (fun t => Real.sqrt (1 - k * schwarzschildDeflectionWeight (Real.sin t))) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_const.mul hW))
  have hp (k : ℝ) : Measurable (p k) := (hSqrt k).inv
  have hp₁ (k : ℝ) : Measurable (p₁ k) := hW.div (measurable_const.mul ((hSqrt k).pow_const 3))
  have hp₂ (k : ℝ) : Measurable (p₂ k) := (measurable_const.mul (hW.pow_const 2)).div
    (measurable_const.mul ((hSqrt k).pow_const 5))
  have hInt (k : ℝ) (hk : k ∈ S) : Integrable (p k) μ :=
    (integrable_const (2 : ℝ)).mono' (hp k).aestronglyMeasurable
      (hPhase.mono (fun _ hz => (weak_deflection_derivative_bounds hk hz).2.1))
  have hInt₁ (k : ℝ) (hk : k ∈ S) : Integrable (p₁ k) μ :=
    (integrable_const (6 : ℝ)).mono' (hp₁ k).aestronglyMeasurable
      (hPhase.mono (fun _ hz => (weak_deflection_derivative_bounds hk hz).2.2.1))
  have hD (k : ℝ) (hk : k ∈ S) : HasDerivAt I (I₁ k) k ∧ HasDerivAt I₁ (I₂ k) k := by
    have hNear : S ∈ 𝓝 k := isOpen_Ioo.mem_nhds hk
    have hPt : ∀ᵐ t ∂μ, ∀ k' ∈ S,
        HasDerivAt (fun k => p k t) (p₁ k' t) k' ∧ HasDerivAt (fun k => p₁ k t) (p₂ k' t) k' :=
      hPhase.mono (fun t hz k' hk' =>
        schwarzschild_deflection_smooth_derivatives (weak_deflection_derivative_bounds hk' hz).1)
    have hD₁ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hNear
      (Eventually.of_forall (fun k' => (hp k').aestronglyMeasurable)) (hInt k hk)
      (hp₁ k).aestronglyMeasurable (hPhase.mono (fun _ hz k' hk' => (weak_deflection_derivative_bounds hk' hz).2.2.1))
      (integrable_const (6 : ℝ)) (hPt.mono (fun _ ht k' hk' => (ht k' hk').1))
    have hD₂ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hNear
      (Eventually.of_forall (fun k' => (hp₁ k').aestronglyMeasurable)) (hInt₁ k hk)
      (hp₂ k).aestronglyMeasurable (hPhase.mono (fun _ hz k' hk' => (weak_deflection_derivative_bounds hk' hz).2.2.2))
      (integrable_const (54 : ℝ)) (hPt.mono (fun _ ht k' hk' => (ht k' hk').2))
    exact ⟨hD₁.2,hD₂.2⟩
  have hFormula (k : ℝ) (hk : k ∈ S) : schwarzschildDeflectionAngle k = 2 * I k - Real.pi := by
    have hk' : k < 2 / 3 := hk.2.trans (by norm_num)
    rw [schwarzschildDeflectionAngle,(schwarzschild_deflection_sine_substitution hk').2,
      intervalIntegral.integral_of_le hb.le]
  have hA₁ (k : ℝ) (hk : k ∈ S) : HasDerivAt schwarzschildDeflectionAngle (2 * I₁ k) k := by
    apply (((hD k hk).1.const_mul 2).sub_const Real.pi).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hk] with k' hk'
    exact hFormula k' hk'
  have hA₂ : HasDerivAt (deriv schwarzschildDeflectionAngle) (2 * I₂ h) h := by
    apply ((hD h hh).2.const_mul 2).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hh] with k hk
    exact (hA₁ k hk).deriv
  rw [intervalIntegral.integral_of_le hb.le,intervalIntegral.integral_of_le hb.le]
  exact ⟨hA₁ h hh,hA₂⟩

/-- Both exact derivatives at flat space, read from the proved moments.
Math Workspace anchor: h-8e2a2410fda59c95 -/
theorem schwarzschild_deflection_flat_derivatives :
    HasDerivAt schwarzschildDeflectionAngle 2 0 ∧
      HasDerivAt (deriv schwarzschildDeflectionAngle) (15 * Real.pi / 8 - 2) 0 := by
  obtain ⟨h1,h2⟩ := schwarzschild_deflection_differentiate_integral (h := 0) (by norm_num)
  have hP₁ (t : ℝ) : schwarzschildDeflectionFirst 0 (Real.sin t) =
      (1 / 2) * schwarzschildDeflectionWeight (Real.sin t) := by
    unfold schwarzschildDeflectionFirst
    simp only [zero_mul,sub_zero,Real.sqrt_one,one_pow,mul_one]
    ring
  have hP₂ (t : ℝ) : schwarzschildDeflectionSecond 0 (Real.sin t) =
      (3 / 4) * schwarzschildDeflectionWeight (Real.sin t) ^ 2 := by
    unfold schwarzschildDeflectionSecond
    simp only [zero_mul,sub_zero,Real.sqrt_one,one_pow,mul_one]
    ring
  simp_rw [hP₁,intervalIntegral.integral_const_mul] at h1
  simp_rw [hP₂,intervalIntegral.integral_const_mul] at h2
  have hM₁ : (∫ t in (0 : ℝ)..(Real.pi / 2), schwarzschildDeflectionWeight (Real.sin t)) = 2 := by
    simpa only [pow_one,schwarzschild_deflection_moments.1] using (schwarzschild_deflection_moment_substitution 1).2.symm
  have hM₂ : (∫ t in (0 : ℝ)..(Real.pi / 2), schwarzschildDeflectionWeight (Real.sin t) ^ 2) =
      5 * Real.pi / 4 - 4 / 3 := by
    rw [← (schwarzschild_deflection_moment_substitution 2).2,schwarzschild_deflection_moments.2]
  rw [hM₁] at h1
  rw [hM₂] at h2
  constructor
  · convert h1 using 1
    norm_num
  · convert h2 using 1
    ring

end

end MathLibrary.MathematicalRelativity
