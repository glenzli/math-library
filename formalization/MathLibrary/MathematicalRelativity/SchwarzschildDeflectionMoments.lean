import MathLibrary.MathematicalRelativity.SchwarzschildDeflectionIntegral

/-! # The first two weighted moments of the angular integrand -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set MeasureTheory
open scoped Interval

/-- The source's coefficient integral with the original integrable weight.
Math Workspace anchor: h-ee8fa992982abb95 -/
def schwarzschildDeflectionMoment (degree : ℕ) : ℝ :=
  ∫ z in (0 : ℝ)..1, schwarzschildDeflectionWeight z ^ degree / Real.sqrt (1 - z ^ 2)

/-- The sine substitution identifies the actual coefficient integral with
its angular reading and proves integrability of the original weight.
Math Workspace anchor: h-ee8fa992982abb95 -/
theorem schwarzschild_deflection_moment_substitution (n : ℕ) :
    IntervalIntegrable (fun z => schwarzschildDeflectionWeight z ^ n / Real.sqrt (1 - z ^ 2)) volume 0 1 ∧
      schwarzschildDeflectionMoment n = ∫ t in (0 : ℝ)..(Real.pi / 2),
        schwarzschildDeflectionWeight (Real.sin t) ^ n := by
  let b := Real.pi / 2
  let g := fun z => schwarzschildDeflectionWeight z ^ n / Real.sqrt (1 - z ^ 2)
  let f := fun t => schwarzschildDeflectionWeight (Real.sin t) ^ n
  have hb : 0 < b := half_pos Real.pi_pos
  have hTop : b ≤ Real.pi := by dsimp [b]; linarith [Real.pi_pos]
  have hf : ContinuousOn f (Icc 0 b) := by
    have hSin (t : ℝ) (ht : t ∈ Icc 0 b) : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hTop)
    have hDen : ContinuousOn (fun t : ℝ => 1 + Real.sin t) (Icc 0 b) :=
      continuousOn_const.add Real.continuous_sin.continuousOn
    have hW := Real.continuous_sin.continuousOn.add (hDen.inv₀ (fun t ht =>
      (show 0 < 1 + Real.sin t by linarith [hSin t ht]).ne'))
    exact hW.pow n
  have hEq (t : ℝ) (ht : t ∈ Ioo 0 b) : (g ∘ Real.sin) t * Real.cos t = f t := by
    have hC : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩
    have hSq : 1 - Real.sin t ^ 2 = Real.cos t ^ 2 := by linarith only [Real.sin_sq_add_cos_sq t]
    change schwarzschildDeflectionWeight (Real.sin t) ^ n / Real.sqrt (1 - Real.sin t ^ 2) * Real.cos t = _
    rw [hSq,Real.sqrt_sq hC.le,div_mul_cancel₀ _ hC.ne']
  have hAE : (fun t => (g ∘ Real.sin) t * Real.cos t) =ᵐ[volume.restrict (Ι 0 b)] f := by
    rw [uIoc_of_le hb.le,← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
    exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all volume hEq)
  have hSinDeriv (t : ℝ) (_ : t ∈ Ioo (min 0 b) (max 0 b)) : HasDerivAt Real.sin (Real.cos t) t :=
    Real.hasDerivAt_sin t
  have hCos (t : ℝ) (ht : t ∈ Ioo (min 0 b) (max 0 b)) : 0 ≤ Real.cos t := by
    rw [min_eq_left hb.le,max_eq_right hb.le] at ht
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩).le
  have hSub := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (g := g)
    Real.continuous_sin.continuousOn hSinDeriv hCos
  have hInt := hSub.1 ((intervalIntegrable_congr_ae hAE).2 (hf.intervalIntegrable_of_Icc hb.le))
  have hCalc := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g)
    Real.continuous_sin.continuousOn hSinDeriv hCos
  have hSinB : Real.sin b = 1 := Real.sin_pi_div_two
  rw [Real.sin_zero,hSinB] at hInt hCalc
  rw [intervalIntegral.integral_congr_ae_restrict hAE] at hCalc
  exact ⟨hInt,hCalc.symm⟩

private theorem inverse_one_add_sin_integrals :
    (∫ t in (0 : ℝ)..(Real.pi / 2), (1 + Real.sin t)⁻¹) = 1 ∧
    (∫ t in (0 : ℝ)..(Real.pi / 2), ((1 + Real.sin t) ^ 2)⁻¹) = 2 / 3 := by
  let b := Real.pi / 2
  let D := fun t => 1 + Real.sin t
  let f := fun t => -Real.cos t / D t
  let g := fun t => -Real.cos t / (D t) ^ 2
  have hb : 0 < b := half_pos Real.pi_pos
  have hTop : b ≤ Real.pi := by dsimp [b]; linarith [Real.pi_pos]
  have hD (t : ℝ) (ht : t ∈ Icc 0 b) : D t ≠ 0 :=
    (show 0 < D t from zero_lt_one.trans_le (le_add_of_nonneg_right
      (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hTop)))).ne'
  have hC : Continuous D := continuous_const.add Real.continuous_sin
  have hInv := hC.continuousOn.inv₀ hD
  have hInvSq := (hC.continuousOn.pow 2).inv₀ (fun t ht => pow_ne_zero 2 (hD t ht))
  have hDeriv (t : ℝ) : HasDerivAt D (Real.cos t) t := by
    simpa only [D,add_comm] using (Real.hasDerivAt_sin t).const_add 1
  have hf (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt f (D t)⁻¹ t := by
    have hd := (Real.hasDerivAt_cos t).neg.div (hDeriv t) (hD t ht)
    convert hd using 1
    simp only [neg_neg,Pi.neg_apply]
    field_simp [hD t ht]
    dsimp only [D]
    nlinarith only [Real.sin_sq_add_cos_sq t]
  have hg (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt g (3 * ((D t) ^ 2)⁻¹ - (D t)⁻¹) t := by
    have hd := (Real.hasDerivAt_cos t).neg.div ((hDeriv t).pow 2) (pow_ne_zero 2 (hD t ht))
    convert hd using 1
    simp only [neg_neg,Pi.neg_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp [hD t ht]
    dsimp only [D]
    linear_combination (-2 : ℝ) * Real.sin_sq_add_cos_sq t
  have hBoth (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt (fun u => (f u + g u) / 3) ((D t) ^ 2)⁻¹ t := by
    convert ((hf t ht).add (hg t ht)).div_const 3 using 1
    ring
  have hInt₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := b)
    (by simpa only [uIcc_of_le hb.le] using hf) (hInv.intervalIntegrable_of_Icc hb.le)
  have hInt₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := b)
    (by simpa only [uIcc_of_le hb.le] using hBoth) (hInvSq.intervalIntegrable_of_Icc hb.le)
  refine ⟨hInt₁.trans ?_,hInt₂.trans ?_⟩
  · norm_num [f,D,b,Real.cos_pi_div_two,Real.sin_pi_div_two]
  · norm_num [f,g,D,b,Real.cos_pi_div_two,Real.sin_pi_div_two]

/-- The exact first and second coefficients of the weak-field integral.
Math Workspace anchor: h-ee8fa992982abb95 -/
theorem schwarzschild_deflection_moments : schwarzschildDeflectionMoment 1 = 2 ∧
    schwarzschildDeflectionMoment 2 = 5 * Real.pi / 4 - 4 / 3 := by
  let b := Real.pi / 2
  let D := fun t => (1 + Real.sin t)⁻¹
  have hb : 0 < b := half_pos Real.pi_pos
  have hTop : b ≤ Real.pi := by dsimp [b]; linarith [Real.pi_pos]
  have hs (t : ℝ) (ht : t ∈ Icc 0 b) : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hTop)
  have hD : ContinuousOn D (Icc 0 b) :=
    (continuousOn_const.add Real.continuous_sin.continuousOn).inv₀ (fun t ht =>
      (show 0 < 1 + Real.sin t by linarith [hs t ht]).ne')
  have hSin : IntervalIntegrable Real.sin volume 0 b := Real.continuous_sin.intervalIntegrable _ _
  have hInv : IntervalIntegrable D volume 0 b := hD.intervalIntegrable_of_Icc hb.le
  have hSinSq : IntervalIntegrable (fun t => Real.sin t ^ 2) volume 0 b :=
    (Real.continuous_sin.pow 2).intervalIntegrable _ _
  have hMixed : IntervalIntegrable (fun t => 2 * (Real.sin t * D t)) volume 0 b :=
    (continuousOn_const.mul (Real.continuous_sin.continuousOn.mul hD)).intervalIntegrable_of_Icc hb.le
  have hInvSq : IntervalIntegrable (fun t => D t ^ 2) volume 0 b := (hD.pow 2).intervalIntegrable_of_Icc hb.le
  obtain ⟨hRecip,hRecip2⟩ := inverse_one_add_sin_integrals
  have hD2 : (∫ t in (0 : ℝ)..b, D t ^ 2) = 2 / 3 := by
    simpa only [D,inv_pow] using hRecip2
  have hIntegralSin : (∫ t in (0 : ℝ)..b, Real.sin t) = 1 := by rw [integral_sin]; simp [b,Real.cos_pi_div_two]
  have hIntegralSinSq : (∫ t in (0 : ℝ)..b, Real.sin t ^ 2) = Real.pi / 4 := by
    rw [integral_sin_sq]
    simp [b,Real.cos_pi_div_two]
    ring
  have hCross : (∫ t in (0 : ℝ)..b, 2 * (Real.sin t * D t)) = Real.pi - 2 := by
    have hEq : (∫ t in (0 : ℝ)..b, 2 * (Real.sin t * D t)) = ∫ t in (0 : ℝ)..b, 2 * (1 - D t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hb.le] at ht
      dsimp only [D]
      have ht0 : 1 + Real.sin t ≠ 0 := (show 0 < 1 + Real.sin t by linarith [hs t ht]).ne'
      field_simp [ht0]
      ring
    rw [hEq,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub intervalIntegrable_const hInv,
      intervalIntegral.integral_const,hRecip]
    simp only [smul_eq_mul,sub_zero,mul_one,b]
    ring
  constructor
  · rw [(schwarzschild_deflection_moment_substitution 1).2]
    simp only [pow_one,schwarzschildDeflectionWeight]
    rw [intervalIntegral.integral_add hSin hInv,hIntegralSin,hRecip]
    norm_num
  · rw [(schwarzschild_deflection_moment_substitution 2).2]
    have hSquare : (fun t => schwarzschildDeflectionWeight (Real.sin t) ^ 2) =
        fun t => (Real.sin t ^ 2 + 2 * (Real.sin t * D t)) + D t ^ 2 := by
      funext t
      unfold schwarzschildDeflectionWeight D
      ring
    rw [hSquare,intervalIntegral.integral_add (hSinSq.add hMixed) hInvSq,
      intervalIntegral.integral_add hSinSq hMixed,hIntegralSinSq,hCross,hD2]
    ring

end

end MathLibrary.MathematicalRelativity
