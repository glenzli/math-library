import MathLibrary.MathematicalRelativity.SchwarzschildDeflectionTurning

/-! # Cubic error for two finite scattering observation radii -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set MeasureTheory
open scoped Interval

private theorem deflection_density_tail_pointwise {h z : ℝ} (hh : h ∈ Ioo (0 : ℝ) (2 / 3))
    (hz : z ∈ Icc 0 (Real.sqrt (1 - h) / 2)) :
    let S := Real.sqrt (1 - h)
    let D := schwarzschildDeflectionRadicand h z
    0 < D ∧ 0 ≤ (Real.sqrt D)⁻¹ - S⁻¹ ∧
      (Real.sqrt D)⁻¹ - S⁻¹ ≤ 2 * z ^ 2 / S ^ 3 := by
  intro S D
  have hS : 0 < S := Real.sqrt_pos.mpr (by linarith [hh.2])
  have hS2 : S ^ 2 = 1 - h := Real.sq_sqrt (by linarith [hh.2])
  have hSLe : S ≤ 1 := (sq_le_sq₀ hS.le (by norm_num)).1 (by rw [hS2]; nlinarith [hh.1])
  have hz1 : z ≤ 1 := by linarith [hz.2]
  have hHZ : 0 ≤ h * z := mul_nonneg hh.1.le hz.1
  have hHZ' : h * z ≤ 1 := (mul_le_of_le_one_right hh.1.le hz1).trans (by linarith [hh.2])
  have hFactor : S ^ 2 - D = z ^ 2 * (1 - h * z) := by
    rw [hS2]
    dsimp only [D,schwarzschildDeflectionRadicand]
    ring
  have hDiff0 : 0 ≤ S ^ 2 - D := by rw [hFactor]; exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hHZ')
  have hDiffHi : S ^ 2 - D ≤ z ^ 2 := by
    rw [hFactor]
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith only [hHZ])
  have hzSq : z ^ 2 ≤ (S / 2) ^ 2 := (sq_le_sq₀ hz.1 (by positivity)).2 hz.2
  have hDLo : (S / 2) ^ 2 ≤ D := by nlinarith only [hzSq,hDiffHi,sq_nonneg S]
  have hD : 0 < D := (sq_pos_of_pos (half_pos hS)).trans_le hDLo
  let A := Real.sqrt D
  have hA : 0 < A := Real.sqrt_pos.mpr hD
  have hA2 : A ^ 2 = D := Real.sq_sqrt hD.le
  have hALo : S / 2 ≤ A := (sq_le_sq₀ (by positivity) hA.le).1 (by rwa [hA2])
  have hAHi : A ≤ S := (sq_le_sq₀ hA.le hS.le).1 (by rw [hA2]; linarith only [hDiff0])
  let den := (S + A) * A * S
  have hDen : 0 < den := by dsimp [den]; positivity
  have hDenLo : S ^ 3 / 2 ≤ den := by
    calc
      _ = S * (S / 2) * S := by ring
      _ ≤ (S + A) * (S / 2) * S := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hS.le
      _ ≤ den := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hALo (by positivity)) hS.le
  have hEq : A⁻¹ - S⁻¹ = (S ^ 2 - D) / den := by
    rw [← hA2]
    unfold den
    field_simp [hA.ne',hS.ne',show S + A ≠ 0 by positivity]
    ring
  refine ⟨hD,sub_nonneg.mpr ((inv_le_inv₀ hS hA).2 hAHi),?_⟩
  change A⁻¹ - S⁻¹ ≤ _
  rw [hEq]
  calc
    _ ≤ z ^ 2 / den := div_le_div_of_nonneg_right hDiffHi hDen.le
    _ ≤ z ^ 2 / (S ^ 3 / 2) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hDenLo
    _ = _ := by ring

private theorem deflection_one_tail {h k : ℝ} (hh : h ∈ Ioo (0 : ℝ) (2 / 3))
    (hk : k ∈ Icc 0 (Real.sqrt (1 - h) / 2)) :
    let S := Real.sqrt (1 - h)
    let g := fun z => (Real.sqrt (schwarzschildDeflectionRadicand h z))⁻¹
    let error := (∫ z in (0 : ℝ)..k, g z) - k / S
    0 ≤ error ∧ error ≤ 2 / 3 * (k / S) ^ 3 := by
  intro S g error
  have hC : Continuous (fun z => schwarzschildDeflectionRadicand h z) := by
    dsimp [schwarzschildDeflectionRadicand]
    fun_prop
  have hPos (z : ℝ) (hz : z ∈ Icc 0 k) : 0 < schwarzschildDeflectionRadicand h z :=
    (deflection_density_tail_pointwise hh ⟨hz.1,hz.2.trans hk.2⟩).1
  have hC₁ : ContinuousOn g (Icc 0 k) :=
    (Real.continuous_sqrt.comp hC).continuousOn.inv₀ (fun z hz => (Real.sqrt_pos.mpr (hPos z hz)).ne')
  have hC₂ : ContinuousOn (fun z => g z - S⁻¹) (Icc 0 k) := hC₁.sub continuousOn_const
  have hC₃ : Continuous (fun z : ℝ => 2 / S ^ 3 * z ^ 2) := by fun_prop
  have hI := (hC₁.intervalIntegrable_of_Icc (μ := volume) hk.1)
  have hIntEq : error = ∫ z in (0 : ℝ)..k, g z - S⁻¹ := by
    rw [intervalIntegral.integral_sub hI intervalIntegrable_const,intervalIntegral.integral_const,
      sub_zero,smul_eq_mul]
    rfl
  rw [hIntEq]
  refine ⟨intervalIntegral.integral_nonneg hk.1 (fun z hz =>
    (deflection_density_tail_pointwise hh ⟨hz.1,hz.2.trans hk.2⟩).2.1),?_⟩
  have hUpper := intervalIntegral.integral_mono_on (μ := volume) hk.1 (hC₂.intervalIntegrable_of_Icc hk.1)
    (hC₃.intervalIntegrable 0 k) (by
      intro z hz
      have hb := (deflection_density_tail_pointwise hh ⟨hz.1,hz.2.trans hk.2⟩).2.2
      change g z - S⁻¹ ≤ 2 * z ^ 2 / S ^ 3 at hb
      simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hb)
  rw [intervalIntegral.integral_const_mul,integral_pow] at hUpper
  exact hUpper.trans_eq (by norm_num; ring)

/-- The difference between the infinite and finite readouts of the actual
null ray has the source's two leading tail terms and a uniform cubic bound.
Math Workspace anchor: h-a56a50a47c8a746e -/
theorem schwarzschild_scattering_finite_endpoint_error {M e ℓ outer R₁ R₂ : ℝ}
    (hM : 0 < M) (he : 0 < e) (hℓ : 0 < ℓ) (hOuter : 3 * M < outer)
    (hRoot : schwarzschildEffectivePotential M 0 ℓ outer = e ^ 2)
    (h₁ : outer < R₁) (h₂ : outer < R₂)
    (hFar₁ : 2 * schwarzschildScatteringImpact M outer ≤ R₁)
    (hFar₂ : 2 * schwarzschildScatteringImpact M outer ≤ R₂) :
    let h := 2 * M / outer
    let b := ℓ / e
    let X := schwarzschildNullScatteringOrbit M e ℓ outer
    let clock := schwarzschildNullScatteringClock e ℓ outer
    let φ := X.azimuth (clock (-Real.sqrt (R₂ - outer))) - X.azimuth (clock (Real.sqrt (R₁ - outer)))
    let remainder := (schwarzschildDeflectionAzimuth h - φ) - b * (R₁⁻¹ + R₂⁻¹)
    0 ≤ remainder ∧ remainder ≤ (2 / 3) * b ^ 3 * ((R₁ ^ 3)⁻¹ + (R₂ ^ 3)⁻¹) := by
  intro h b X clock φ remainder
  let S := Real.sqrt (1 - h)
  let g := fun z => (Real.sqrt (schwarzschildDeflectionRadicand h z))⁻¹
  have hO : 0 < outer := (show 0 < 3 * M by positivity).trans hOuter
  have hh : h ∈ Ioo (0 : ℝ) (2 / 3) :=
    ⟨by dsimp only [h]; positivity,(div_lt_iff₀ hO).2 (by linarith)⟩
  have hS : 0 < S := Real.sqrt_pos.mpr (by linarith [hh.2])
  have hS2 : S ^ 2 = 1 - h := Real.sq_sqrt (by linarith [hh.2])
  have hSHi : S ≤ 1 := (sq_le_sq₀ hS.le (by norm_num)).1 (by rw [hS2]; nlinarith [hh.1])
  have hB : b = outer / S := (schwarzschild_scattering_impact_iff hM hOuter he hℓ).1 hRoot
  have hNear {R : ℝ} (hR : outer < R) (hFar : 2 * schwarzschildScatteringImpact M outer ≤ R) :
      outer / R ∈ Icc 0 (S / 2) := by
    have hR0 : 0 < R := hO.trans hR
    refine ⟨div_nonneg hO.le hR0.le,(div_le_iff₀ hR0).2 ?_⟩
    change 2 * (outer / S) ≤ R at hFar
    rw [← mul_div_assoc] at hFar
    have hCross := (div_le_iff₀ hS).1 hFar
    linarith only [hCross]
  have hK₁ := hNear h₁ hFar₁
  have hK₂ := hNear h₂ hFar₂
  have hTotal : IntervalIntegrable g volume 0 1 := (schwarzschild_deflection_sine_substitution hh.2).1
  have hSplit {k : ℝ} (hk : k ∈ Icc 0 (S / 2)) :
      (∫ z in (0 : ℝ)..k, g z) + (∫ z in k..1, g z) = ∫ z in (0 : ℝ)..1, g z := by
    have hk1 : k ≤ 1 := by linarith [hk.2]
    have int₁ : IntervalIntegrable g volume 0 k := hTotal.mono_set (by
      rw [uIcc_of_le hk.1,uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right hk1)
    have int₂ : IntervalIntegrable g volume k 1 := hTotal.mono_set (by
      rw [uIcc_of_le hk1,uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_left hk.1)
    exact intervalIntegral.integral_add_adjacent_intervals int₁ int₂
  obtain ⟨_,_,_,_,_,_,_,_,_,hRead⟩ := schwarzschild_scattering_finite_azimuth hM he hℓ hOuter hRoot h₁ h₂
  change φ = (∫ z in (outer / R₁)..1, g z) + ∫ z in (outer / R₂)..1, g z at hRead
  have hTotalDifference : schwarzschildDeflectionAzimuth h - φ =
      (∫ z in (0 : ℝ)..(outer / R₁), g z) + (∫ z in (0 : ℝ)..(outer / R₂), g z) := by
    change 2 * (∫ z in (0 : ℝ)..1, g z) - φ = _
    rw [hRead]
    linarith only [hSplit hK₁,hSplit hK₂]
  have hScale (R : ℝ) : (outer / R) / S = b * R⁻¹ := by rw [hB]; ring
  have hRemainder : remainder =
      ((∫ z in (0 : ℝ)..(outer / R₁), g z) - (outer / R₁) / S) +
      ((∫ z in (0 : ℝ)..(outer / R₂), g z) - (outer / R₂) / S) := by
    change schwarzschildDeflectionAzimuth h - φ - b * (R₁⁻¹ + R₂⁻¹) = _
    rw [hTotalDifference,hScale R₁,hScale R₂]
    ring
  obtain ⟨hZ₁,hU₁⟩ := deflection_one_tail hh hK₁
  obtain ⟨hZ₂,hU₂⟩ := deflection_one_tail hh hK₂
  rw [hRemainder]
  refine ⟨add_nonneg hZ₁ hZ₂,(add_le_add hU₁ hU₂).trans_eq ?_⟩
  change (2 / 3) * ((outer / R₁) / S) ^ 3 + (2 / 3) * ((outer / R₂) / S) ^ 3 = _
  rw [hScale R₁,hScale R₂]
  simp only [mul_pow,inv_pow]
  ring

end

end MathLibrary.MathematicalRelativity
