import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic

/-! The cubic oscillatory integral at the fold and a uniform exterior-tail bound. -/

open Complex Filter MeasureTheory Set intervalIntegral
open scoped Topology Interval

namespace MathLibrary.MathematicalRelativity

/-- foldAiryPhase.
Math Workspace anchor: h-60c26f414e81d51e -/
noncomputable def foldAiryPhase (σ s : ℝ) : ℝ := s ^ 3 / 3 - σ * s

/-- foldAiryWave.
Math Workspace anchor: h-60c26f414e81d51e -/
noncomputable def foldAiryWave (σ s : ℝ) : ℂ := Complex.exp ((foldAiryPhase σ s : ℂ) * I)

/-- foldAiryTruncated.
Math Workspace anchor: h-60c26f414e81d51e -/
noncomputable def foldAiryTruncated (σ D : ℝ) : ℂ := ∫ s in -D..D, foldAiryWave σ s

private noncomputable def airySlope (σ s : ℝ) : ℝ := s ^ 2 - σ

private noncomputable def airyWeight (σ s : ℝ) : ℝ := (airySlope σ s)⁻¹

private noncomputable def airyWeightDerivative (σ s : ℝ) : ℝ := -(2 * s) / (airySlope σ s) ^ 2

private noncomputable def airyPrimitiveProduct (σ s : ℝ) : ℂ :=
  (airyWeight σ s : ℂ) * foldAiryWave σ s

private theorem airy_phase_deriv (σ s : ℝ) :
    HasDerivAt (foldAiryPhase σ) (airySlope σ s) s := by
  have h := ((hasDerivAt_pow 3 s).div_const 3).sub ((hasDerivAt_id s).const_mul σ)
  convert h using 1
  unfold airySlope
  ring

private theorem airy_wave_deriv (σ s : ℝ) :
    HasDerivAt (foldAiryWave σ) (foldAiryWave σ s * ((airySlope σ s : ℂ) * I)) s :=
  (((airy_phase_deriv σ s).ofReal_comp).mul_const I).cexp

private theorem airy_wave_continuous (σ : ℝ) : Continuous (foldAiryWave σ) := by
  unfold foldAiryWave foldAiryPhase
  fun_prop

private theorem airy_wave_norm (σ s : ℝ) : ‖foldAiryWave σ s‖ = 1 := by
  simp [foldAiryWave, Complex.norm_exp]

private theorem airy_weight_deriv (σ s : ℝ) (hs : airySlope σ s ≠ 0) :
    HasDerivAt (airyWeight σ) (airyWeightDerivative σ s) s := by
  have h := ((hasDerivAt_pow 2 s).sub_const σ).inv hs
  simpa [airyWeight, airyWeightDerivative, airySlope] using h

private theorem airy_product_deriv (σ s : ℝ) (hs : airySlope σ s ≠ 0) :
    HasDerivAt (airyPrimitiveProduct σ)
      (I * foldAiryWave σ s + (airyWeightDerivative σ s : ℂ) * foldAiryWave σ s) s := by
  have h := ((airy_weight_deriv σ s hs).ofReal_comp).mul (airy_wave_deriv σ s)
  convert h using 1
  have he : (airyWeight σ s : ℂ) * (airySlope σ s : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, airyWeight, inv_mul_cancel₀ hs, Complex.ofReal_one]
  linear_combination -(I * foldAiryWave σ s) * he

private theorem airy_slope_lower {σ A s : ℝ} (hA : 0 < A) (hσ : 2 * |σ| ≤ A ^ 2)
    (hs : A ≤ s) : s ^ 2 / 2 ≤ airySlope σ s := by
  have hs' : A ^ 2 ≤ s ^ 2 := (sq_le_sq₀ hA.le (hA.le.trans hs)).mpr hs
  unfold airySlope
  linarith [le_abs_self σ]

/-- Each finite positive Airy tail has a uniform inverse-square bound once
the cutoff exceeds the possible stationary points on a bounded parameter set.
Math Workspace anchor: h-60c26f414e81d51e -/
theorem fold_airy_right_tail {σ A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hσ : 2 * |σ| ≤ A ^ 2) :
    ‖∫ s in A..B, foldAiryWave σ s‖ ≤ 4 / A ^ 2 := by
  let K := foldAiryWave σ
  let g := airyPrimitiveProduct σ
  let Q := airyWeight σ
  let R := fun s => (airyWeightDerivative σ s : ℂ) * K s
  have hp (s : ℝ) (hs : s ∈ Icc A B) : 0 < airySlope σ s := by
    have hn : 0 < s := hA.trans_le hs.1
    exact (by positivity : 0 < s ^ 2 / 2).trans_le (airy_slope_lower hA hσ hs.1)
  have hContK := (airy_wave_continuous σ).continuousOn (s := Icc A B)
  have hContP : ContinuousOn (airySlope σ) (Icc A B) := by unfold airySlope; fun_prop
  have hContQ' : ContinuousOn (airyWeightDerivative σ) (Icc A B) := by
    unfold airyWeightDerivative
    exact (by fun_prop : ContinuousOn (fun s : ℝ => -(2 * s)) (Icc A B)).div
      (hContP.pow 2) (fun s hs => pow_ne_zero _ (hp s hs).ne')
  have hContR : ContinuousOn R (Icc A B) := (Complex.continuous_ofReal.comp_continuousOn hContQ').mul hContK
  have iK : IntervalIntegrable K volume A B := hContK.intervalIntegrable_of_Icc hAB
  have iR : IntervalIntegrable R volume A B := hContR.intervalIntegrable_of_Icc hAB
  have hFT : (∫ s in A..B, I * K s + R s) = g B - g A := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro s hs
      rw [uIcc_of_le hAB] at hs
      exact airy_product_deriv σ s (hp s hs).ne'
    · exact (iK.const_mul I).add iR
  rw [intervalIntegral.integral_add (iK.const_mul I) iR] at hFT
  have hMul : (∫ x in A..B, I * K x) = I * ∫ x in A..B, K x :=
    intervalIntegral.integral_const_mul I K
  rw [hMul] at hFT
  have hEq : I * (∫ s in A..B, K s) = g B - g A - ∫ s in A..B, R s :=
    (eq_sub_iff_add_eq).mpr hFT
  have hNormR : (∫ s in A..B, ‖R s‖) = Q A - Q B := by
    calc
      _ = ∫ s in A..B, -(airyWeightDerivative σ s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hAB] at hs
        change ‖(airyWeightDerivative σ s : ℂ) * K s‖ = _
        rw [norm_mul, airy_wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos]
        unfold airyWeightDerivative
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [hA.trans_le hs.1]) (sq_nonneg _)
      _ = -(Q B) - -(Q A) := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · intro s hs
          rw [uIcc_of_le hAB] at hs
          exact (airy_weight_deriv σ s (hp s hs).ne').neg
        · exact (hContQ'.neg.intervalIntegrable_of_Icc hAB)
      _ = _ := by ring
  have hG (s : ℝ) (hs : s ∈ Icc A B) : ‖g s‖ = Q s := by
    change ‖(Q s : ℂ) * K s‖ = Q s
    rw [norm_mul, airy_wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
    exact inv_pos.mpr (hp s hs)
  have hQA : Q A ≤ 2 / A ^ 2 := by
    have hA2 : 0 < A ^ 2 / 2 := by positivity
    have hPA := hp A ⟨le_rfl, hAB⟩
    calc
      _ ≤ (A ^ 2 / 2)⁻¹ := (inv_le_inv₀ hPA hA2).mpr (airy_slope_lower hA hσ le_rfl)
      _ = _ := by field_simp
  calc
    _ = ‖I * (∫ s in A..B, K s)‖ := by rw [norm_mul, norm_I, one_mul]
    _ = ‖g B - g A - ∫ s in A..B, R s‖ := by rw [hEq]
    _ ≤ (‖g B‖ + ‖g A‖) + ∫ s in A..B, ‖R s‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_integral_le_integral_norm hAB))
    _ = 2 * Q A := by
      rw [hG B ⟨hAB, le_rfl⟩, hG A ⟨le_rfl, hAB⟩, hNormR]
      ring
    _ ≤ 2 * (2 / A ^ 2) := mul_le_mul_of_nonneg_left hQA (by norm_num)
    _ = _ := by ring

/-- fold airy wave negative.
Math Workspace anchor: h-60c26f414e81d51e -/
theorem fold_airy_wave_negative (σ s : ℝ) :
    foldAiryWave σ (-s) = (starRingEnd ℂ) (foldAiryWave σ s) := by
  unfold foldAiryWave
  rw [← Complex.exp_conj]
  have h : foldAiryPhase σ (-s) = -foldAiryPhase σ s := by
    unfold foldAiryPhase
    ring
  rw [h]
  congr 1
  simp [mul_neg, neg_mul]

private theorem airy_conj_interval (σ A B : ℝ) :
    (∫ s in A..B, (starRingEnd ℂ) (foldAiryWave σ s)) =
      (starRingEnd ℂ) (∫ s in A..B, foldAiryWave σ s) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm
    ((airy_wave_continuous σ).intervalIntegrable A B)

/-- fold airy left tail.
Math Workspace anchor: h-60c26f414e81d51e -/
theorem fold_airy_left_tail {σ A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hσ : 2 * |σ| ≤ A ^ 2) :
    ‖∫ s in -B..-A, foldAiryWave σ s‖ ≤ 4 / A ^ 2 := by
  rw [← intervalIntegral.integral_comp_neg (f := foldAiryWave σ) (a := A) (b := B)]
  simp_rw [fold_airy_wave_negative, airy_conj_interval, Complex.norm_conj]
  exact fold_airy_right_tail hA hAB hσ

private theorem airy_cutoff_difference (σ A B : ℝ) :
    foldAiryTruncated σ B - foldAiryTruncated σ A =
      (∫ s in -B..-A, foldAiryWave σ s) + (∫ s in A..B, foldAiryWave σ s) := by
  have hI (a b : ℝ) : IntervalIntegrable (foldAiryWave σ) volume a b :=
    (airy_wave_continuous σ).intervalIntegrable a b
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hI (-B) (-A)) (hI (-A) A)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hI (-B) A) (hI A B)
  unfold foldAiryTruncated
  rw [← h2, ← h1]
  abel

/-- fold airy truncated cauchy bound.
Math Workspace anchor: h-60c26f414e81d51e -/
theorem fold_airy_truncated_cauchy_bound {σ A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hσ : 2 * |σ| ≤ A ^ 2) :
    ‖foldAiryTruncated σ B - foldAiryTruncated σ A‖ ≤ 8 / A ^ 2 := by
  rw [airy_cutoff_difference]
  exact (norm_add_le _ _).trans <| (add_le_add (fold_airy_left_tail hA hAB hσ)
    (fold_airy_right_tail hA hAB hσ)).trans_eq (by ring)

private theorem airy_tail_bound_tendsto :
    Tendsto (fun A : ℝ => 8 / A ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun A : ℝ => A⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have he := (h.pow 2).const_mul 8
  simpa [inv_pow, div_eq_mul_inv] using he

private theorem airy_raw_limit_exists (σ : ℝ) :
    ∃ v : ℂ, Tendsto (foldAiryTruncated σ) atTop (𝓝 v) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨D, hD⟩ := eventually_atTop.mp (airy_tail_bound_tendsto.eventually (gt_mem_nhds hε))
  let A := max D (1 + 2 * |σ|)
  have hBase : 1 + 2 * |σ| ≤ A := le_max_right _ _
  have hA1 : 1 ≤ A := by linarith [abs_nonneg σ]
  have hDom (x : ℝ) (hx : A ≤ x) : 2 * |σ| ≤ x ^ 2 := by
    have hx1 : 1 ≤ x := hA1.trans hx
    have hs : x ≤ x ^ 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ x) (by linarith : 0 ≤ x - 1)]
    linarith
  refine ⟨A, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  rcases le_total m n with h | h
  · rw [norm_sub_rev]
    exact (fold_airy_truncated_cauchy_bound (zero_lt_one.trans_le (hA1.trans hm)) h (hDom m hm)).trans_lt
      (hD m ((le_max_left _ _).trans hm))
  · exact (fold_airy_truncated_cauchy_bound (zero_lt_one.trans_le (hA1.trans hn)) h (hDom n hn)).trans_lt
      (hD n ((le_max_left _ _).trans hn))

private noncomputable def foldAiryRaw (σ : ℝ) : ℂ := Classical.choose (airy_raw_limit_exists σ)

/-- The normalized Airy value in the fold variable σ, corresponding to Ai(-σ).
Math Workspace anchor: h-60c26f414e81d51e -/
noncomputable def foldAiryValue (σ : ℝ) : ℂ := foldAiryRaw σ / (2 * (Real.pi : ℂ))

/-- fold airy integral limit.
Math Workspace anchor: h-60c26f414e81d51e -/
theorem fold_airy_integral_limit (σ : ℝ) :
    Tendsto (fun D => (foldAiryTruncated σ D) / (2 * (Real.pi : ℂ))) atTop (𝓝 (foldAiryValue σ)) :=
  (Classical.choose_spec (airy_raw_limit_exists σ)).div_const _

/-- fold airy tail to limit.
Math Workspace anchor: h-60c26f414e81d51e -/
theorem fold_airy_tail_to_limit {σ A : ℝ} (hA : 0 < A) (hσ : 2 * |σ| ≤ A ^ 2) :
    ‖foldAiryValue σ - foldAiryTruncated σ A / (2 * (Real.pi : ℂ))‖ ≤ 4 / (Real.pi * A ^ 2) := by
  have hlim : Tendsto (foldAiryTruncated σ) atTop (𝓝 (foldAiryRaw σ)) :=
    Classical.choose_spec (airy_raw_limit_exists σ)
  have hRaw : ‖foldAiryRaw σ - foldAiryTruncated σ A‖ ≤ 8 / A ^ 2 := by
    apply le_of_tendsto (hlim.sub_const (foldAiryTruncated σ A)).norm
    exact (eventually_ge_atTop A).mono fun B hB => fold_airy_truncated_cauchy_bound hA hB hσ
  unfold foldAiryValue
  rw [← sub_div, norm_div, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  exact (div_le_div_of_nonneg_right hRaw (by positivity)).trans_eq (by ring)

/-- fold airy integral uniform on bounded.
Math Workspace anchor: h-60c26f414e81d51e -/
theorem fold_airy_integral_uniform_on_bounded (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, ∀ D ≥ A, ∀ σ : ℝ, |σ| ≤ M →
      ‖foldAiryValue σ - foldAiryTruncated σ D / (2 * (Real.pi : ℂ))‖ < ε := by
  have hConst : 0 < (2 * Real.pi)⁻¹ := by positivity
  have h := airy_tail_bound_tendsto.const_mul ((2 * Real.pi)⁻¹)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (by simpa using hε)))
  let A := max N (1 + 2 * |M|)
  refine ⟨A, fun D hD σ hσ => ?_⟩
  have hA : 1 + 2 * |M| ≤ D := (le_max_right _ _).trans hD
  have hD1 : 1 ≤ D := by linarith [abs_nonneg M]
  have hSq : D ≤ D ^ 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ D) (by linarith : 0 ≤ D - 1)]
  have hDom : 2 * |σ| ≤ D ^ 2 := by linarith [le_abs_self M]
  have hTail := fold_airy_tail_to_limit (zero_lt_one.trans_le hD1) hDom
  refine hTail.trans_lt ?_
  have hb := hN D ((le_max_left _ _).trans hD)
  change (2 * Real.pi)⁻¹ * (8 / D ^ 2) < ε at hb
  have he : 4 / (Real.pi * D ^ 2) = (2 * Real.pi)⁻¹ * (8 / D ^ 2) := by ring
  rwa [he]

/-- fold airy value real.
Math Workspace anchor: h-60c26f414e81d51e -/
theorem fold_airy_value_real (σ : ℝ) : (foldAiryValue σ).im = 0 := by
  have cut_conj (A : ℝ) : (starRingEnd ℂ) (foldAiryTruncated σ A) = foldAiryTruncated σ A := by
    unfold foldAiryTruncated
    rw [← airy_conj_interval]
    simp_rw [← fold_airy_wave_negative, intervalIntegral.integral_comp_neg, neg_neg]
  have hIm (A : ℝ) : (foldAiryTruncated σ A).im = 0 := by
    have h := congrArg Complex.im (cut_conj A)
    simp only [Complex.conj_im] at h
    linarith
  have hRaw : Tendsto (foldAiryTruncated σ) atTop (𝓝 (foldAiryRaw σ)) :=
    Classical.choose_spec (airy_raw_limit_exists σ)
  have hImRaw : (foldAiryRaw σ).im = 0 := by
    have h := Complex.continuous_im.continuousAt.tendsto.comp hRaw
    have hz : Tendsto (fun A : ℝ => (foldAiryTruncated σ A).im) atTop (𝓝 0) := by
      simp_rw [hIm]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h hz
  unfold foldAiryValue
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.div_ofReal_im, hImRaw, zero_div]

/-- The exact $w^{-1/3}$ substitution in the unperturbed critical Airy phase.
Math Workspace anchor: h-42dad117dc06420e -/
theorem fold_airy_phase_scaled {w : ℝ} (hw : 0 < w) (β s : ℝ) :
    w * ((w ^ (-1 / 3 : ℝ) * s) ^ 3 / 3 - β * (w ^ (-1 / 3 : ℝ) * s)) =
      foldAiryPhase (w ^ (2 / 3 : ℝ) * β) s := by
  let h := w ^ (1 / 3 : ℝ)
  have hh : 0 < h := Real.rpow_pos_of_pos hw _
  have hCube : h ^ 3 = w := by
    dsimp [h]
    rw [← Real.rpow_mul_natCast hw.le]
    norm_num
  have hSq : h ^ 2 = w ^ (2 / 3 : ℝ) := by
    dsimp [h]
    rw [← Real.rpow_mul_natCast hw.le]
    norm_num
  rw [show (-1 / 3 : ℝ) = -(1 / 3) by ring, Real.rpow_neg hw.le]
  change w * ((h⁻¹ * s) ^ 3 / 3 - β * (h⁻¹ * s)) = foldAiryPhase (w ^ (2 / 3 : ℝ) * β) s
  rw [← hSq, ← hCube]
  unfold foldAiryPhase
  field_simp [hh.ne']

end MathLibrary.MathematicalRelativity
