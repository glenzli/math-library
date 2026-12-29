import MathLibrary.MathematicalRelativity.SchwarzschildStaticReadouts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Asymptotics.Defs

/-! # Proper distance and acceleration near the exterior horizon -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter Set MeasureTheory
open scoped Interval Topology Asymptotics

/-- Radial length from the horizon on a static spatial slice.
Math Workspace anchor: h-d9e8e85a9482a08c -/
def schwarzschildHorizonLength (rₛ r : ℝ) : ℝ :=
  ∫ u in rₛ..r, (schwarzschildLapse rₛ u)⁻¹

private theorem inverse_sqrt_power {u : ℝ} (hu : 0 ≤ u) :
    (Real.sqrt u)⁻¹ = u ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg hu, Real.sqrt_eq_rpow]

private theorem inverse_sqrt_integrable {δ : ℝ} (hδ : 0 < δ) :
    IntervalIntegrable (fun u : ℝ => (Real.sqrt u)⁻¹) volume 0 δ := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := δ)
    (r := -(1 / 2 : ℝ)) (by norm_num)
  apply h.congr
  intro u hu
  rw [uIoc_of_le hδ.le] at hu
  exact (inverse_sqrt_power hu.1.le).symm

private theorem inverse_sqrt_integral {δ : ℝ} (hδ : 0 < δ) :
    (∫ u in (0 : ℝ)..δ, (Real.sqrt u)⁻¹) = 2 * Real.sqrt δ := by
  calc
    _ = ∫ u in (0 : ℝ)..δ, u ^ (-(1 / 2 : ℝ)) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hδ.le] at hu
      exact inverse_sqrt_power hu.1
    _ = _ := by
      rw [integral_rpow (Or.inl (by norm_num : -1 < -(1 / 2 : ℝ)))]
      have hHalf : (-(1 / 2 : ℝ)) + 1 = 1 / 2 := by norm_num
      simp only [hHalf, ← Real.sqrt_eq_rpow, Real.sqrt_zero, sub_zero]
      ring

/-- Translation to the exterior displacement and integration of the
square-root singularity give two explicit bounds on the actual length.
Math Workspace anchor: h-d9e8e85a9482a08c -/
theorem schwarzschild_horizon_length_bounds {rₛ δ : ℝ} (hₛ : 0 < rₛ) (hδ : 0 < δ) :
    2 * Real.sqrt (rₛ * δ) ≤ schwarzschildHorizonLength rₛ (rₛ + δ) ∧
      schwarzschildHorizonLength rₛ (rₛ + δ) ≤ 2 * Real.sqrt ((rₛ + δ) * δ) := by
  have hTranslate : schwarzschildHorizonLength rₛ (rₛ + δ) =
      ∫ u in (0 : ℝ)..δ, Real.sqrt (rₛ + u) * (Real.sqrt u)⁻¹ := by
    unfold schwarzschildHorizonLength
    have hShift (u : ℝ) (hu : u ∈ Icc 0 δ) :
        (schwarzschildLapse rₛ (u + rₛ))⁻¹ = Real.sqrt (rₛ + u) * (Real.sqrt u)⁻¹ := by
      have hRad : 0 < u + rₛ := by linarith [hu.1]
      have hF : schwarzschildF rₛ (u + rₛ) = u / (u + rₛ) := by
        unfold schwarzschildF
        field_simp
        ring
      rw [schwarzschildLapse, hF, Real.sqrt_div hu.1, inv_div, div_eq_mul_inv, add_comm u rₛ]
    calc
      _ = ∫ u in (0 : ℝ)..δ, (schwarzschildLapse rₛ (u + rₛ))⁻¹ := by
        simpa only [zero_add, add_comm δ rₛ] using (intervalIntegral.integral_comp_add_right
          (a := (0 : ℝ)) (b := δ) (f := fun u => (schwarzschildLapse rₛ u)⁻¹) rₛ).symm
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hδ.le] at hu
        exact hShift u hu
  have hInv := inverse_sqrt_integrable hδ
  have hCont : Continuous (fun u : ℝ => Real.sqrt (rₛ + u)) :=
    Real.continuous_sqrt.comp (continuous_const.add continuous_id)
  have hInt := hInv.continuousOn_mul hCont.continuousOn
  have hLo := intervalIntegral.integral_mono_on hδ.le (hInv.const_mul (Real.sqrt rₛ)) hInt
    (fun u hu => mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [hu.1]))
      (inv_nonneg.mpr (Real.sqrt_nonneg u)))
  have hHi := intervalIntegral.integral_mono_on hδ.le hInt (hInv.const_mul (Real.sqrt (rₛ + δ)))
    (fun u hu => mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [hu.2]))
      (inv_nonneg.mpr (Real.sqrt_nonneg u)))
  rw [hTranslate]
  constructor
  · rw [Real.sqrt_mul hₛ.le]
    rw [intervalIntegral.integral_const_mul, inverse_sqrt_integral hδ] at hLo
    linarith
  · rw [Real.sqrt_mul (by positivity : 0 ≤ rₛ + δ)]
    rw [intervalIntegral.integral_const_mul, inverse_sqrt_integral hδ] at hHi
    linarith

private theorem horizon_sqrt_decomposition {rₛ δ : ℝ} (hₛ : 0 < rₛ) :
    Real.sqrt (rₛ + δ) = Real.sqrt rₛ * Real.sqrt (1 + δ / rₛ) := by
  rw [← Real.sqrt_mul hₛ.le]
  congr 1
  field_simp

private theorem horizon_scaled_sqrt_bounds {rₛ δ : ℝ} (hₛ : 0 < rₛ) (hδ : 0 < δ) :
    1 ≤ Real.sqrt (1 + δ / rₛ) ∧ Real.sqrt (1 + δ / rₛ) ≤ 1 + δ / (2 * rₛ) := by
  have hw : 0 < δ / rₛ := div_pos hδ hₛ
  have hEq : δ / (2 * rₛ) = (δ / rₛ) / 2 := by ring
  refine ⟨?_, ?_⟩
  · simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + δ / rₛ by linarith)
  · rw [hEq]
    apply (Real.sqrt_le_left (by linarith : 0 ≤ 1 + (δ / rₛ) / 2)).2
    nlinarith only [sq_nonneg (δ / rₛ)]

/-- Exact linear error bounds for the dimensionless leading length and lapse
ratios at positive exterior displacement.
Math Workspace anchor: h-d9e8e85a9482a08c -/
theorem schwarzschild_horizon_normalized_bounds {rₛ δ : ℝ} (hₛ : 0 < rₛ) (hδ : 0 < δ) :
    let normalizedLength := schwarzschildHorizonLength rₛ (rₛ + δ) / (2 * Real.sqrt (rₛ * δ))
    let normalizedLapse := schwarzschildLapse rₛ (rₛ + δ) / Real.sqrt (δ / rₛ)
    1 ≤ normalizedLength ∧ normalizedLength ≤ 1 + δ / (2 * rₛ) ∧
      1 - δ / (2 * rₛ) ≤ normalizedLapse ∧ normalizedLapse ≤ 1 := by
  intro normalizedLength normalizedLapse
  let w := Real.sqrt (1 + δ / rₛ)
  obtain ⟨hwLower, hwUpper⟩ := horizon_scaled_sqrt_bounds hₛ hδ
  have hw : 0 < w := lt_of_lt_of_le zero_lt_one hwLower
  obtain ⟨hLo, hHi⟩ := schwarzschild_horizon_length_bounds hₛ hδ
  have hDen : 0 < 2 * Real.sqrt (rₛ * δ) := by positivity
  have hNum : 2 * Real.sqrt ((rₛ + δ) * δ) = (2 * Real.sqrt (rₛ * δ)) * w := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ rₛ + δ), Real.sqrt_mul hₛ.le,
      horizon_sqrt_decomposition hₛ]
    dsimp only [w]
    ring
  have hLengthHi : normalizedLength ≤ w := by
    apply (div_le_iff₀ hDen).2
    rw [mul_comm w, ← hNum]
    exact hHi
  have hF : schwarzschildF rₛ (rₛ + δ) = δ / (rₛ + δ) := by
    unfold schwarzschildF
    field_simp
    ring
  have hnₑ : 0 < Real.sqrt rₛ := Real.sqrt_pos.mpr hₛ
  have hnδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hLapse : normalizedLapse = 1 / w := by
    dsimp only [normalizedLapse, schwarzschildLapse]
    rw [hF, Real.sqrt_div hδ.le, Real.sqrt_div hδ.le, horizon_sqrt_decomposition hₛ]
    change (Real.sqrt δ / (Real.sqrt rₛ * w)) / (Real.sqrt δ / Real.sqrt rₛ) = 1 / w
    field_simp [hnₑ.ne', hnδ.ne', hw.ne']
  have hGap : 1 - 1 / w ≤ w - 1 := by
    have hGapEq : 1 - 1 / w = (w - 1) / w := by
      rw [sub_div, div_self hw.ne']
    rw [hGapEq]
    exact (div_le_iff₀ hw).2 (le_mul_of_one_le_right (by linarith [show 1 ≤ w from hwLower]) hwLower)
  refine ⟨(le_div_iff₀ hDen).2 (by simpa using hLo), hLengthHi.trans hwUpper, ?_, ?_⟩
  · rw [hLapse]
    linarith [show w ≤ 1 + δ / (2 * rₛ) from hwUpper]
  · rw [hLapse]
    exact (div_le_iff₀ hw).2 (by simpa only [one_mul] using hwLower)

/-- The two exact one-sided Big-O relative bounds asserted in the paired
solution, expressed in the positive displacement from the horizon.
Math Workspace anchor: h-d9e8e85a9482a08c -/
theorem schwarzschild_horizon_relative_errors {rₛ : ℝ} (hₛ : 0 < rₛ) :
    (fun δ => schwarzschildHorizonLength rₛ (rₛ + δ) / (2 * Real.sqrt (rₛ * δ)) - 1)
        =O[𝓝[>] (0 : ℝ)] (fun δ => δ / rₛ) ∧
      (fun δ => schwarzschildLapse rₛ (rₛ + δ) / Real.sqrt (δ / rₛ) - 1)
        =O[𝓝[>] (0 : ℝ)] (fun δ => δ / rₛ) := by
  have hSide : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  constructor
  · apply Asymptotics.IsBigO.of_bound (1 / 2)
    filter_upwards [hSide] with δ hδ
    obtain ⟨hLo,hHi,_,_⟩ := schwarzschild_horizon_normalized_bounds hₛ hδ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hLo),
      abs_of_pos (div_pos hδ hₛ)]
    calc
      _ ≤ δ / (2 * rₛ) := by linarith
      _ = _ := by ring
  · apply Asymptotics.IsBigO.of_bound (1 / 2)
    filter_upwards [hSide] with δ hδ
    obtain ⟨_,_,hLo,hHi⟩ := schwarzschild_horizon_normalized_bounds hₛ hδ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hHi),
      abs_of_pos (div_pos hδ hₛ)]
    calc
      _ ≤ δ / (2 * rₛ) := by linarith
      _ = _ := by ring

private theorem schwarzschild_horizon_shift {rₛ : ℝ} :
    Tendsto (fun r : ℝ => r - rₛ) (𝓝[>] rₛ) (𝓝[>] 0) := by
  have hSide : ∀ᶠ r in 𝓝[>] rₛ, rₛ < r := self_mem_nhdsWithin
  refine tendsto_nhdsWithin_iff.2 ⟨?_, hSide.mono fun _ h => sub_pos.mpr h⟩
  have hCont : Continuous (fun r : ℝ => r - rₛ) := continuous_id.sub continuous_const
  simpa using (hCont.continuousAt (x := rₛ)).tendsto.mono_left nhdsWithin_le_nhds

/-- The ratio of lapse to radial proper distance, and the product of static
proper acceleration and radial proper distance, have the stated exterior limits.
Math Workspace anchor: h-d9e8e85a9482a08c -/
theorem schwarzschild_horizon_length_lapse_and_acceleration_limits {c rₛ : ℝ}
    (hₛ : 0 < rₛ) :
    Tendsto (fun r => schwarzschildLapse rₛ r / schwarzschildHorizonLength rₛ r)
        (𝓝[>] rₛ) (𝓝 (1 / (2 * rₛ))) ∧
      Tendsto (fun r => schwarzschildHorizonLength rₛ r * schwarzschildStaticAcceleration c rₛ r)
        (𝓝[>] rₛ) (𝓝 (c ^ 2)) := by
  let l := 𝓝[>] (0 : ℝ)
  let L := fun δ => schwarzschildHorizonLength rₛ (rₛ + δ) / (2 * Real.sqrt (rₛ * δ))
  let N := fun δ => schwarzschildLapse rₛ (rₛ + δ) / Real.sqrt (δ / rₛ)
  have hRight : ∀ᶠ δ in l, 0 < δ := self_mem_nhdsWithin
  have hUpper : Tendsto (fun δ : ℝ => 1 + δ / (2 * rₛ)) l (𝓝 1) := by
    have h : Continuous (fun δ : ℝ => 1 + δ / (2 * rₛ)) := by fun_prop
    simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hLower : Tendsto (fun δ : ℝ => 1 - δ / (2 * rₛ)) l (𝓝 1) := by
    have h : Continuous (fun δ : ℝ => 1 - δ / (2 * rₛ)) := by fun_prop
    simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hL : Tendsto L l (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    · exact hRight.mono fun _ hδ => (schwarzschild_horizon_normalized_bounds hₛ hδ).1
    · exact hRight.mono fun _ hδ => (schwarzschild_horizon_normalized_bounds hₛ hδ).2.1
  have hN : Tendsto N l (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower tendsto_const_nhds
    · exact hRight.mono fun _ hδ => (schwarzschild_horizon_normalized_bounds hₛ hδ).2.2.1
    · exact hRight.mono fun _ hδ => (schwarzschild_horizon_normalized_bounds hₛ hδ).2.2.2
  have hScale : Tendsto (fun _ : ℝ => 1 / (2 * rₛ)) l (𝓝 (1 / (2 * rₛ))) :=
    tendsto_const_nhds
  have hJoint : Tendsto (fun δ => (1 / (2 * rₛ)) * (N δ / L δ)) l
      (𝓝 (1 / (2 * rₛ))) := by
    simpa using hScale.mul (hN.div hL one_ne_zero)
  have hShifted : Tendsto (fun δ => schwarzschildLapse rₛ (rₛ + δ) /
      schwarzschildHorizonLength rₛ (rₛ + δ)) l (𝓝 (1 / (2 * rₛ))) := by
    apply hJoint.congr'
    filter_upwards [hRight] with δ hδ
    have hRoot : Real.sqrt (rₛ * δ) = rₛ * Real.sqrt (δ / rₛ) := by
      calc
        _ = Real.sqrt (rₛ ^ 2 * (δ / rₛ)) := by congr 1; field_simp
        _ = _ := by rw [Real.sqrt_mul (sq_nonneg rₛ), Real.sqrt_sq hₛ.le]
    have hRho : 0 < schwarzschildHorizonLength rₛ (rₛ + δ) :=
      (by positivity : 0 < 2 * Real.sqrt (rₛ * δ)).trans_le (schwarzschild_horizon_length_bounds hₛ hδ).1
    have hNroot : 0 < Real.sqrt (δ / rₛ) := Real.sqrt_pos.mpr (div_pos hδ hₛ)
    dsimp only [N, L]
    rw [hRoot]
    field_simp
  have hShift := schwarzschild_horizon_shift (rₛ := rₛ)
  have hRatio : Tendsto (fun r => schwarzschildLapse rₛ r / schwarzschildHorizonLength rₛ r)
      (𝓝[>] rₛ) (𝓝 (1 / (2 * rₛ))) := by
    have h := hShifted.comp hShift
    simpa only [Function.comp_def, add_sub_cancel] using h
  refine ⟨hRatio, ?_⟩
  have hRec := hRatio.inv₀ (by positivity : (1 / (2 * rₛ) : ℝ) ≠ 0)
  have hFactor : Tendsto (fun r : ℝ => c ^ 2 * rₛ / (2 * r ^ 2)) (𝓝[>] rₛ)
      (𝓝 (c ^ 2 * rₛ / (2 * rₛ ^ 2))) := by
    have hCont : ContinuousAt (fun r : ℝ => c ^ 2 * rₛ / (2 * r ^ 2)) rₛ :=
      continuousAt_const.div (by fun_prop) (by positivity)
    exact hCont.tendsto.mono_left nhdsWithin_le_nhds
  have hValue : (1 / (2 * rₛ))⁻¹ * (c ^ 2 * rₛ / (2 * rₛ ^ 2)) = c ^ 2 := by
    field_simp
  rw [← hValue]
  apply (hRec.mul hFactor).congr'
  filter_upwards [show ∀ᶠ r in 𝓝[>] rₛ, rₛ < r from self_mem_nhdsWithin] with r hr
  simp only [schwarzschildStaticAcceleration, inv_div]
  ring

end

end MathLibrary.MathematicalRelativity
