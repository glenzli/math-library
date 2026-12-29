import MathLibrary.MathematicalRelativity.SchwarzschildCriticalDeflectionModel
import MathLibrary.MathematicalRelativity.SchwarzschildDeflectionTurning
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The finite remainder after subtraction of the photon-sphere logarithm -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval

/-- The normalized residual factor multiplying the singular model.
Math Workspace anchor: h-95662d11f9ab4d39 -/
def schwarzschildCriticalTau (δ s : ℝ) : ℝ := (δ * s + ((2 - δ) / 3) * s ^ 2) / (δ + s)

/-- The regularized integrand left after the singular term is subtracted.
Math Workspace anchor: h-95662d11f9ab4d39 -/
def schwarzschildCriticalRemainder (δ s : ℝ) : ℝ :=
  ((Real.sqrt (1 - schwarzschildCriticalTau δ s))⁻¹ - 1) / Real.sqrt (s * (δ + s))

/-- The physical angular window on one leg, measured from s = 0 at the
closest point up to the chosen s = a.
Math Workspace anchor: h-6a229aa3e8c57cd9 -/
def schwarzschildCriticalWindow (δ a : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..a, (Real.sqrt (s * (δ + (1 - δ) * s - (2 - δ) / 3 * s ^ 2)))⁻¹

private theorem critical_tau_bounds {δ s : ℝ} (hδ : δ ∈ Icc (0 : ℝ) (1 / 2))
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    0 ≤ schwarzschildCriticalTau δ s ∧ schwarzschildCriticalTau δ s ≤ s ∧ schwarzschildCriticalTau δ s ≤ 5 / 6 := by
  let h := (2 - δ) / 3
  have h0 : 0 ≤ h := by dsimp only [h]; linarith [hδ.2]
  have hh : h ≤ 2 / 3 := by dsimp only [h]; linarith [hδ.1]
  have h1 : h ≤ 1 := hh.trans (by norm_num)
  have hDen : 0 < δ + s := add_pos_of_nonneg_of_pos hδ.1 hs.1
  change 0 ≤ (δ * s + h * s ^ 2) / (δ + s) ∧ (δ * s + h * s ^ 2) / (δ + s) ≤ s ∧ _
  have hτ : schwarzschildCriticalTau δ s = h * s + (1 - h) * (δ * s / (δ + s)) := by
    change (δ * s + h * s ^ 2) / (δ + s) = _
    field_simp [hDen.ne']
    ring
  refine ⟨div_nonneg (add_nonneg (mul_nonneg hδ.1 hs.1.le) (mul_nonneg h0 (sq_nonneg s))) hDen.le,?_,?_⟩
  · apply (div_le_iff₀ hDen).2
    nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg s)]
  · have hDS : δ * s / (δ + s) ≤ δ := (div_le_iff₀ hDen).2 (by nlinarith only [sq_nonneg δ])
    rw [hτ]
    calc
      _ ≤ h + (1 - h) * δ := add_le_add (mul_le_of_le_one_right h0 hs.2)
        (mul_le_mul_of_nonneg_left hDS (sub_nonneg.mpr h1))
      _ ≤ h + (1 - h) * (1 / 2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hδ.2 (sub_nonneg.mpr h1))
      _ ≤ _ := by linarith only [hh]

private theorem critical_remainder_bounds {δ s : ℝ} (hδ : δ ∈ Icc (0 : ℝ) (1 / 2))
    (hs : s ∈ Ioc (0 : ℝ) 1) : 0 ≤ schwarzschildCriticalRemainder δ s ∧
      schwarzschildCriticalRemainder δ s ≤ 3 := by
  let τ := schwarzschildCriticalTau δ s
  let U := Real.sqrt (1 - τ)
  let A := Real.sqrt (s * (δ + s))
  obtain ⟨hτ0,hτs,hτ1⟩ := critical_tau_bounds hδ hs
  change 0 ≤ τ at hτ0
  change τ ≤ s at hτs
  change τ ≤ 5 / 6 at hτ1
  have hU : 0 < U := Real.sqrt_pos.mpr (by linarith only [hτ1])
  have hU2 : U ^ 2 = 1 - τ := Real.sq_sqrt (by linarith only [hτ1])
  have hULo : (1 : ℝ) / 3 ≤ U := (sq_le_sq₀ (by norm_num) hU.le).1 (by rw [hU2]; linarith only [hτ1])
  have hD : 0 < U * (1 + U) := by positivity
  have hA : 0 < A := Real.sqrt_pos.mpr (mul_pos hs.1 (add_pos_of_nonneg_of_pos hδ.1 hs.1))
  have hASq : A ^ 2 = s * (δ + s) :=
    Real.sq_sqrt (mul_nonneg hs.1.le (add_nonneg hδ.1 hs.1.le))
  have hALo : s ≤ A := (sq_le_sq₀ hs.1.le hA.le).1 (by
    rw [hASq]
    nlinarith only [mul_nonneg hs.1.le hδ.1])
  have hId : U⁻¹ - 1 = τ / (U * (1 + U)) := by
    field_simp [hU.ne',show 1 + U ≠ 0 by positivity]
    nlinarith only [hU2]
  have hDenLo : (1 : ℝ) / 3 ≤ U * (1 + U) := by nlinarith only [hULo,sq_nonneg U]
  change 0 ≤ (U⁻¹ - 1) / A ∧ (U⁻¹ - 1) / A ≤ 3
  rw [hId]
  refine ⟨div_nonneg (div_nonneg hτ0 hD.le) hA.le,?_⟩
  apply (div_le_iff₀ hA).2
  calc
    _ ≤ τ / (1 / 3) := div_le_div_of_nonneg_left hτ0 (by norm_num) hDenLo
    _ ≤ _ := by linarith only [hτs,hALo]

private theorem critical_remainder_measurable (δ : ℝ) : Measurable (schwarzschildCriticalRemainder δ) := by
  unfold schwarzschildCriticalRemainder schwarzschildCriticalTau
  fun_prop

private theorem critical_remainder_integrable {δ a : ℝ} (hδ : δ ∈ Icc (0 : ℝ) (1 / 2))
    (ha : a ∈ Ioc (0 : ℝ) 1) : IntervalIntegrable (schwarzschildCriticalRemainder δ) volume 0 a := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.1.le]
  apply Integrable.mono' (g := fun _ => (3 : ℝ))
  · haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) a)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact measure_Ioc_lt_top⟩
    exact integrable_const _
  · exact (critical_remainder_measurable δ).aestronglyMeasurable
  · apply (ae_restrict_mem measurableSet_Ioc).mono
    intro s hs
    obtain ⟨hlo,hhi⟩ := critical_remainder_bounds hδ ⟨hs.1,hs.2.trans ha.2⟩
    simpa only [Real.norm_eq_abs,abs_of_nonneg hlo] using hhi

/-- Subtraction is exact on the truncated integral. Both summands are
integrable as the simple turning point is approached from the exterior.
Math Workspace anchor: h-95662d11f9ab4d39 -/
theorem schwarzschild_critical_window_split {δ a : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 2))
    (ha : a ∈ Ioc (0 : ℝ) 1) :
    schwarzschildCriticalWindow δ a = schwarzschildCriticalModelIntegral δ a +
      ∫ s in (0 : ℝ)..a, schwarzschildCriticalRemainder δ s := by
  have hModel := (schwarzschild_critical_model_evaluation hδ.1 ha.1).1
  have hRest := critical_remainder_integrable (Ioc_subset_Icc_self hδ) ha
  unfold schwarzschildCriticalWindow schwarzschildCriticalModelIntegral
  rw [← intervalIntegral.integral_add hModel hRest]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ha.1.le]
  apply (ae_restrict_iff' measurableSet_Ioc).2
  apply ae_of_all volume
  intro s hs
  let τ := schwarzschildCriticalTau δ s
  let A := Real.sqrt (s * (δ + s))
  let U := Real.sqrt (1 - τ)
  have hDen : 0 < δ + s := add_pos hδ.1 hs.1
  have hA : 0 < A := Real.sqrt_pos.mpr (mul_pos hs.1 hDen)
  have hτ := (critical_tau_bounds (Ioc_subset_Icc_self hδ) ⟨hs.1,hs.2.trans ha.2⟩).2.2
  have hU : 0 < U := Real.sqrt_pos.mpr (by dsimp only [τ]; linarith only [hτ])
  have hFactor : s * (δ + (1 - δ) * s - (2 - δ) / 3 * s ^ 2) = s * (δ + s) * (1 - τ) := by
    dsimp only [τ,schwarzschildCriticalTau]
    field_simp [hDen.ne']
    ring
  change (Real.sqrt (s * (δ + (1 - δ) * s - (2 - δ) / 3 * s ^ 2)))⁻¹ =
    (Real.sqrt (s * (δ + s)))⁻¹ + schwarzschildCriticalRemainder δ s
  rw [hFactor,Real.sqrt_mul (mul_nonneg hs.1.le hDen.le)]
  change (A * U)⁻¹ = A⁻¹ + (U⁻¹ - 1) / A
  field_simp [hA.ne',hU.ne']
  ring

private theorem critical_remainder_continuous_at_zero {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ContinuousAt (fun δ => schwarzschildCriticalRemainder δ s) 0 := by
  have hs0 : s ≠ 0 := hs.1.ne'
  have hτ : ContinuousAt (fun δ => schwarzschildCriticalTau δ s) 0 := by
    unfold schwarzschildCriticalTau
    have hCnum : Continuous (fun δ : ℝ => δ * s + (2 - δ) / 3 * s ^ 2) := by fun_prop
    exact hCnum.continuousAt.div (continuousAt_id.add continuousAt_const) (by simpa using hs0)
  have hA : Continuous (fun δ => Real.sqrt (s * (δ + s))) := by fun_prop
  have hU : ContinuousAt (fun δ => Real.sqrt (1 - schwarzschildCriticalTau δ s)) 0 :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub hτ)
  have hArg0 := (critical_tau_bounds (by norm_num : (0 : ℝ) ∈ Icc 0 (1 / 2)) hs).2.2
  have hU0 : Real.sqrt (1 - schwarzschildCriticalTau 0 s) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith only [hArg0])).ne'
  have hA0 : Real.sqrt (s * (0 + s)) ≠ 0 := (Real.sqrt_pos.mpr (by
    rw [zero_add]; exact mul_pos hs.1 hs.1)).ne'
  exact ((hU.inv₀ hU0).sub continuousAt_const).div hA.continuousAt hA0

/-- A uniform bound on the remainder justifies the limit under the integral
as the two roots merge; no singular integral is used in dominated convergence.
Math Workspace anchor: h-95662d11f9ab4d39 -/
theorem schwarzschild_critical_remainder_integral_limit {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun δ => ∫ s in (0 : ℝ)..a, schwarzschildCriticalRemainder δ s) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ s in (0 : ℝ)..a, schwarzschildCriticalRemainder 0 s)) := by
  have hAt : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < 1 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (fun _ => (3 : ℝ)) (Eventually.of_forall (fun δ => (critical_remainder_measurable δ).aestronglyMeasurable))
    (by
      filter_upwards [self_mem_nhdsWithin,hAt] with δ hδ hd
      have hδ' : 0 < δ := hδ
      apply ae_of_all volume
      intro s hs
      rw [uIoc_of_le ha.1.le] at hs
      obtain ⟨hLo,hHi⟩ := critical_remainder_bounds ⟨hδ'.le,hd.le⟩ ⟨hs.1,hs.2.trans ha.2⟩
      simpa only [Real.norm_eq_abs,abs_of_nonneg hLo] using hHi)
    intervalIntegrable_const (ae_of_all volume (fun s hs => by
      rw [uIoc_of_le ha.1.le] at hs
      exact (critical_remainder_continuous_at_zero ⟨hs.1,hs.2.trans ha.2⟩).tendsto.mono_left nhdsWithin_le_nhds))

/-- The finite part of the logarithmic divergence, for every fixed cut-off a.
Math Workspace anchor: h-6a229aa3e8c57cd9 -/
def schwarzschildCriticalFinitePart (a : ℝ) : ℝ := 2 * Real.log (2 / (1 + Real.sqrt (1 - 2 * a / 3)))

/-- Evaluation of the actual limiting residual, including its original
form with division by s. The continuous primitive gives the exact constant.
Math Workspace anchor: h-6a229aa3e8c57cd9 -/
theorem schwarzschild_critical_remainder_evaluation {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..a, schwarzschildCriticalRemainder 0 s) = schwarzschildCriticalFinitePart a ∧
    (∫ s in (0 : ℝ)..a, ((Real.sqrt (1 - 2 * s / 3))⁻¹ - 1) / s) = schwarzschildCriticalFinitePart a := by
  let U := fun s => Real.sqrt (1 - 2 * s / 3)
  let P := fun s => -2 * Real.log (1 + U s)
  let f := fun s => (2 / 3) / (U s * (1 + U s))
  have hR (s : ℝ) (hs : s ∈ Icc 0 a) : 0 < 1 - 2 * s / 3 := by linarith [hs.2,ha.2]
  have hU (s : ℝ) (hs : s ∈ Icc 0 a) : 0 < U s := Real.sqrt_pos.mpr (hR s hs)
  have hC : Continuous U := by dsimp only [U]; fun_prop
  have hF : ContinuousOn f (Icc (0 : ℝ) a) := continuousOn_const.div
    (hC.continuousOn.mul (continuousOn_const.add hC.continuousOn))
    (fun s hs => mul_ne_zero (hU s hs).ne' (by positivity))
  have hDeriv (s : ℝ) (hs : s ∈ Icc 0 a) : HasDerivAt P (f s) s := by
    have hArg : HasDerivAt (fun t : ℝ => 1 - 2 * t / 3) (-(2 / 3 : ℝ)) s := by
      have hd := ((hasDerivAt_id s).const_mul (2 : ℝ)).div_const (3 : ℝ)
      simpa only [id_eq,mul_one] using hd.const_sub 1
    have hS : HasDerivAt U (1 / (2 * U s) * (-(2 / 3 : ℝ))) s :=
      (Real.hasDerivAt_sqrt (hR s hs).ne').comp s hArg
    have hD : 0 < 1 + U s := by linarith [hU s hs]
    have hd := ((Real.hasDerivAt_log hD.ne').comp s (hS.const_add 1)).const_mul (-2)
    have hD' : HasDerivAt (fun t => -2 * Real.log (1 + U t))
        (-2 * (1 + U s)⁻¹ * (1 / (2 * U s) * (-(2 / 3 : ℝ)))) s := by
      simpa only [Function.comp_apply,add_comm (U s),mul_assoc,add_comm (U _)] using hd
    convert hD' using 1
    dsimp only [f]
    field_simp [(hU s hs).ne',hD.ne']
  have hEval := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := a)
    (by simpa only [uIcc_of_le ha.1.le] using hDeriv) (hF.intervalIntegrable_of_Icc ha.1.le)
  have hEnd : P a - P 0 = schwarzschildCriticalFinitePart a := by
    have hU0 : U 0 = 1 := by norm_num [U]
    unfold P schwarzschildCriticalFinitePart
    rw [hU0,show (1 : ℝ) + 1 = 2 by norm_num,Real.log_div (by norm_num)
      (show 1 + Real.sqrt (1 - 2 * a / 3) ≠ 0 by positivity)]
    dsimp only [U]
    ring
  have hValue (s : ℝ) (hs : s ∈ Ioc 0 a) : ((U s)⁻¹ - 1) / s = f s := by
    have hU' := hU s (Ioc_subset_Icc_self hs)
    have hSq : U s ^ 2 = 1 - 2 * s / 3 := Real.sq_sqrt (hR s (Ioc_subset_Icc_self hs)).le
    have hDen : 0 < 1 + U s := by linarith
    unfold f
    field_simp [hU'.ne',hDen.ne',hs.1.ne']
    nlinarith only [hSq]
  have hRaw (s : ℝ) (hs : s ∈ Ioc 0 a) : schwarzschildCriticalRemainder 0 s = ((U s)⁻¹ - 1) / s := by
    have hτ : schwarzschildCriticalTau 0 s = 2 * s / 3 := by
      unfold schwarzschildCriticalTau
      field_simp [hs.1.ne']
      ring
    unfold schwarzschildCriticalRemainder
    rw [hτ,zero_add,← sq,Real.sqrt_sq hs.1.le]
  have hI₁ : (∫ s in (0 : ℝ)..a, schwarzschildCriticalRemainder 0 s) = ∫ s in (0 : ℝ)..a, f s := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ha.1.le]
    exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all volume (fun s hs => (hRaw s hs).trans (hValue s hs)))
  have hI₂ : (∫ s in (0 : ℝ)..a, ((U s)⁻¹ - 1) / s) = ∫ s in (0 : ℝ)..a, f s := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ha.1.le]
    exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all volume hValue)
  exact ⟨hI₁.trans (hEval.trans hEnd),hI₂.trans (hEval.trans hEnd)⟩

/-- The truncated angular window has the same logarithmic coefficient and
its own finite constant. This includes the full ray when a = 1.
Math Workspace anchor: h-6a229aa3e8c57cd9 -/
theorem schwarzschild_critical_window_log_limit {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun δ => schwarzschildCriticalWindow δ a - Real.log (4 * a / δ)) (𝓝[>] (0 : ℝ))
      (𝓝 (schwarzschildCriticalFinitePart a)) := by
  have hRest := schwarzschild_critical_remainder_integral_limit ha
  rw [(schwarzschild_critical_remainder_evaluation ha).1] at hRest
  have hSum := (schwarzschild_critical_model_log_limit ha.1).add hRest
  rw [zero_add] at hSum
  apply hSum.congr'
  have hAt : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < 1 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,hAt] with δ hd hn
  have hd' : 0 < δ := hd
  change schwarzschildCriticalModelIntegral δ a - Real.log (4 * a / δ) + _ = _
  rw [schwarzschild_critical_window_split ⟨hd',hn.le⟩ ha]
  ring

/-- Shortening the angular window to zero makes its finite contribution
vanish continuously.
Math Workspace anchor: h-6a229aa3e8c57cd9 -/
theorem schwarzschild_critical_finite_part_at_zero :
    Tendsto schwarzschildCriticalFinitePart (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let P := fun a : ℝ => 2 / (1 + Real.sqrt (1 - 2 * a / 3))
  have hP : P 0 = 1 := by norm_num [P]
  have hC : ContinuousAt P 0 := by
    have hs : Continuous (fun a : ℝ => Real.sqrt (1 - 2 * a / 3)) := by fun_prop
    exact continuousAt_const.div (continuousAt_const.add hs.continuousAt) (by norm_num)
  have hP' : Tendsto P (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    rw [← hP]
    exact hC.tendsto.mono_left nhdsWithin_le_nhds
  have hLog := ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hP').const_mul 2
  simpa only [Real.log_one,mul_zero] using hLog

/-- For a strictly interior cut-off, the window is exactly half the finite
azimuth of the physical ray between the two matching outer radii.
Math Workspace anchor: h-6a229aa3e8c57cd9 -/
theorem schwarzschild_critical_window_finite_readout {M e ℓ outer a : ℝ} (hM : 0 < M)
    (he : 0 < e) (hℓ : 0 < ℓ) (hOuter : 3 * M < outer)
    (hRoot : schwarzschildEffectivePotential M 0 ℓ outer = e ^ 2) (ha : a ∈ Ioo (0 : ℝ) 1) :
    let R := outer / (1 - a)
    let X := schwarzschildNullScatteringOrbit M e ℓ outer
    let clock := schwarzschildNullScatteringClock e ℓ outer
    (X.azimuth (clock (-Real.sqrt (R - outer))) - X.azimuth (clock (Real.sqrt (R - outer)))) / 2 =
      schwarzschildCriticalWindow (schwarzschildCriticalGap (2 * M / outer)) a := by
  intro R X clock
  let h := 2 * M / outer
  let δ := schwarzschildCriticalGap h
  let g := fun z => (Real.sqrt (schwarzschildDeflectionRadicand h z))⁻¹
  have hO : 0 < outer := (show 0 < 3 * M by positivity).trans hOuter
  have hDen : 0 < 1 - a := sub_pos.mpr ha.2
  have hR : outer < R := (lt_div_iff₀ hDen).2 (by nlinarith only [mul_pos hO ha.1])
  have hZ : outer / R = 1 - a := by dsimp only [R]; field_simp [hO.ne',hDen.ne']
  obtain ⟨_,_,_,_,_,_,_,_,_,hRead⟩ := schwarzschild_scattering_finite_azimuth hM he hℓ hOuter hRoot hR hR
  change X.azimuth (clock (-Real.sqrt (R - outer))) - X.azimuth (clock (Real.sqrt (R - outer))) =
    (∫ z in (outer / R)..1, g z) + ∫ z in (outer / R)..1, g z at hRead
  have hSub := intervalIntegral.integral_comp_sub_left (a := 0) (b := a) g 1
  rw [hZ] at hRead
  simp only [sub_zero] at hSub
  rw [hRead,← hSub]
  change ((∫ s in (0 : ℝ)..a, g (1 - s)) + (∫ s in (0 : ℝ)..a, g (1 - s))) / 2 = _
  have hF : (fun s => g (1 - s)) = (fun s =>
      (Real.sqrt (s * (δ + (1 - δ) * s - (2 - δ) / 3 * s ^ 2)))⁻¹) := by
    funext s
    change (Real.sqrt (schwarzschildDeflectionRadicand h (1 - s)))⁻¹ = _
    have hh : h = (2 - δ) / 3 := by dsimp only [δ,schwarzschildCriticalGap]; ring
    rw [(schwarzschild_critical_deflection_reflected h).1 s]
    change (Real.sqrt (s * (δ + (1 - δ) * s - h * s ^ 2)))⁻¹ = _
    rw [hh]
  rw [hF]
  unfold schwarzschildCriticalWindow
  ring

/-- At the full angular window the finite part is the source's 17.2
constant, and the full azimuth is the one obtained from the actual ray.
Math Workspace anchor: h-95662d11f9ab4d39 -/
theorem schwarzschild_critical_half_azimuth_limit :
    Tendsto (fun δ => schwarzschildDeflectionAzimuth ((2 - δ) / 3) / 2 - Real.log (4 / δ))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.log (2 / (1 + (Real.sqrt 3)⁻¹)))) := by
  have hOne : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
  have hLim := schwarzschild_critical_window_log_limit hOne
  have hRate : (Real.sqrt 3)⁻¹ = Real.sqrt (1 - (2 : ℝ) * 1 / 3) := by
    rw [← Real.sqrt_inv]
    congr 1
    norm_num
  have hConst : schwarzschildCriticalFinitePart 1 = 2 * Real.log (2 / (1 + (Real.sqrt 3)⁻¹)) := by
    rw [hRate]
    rfl
  rw [hConst] at hLim
  apply hLim.congr'
  exact Eventually.of_forall (fun δ => by
    have h := (schwarzschild_critical_deflection_reflected ((2 - δ) / 3)).2
    have hGap : schwarzschildCriticalGap ((2 - δ) / 3) = δ := by unfold schwarzschildCriticalGap; ring
    rw [hGap] at h
    simp only [mul_one]
    change schwarzschildCriticalWindow δ 1 - Real.log (4 / δ) =
      schwarzschildDeflectionAzimuth ((2 - δ) / 3) / 2 - Real.log (4 / δ)
    rw [h]
    rfl)

end

end MathLibrary.MathematicalRelativity
