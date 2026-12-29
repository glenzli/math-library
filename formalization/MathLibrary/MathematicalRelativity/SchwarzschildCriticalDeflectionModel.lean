import MathLibrary.MathematicalRelativity.SchwarzschildDeflectionIntegral
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! # The singular model at the critical photon radius -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set Filter MeasureTheory
open scoped Topology Interval

/-- The exact coefficient of the simple zero as it approaches the double zero.
Math Workspace anchor: h-95662d11f9ab4d39 -/
def schwarzschildCriticalGap (h : ℝ) : ℝ := 2 - 3 * h

/-- The source model integral, with a variable but fixed upper end.
Math Workspace anchor: h-c5840894d6f699c9 -/
def schwarzschildCriticalModelIntegral (δ a : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..a, (Real.sqrt (s * (δ + s)))⁻¹

/-- Reflection about the turning endpoint gives the original exact cubic
radicand in the variable s, including the first-order term when δ > 0.
Math Workspace anchor: h-95662d11f9ab4d39 -/
theorem schwarzschild_critical_deflection_reflected (h : ℝ) :
    let δ := schwarzschildCriticalGap h
    (∀ s : ℝ, schwarzschildDeflectionRadicand h (1 - s) = s * (δ + (1 - δ) * s - h * s ^ 2)) ∧
      schwarzschildDeflectionAzimuth h / 2 =
        ∫ s in (0 : ℝ)..1, (Real.sqrt (s * (δ + (1 - δ) * s - h * s ^ 2)))⁻¹ := by
  intro δ
  have hFactor (s : ℝ) : schwarzschildDeflectionRadicand h (1 - s) =
      s * (δ + (1 - δ) * s - h * s ^ 2) := by
    dsimp only [schwarzschildDeflectionRadicand,δ,schwarzschildCriticalGap]
    ring
  refine ⟨hFactor,?_⟩
  have hSub := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun z => (Real.sqrt (schwarzschildDeflectionRadicand h z))⁻¹) 1
  simp only [sub_self,sub_zero,hFactor] at hSub
  unfold schwarzschildDeflectionAzimuth
  rw [← hSub]
  ring

/-- The model integral is genuinely integrable at zero for δ > 0. The
square-root substitution and the standard derivative of arsinh evaluate it.
Math Workspace anchor: h-c5840894d6f699c9 -/
theorem schwarzschild_critical_model_evaluation {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    IntervalIntegrable (fun s => (Real.sqrt (s * (δ + s)))⁻¹) volume 0 a ∧
      schwarzschildCriticalModelIntegral δ a = 2 * Real.arsinh (Real.sqrt (a / δ)) ∧
      schwarzschildCriticalModelIntegral δ a =
        2 * Real.log ((Real.sqrt a + Real.sqrt (a + δ)) / Real.sqrt δ) := by
  let U := Real.sqrt δ
  let b := Real.sqrt a
  let g := fun s => (Real.sqrt (s * (δ + s)))⁻¹
  let f := fun t => 2 / Real.sqrt (δ + t ^ 2)
  have hU : 0 < U := Real.sqrt_pos.mpr hδ
  have hUq : U ^ 2 = δ := Real.sq_sqrt hδ.le
  have hb : 0 < b := Real.sqrt_pos.mpr ha
  have hbq : b ^ 2 = a := Real.sq_sqrt ha.le
  have hC : Continuous f := by
    have hCArg : Continuous (fun t : ℝ => δ + t ^ 2) := by fun_prop
    exact continuous_const.div (Real.continuous_sqrt.comp hCArg) (fun t => (Real.sqrt_pos.mpr (by positivity)).ne')
  have hG (t : ℝ) (ht : 0 < t) : (g ∘ fun x : ℝ => x ^ 2) t * (2 * t) = f t := by
    change (Real.sqrt (t ^ 2 * (δ + t ^ 2)))⁻¹ * (2 * t) = _
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le]
    dsimp only [f]
    field_simp [ht.ne', (Real.sqrt_pos.mpr (by positivity : 0 < δ + t ^ 2)).ne']
  have hAE : (fun t => (g ∘ fun x : ℝ => x ^ 2) t * (2 * t)) =ᵐ[volume.restrict (Ι 0 b)] f := by
    rw [uIoc_of_le hb.le]
    exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all volume (fun t ht => hG t ht.1))
  have hDerivative (t : ℝ) (_ : t ∈ Ioo (min 0 b) (max 0 b)) :
      HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by simpa using (hasDerivAt_pow 2 t)
  have hPositive (t : ℝ) (ht : t ∈ Ioo (min 0 b) (max 0 b)) : 0 ≤ 2 * t := by
    rw [min_eq_left hb.le,max_eq_right hb.le] at ht
    exact mul_nonneg (by norm_num) ht.1.le
  have hPowC : ContinuousOn (fun x : ℝ => x ^ 2) (uIcc 0 b) := (continuous_id.pow 2).continuousOn
  have hSub := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (g := g) hPowC hDerivative hPositive
  have hInt := hSub.1 ((intervalIntegrable_congr_ae hAE).2 (hC.intervalIntegrable 0 b))
  have hEq := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g) hPowC hDerivative hPositive
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),hbq] at hInt hEq
  rw [intervalIntegral.integral_congr_ae_restrict hAE] at hEq
  have hS (t : ℝ) : Real.sqrt (1 + (t / U) ^ 2) = Real.sqrt (δ + t ^ 2) / U := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hU.le)).1
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (t / U) ^ 2),div_pow,div_pow,
      Real.sq_sqrt (by positivity : 0 ≤ δ + t ^ 2),hUq]
    field_simp [hδ.ne']
  have hPrimitive (t : ℝ) (_ : t ∈ uIcc 0 b) : HasDerivAt (fun x => 2 * Real.arsinh (x / U)) (f t) t := by
    have hd := ((Real.hasDerivAt_arsinh (t / U)).comp t ((hasDerivAt_id t).div_const U)).const_mul 2
    convert hd using 1
    dsimp only [f]
    rw [hS]
    field_simp [hU.ne',(Real.sqrt_pos.mpr (by positivity : 0 < δ + t ^ 2)).ne']
  have hCal := intervalIntegral.integral_eq_sub_of_hasDerivAt hPrimitive (hC.intervalIntegrable 0 b)
  have hRad : Real.sqrt (a / δ) = b / U := Real.sqrt_div ha.le _
  have hAr : schwarzschildCriticalModelIntegral δ a = 2 * Real.arsinh (Real.sqrt (a / δ)) := by
    change (∫ s in (0 : ℝ)..a,g s) = _
    rw [← hEq,hCal,hRad]
    simp
  refine ⟨hInt,hAr,?_⟩
  rw [hAr,Real.arsinh,hRad,hS b,hbq,← add_div,add_comm δ a]

/-- Subtracting the logarithm leaves a remainder tending to zero at the
positive threshold. The factor 4a records the dependence on the upper end.
Math Workspace anchor: h-c5840894d6f699c9 -/
theorem schwarzschild_critical_model_log_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun δ => schwarzschildCriticalModelIntegral δ a - Real.log (4 * a / δ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let A := Real.sqrt a
  let P := fun δ => (A + Real.sqrt (a + δ)) / (2 * A)
  have hA : 0 < A := Real.sqrt_pos.mpr ha
  have hP0 : P 0 = 1 := by
    dsimp only [P,A]
    rw [add_zero,← two_mul,div_self (mul_ne_zero (by norm_num) hA.ne')]
  have hC : Continuous P := ((continuous_const.add
    (Real.continuous_sqrt.comp (continuous_const.add continuous_id))).div_const (2 * A))
  have hP : Tendsto P (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have h : Tendsto P (𝓝[>] (0 : ℝ)) (𝓝 (P 0)) := hC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hP0] at h
  have hLog : Tendsto (fun δ => Real.log (P δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hP
    simpa only [Real.log_one] using h
  have hTwice : Tendsto (fun δ => 2 * Real.log (P δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using hLog.const_mul 2
  apply hTwice.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hd
  have hδ : 0 < δ := hd
  let U := Real.sqrt δ
  have hU : 0 < U := Real.sqrt_pos.mpr hδ
  have hCheck : 4 * a / δ = (2 * A / U) ^ 2 := by
    rw [div_pow,mul_pow,show A ^ 2 = a from Real.sq_sqrt ha.le,show U ^ 2 = δ from Real.sq_sqrt hδ.le]
    ring
  have hFull := (schwarzschild_critical_model_evaluation hδ ha).2.2
  have hLogDiff : Real.log ((A + Real.sqrt (a + δ)) / U) - Real.log (2 * A / U) = Real.log (P δ) := by
    rw [← Real.log_div (by dsimp only [U,A]; positivity) (by dsimp only [U,A]; positivity)]
    congr 1
    dsimp only [P]
    field_simp [hU.ne',hA.ne']
  rw [hFull,hCheck,Real.log_pow]
  change 2 * Real.log (P δ) = 2 * Real.log ((A + Real.sqrt (a + δ)) / U) - 2 * Real.log (2 * A / U)
  linarith only [hLogDiff]

end

end MathLibrary.MathematicalRelativity
