import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace MathLibrary.Analysis

open MeasureTheory Set
open scoped ENNReal

private theorem integral_abs_cos_sub (a : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, |Real.cos (θ - a)|) = 2 := by
  have hPeriod : Function.Periodic (fun x : ℝ => |Real.cos x|) Real.pi := by
    intro x
    simp only [Real.cos_add_pi, abs_neg]
  have hOrdered : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hAbs : (∫ θ in -(Real.pi / 2)..Real.pi / 2, |Real.cos θ|) =
      ∫ θ in -(Real.pi / 2)..Real.pi / 2, Real.cos θ := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le hOrdered] at hθ
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hθ)
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => |Real.cos x|) a, zero_sub,
    show Real.pi - a = -a + Real.pi by ring,
    hPeriod.intervalIntegral_add_eq (-a) (-(Real.pi / 2)),
    show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring,
    hAbs, integral_cos, Real.sin_neg, Real.sin_pi_div_two]
  norm_num

/-- The integral of the absolute planar projection over a half-turn is twice
the Euclidean length of the vector. -/
theorem integral_abs_planar_projection (v₁ v₂ : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, |v₁ * Real.cos θ + v₂ * Real.sin θ|) =
      2 * Real.sqrt (v₁ ^ 2 + v₂ ^ 2) := by
  let z : ℂ := ⟨v₁, v₂⟩
  have hNorm : ‖z‖ = Real.sqrt (v₁ ^ 2 + v₂ ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (v₁ * v₁ + v₂ * v₂) = Real.sqrt (v₁ ^ 2 + v₂ ^ 2)
    rw [pow_two, pow_two]
  have hRe : ‖z‖ * Real.cos z.arg = v₁ := Complex.norm_mul_cos_arg z
  have hIm : ‖z‖ * Real.sin z.arg = v₂ := Complex.norm_mul_sin_arg z
  have hProjection (θ : ℝ) : |v₁ * Real.cos θ + v₂ * Real.sin θ| =
      ‖z‖ * |Real.cos (θ - z.arg)| := by
    have hDot : v₁ * Real.cos θ + v₂ * Real.sin θ = ‖z‖ * Real.cos (θ - z.arg) := by
      rw [← hRe, ← hIm, Real.cos_sub]
      ring
    rw [hDot, abs_mul, abs_of_nonneg (norm_nonneg z)]
  calc
    _ = ∫ θ in (0 : ℝ)..Real.pi, ‖z‖ * |Real.cos (θ - z.arg)| :=
      intervalIntegral.integral_congr fun θ _ => hProjection θ
    _ = ‖z‖ * (∫ θ in (0 : ℝ)..Real.pi, |Real.cos (θ - z.arg)|) :=
      intervalIntegral.integral_const_mul _ _
    _ = _ := by rw [integral_abs_cos_sub, hNorm, mul_comm]

/-- The nonnegative half-turn projection integral on the closed angular interval,
in the Euclidean vector form used by Tonelli's theorem. -/
theorem lintegral_abs_planar_projection_on_Icc (v : EuclideanSpace ℝ (Fin 2)) :
    (∫⁻ θ in Icc (0 : ℝ) Real.pi, ENNReal.ofReal |v 0 * Real.cos θ + v 1 * Real.sin θ|) =
      2 * ENNReal.ofReal ‖v‖ := by
  let f (θ : ℝ) := |v 0 * Real.cos θ + v 1 * Real.sin θ|
  change (∫⁻ θ in Icc (0 : ℝ) Real.pi, ENNReal.ofReal (f θ)) = 2 * ENNReal.ofReal ‖v‖
  have hContinuous : Continuous f :=
    ((continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)).abs
  have hIntegrable : IntegrableOn f (Icc 0 Real.pi) := hContinuous.continuousOn.integrableOn_Icc
  have hInterval : (∫ θ in (0 : ℝ)..Real.pi, f θ) = ∫ θ in Icc (0 : ℝ) Real.pi, f θ := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, restrict_Ioc_eq_restrict_Icc]
  have hNorm : Real.sqrt (v 0 ^ 2 + v 1 ^ 2) = ‖v‖ := by
    have hSq := EuclideanSpace.real_norm_sq_eq v
    rw [Fin.sum_univ_two] at hSq
    rw [← hSq, Real.sqrt_sq (norm_nonneg v)]
  rw [← ofReal_integral_eq_lintegral_ofReal hIntegrable
    (Filter.Eventually.of_forall fun θ => abs_nonneg _), ← hInterval,
    show (∫ θ in (0 : ℝ)..Real.pi, f θ) = 2 * Real.sqrt (v 0 ^ 2 + v 1 ^ 2) from
      integral_abs_planar_projection (v 0) (v 1), hNorm,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

end MathLibrary.Analysis
