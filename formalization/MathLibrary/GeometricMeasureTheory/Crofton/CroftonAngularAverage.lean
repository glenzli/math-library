import MathLibrary.GeometricMeasureTheory.Crofton.CroftonGeometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Interval

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem crofton_abs_cos_periodic :
    Function.Periodic (fun θ => |Real.cos θ|) Real.pi := by
  intro θ
  change |Real.cos (θ + Real.pi)| = |Real.cos θ|
  rw [Real.cos_add_pi, abs_neg]

private theorem crofton_integral_shifted_abs_cos (d : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, |Real.cos (θ - d)|) = 2 := by
  have hπ := Real.pi_pos
  let a : ℝ := -(Real.pi / 2)
  calc
    _ = ∫ θ in (-d)..(-d + Real.pi), |Real.cos θ| := by
      simpa only [zero_sub, sub_eq_add_neg, zero_add, add_comm Real.pi] using
        (intervalIntegral.integral_comp_sub_right (f := fun θ => |Real.cos θ|)
          (a := (0 : ℝ)) (b := Real.pi) d)
    _ = ∫ θ in a..a + Real.pi, |Real.cos θ| :=
      crofton_abs_cos_periodic.intervalIntegral_add_eq (-d) a
    _ = ∫ θ in -(Real.pi / 2)..Real.pi / 2, |Real.cos θ| := by
      have ha : a + Real.pi = Real.pi / 2 := by dsimp [a]; ring
      rw [ha]
    _ = ∫ θ in -(Real.pi / 2)..Real.pi / 2, Real.cos θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [uIcc_of_le (by linarith : -(Real.pi / 2) ≤ Real.pi / 2)] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hθ)
    _ = 2 := by rw [integral_cos, Real.sin_neg, Real.sin_pi_div_two]; norm_num

/-- Averaging the absolute Euclidean coordinate over a half turn gives twice
the norm of the projected vector. The zero vector is included. -/
theorem crofton_integral_abs_projection (v : Plane) :
    (∫ θ in (0 : ℝ)..Real.pi, |crofton_projection (crofton_normal θ) v|) = 2 * ‖v‖ := by
  obtain ⟨φ, _, hφ⟩ := exists_planeScalarProjection_polar v
  simp_rw [crofton_projection_normal_eq_planeScalarProjection, hφ, abs_mul,
    abs_of_nonneg (norm_nonneg v)]
  rw [intervalIntegral.integral_const_mul, crofton_integral_shifted_abs_cos, mul_comm]

/-- The same angular average as a nonnegative integral over the actual half-open
normal-angle interval. -/
theorem crofton_lintegral_abs_projection (v : Plane) :
    (∫⁻ θ in Ico 0 Real.pi, ENNReal.ofReal |crofton_projection (crofton_normal θ) v|) =
      2 * ENNReal.ofReal ‖v‖ := by
  have hf : Continuous fun θ => |crofton_projection (crofton_normal θ) v| :=
    (continuous_crofton_projection_normal.comp (continuous_id.prodMk continuous_const)).abs
  have hInt := hf.integrableOn_Icc (μ := (volume : Measure ℝ)) (a := (0 : ℝ)) (b := Real.pi)
  have hNonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ico 0 Real.pi)]
      (fun θ => |crofton_projection (crofton_normal θ) v|) :=
    Eventually.of_forall fun _ => abs_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal (hInt.mono_set Ico_subset_Icc_self) hNonneg,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    crofton_integral_abs_projection, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem crofton_lintegral_angles_abs_cos :
    (∫⁻ θ in Ico 0 Real.pi, ENNReal.ofReal |Real.cos θ|) = 2 := by
  let e : Plane := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hproj (θ : ℝ) : crofton_projection (crofton_normal θ) e = Real.cos θ := by
    rw [crofton_projection_coordinates, crofton_normal_zero_coordinate, crofton_normal_one_coordinate]
    change Real.cos θ * 1 + Real.sin θ * 0 = Real.cos θ
    ring
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.norm_eq]
  simpa only [hproj, he, ENNReal.ofReal_one, mul_one] using crofton_lintegral_abs_projection e

theorem crofton_lintegral_angles_abs_sin :
    (∫⁻ θ in Ico 0 Real.pi, ENNReal.ofReal |Real.sin θ|) = 2 := by
  let e : Plane := WithLp.toLp 2 ![(0 : ℝ), 1]
  have hproj (θ : ℝ) : crofton_projection (crofton_normal θ) e = Real.sin θ := by
    rw [crofton_projection_coordinates, crofton_normal_zero_coordinate, crofton_normal_one_coordinate]
    change Real.cos θ * 0 + Real.sin θ * 1 = Real.sin θ
    ring
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.norm_eq]
  simpa only [hproj, he, ENNReal.ofReal_one, mul_one] using crofton_lintegral_abs_projection e

end MathLibrary.GeometricMeasureTheory
