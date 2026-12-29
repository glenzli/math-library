import MathLibrary.GeometricMeasureTheory.FractionalRectangleVariation.FractionalCircleAngular

/-! # Angular integrals of the actual planar quadratic mode -/

open Filter MathLibrary.Analysis MeasureTheory Metric Set
open scoped ENNReal Interval

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Circle" => sphere (0 : Plane) 1

theorem radial_circle_integral_param_nonneg {f : Plane → ℝ} (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) :
    (∫ θ : Circle, f θ.val ∂radialSphereArea 1) =
      ∫ t in (0 : ℝ)..2 * Real.pi, f (unit_circle_parametrization t) := by
  have ha : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hL : Measurable fun x : Plane => ENNReal.ofReal (f x) := hf.measurable.ennreal_ofReal
  have hC : Continuous fun t : ℝ => f (unit_circle_parametrization t) :=
    hf.comp (continuous_iff_continuousAt.mpr fun t => (threeHalfCircle_hasDerivAt t).continuousAt)
  have hInt := hC.integrableOn_Icc (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun θ : Circle => f θ.val)
    (Eventually.of_forall fun θ => hn θ.val)
    (hf.comp continuous_subtype_val).aestronglyMeasurable,
    radial_circle_lintegral_param hL,
    ← ofReal_integral_eq_lintegral_ofReal (hInt.mono_set Ico_subset_Icc_self)
      (Eventually.of_forall fun x => hn (unit_circle_parametrization x)),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (Eventually.of_forall
      fun x => hn (unit_circle_parametrization x))),
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha]

private theorem integral_abs_cos_half_turn :
    (∫ t in (0 : ℝ)..Real.pi, |Real.cos t|) = 2 := by
  have hi := Real.continuous_cos.abs.integrableOn_Icc (μ := volume) (a := (0 : ℝ)) (b := Real.pi)
  have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ico 0 Real.pi)]
      (fun x => |Real.cos x|) := Eventually.of_forall fun _ => abs_nonneg _
  have h := ofReal_integral_eq_lintegral_ofReal (hi.mono_set Ico_subset_Icc_self) hn
  rw [crofton_lintegral_angles_abs_cos] at h
  have hReal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hn), integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le] at hReal
  simpa using hReal

theorem integral_abs_cos_double_angle_full_turn :
    (∫ t in (0 : ℝ)..2 * Real.pi, |Real.cos (2 * t)|) = 4 := by
  have hPeriod : Function.Periodic (fun x : ℝ => |Real.cos x|) Real.pi := by
    intro x
    change |Real.cos (x + Real.pi)| = |Real.cos x|
    rw [Real.cos_add_pi, abs_neg]
  have hFour := hPeriod.intervalIntegral_add_zsmul_eq 4 0 fun a b =>
    Real.continuous_cos.abs.intervalIntegrable (μ := volume) a b
  simp only [zero_add, zsmul_eq_mul, Int.cast_ofNat] at hFour
  rw [intervalIntegral.integral_comp_mul_left (f := fun x : ℝ => |Real.cos x|)
    (by norm_num : (2 : ℝ) ≠ 0), mul_zero,
    show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring, hFour, integral_abs_cos_half_turn]
  norm_num [smul_eq_mul]

/-- The absolute quadratic angular mode has integral four against the true circle measure. -/
theorem integral_radial_circle_abs_quadratic_mode :
    (∫ θ : Circle, |θ.val 0 ^ 2 - θ.val 1 ^ 2| ∂radialSphereArea 1) = 4 := by
  have hCoordinate (i : Fin 2) : Continuous fun x : Plane => x i :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
  rw [radial_circle_integral_param_nonneg
    (((hCoordinate 0).pow 2).sub ((hCoordinate 1).pow 2)).abs (fun _ => abs_nonneg _)]
  refine _root_.Eq.trans (intervalIntegral.integral_congr ?_) integral_abs_cos_double_angle_full_turn
  intro t _
  change |Real.cos t ^ 2 - Real.sin t ^ 2| = |Real.cos (2 * t)|
  rw [Real.cos_two_mul']

theorem radial_circle_real_area :
    (radialSphereArea 1).real univ = 2 * Real.pi := by
  have h := radial_circle_integral_param_nonneg (f := fun _ : Plane => (1 : ℝ))
    continuous_const (fun _ => zero_le_one)
  simpa [integral_const, intervalIntegral.integral_const, smul_eq_mul] using h

end MathLibrary.GeometricMeasureTheory
