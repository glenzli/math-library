import MathLibrary.GeometricMeasureTheory.PlanarTentSharpLayerComparison.PlanarTentLayers
import MathLibrary.GeometricMeasureTheory.RieszProjection.PlanarScalarProjection
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # The true L² norm and the strict layer gap of the planar radial tent -/

open MathLibrary.Analysis MeasureTheory Metric Set
open scoped ENNReal Interval

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The actual closed disk of radius R contains the support of the nonnegative tent. -/
theorem hasCompactSupport_planar_radial_tent {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (planarRadialTent R) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) R)
  intro x hx
  by_contra hMem
  have hOut : R ≤ ‖x‖ := by
    rw [mem_closedBall, dist_zero_right] at hMem
    exact (lt_of_not_ge hMem).le
  exact hx (planar_radial_tent_eq_zero_of_le_norm hR hOut)

private theorem intervalIntegral_planar_tent_radial_sq {R : ℝ} (hR : 0 < R) :
    (∫ s in (0 : ℝ)..R, s * (1 - s / R) ^ 2) = R ^ 2 / 12 := by
  let A := 2 / R
  let B := (1 : ℝ) / R ^ 2
  have hPolynomial : (fun s : ℝ => s * (1 - s / R) ^ 2) =
      fun s => s - A * s ^ 2 + B * s ^ 3 := by
    funext s
    dsimp [A, B]
    field_simp [hR.ne']
    ring
  have h₁ : IntervalIntegrable (fun s : ℝ => s) volume 0 R := continuous_id.intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun s : ℝ => A * s ^ 2) volume 0 R :=
    ((continuous_id.pow 2).const_mul A).intervalIntegrable _ _
  have h₃ : IntervalIntegrable (fun s : ℝ => B * s ^ 3) volume 0 R :=
    ((continuous_id.pow 3).const_mul B).intervalIntegrable _ _
  rw [hPolynomial, intervalIntegral.integral_add (h₁.sub h₂) h₃, intervalIntegral.integral_sub h₁ h₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow, integral_pow]
  dsimp [A, B]
  norm_num
  field_simp [hR.ne']
  ring

/-- Exact squared integral of the original tent on the actual Euclidean Haar plane. -/
theorem integral_planar_radial_tent_sq {R : ℝ} (hR : 0 < R) :
    (∫ x, planarRadialTent R x ^ 2 ∂(volume : Measure Plane)) = Real.pi * R ^ 2 / 6 := by
  have hSupport : ∀ x ∉ ball (0 : Plane) R, planarRadialTent R x ^ 2 = 0 := by
    intro x hx
    rw [mem_ball, dist_zero_right] at hx
    rw [planar_radial_tent_eq_zero_of_le_norm hR (le_of_not_gt hx)]
    norm_num
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hSupport,
    planar_disk_polar_integral hR ((continuous_planar_radial_tent R).pow 2)]
  have hIntegrand (θ : ℝ) :
      (∫ s in (0 : ℝ)..R, s * planarRadialTent R (s • unit_circle_parametrization θ) ^ 2) =
        ∫ s in (0 : ℝ)..R, s * (1 - s / R) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hR.le] at hs
    have hNorm : ‖s • unit_circle_parametrization θ‖ = s := by
      have hUnit : ‖unit_circle_parametrization θ‖ = 1 := norm_planeUnitDirection θ
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, hUnit, mul_one]
    change s * planarRadialTent R (s • unit_circle_parametrization θ) ^ 2 = s * (1 - s / R) ^ 2
    rw [planar_radial_tent_of_norm_le hR (hNorm.trans_le hs.2), hNorm]
  simp_rw [hIntegrand, intervalIntegral_planar_tent_radial_sq hR]
  simp [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The true extended L² seminorm is finite and has the stated exact square-root value. -/
theorem eLpNorm_planar_radial_tent_two {R : ℝ} (hR : 0 < R) :
    eLpNorm (planarRadialTent R) 2 (volume : Measure Plane) =
      ENNReal.ofReal (R * Real.sqrt (Real.pi / 6)) := by
  have hMem : MemLp (planarRadialTent R) 2 (volume : Measure Plane) :=
    (continuous_planar_radial_tent R).memLp_of_hasCompactSupport (hasCompactSupport_planar_radial_tent hR)
  rw [hMem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  have hExponent : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp_rw [hExponent, Real.rpow_two, Real.norm_eq_abs,
    abs_of_nonneg (planar_radial_tent_nonneg R _)]
  rw [integral_planar_radial_tent_sq hR]
  change ENNReal.ofReal ((Real.pi * R ^ 2 / 6) ^ (2 : ℝ)⁻¹) = _
  rw [← one_div, ← Real.sqrt_eq_rpow, show Real.pi * R ^ 2 / 6 = R ^ 2 * (Real.pi / 6) by ring,
    Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]

/-- The squares of the layer integral and the actual norm differ by exactly
one twelfth of the area of the supporting disk. -/
theorem planar_radial_tent_squared_layer_gap {R : ℝ} (hR : 0 < R) :
    (∫ t in Ioi (0 : ℝ), Real.sqrt ((volume : Measure Plane).real {x | t < planarRadialTent R x})) ^ 2 -
      (eLpNorm (planarRadialTent R) 2 (volume : Measure Plane)).toReal ^ 2 =
      Real.pi * R ^ 2 / 12 := by
  rw [integral_planar_radial_tent_layer_root hR, eLpNorm_planar_radial_tent_two hR,
    ENNReal.toReal_ofReal (by positivity), div_pow, mul_pow, mul_pow,
    Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by positivity : 0 ≤ Real.pi / 6)]
  ring

/-- Combining different layers gives a strictly larger bound than the true L² norm. -/
theorem planar_radial_tent_norm_lt_layer_integral {R : ℝ} (hR : 0 < R) :
    (eLpNorm (planarRadialTent R) 2 (volume : Measure Plane)).toReal <
      ∫ t in Ioi (0 : ℝ), Real.sqrt ((volume : Measure Plane).real {x | t < planarRadialTent R x}) := by
  have hLayer : 0 ≤ ∫ t in Ioi (0 : ℝ),
      Real.sqrt ((volume : Measure Plane).real {x | t < planarRadialTent R x}) := by
    rw [integral_planar_radial_tent_layer_root hR]
    positivity
  apply (sq_lt_sq₀ ENNReal.toReal_nonneg hLayer).mp
  have hGap := planar_radial_tent_squared_layer_gap hR
  linarith only [hGap, show 0 < Real.pi * R ^ 2 / 12 by positivity]

end MathLibrary.GeometricMeasureTheory
