import MathLibrary.GeometricMeasureTheory.SquaredRadiusBallLaw.SquaredRadiusFibers
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Metric Set
open scoped ENNReal Gradient

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The radial density with the normalized unit-sphere area factored out.

Math Workspace anchor: h-d6835dec9df097f3
-/
noncomputable def squaredRadiusDensityShape (d : ℕ) (R : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioo 0 (R^2)).indicator (fun t => ENNReal.ofReal (t ^ ((d : ℝ)/2 - 1) / 2))

/-- Math Workspace anchor: h-d6835dec9df097f3
-/
theorem measurable_squaredRadiusDensityShape (d : ℕ) (R : ℝ) :
    Measurable (squaredRadiusDensityShape d R) := by
  unfold squaredRadiusDensityShape
  exact Measurable.indicator (by fun_prop) measurableSet_Ioo

private theorem radius_sphere_density_factor (m : ℕ) {t : ℝ} (ht : 0 < t) :
    (Real.sqrt t)^m / (2*Real.sqrt t) = t ^ (((m+1 : ℕ):ℝ)/2 - 1) / 2 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.le,
    show ((m+1 : ℕ):ℝ)/2 - 1 = (1/2 : ℝ)*m - 1/2 by push_cast; ring,
    Real.rpow_sub ht]
  field_simp

/-- The inverse-gradient integral gives the actual sphere area
times the original density shape at each height.

Math Workspace anchor: h-d6835dec9df097f3
-/
theorem squaredRadius_regularFiber_density {m : ℕ} {R : ℝ} (hR : 0 < R) (t : ℝ) :
    (∫⁻ x in scalarRegularPoints (@euclideanSquaredRadius (m+1)) (ball 0 R) ∩
      (@euclideanSquaredRadius (m+1)) ⁻¹' {t},
      (1 : ℝ≥0∞) / ENNReal.ofReal ‖∇ (@euclideanSquaredRadius (m+1)) x‖
      ∂(normalizedHausdorffMeasure m : Measure 𝔼[m+1])) =
      normalizedHausdorffMeasure m (sphere (0 : 𝔼[m+1]) 1) *
        squaredRadiusDensityShape (m+1) R t := by
  by_cases ht : t ∈ Ioo 0 (R^2)
  · rw [euclideanSquaredRadius_regular_fiber hR ht]
    have hS := Real.sqrt_pos.2 ht.1
    have hDen : 0 < 2*Real.sqrt t := by positivity
    have hInv : 1 / ENNReal.ofReal (2 * Real.sqrt t) = ENNReal.ofReal (1 / (2 * Real.sqrt t)) := by
      rw [ENNReal.ofReal_div_of_pos hDen, ENNReal.ofReal_one]
    calc
      _ = ∫⁻ _ in sphere (0 : 𝔼[m+1]) (Real.sqrt t), (1 : ℝ≥0∞) / ENNReal.ofReal (2*Real.sqrt t)
          ∂(normalizedHausdorffMeasure m : Measure 𝔼[m+1]) := by
        refine setLIntegral_congr_fun isClosed_sphere.measurableSet fun x hx => ?_
        rw [euclideanSquaredRadius_gradient_norm, mem_sphere_zero_iff_norm.mp hx]
      _ = _ := by
        rw [setLIntegral_const, normalizedHausdorffMeasure_sphere_scale m hS, hInv,
          squaredRadiusDensityShape, indicator_of_mem ht]
        rw [← mul_assoc, ← ENNReal.ofReal_pow hS.le,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/(2*Real.sqrt t)), mul_comm]
        congr 1
        rw [← radius_sphere_density_factor m ht.1]
        simp [div_eq_mul_inv, mul_comm]
  · simp [euclideanSquaredRadius_regular_fiber_empty hR ht, squaredRadiusDensityShape, ht]

end MathLibrary.GeometricMeasureTheory
