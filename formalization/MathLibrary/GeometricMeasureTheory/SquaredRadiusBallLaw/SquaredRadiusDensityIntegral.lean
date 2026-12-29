import MathLibrary.GeometricMeasureTheory.SquaredRadiusBallLaw.SquaredRadiusDensityShape

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set
open scoped ENNReal

/-- The radial density shape integrates to Rᵈ/d, including its integrable
endpoint at radius zero.

Math Workspace anchor: h-09d8575ed450bfc4
-/
theorem squaredRadius_densityShape_mass {d : ℕ} (hd : 0 < d) {R : ℝ} (hR : 0 < R) :
    (∫⁻ t, squaredRadiusDensityShape d R t) = ENNReal.ofReal (R^d / (d : ℝ)) := by
  let p : ℝ := (d : ℝ)/2 - 1
  let b : ℝ := R^2
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hp : -1 < p := by dsimp [p]; linarith only [hd']
  have hb : 0 ≤ b := sq_nonneg R
  have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
    (intervalIntegral.intervalIntegrable_rpow' hp (a := 0) (b := b))
  have hNonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) b)] (fun t : ℝ => t^p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _
  have hPower : (∫⁻ t in Ioo 0 b, ENNReal.ofReal (t^p)) = ENNReal.ofReal (R^d/((d : ℝ)/2)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hI hNonneg,
      ← intervalIntegral.integral_of_le hb, integral_rpow (Or.inl hp)]
    rw [show p+1=(d:ℝ)/2 by dsimp [p]; ring,
      Real.zero_rpow (by positivity : (d : ℝ)/2 ≠ 0), sub_zero]
    have hbPow : b ^ ((d:ℝ)/2) = R^d := by
      dsimp [b]
      rw [← Real.rpow_natCast_mul hR.le]
      rw [show ((2 : ℕ) : ℝ)*((d:ℝ)/2) = (d:ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [hbPow]
  rw [squaredRadiusDensityShape, lintegral_indicator measurableSet_Ioo]
  change (∫⁻ t in Ioo 0 b, ENNReal.ofReal (t^p / 2)) = _
  have hFactor (t : ℝ) : ENNReal.ofReal (t^p/2) =
      ENNReal.ofReal (1/2) * ENNReal.ofReal (t^p) := by
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2)]
    congr 1
    ring
  simp_rw [hFactor]
  rw [lintegral_const_mul _ (by fun_prop),hPower,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2)]
  congr 1
  field_simp

end MathLibrary.GeometricMeasureTheory
