import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set
open scoped ENNReal Pointwise

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The real inverse-dimension power of Lebesgue volume in the Euclidean space. -/
noncomputable def minkowskiVolumeRoot {d : ℕ} (S : Set 𝔼[d]) : ℝ :=
  (volume S).toReal ^ (1 / (d : ℝ))

/-- The exact Euclidean dilation law after taking the real value of volume. -/
theorem minkowski_volume_toReal_smul {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (S : Set 𝔼[d]) :
    (volume (a • S)).toReal = a ^ d * (volume S).toReal := by
  rw [Measure.addHaar_smul_of_nonneg volume ha, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg ha d)]

/-- A positive Euclidean homothety multiplies the inverse-dimension power of
volume by its scale. Translation preserves the volume. -/
theorem minkowski_volume_root_homothety {d : ℕ} (hd : 0 < d) (p : 𝔼[d]) {a : ℝ} (ha : 0 < a)
    (S : Set 𝔼[d]) : minkowskiVolumeRoot (p +ᵥ a • S) = a * minkowskiVolumeRoot S := by
  unfold minkowskiVolumeRoot
  rw [measure_vadd volume p, minkowski_volume_toReal_smul ha.le,
    Real.mul_rpow (pow_nonneg ha.le d) ENNReal.toReal_nonneg,
    ← Real.rpow_natCast_mul ha.le,
    show (d : ℝ) * (1 / (d : ℝ)) = 1 from mul_one_div_cancel (Nat.cast_ne_zero.mpr hd.ne'),
    Real.rpow_one]

end MathLibrary.GeometricMeasureTheory
