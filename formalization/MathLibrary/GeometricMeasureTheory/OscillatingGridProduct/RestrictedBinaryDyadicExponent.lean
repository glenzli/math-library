import MathLibrary.GeometricMeasureTheory.OscillatingGridProduct.RapidBinaryBlocks
import MathLibrary.GeometricMeasureTheory.GeometricScales.BoxGeometricScales

namespace MathLibrary.GeometricMeasureTheory

open Set

/-- With the actual half-open grid, a binary block set has sampled logarithmic
exponent equal to its exact fraction of permitted positions.

Math Workspace anchor: h-e125ed546279387c
-/
theorem restrictedBinaryGrid_sampledExponent {S : Set ℕ} (hS : (Ioi 0 \ S).Infinite) (k : ℕ) :
    sampledCoveringExponent 2 (fun r => gridCoverCount r (realGridSet (restrictedBinarySet S))) k =
      restrictedBinaryPositionRatio S k := by
  change Real.log (gridCoverCount ((2⁻¹ : ℝ)^k) (realGridSet (restrictedBinarySet S)) : ℝ) /
    ((k : ℝ) * Real.log 2) = (restrictedBinaryPositionCount S k : ℝ) / (k : ℝ)
  rw [restrictedBinary_gridCoverCount hS k,
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    mul_div_mul_right _ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

end MathLibrary.GeometricMeasureTheory
