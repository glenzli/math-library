import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The derivative of the true distance along a straight variation whose base point differs from the terminal. -/
theorem steiner_hasDerivAt_dist_along_line {p q : E} (hq : q ≠ p) (v : E) :
    HasDerivAt (fun t : ℝ => dist (q + t • v) p) (inner ℝ (q - p) v / dist q p) 0 := by
  have hDirection : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa only [one_smul] using HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) v
  have hLine : HasDerivAt (fun t : ℝ => q + t • v - p) v 0 := (hDirection.const_add q).sub_const p
  have hDen : ‖q - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq)
  have hSquared : ‖(q + (0 : ℝ) • v - p)‖ ^ 2 ≠ 0 := by
    simpa only [zero_smul, add_zero] using pow_ne_zero 2 hDen
  have h := hLine.norm_sq.sqrt hSquared
  convert h using 1
  · funext t
    rw [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  · rw [dist_eq_norm, zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)]
    field_simp

end MathLibrary.GeometricMeasureTheory
