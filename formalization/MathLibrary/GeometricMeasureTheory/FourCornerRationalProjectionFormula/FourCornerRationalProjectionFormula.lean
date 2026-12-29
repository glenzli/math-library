import MathLibrary.GeometricMeasureTheory.FourCornerRationalProjectionFormula.FourCornerRationalDigitSet
import MathLibrary.GeometricMeasureTheory.FourCornerRationalProjectionFormula.FourCornerRationalProjectionGeometry

/-! # The actual normalized rational projection as a four-adic digit set -/

open Set
open scoped Pointwise

namespace MathLibrary.GeometricMeasureTheory

/-- Formula (39.1) in true unit orthogonal coordinates for slope p/q.

Math Workspace anchor: h-bb1f9bad03ca2be2
-/
theorem four_corner_rational_projection_formula (p q : ℕ) (hq : 0 < q) :
    planeScalarProjection (Real.arctan ((p : ℝ) / (q : ℝ))) '' fourCornerCantorDust =
      (3 / Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2)) • fourCornerRationalDigitSet p q := by
  rw [four_corner_rational_projection_eq_scaled_sum p q hq,
    four_corner_cantor_rational_digit_sum p q, smul_smul]
  rw [div_eq_mul_inv, mul_comm (3 : ℝ)]

end MathLibrary.GeometricMeasureTheory
