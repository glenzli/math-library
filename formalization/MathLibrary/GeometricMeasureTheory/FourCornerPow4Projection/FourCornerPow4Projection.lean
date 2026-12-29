import MathLibrary.GeometricMeasureTheory.FourCornerPow4Projection.FourCornerCantorPow4Prefix
import MathLibrary.GeometricMeasureTheory.FourCornerPow4Projection.FourCornerCantorDiagonalNull
import MathLibrary.GeometricMeasureTheory.FourCornerPow4Projection.FourCornerProjectionNull

/-! # Four-corner projections in every slope that is a nonnegative power of four -/

open MeasureTheory Set
open scoped Pointwise

namespace MathLibrary.GeometricMeasureTheory

private theorem real_volume_finite_add_eq_zero {P S : Set ℝ}
    (hP : P.Finite) (hS : (volume : Measure ℝ) S = 0) :
    (volume : Measure ℝ) (P + S) = 0 := by
  have hUnion : P + S = ⋃ p ∈ P, (fun x : ℝ => x + p) '' S := by
    ext y
    constructor
    · rintro ⟨p, hp, x, hx, rfl⟩
      exact mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨hp, x, hx, add_comm x p⟩⟩
    · intro hy
      obtain ⟨p, hp, x, hx, rfl⟩ := mem_iUnion₂.mp hy
      exact ⟨p, hp, x, hx, add_comm p x⟩
  rw [hUnion, measure_biUnion_null_iff hP.countable]
  intro p _
  have hTranslate : (fun x : ℝ => x + p) '' S = (fun x : ℝ => x + (-p)) ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [mem_preimage, add_neg_cancel_right] using hx
    · intro hy
      exact ⟨y + (-p), hy, by simp⟩
  rw [hTranslate, measure_preimage_add_right, hS]

/-- Multiplication by a power of four changes the diagonal sum only
by taking a finite family of translates of that true null sum.

Math Workspace anchor: h-1ba20fc75524a13f
-/
theorem four_corner_cantor_add_pow4_volume_zero (k : ℕ) :
    (volume : Measure ℝ) (fourCornerCantorSet + (4 : ℝ) ^ k • fourCornerCantorSet) = 0 := by
  rw [four_corner_pow4_smul_eq_prefix_add, add_left_comm]
  exact real_volume_finite_add_eq_zero (four_corner_prefix_values_finite k)
    four_corner_cantor_add_self_volume_zero

/-- The actual normalized orthogonal projection is null for each power of four. -/
theorem four_corner_pow4_projection_volume_zero (k : ℕ) :
    (volume : Measure ℝ) (planeScalarProjection (Real.arctan ((4 : ℝ) ^ k)) '' fourCornerCantorDust) =
      0 :=
  four_corner_projection_volume_zero_of_weighted_sum (four_corner_cantor_add_pow4_volume_zero k)

/-- The same statement for the nonnegative integer powers in the textbook.

Math Workspace anchor: h-ca3af9fec1acf017
-/
theorem four_corner_pow4_projection_volume_zero_integer (k : ℤ) (hk : 0 ≤ k) :
    (volume : Measure ℝ) (planeScalarProjection (Real.arctan ((4 : ℝ) ^ k)) '' fourCornerCantorDust) =
      0 := by
  simpa only [← zpow_natCast, Int.toNat_of_nonneg hk] using
    four_corner_pow4_projection_volume_zero k.toNat

end MathLibrary.GeometricMeasureTheory
