import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace MathLibrary.Geometry

open MeasureTheory
open scoped BigOperators Pointwise

noncomputable section

variable {d : ℕ}

/-- The matrix whose columns are the segment generators. -/
def segmentColumns (v : Fin d → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => v j i

private theorem dilation_segment (t : ℝ) (v : Fin d → ℝ) :
    t • segment ℝ (0 : Fin d → ℝ) v = segment ℝ 0 (t • v) := by
  let f : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := t • LinearMap.id
  simpa [f] using (image_segment ℝ f.toAffineMap 0 v)

private theorem dilated_segments_eq_image (v : Fin d → Fin d → ℝ) (t : Fin d → ℝ) :
    (∑ i, t i • segment ℝ (0 : Fin d → ℝ) (v i)) =
      Matrix.toLin' (segmentColumns fun i => t i • v i) '' Set.Icc 0 1 := by
  simp_rw [dilation_segment, ← parallelepiped_eq_sum_segment, parallelepiped]
  congr 1
  ext x j
  simp [segmentColumns, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm, mul_left_comm]

/-- The volume of the Minkowski sum of dilated segments, including singular families
and zero dilation parameters. -/
private theorem segment_sum_measure (v : Fin d → Fin d → ℝ) (t : Fin d → ℝ) :
    volume (∑ i, t i • segment ℝ (0 : Fin d → ℝ) (v i)) =
      ENNReal.ofReal |(∏ i, t i) * (segmentColumns v).det| := by
  have hbox : volume (Set.Icc (0 : Fin d → ℝ) 1) = 1 := by
    simp [Real.volume_Icc_pi]
  have hdet : (segmentColumns fun i => t i • v i).det =
      (∏ i, t i) * (segmentColumns v).det :=
    Matrix.det_mul_row t (segmentColumns v)
  rw [dilated_segments_eq_image, Measure.addHaar_image_linearMap, LinearMap.det_toLin',
    hbox, mul_one, hdet]

/-- With nonnegative dilations the volume is the determinant magnitude times their product. -/
theorem segment_sum_volume (v : Fin d → Fin d → ℝ) (t : Fin d → ℝ) (ht : 0 ≤ t) :
    (volume (∑ i, t i • segment ℝ (0 : Fin d → ℝ) (v i))).toReal =
      |(segmentColumns v).det| * ∏ i, t i := by
  rw [segment_sum_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_mul,
    abs_of_nonneg (Finset.prod_nonneg (fun i _ => ht i)), mul_comm]

/-- The volume polynomial in one formal dilation variable per segment. -/
def segmentVolumePolynomial (v : Fin d → Fin d → ℝ) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C |(segmentColumns v).det| * ∏ i, MvPolynomial.X i

theorem segment_volume_polynomial_eval (v : Fin d → Fin d → ℝ) (t : Fin d → ℝ) (ht : 0 ≤ t) :
    MvPolynomial.eval t (segmentVolumePolynomial v) =
      (volume (∑ i, t i • segment ℝ (0 : Fin d → ℝ) (v i))).toReal := by
  rw [segment_sum_volume v t ht]
  simp [segmentVolumePolynomial]

/-- The exponent of the product of the `d` distinct dilation variables. -/
def segmentProductDegree (d : ℕ) : Fin d →₀ ℕ :=
  Finsupp.indicator Finset.univ (fun _ _ => 1)

/-- The mixed volume of the segments is the full product coefficient divided by `d!`. -/
theorem segment_mixed_coefficient (v : Fin d → Fin d → ℝ) :
    (segmentVolumePolynomial v).coeff (segmentProductDegree d) / d.factorial =
      |(segmentColumns v).det| / d.factorial := by
  have hprod : ∏ i : Fin d, MvPolynomial.X (R := ℝ) i =
      MvPolynomial.monomial (segmentProductDegree d) 1 := by
    simpa [segmentProductDegree] using
      MvPolynomial.prod_X_pow (R := ℝ) (fun _ : Fin d => (1 : ℕ)) Finset.univ
  rw [segmentVolumePolynomial, hprod, MvPolynomial.coeff_C_mul]
  simp

/-- A linearly dependent family has the zero volume polynomial and zero actual volume. -/
theorem dependent_segment_volume (v : Fin d → Fin d → ℝ) (h : ¬LinearIndependent ℝ v)
    (t : Fin d → ℝ) :
    segmentVolumePolynomial v = 0 ∧
      volume (∑ i, t i • segment ℝ (0 : Fin d → ℝ) (v i)) = 0 := by
  have hdet : (segmentColumns v).det = 0 :=
    Matrix.det_eq_zero_of_not_linearIndependent_cols (by simpa [segmentColumns] using h)
  simp [segmentVolumePolynomial, segment_sum_measure, hdet]

/-- If even one dilation is zero, the actual sum has zero volume. -/
theorem segment_zero_parameter (v : Fin d → Fin d → ℝ) (t : Fin d → ℝ) (i : Fin d)
    (hi : t i = 0) :
    volume (∑ j, t j • segment ℝ (0 : Fin d → ℝ) (v j)) = 0 := by
  simp [segment_sum_measure, Finset.prod_eq_zero (Finset.mem_univ i) hi]

end
end MathLibrary.Geometry
