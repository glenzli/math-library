import MathLibrary.GeometricMeasureTheory.Crofton.CroftonFoldedCounts
import MathLibrary.GeometricMeasureTheory.Crofton.CroftonAngularAverage

open MeasureTheory Set
open scoped ENNReal Real

namespace MathLibrary.GeometricMeasureTheory

private theorem crofton_folded_half_mul_two : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
  rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by simp)]

/-- The actual double integral with geometric intersections equals one.

Math Workspace anchor: h-2b1a209d372147ab
-/
theorem crofton_folded_image_crofton_integral :
    (1 / 2 : ℝ≥0∞) *
        (∫⁻ θ in Ico 0 π,
          (∫⁻ t : ℝ, crofton_count (crofton_folded_curve '' Icc (0 : ℝ) 2)
            (crofton_normal θ) t ∂volume) ∂volume) = 1 := by
  simp_rw [crofton_folded_image_count_lintegral]
  rw [crofton_lintegral_angles_abs_cos, crofton_folded_half_mul_two]

/-- The actual double integral with parameter multiplicity equals two.

Math Workspace anchor: h-2b1a209d372147ab
-/
theorem crofton_folded_parameter_crofton_integral :
    (1 / 2 : ℝ≥0∞) *
        (∫⁻ θ in Ico 0 π, (∫⁻ t : ℝ, crofton_folded_parameter_count θ t ∂volume) ∂volume) = 2 := by
  simp_rw [crofton_folded_parameter_count_lintegral]
  rw [lintegral_const_mul _ Real.continuous_cos.abs.measurable.ennreal_ofReal,
    crofton_lintegral_angles_abs_cos, ← mul_assoc, crofton_folded_half_mul_two, one_mul]

/-- The two requested Crofton integrals respectively recover the actual image length and path variation.

Math Workspace anchor: h-52947ff54c80a4fe
-/
theorem crofton_folded_line_integrals_match_lengths :
    ((1 / 2 : ℝ≥0∞) *
      (∫⁻ θ in Ico 0 π,
        (∫⁻ t : ℝ, crofton_count (crofton_folded_curve '' Icc (0 : ℝ) 2)
          (crofton_normal θ) t ∂volume) ∂volume) =
        normalizedHausdorffMeasure 1 (crofton_folded_curve '' Icc (0 : ℝ) 2)) ∧
    ((1 / 2 : ℝ≥0∞) *
      (∫⁻ θ in Ico 0 π, (∫⁻ t : ℝ, crofton_folded_parameter_count θ t ∂volume) ∂volume) =
        eVariationOn crofton_folded_curve (Icc (0 : ℝ) 2)) :=
  ⟨crofton_folded_image_crofton_integral.trans crofton_folded_curve_image_length.symm,
   crofton_folded_parameter_crofton_integral.trans crofton_folded_curve_path_length.symm⟩

end MathLibrary.GeometricMeasureTheory
