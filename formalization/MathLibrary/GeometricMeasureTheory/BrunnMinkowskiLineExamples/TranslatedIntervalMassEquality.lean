import MathLibrary.GeometricMeasureTheory.BrunnMinkowskiLineExamples.IntervalStepMass
import Mathlib.Analysis.Calculus.Deriv.Mul

open MeasureTheory Set

namespace MathLibrary.GeometricMeasureTheory

/-- The affine positions realize the same normalized cumulative Lebesgue mass on both supports.

Math Workspace anchor: h-c79019f1f54fddfd
-/
theorem translated_interval_mass_coordinates {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (2 * u : ℝ) ∈ Ioo 0 2 ∧ (5 + 2 * u : ℝ) ∈ Ioo 5 7 ∧
      line_mass_cumulative (line_mass_density (Ioo 0 2) 1) (2 * u) = u ∧
      line_mass_cumulative (line_mass_density (Ioo 5 7) 1) (5 + 2 * u) = u := by
  have hx : (2 * u : ℝ) ∈ Ioo 0 2 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hy : (5 + 2 * u : ℝ) ∈ Ioo 5 7 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨hx, hy, ?_, ?_⟩
  · rw [line_mass_cumulative_interval one_pos hx]
    ring
  · rw [line_mass_cumulative_interval one_pos hy]
    ring

theorem translated_interval_mass_equal_speeds (u : ℝ) :
    HasDerivAt (fun v : ℝ => 2 * v) 2 u ∧ HasDerivAt (fun v : ℝ => 5 + 2 * v) 2 u := by
  have h : HasDerivAt (fun v : ℝ => 2 * v) 2 u := by
    simpa only [mul_one] using (hasDerivAt_id u).const_mul 2
  exact ⟨h, h.const_add 5⟩

/-- Interpolating the two mass maps translates the exact open image without changing its length.

Math Workspace anchor: h-c79019f1f54fddfd
-/
theorem translated_interval_mass_image (t : ℝ) :
    (fun u : ℝ => line_mass_mix t (2 * u) (5 + 2 * u)) '' Ioo 0 1 = Ioo (5 * t) (5 * t + 2) := by
  have hAffine : (fun u : ℝ => line_mass_mix t (2 * u) (5 + 2 * u)) =
      (fun u : ℝ => 5 * t + 2 * u) := by
    funext u
    unfold line_mass_mix
    ring
  rw [hAffine, line_mass_affine_image_Ioo (by norm_num : (0 : ℝ) < 2) (5 * t) 0 1,
    mul_zero, add_zero, mul_one]

theorem translated_interval_mass_pair_image {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    image2 (line_mass_mix t) (Ioo 0 2) (Ioo 5 7) = Ioo (5 * t) (5 * t + 2) := by
  have hLeft : line_mass_mix t 0 5 = 5 * t := by unfold line_mass_mix; ring
  have hRight : line_mass_mix t 2 7 = 5 * t + 2 := by unfold line_mass_mix; ring
  rw [line_mass_mix_intervals ht (by norm_num : (0 : ℝ) < 2) (by norm_num : (5 : ℝ) < 7),
    hLeft, hRight]

/-- The stated indicator satisfies the pointwise hypothesis and attains equality of the actual integrals.

Math Workspace anchor: h-c79019f1f54fddfd
-/
theorem translated_interval_mass_equality {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let f := line_mass_density (Ioo 0 2) 1
    let g := line_mass_density (Ioo 5 7) 1
    let h := line_mass_density (Ioo (5 * t) (5 * t + 2)) 1
    (∀ x y, f x ^ (1 - t) * g y ^ t ≤ h (line_mass_mix t x y)) ∧
      (∫ z, h z) = (∫ z, f z) ^ (1 - t) * (∫ z, g z) ^ t ∧ (∫ z, h z) = 2 := by
  intro f g h
  have hF : (∫ z, f z) = 2 := by
    rw [integral_line_mass_density_interval (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hG : (∫ z, g z) = 2 := by
    rw [integral_line_mass_density_interval (by norm_num : (5 : ℝ) ≤ 7)]
    norm_num
  have hH : (∫ z, h z) = 2 := by
    rw [integral_line_mass_density_interval (by linarith : 5 * t ≤ 5 * t + 2)]
    ring
  refine ⟨(line_mass_indicator_bound_iff ht _ _ _ _ h (line_mass_density_nonneg zero_le_one)).2 ?_,
    ?_, hH⟩
  · rw [translated_interval_mass_pair_image ht, Real.one_rpow, Real.one_rpow, one_mul]
  · rw [hF, hG, hH, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel, Real.rpow_one]

end MathLibrary.GeometricMeasureTheory
