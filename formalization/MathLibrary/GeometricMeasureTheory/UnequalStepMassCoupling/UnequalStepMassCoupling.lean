import MathLibrary.GeometricMeasureTheory.BrunnMinkowskiLineExamples.IntervalStepMass
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.Deriv.Mul

open MeasureTheory Set

namespace MathLibrary.GeometricMeasureTheory

noncomputable def unequal_step_left_density : ℝ → ℝ := line_mass_density (Ioo 0 1) 2

noncomputable def unequal_step_right_density : ℝ → ℝ := line_mass_density (Ioo 2 4) 1

theorem unequal_step_total_masses :
    (∫ x, unequal_step_left_density x) = 2 ∧ (∫ y, unequal_step_right_density y) = 2 := by
  constructor
  · rw [unequal_step_left_density, integral_line_mass_density_interval (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  · rw [unequal_step_right_density, integral_line_mass_density_interval (by norm_num : (2 : ℝ) ≤ 4)]
    norm_num

/-- The actual normalized cumulative Lebesgue masses on the two open supports.

Math Workspace anchor: h-baf24e67a2e481f5
-/
theorem unequal_step_cumulative_masses {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (2 : ℝ) 4) :
    line_mass_cumulative unequal_step_left_density x = x ∧
      line_mass_cumulative unequal_step_right_density y = (y - 2) / 2 := by
  constructor
  · simpa [unequal_step_left_density] using line_mass_cumulative_interval (by norm_num : (0 : ℝ) < 2) hx
  · rw [unequal_step_right_density, line_mass_cumulative_interval one_pos hy]
    norm_num

/-- The two specified physical positions carry exactly the same normalized mass coordinate.

Math Workspace anchor: h-14c539d1e0166373
-/
theorem unequal_step_mass_coordinates {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    u ∈ Ioo (0 : ℝ) 1 ∧ (2 + 2 * u : ℝ) ∈ Ioo 2 4 ∧
      line_mass_cumulative unequal_step_left_density u = u ∧
      line_mass_cumulative unequal_step_right_density (2 + 2 * u) = u := by
  have hy : (2 + 2 * u : ℝ) ∈ Ioo 2 4 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨hx, hY⟩ := unequal_step_cumulative_masses hu hy
  refine ⟨hu, hy, hx, hY.trans ?_⟩
  ring

theorem unequal_step_mass_speeds (u : ℝ) :
    HasDerivAt (fun v : ℝ => v) 1 u ∧ HasDerivAt (fun v : ℝ => 2 + 2 * v) 2 u := by
  have h : HasDerivAt (fun v : ℝ => 2 * v) 2 u := by
    simpa only [mul_one] using (hasDerivAt_id u).const_mul 2
  exact ⟨hasDerivAt_id u, h.const_add 2⟩

theorem unequal_step_mass_mix_formula (t u : ℝ) :
    line_mass_mix t u (2 + 2 * u) = 2 * t + (1 + t) * u := by
  unfold line_mass_mix
  ring

/-- The weighted mass-coordinate image is exactly the stated open interval.

Math Workspace anchor: h-14c539d1e0166373
-/
theorem unequal_step_mass_image {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (fun u : ℝ => line_mass_mix t u (2 + 2 * u)) '' Ioo 0 1 = Ioo (2 * t) (1 + 3 * t) := by
  have hSlope : 0 < 1 + t := by linarith [ht.1]
  have hEnd : (2 : ℝ) * t + (1 + t) = 1 + 3 * t := by ring
  simp_rw [unequal_step_mass_mix_formula]
  rw [line_mass_affine_image_Ioo hSlope, mul_zero, add_zero, mul_one, hEnd]

/-- All positive pairs produce exactly the same open interval as the matched pairs.

Math Workspace anchor: h-baf24e67a2e481f5
-/
theorem unequal_step_pair_image {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    image2 (line_mass_mix t) (Ioo 0 1) (Ioo 2 4) = Ioo (2 * t) (1 + 3 * t) := by
  have hLeft : line_mass_mix t 0 2 = 2 * t := by unfold line_mass_mix; ring
  have hRight : line_mass_mix t 1 4 = 1 + 3 * t := by unfold line_mass_mix; ring
  rw [line_mass_mix_intervals ht (by norm_num : (0 : ℝ) < 1) (by norm_num : (2 : ℝ) < 4), hLeft, hRight]

noncomputable def unequal_step_minimum (t : ℝ) : ℝ → ℝ :=
  line_mass_density (Ioo (2 * t) (1 + 3 * t)) ((2 : ℝ) ^ (1 - t))

/-- The displayed step function is pointwise least among the actual nonnegative bounds.

Math Workspace anchor: h-14c539d1e0166373
-/
theorem unequal_step_minimum_isLeast {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    IsLeast {h : ℝ → ℝ | (∀ z, 0 ≤ h z) ∧
      ∀ x y, unequal_step_left_density x ^ (1 - t) * unequal_step_right_density y ^ t ≤
        h (line_mass_mix t x y)} (unequal_step_minimum t) := by
  have hIff (h : ℝ → ℝ) (hn : ∀ x, 0 ≤ h x) :
      (∀ x y, unequal_step_left_density x ^ (1 - t) * unequal_step_right_density y ^ t ≤
        h (line_mass_mix t x y)) ↔ unequal_step_minimum t ≤ h := by
    simpa only [unequal_step_left_density, unequal_step_right_density, unequal_step_minimum,
      unequal_step_pair_image ht, Real.one_rpow, mul_one] using
      line_mass_indicator_bound_iff ht (Ioo 0 1) (Ioo 2 4) 2 1 h hn
  have hPos : ∀ z, 0 ≤ unequal_step_minimum t z :=
    line_mass_density_nonneg (Real.rpow_nonneg (by norm_num) _)
  exact ⟨⟨hPos, (hIff _ hPos).2 le_rfl⟩, fun _ h => (hIff _ h.1).1 h.2⟩

/-- The integral of the exact least bound over its actual open interval.

Math Workspace anchor: h-baf24e67a2e481f5
-/
theorem unequal_step_minimum_integral {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (∫ z, unequal_step_minimum t z) = (2 : ℝ) ^ (1 - t) * (1 + t) := by
  rw [unequal_step_minimum, integral_line_mass_density_interval (by linarith [ht.1] : 2 * t ≤ 1 + 3 * t)]
  ring

private theorem unequal_step_strict_weighted_amgm {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (2 : ℝ) ^ t < 1 + t := by
  let w : Fin 2 → ℝ := ![1 - t, t]
  let v : Fin 2 → ℝ := ![1, 2]
  have hWeight : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < w i := by
    intro i _
    fin_cases i
    · exact sub_pos.mpr ht.2
    · exact ht.1
  have hSum : ∑ i : Fin 2, w i = 1 := by
    rw [Fin.sum_univ_two]
    change 1 - t + t = 1
    ring
  have hValues : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ v i := by
    intro i _
    fin_cases i <;> norm_num [v]
  have hStrict := (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos Finset.univ w v
    hWeight hSum hValues).2 ⟨0, Finset.mem_univ _, 1, Finset.mem_univ _, by norm_num [v]⟩
  rw [Fin.prod_univ_two, Fin.sum_univ_two] at hStrict
  change (1 : ℝ) ^ (1 - t) * (2 : ℝ) ^ t < (1 - t) * 1 + t * 2 at hStrict
  rw [Real.one_rpow, one_mul] at hStrict
  linarith

/-- The genuine least integral is strictly above two for every weight in the open unit interval.

Math Workspace anchor: h-baf24e67a2e481f5
-/
theorem unequal_step_minimum_integral_gt_two {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (2 : ℝ) < ∫ z, unequal_step_minimum t z := by
  rw [unequal_step_minimum_integral ht]
  have h := mul_lt_mul_of_pos_left (unequal_step_strict_weighted_amgm ht)
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 - t))
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel, Real.rpow_one] at h
  exact h

end MathLibrary.GeometricMeasureTheory
