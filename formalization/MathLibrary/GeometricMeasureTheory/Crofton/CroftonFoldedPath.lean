import MathLibrary.GeometricMeasureTheory.LipschitzCurveArea.CurveAreaLineCoordinates
import MathLibrary.GeometricMeasureTheory.Polyline.PolygonalVariation

open Metric MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private noncomputable def crofton_folded_axis : ℝ →ₗᵢ[ℝ] Plane :=
  LinearIsometry.toSpanSingleton ℝ Plane (v := EuclideanSpace.single 0 1) (by simp)

private theorem crofton_folded_axis_apply (r : ℝ) :
    crofton_folded_axis r = EuclideanSpace.single 0 r := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [crofton_folded_axis, PiLp.smul_apply]

/-- The true first coordinate of the folded path. -/
noncomputable def crofton_folded_abscissa (s : ℝ) : ℝ := 1 - |s - 1|

/-- The physical plane curve in the exercise, later restricted to the actual closed parameter interval.

Math Workspace anchor: h-2b1a209d372147ab
-/
noncomputable def crofton_folded_curve (s : ℝ) : Plane :=
  EuclideanSpace.single 0 (crofton_folded_abscissa s)

theorem crofton_folded_curve_coordinates (s : ℝ) :
    crofton_folded_curve s = WithLp.toLp 2 ![1 - |s - 1|, 0] := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [crofton_folded_curve, crofton_folded_abscissa]

theorem crofton_folded_abscissa_left {s : ℝ} (hs : s ≤ 1) : crofton_folded_abscissa s = s := by
  rw [crofton_folded_abscissa, abs_of_nonpos (sub_nonpos.mpr hs)]
  ring

theorem crofton_folded_abscissa_right {s : ℝ} (hs : 1 ≤ s) : crofton_folded_abscissa s = 2 - s := by
  rw [crofton_folded_abscissa, abs_of_nonneg (sub_nonneg.mpr hs)]
  ring

theorem crofton_folded_abscissa_in_unit_interval {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) :
    crofton_folded_abscissa s ∈ Icc (0 : ℝ) 1 := by
  rcases le_total s 1 with h | h
  · rw [crofton_folded_abscissa_left h]
    exact ⟨hs.1, h⟩
  · rw [crofton_folded_abscissa_right h]
    exact ⟨by linarith [hs.2], by linarith⟩

/-- The set underlying the path is the closed unit segment on the horizontal axis.

Math Workspace anchor: h-2b1a209d372147ab
-/
theorem crofton_folded_curve_image :
    crofton_folded_curve '' Icc (0 : ℝ) 2 = (EuclideanSpace.single (0 : Fin 2)) '' Icc (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨crofton_folded_abscissa s, crofton_folded_abscissa_in_unit_interval hs, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r, ⟨hr.1, by linarith [hr.2]⟩, ?_⟩
    rw [crofton_folded_curve, crofton_folded_abscissa_left hr.2]

/-- Every horizontal coordinate in the image has the prescribed two visits, with a singleton at the turn. -/
theorem crofton_folded_abscissa_fiber {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    {s : ℝ | s ∈ Icc (0 : ℝ) 2 ∧ crofton_folded_abscissa s = r} = {r, 2 - r} := by
  ext s
  constructor
  · rintro ⟨_, hs⟩
    rw [mem_insert_iff, mem_singleton_iff]
    rcases le_total s 1 with h | h
    · exact Or.inl ((crofton_folded_abscissa_left h).symm.trans hs)
    · rw [crofton_folded_abscissa_right h] at hs
      exact Or.inr (by linarith)
  · rw [mem_insert_iff, mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨⟨hr.1, by linarith [hr.2]⟩, crofton_folded_abscissa_left hr.2⟩
    · refine ⟨⟨by linarith [hr.2], by linarith [hr.1]⟩, ?_⟩
      rw [crofton_folded_abscissa_right (by linarith [hr.2])]
      ring

/-- The actual geometric image has normalized Hausdorff length one.

Math Workspace anchor: h-2b1a209d372147ab
-/
theorem crofton_folded_curve_image_length :
    normalizedHausdorffMeasure 1 (crofton_folded_curve '' Icc (0 : ℝ) 2) = 1 := by
  rw [normalizedHausdorffMeasure_one_eq_hausdorffMeasure, crofton_folded_curve_image]
  simp_rw [← crofton_folded_axis_apply]
  rw [crofton_folded_axis.isometry.hausdorffMeasure_image (Or.inl zero_le_one),
    hausdorffMeasure_real, Real.volume_Icc]
  norm_num

/-- The actual path variation counts both affine traversals and equals two.

Math Workspace anchor: h-2b1a209d372147ab
-/
theorem crofton_folded_curve_path_length :
    eVariationOn crofton_folded_curve (Icc (0 : ℝ) 2) = 2 := by
  let F : ℝ →ᵃ[ℝ] Plane := crofton_folded_axis.toLinearMap.toAffineMap
  have hMono : StrictMonoOn (fun i : ℕ => (i : ℝ)) (Iic 2) := by
    intro a _ b _ hab
    change (a : ℝ) < (b : ℝ)
    exact_mod_cast hab
  have hAffine : ∀ i ∈ Finset.range 2, ∃ H : ℝ →ᵃ[ℝ] Plane,
      EqOn crofton_folded_curve H (Icc (i : ℝ) ((i + 1 : ℕ) : ℝ)) := by
    intro i hi
    have hi₂ : i < 2 := Finset.mem_range.mp hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · use F
      intro s hs
      have h : s ≤ 1 := by simpa using hs.2
      change EuclideanSpace.single 0 (crofton_folded_abscissa s) = crofton_folded_axis s
      rw [crofton_folded_abscissa_left h, crofton_folded_axis_apply]
    · use F.comp (AffineMap.lineMap (2 : ℝ) 1)
      intro s hs
      have h : 1 ≤ s := by simpa using hs.1
      change EuclideanSpace.single 0 (crofton_folded_abscissa s) =
        crofton_folded_axis (AffineMap.lineMap 2 1 s)
      rw [crofton_folded_abscissa_right h, AffineMap.lineMap_apply_ring', crofton_folded_axis_apply]
      congr 1
      ring
  have h := eVariationOn_Icc_eq_sum_of_piecewise_affine crofton_folded_curve hMono hAffine
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [crofton_folded_curve, crofton_folded_abscissa, ← crofton_folded_axis_apply,
    crofton_folded_axis.isometry.edist_eq, edist_dist, Real.dist_eq] at h
  exact h

end MathLibrary.GeometricMeasureTheory
