import MathLibrary.GeometricMeasureTheory.HausdorffNormalization.NormalizedHausdorffMeasure
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open MeasureTheory Metric Set
open scoped ENNReal Gradient InnerProductSpace Real

namespace MathLibrary.GeometricMeasureTheory

private abbrev SlicePlane := EuclideanSpace ℝ (Fin 2)
private abbrev SliceSpace := EuclideanSpace ℝ (Fin 3)

/-- The Euclidean open unit ball intersected with the actual height fiber. -/
def horizontalUnitBallSlice (t : ℝ) : Set SliceSpace :=
  {x | x 2 = t} ∩ ball 0 1

/-- The Euclidean horizontal-plane chart sends `(x, y)` to `(x, y, t)`. -/
def horizontalPlaneChart (t : ℝ) (p : SlicePlane) : SliceSpace :=
  WithLp.toLp 2 ![p 0, p 1, t]

/-- The ordinary last coordinate on three-space has Euclidean gradient norm one.

Math Workspace anchor: h-39d95431c7866dfd
-/
theorem norm_gradient_lastCoordinate (x : SliceSpace) :
    ‖∇ (fun w : SliceSpace => w 2) x‖ = 1 := by
  let e : SliceSpace := WithLp.toLp 2 ![0, 0, 1]
  have hDual : InnerProductSpace.toDual ℝ SliceSpace e = EuclideanSpace.proj 2 := by
    ext w
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_three]
    change w 0 * 0 + w 1 * 0 + w 2 * 1 = w 2
    ring
  have hGradient : HasGradientAt (fun w : SliceSpace => w 2) e x := by
    rw [hasGradientAt_iff_hasFDerivAt, hDual]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  rw [hGradient.gradient, ← sq_eq_sq₀ (norm_nonneg e) (show (0 : ℝ) ≤ 1 by norm_num)]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change (0 : ℝ)^2 + 0^2 + 1^2 = 1^2
  norm_num

/-- The chart preserves the actual Euclidean distances in the height plane.

Math Workspace anchor: h-39d95431c7866dfd
-/
theorem isometry_horizontalPlaneChart (t : ℝ) : Isometry (horizontalPlaneChart t) := by
  apply Isometry.of_dist_eq
  intro p q
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  change (p 0 - q 0)^2 + (p 1 - q 1)^2 + (t - t)^2 = (p 0 - q 0)^2 + (p 1 - q 1)^2
  ring

private theorem norm_sq_horizontalPlaneChart (t : ℝ) (p : SlicePlane) :
    ‖horizontalPlaneChart t p‖^2 = ‖p‖^2 + t^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  rfl

/-- In the horizontal-plane chart the unit ball cuts out the true open disk.

Math Workspace anchor: h-39d95431c7866dfd
-/
theorem horizontalPlaneChart_preimage_unitBall (t : ℝ) :
    horizontalPlaneChart t ⁻¹' ball (0 : SliceSpace) 1 = ball (0 : SlicePlane) (Real.sqrt (1 - t^2)) := by
  ext p
  rw [mem_preimage, mem_ball, mem_ball, dist_zero_right, dist_zero_right,
    ← sq_lt_sq₀ (norm_nonneg _) (show (0 : ℝ) ≤ 1 by norm_num), norm_sq_horizontalPlaneChart,
    Real.lt_sqrt (norm_nonneg p), one_pow, lt_sub_iff_add_lt]

/-- Every point of the actual slice occurs in the Euclidean chart of the open disk.

Math Workspace anchor: h-39d95431c7866dfd
-/
theorem horizontalUnitBallSlice_eq_image (t : ℝ) :
    horizontalUnitBallSlice t = horizontalPlaneChart t '' ball (0 : SlicePlane) (Real.sqrt (1 - t^2)) := by
  rw [← horizontalPlaneChart_preimage_unitBall t]
  ext w
  constructor
  · rintro ⟨hHeight, hBall⟩
    let p : SlicePlane := WithLp.toLp 2 ![w 0, w 1]
    have hw : horizontalPlaneChart t p = w := by
      apply PiLp.ext
      intro i
      fin_cases i
      · rfl
      · rfl
      · exact hHeight.symm
    exact ⟨p, by rwa [mem_preimage, hw], hw⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨rfl, hp⟩

private theorem sq_height_lt_one_iff (t : ℝ) : t^2 < 1 ↔ |t| < 1 := by
  simpa only [sq_abs, one_pow] using sq_lt_sq₀ (abs_nonneg t) (show (0 : ℝ) ≤ 1 by norm_num)

/-- At and beyond the endpoint heights, the slice of the open ball is empty.

Math Workspace anchor: h-39d95431c7866dfd
-/
theorem horizontalUnitBallSlice_empty_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) :
    horizontalUnitBallSlice t = ∅ := by
  have ht2 : 1 ≤ t^2 := le_of_not_gt fun h => (not_lt_of_ge ht) ((sq_height_lt_one_iff t).mp h)
  rw [horizontalUnitBallSlice_eq_image, Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr ht2),
    ball_zero, image_empty]

/-- Intrinsic area in the true height plane equals the Lebesgue area of the chart disk.

Math Workspace anchor: h-39d95431c7866dfd
-/
theorem horizontalUnitBallSlice_area_eq_disk_volume (t : ℝ) :
    normalizedHausdorffMeasure 2 (horizontalUnitBallSlice t) =
      volume (ball (0 : SlicePlane) (Real.sqrt (1 - t^2))) := by
  rw [horizontalUnitBallSlice_eq_image]
  exact normalizedHausdorffMeasure_isometry_image (isometry_horizontalPlaneChart t) _

/-- The exact normalized Hausdorff area π(1-t²) for interior heights and zero elsewhere.

Math Workspace anchor: h-39d95431c7866dfd
-/
theorem horizontalUnitBallSlice_area (t : ℝ) :
    normalizedHausdorffMeasure 2 (horizontalUnitBallSlice t) =
      (Ioo (-1 : ℝ) 1).indicator (fun u => ENNReal.ofReal (π * (1 - u^2))) t := by
  by_cases ht : |t| < 1
  · have hInterior : t ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp ht
    rw [indicator_of_mem (s := Ioo (-1 : ℝ) 1) hInterior,
      horizontalUnitBallSlice_area_eq_disk_volume,
      InnerProductSpace.volume_ball_of_dim_even (k := 1)
        (by simp : Module.finrank ℝ SlicePlane = 2 * 1)]
    simp only [finrank_euclideanSpace_fin, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by
        have ht2 := (sq_height_lt_one_iff t).mpr ht
        linarith), ← ENNReal.ofReal_mul (by
        have ht2 := (sq_height_lt_one_iff t).mpr ht
        linarith), mul_comm]
  · have hExterior : t ∉ Ioo (-1 : ℝ) 1 := fun h => ht (abs_lt.mpr h)
    rw [horizontalUnitBallSlice_empty_of_one_le_abs (le_of_not_gt ht), measure_empty,
      indicator_of_notMem (s := Ioo (-1 : ℝ) 1) hExterior]

end MathLibrary.GeometricMeasureTheory
