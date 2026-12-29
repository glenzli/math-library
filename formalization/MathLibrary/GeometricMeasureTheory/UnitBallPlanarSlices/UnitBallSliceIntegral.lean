import MathLibrary.GeometricMeasureTheory.UnitBallPlanarSlices.UnitBallHorizontalSlices
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Metric Set
open scoped ENNReal Gradient Real

namespace MathLibrary.GeometricMeasureTheory

private abbrev SlicePlane := EuclideanSpace ℝ (Fin 2)
private abbrev SliceSpace := EuclideanSpace ℝ (Fin 3)

/-- The nonnegative Borel weight is the actual Euclidean unit open ball indicator. -/
noncomputable def unitOpenBallWeight : SliceSpace → ℝ≥0∞ := (ball (0 : SliceSpace) 1).indicator 1

private def rawHorizontalCoordinates : ℝ × (Fin 2 → ℝ) → SliceSpace :=
  fun a => horizontalPlaneChart a.1 (WithLp.toLp 2 a.2)

private theorem measurePreserving_rawHorizontalCoordinates : MeasurePreserving rawHorizontalCoordinates := by
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)
  have hCoordinate : rawHorizontalCoordinates =
      (WithLp.toLp 2 : (Fin 3 → ℝ) → SliceSpace) ∘ split.symm := by
    funext a
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  rw [hCoordinate]
  exact (PiLp.volume_preserving_toLp (Fin 3)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).symm

/-- Tonelli's formula in the volume-preserving height and horizontal coordinates of the unit ball.

Math Workspace anchor: h-39d95431c7866dfd
-/
theorem volume_unitBall_eq_lintegral_horizontalSliceArea :
    volume (ball (0 : SliceSpace) 1) = ∫⁻ t, normalizedHausdorffMeasure 2 (horizontalUnitBallSlice t) := by
  let S := rawHorizontalCoordinates ⁻¹' ball (0 : SliceSpace) 1
  have hS : MeasurableSet S := measurePreserving_rawHorizontalCoordinates.measurable measurableSet_ball
  calc
    volume (ball (0 : SliceSpace) 1) = volume S :=
      (measurePreserving_rawHorizontalCoordinates.measure_preimage measurableSet_ball.nullMeasurableSet).symm
    _ = ∫⁻ t, volume (Prod.mk t ⁻¹' S) :=
      Measure.prod_apply (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Fin 2 → ℝ))) hS
    _ = _ := by
      apply lintegral_congr
      intro t
      rw [horizontalUnitBallSlice_area_eq_disk_volume]
      have hPreimage : Prod.mk t ⁻¹' S =
          (WithLp.toLp 2 : (Fin 2 → ℝ) → SlicePlane) ⁻¹' ball 0 (Real.sqrt (1 - t^2)) := by
        change (horizontalPlaneChart t ∘ (WithLp.toLp 2 : (Fin 2 → ℝ) → SlicePlane)) ⁻¹' ball 0 1 = _
        rw [preimage_comp, horizontalPlaneChart_preimage_unitBall]
      rw [hPreimage]
      exact (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage measurableSet_ball.nullMeasurableSet

/-- The original interval integral of the planar area polynomial is `4π/3`.

Math Workspace anchor: h-39d95431c7866dfd
-/
theorem unitBall_height_polynomial_integral :
    (∫ t in (-1 : ℝ)..1, π * (1 - t^2)) = 4 * π / 3 := by
  have hDeriv (t : ℝ) : HasDerivAt (fun u : ℝ => π * (u - u^3 / 3)) (π * (1 - t^2)) t := by
    convert (((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 3).div_const 3)).const_mul π) using 1
    simp only [id_eq]
    ring
  have hCont : Continuous (fun t : ℝ => π * (1 - t^2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDeriv t) (hCont.intervalIntegrable _ _)]
  ring

/-- The extended nonnegative integral of the actual normalized fiber areas is finite and equals `4π/3`.

Math Workspace anchor: h-39d95431c7866dfd
-/
theorem lintegral_horizontalUnitBallSlice_area :
    (∫⁻ t, normalizedHausdorffMeasure 2 (horizontalUnitBallSlice t)) = ENNReal.ofReal (4 * π / 3) := by
  simp_rw [horizontalUnitBallSlice_area]
  rw [lintegral_indicator measurableSet_Ioo]
  have hCont : Continuous (fun t : ℝ => π * (1 - t^2)) := by fun_prop
  have hInt : IntegrableOn (fun t : ℝ => π * (1 - t^2)) (Ioo (-1) 1) :=
    (hCont.continuousOn.integrableOn_compact (isCompact_Icc (α := ℝ))).mono_set Ioo_subset_Icc_self
  have hNonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioo (-1) 1)] (fun t => π * (1 - t^2)) := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    refine ae_of_all _ (fun t ht => mul_nonneg Real.pi_nonneg ?_)
    have hSq := (sq_lt_sq₀ (abs_nonneg t) (show (0 : ℝ) ≤ 1 by norm_num)).mpr (abs_lt.mpr ht)
    simpa only [sq_abs, one_pow, sub_nonneg] using hSq.le
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hNonneg, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num), unitBall_height_polynomial_integral]

/-- The volume side with the actual indicator and height gradient is the ordinary ball volume.

Math Workspace anchor: h-39d95431c7866dfd
-/
theorem unitBall_weightedHeightVolume_eq_volume :
    (∫⁻ x : SliceSpace, unitOpenBallWeight x * ENNReal.ofReal ‖∇ (fun w : SliceSpace => w 2) x‖) =
      volume (ball (0 : SliceSpace) 1) := by
  simp_rw [norm_gradient_lastCoordinate, ENNReal.ofReal_one, mul_one, unitOpenBallWeight]
  exact lintegral_indicator_one measurableSet_ball

/-- The example's actual weighted integral on each height fiber equals the normalized area of the slice.

Math Workspace anchor: h-39d95431c7866dfd
-/
theorem unitBall_weightedHeightFiber_eq_area (t : ℝ) :
    (∫⁻ x in {w : SliceSpace | w 2 = t}, unitOpenBallWeight x ∂(normalizedHausdorffMeasure 2)) =
      normalizedHausdorffMeasure 2 (horizontalUnitBallSlice t) := by
  rw [unitOpenBallWeight, lintegral_indicator_one measurableSet_ball, Measure.restrict_apply measurableSet_ball,
    horizontalUnitBallSlice, inter_comm]

/-- Both sides for the actual height map and ball indicator evaluate to the same `4π/3`.

Math Workspace anchor: h-39d95431c7866dfd
-/
theorem unitBall_height_coarea_value :
    (∫⁻ x : SliceSpace, unitOpenBallWeight x * ENNReal.ofReal ‖∇ (fun w : SliceSpace => w 2) x‖) =
      ENNReal.ofReal (4 * π / 3) ∧
    (∫⁻ t, ∫⁻ x in {w : SliceSpace | w 2 = t}, unitOpenBallWeight x ∂(normalizedHausdorffMeasure 2)) =
      ENNReal.ofReal (4 * π / 3) := by
  constructor
  · rw [unitBall_weightedHeightVolume_eq_volume, volume_unitBall_eq_lintegral_horizontalSliceArea,
      lintegral_horizontalUnitBallSlice_area]
  · simp_rw [unitBall_weightedHeightFiber_eq_area]
    exact lintegral_horizontalUnitBallSlice_area

end MathLibrary.GeometricMeasureTheory
