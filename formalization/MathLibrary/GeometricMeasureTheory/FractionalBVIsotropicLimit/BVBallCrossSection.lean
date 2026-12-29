import MathLibrary.GeometricMeasureTheory.VectorCoareaChart.VectorCoareaSplitCoordinates
import MathLibrary.GeometricMeasureTheory.LipschitzCurveArea.CurveAreaLineCoordinates
import Mathlib.MeasureTheory.Integral.Prod

/-! # First-coordinate moment of the unit ball through Cartesian sections -/

open MeasureTheory Metric Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The Lebesgue volume of the actual Euclidean unit ball. This includes the
zero-dimensional unit ball. -/
noncomputable def bvUnitBallVolume (m : ℕ) : ℝ :=
  (volume : Measure 𝔼[m]).real (ball 0 1)

private def firstCoordinateIndexSplit (m : ℕ) : (Fin 1 ⊕ Fin m) ≃ Fin (m + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))

private noncomputable def firstCoordinateSplit (m : ℕ) : 𝔼[m + 1] ≃L[ℝ] (ℝ × 𝔼[m]) :=
  (vectorCoareaSplitCoordinates (firstCoordinateIndexSplit m)).trans
    (euclideanLineCoordinate.toContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ 𝔼[m]))

private theorem firstCoordinateSplit_fst {m : ℕ} (x : 𝔼[m + 1]) :
    (firstCoordinateSplit m x).1 = x 0 := by
  change euclideanLineCoordinate ((vectorCoareaSplitCoordinates (firstCoordinateIndexSplit m)) x).1 = _
  rw [vectorCoareaSplitCoordinates_apply, euclideanLineCoordinate_apply]
  rfl

private theorem firstCoordinateSplit_preserves_volume (m : ℕ) :
    MeasurePreserving (firstCoordinateSplit m) volume ((volume : Measure ℝ).prod (volume : Measure 𝔼[m])) :=
  (euclideanLineCoordinate.measurePreserving.prod (MeasurePreserving.id _)).comp
    (vectorCoareaSplitCoordinates_preserves_volume (firstCoordinateIndexSplit m))

private theorem firstCoordinateSplit_norm_sq {m : ℕ} (x : 𝔼[m + 1]) :
    ‖x‖ ^ 2 = (firstCoordinateSplit m x).1 ^ 2 + ‖(firstCoordinateSplit m x).2‖ ^ 2 := by
  let e : 𝔼[m + 1] ≃ₗᵢ[ℝ] WithLp 2 (𝔼[1] × 𝔼[m]) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (firstCoordinateIndexSplit m).symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 1 ⊕ Fin m => ℝ))
  have hFst : ‖(e x).fst‖ ^ 2 = ((e x).fst 0) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  change ‖x‖ ^ 2 = ((e x).fst 0) ^ 2 + ‖(e x).snd‖ ^ 2
  rw [← hFst, ← WithLp.prod_norm_sq_eq_of_L2, e.norm_map]

private def cartesianUnitBall (m : ℕ) : Set (ℝ × 𝔼[m]) :=
  {p | p.1 ^ 2 + ‖p.2‖ ^ 2 < 1}

private theorem firstCoordinateSplit_mem {m : ℕ} (x : 𝔼[m + 1]) :
    x ∈ ball 0 1 ↔ firstCoordinateSplit m x ∈ cartesianUnitBall m := by
  rw [mem_ball_zero_iff]
  change ‖x‖ < 1 ↔ (firstCoordinateSplit m x).1 ^ 2 + ‖(firstCoordinateSplit m x).2‖ ^ 2 < 1
  rw [← firstCoordinateSplit_norm_sq]
  simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg x) (zero_le_one' ℝ)).symm

private theorem slice_radicand_pos {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - t ^ 2 := by
  have hAbs : |t| < 1 := abs_lt.mpr ht
  have hSq := (sq_lt_sq₀ (abs_nonneg t) (zero_le_one' ℝ)).2 hAbs
  rw [sq_abs, one_pow] at hSq
  linarith

private theorem unitBall_slice_mem {m : ℕ} {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (y : 𝔼[m]) :
    (t, y) ∈ cartesianUnitBall m ↔ y ∈ ball 0 (Real.sqrt (1 - t ^ 2)) := by
  rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg y) (Real.sqrt_nonneg _),
    Real.sq_sqrt (slice_radicand_pos ht).le]
  change t ^ 2 + ‖y‖ ^ 2 < 1 ↔ ‖y‖ ^ 2 < 1 - t ^ 2
  constructor <;> intro h <;> linarith only [h]

private theorem no_unitBall_slice {m : ℕ} {t : ℝ} (ht : t ∉ Ioo (-1 : ℝ) 1) (y : 𝔼[m]) :
    (t, y) ∉ cartesianUnitBall m := by
  intro hy
  have hSum : t ^ 2 + ‖y‖ ^ 2 < 1 := hy
  have hSq : |t| ^ 2 < (1 : ℝ) ^ 2 := by
    rw [sq_abs, one_pow]
    linarith only [hSum, sq_nonneg ‖y‖]
  exact ht (abs_lt.mp ((sq_lt_sq₀ (abs_nonneg _) (zero_le_one' ℝ)).mp hSq))

private theorem real_volume_ball_positive_radius (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (volume : Measure 𝔼[m]).real (ball (0 : 𝔼[m]) a) = a ^ m * bvUnitBallVolume m := by
  rw [Measure.real, Measure.addHaar_ball_of_pos volume 0 ha, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg ha.le _)]
  simp only [finrank_euclideanSpace_fin, bvUnitBallVolume, Measure.real]

/-- Cartesian sections of the actual unit ball express its absolute first
coordinate moment in terms of the lower-dimensional ball volume. -/
theorem bv_unit_ball_first_coordinate_cartesian (m : ℕ) :
    (∫ x in ball (0 : 𝔼[m + 1]) 1, |x 0|) =
      (∫ t in Ioo (-1 : ℝ) 1, |t| * (Real.sqrt (1 - t ^ 2)) ^ m) * bvUnitBallVolume m := by
  let μ : Measure 𝔼[m + 1] := volume
  let ν := (volume : Measure ℝ).prod (volume : Measure 𝔼[m])
  let F := (ball (0 : 𝔼[m + 1]) 1).indicator (fun x : 𝔼[m + 1] => |x 0|)
  let H := (cartesianUnitBall m).indicator (fun p : ℝ × 𝔼[m] => |p.1|)
  have hFCont : Continuous (fun x : 𝔼[m + 1] => |x 0|) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) => ℝ) 0).abs
  have hFInt : Integrable F μ :=
    (hFCont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : 𝔼[m + 1]) 1)).mono_set
      ball_subset_closedBall |>.integrable_indicator measurableSet_ball
  have hFH : F = fun x => H (firstCoordinateSplit m x) := by
    funext x
    unfold F H
    by_cases hx : x ∈ ball (0 : 𝔼[m + 1]) 1
    · rw [indicator_of_mem hx, indicator_of_mem ((firstCoordinateSplit_mem x).mp hx),
        firstCoordinateSplit_fst]
    · rw [indicator_of_notMem hx, indicator_of_notMem ((firstCoordinateSplit_mem x).not.mp hx)]
  have hMP := firstCoordinateSplit_preserves_volume m
  have hEmb := (firstCoordinateSplit m).toHomeomorph.measurableEmbedding
  have hHInt : Integrable H ν := (hMP.integrable_comp_emb hEmb).mp (by rwa [Function.comp_def, ← hFH])
  have hSection (t : ℝ) :
      (∫ y, H (t, y)) =
        (Ioo (-1 : ℝ) 1).indicator (fun t => |t| * (Real.sqrt (1 - t ^ 2)) ^ m * bvUnitBallVolume m) t := by
    by_cases ht : t ∈ Ioo (-1 : ℝ) 1
    · have hInner :
          (fun y => H (t, y)) = (ball (0 : 𝔼[m]) (Real.sqrt (1 - t ^ 2))).indicator (fun _ => |t|) := by
        funext y
        unfold H
        by_cases hy : y ∈ ball (0 : 𝔼[m]) (Real.sqrt (1 - t ^ 2))
        · rw [indicator_of_mem hy, indicator_of_mem ((unitBall_slice_mem ht y).mpr hy)]
        · rw [indicator_of_notMem hy, indicator_of_notMem ((unitBall_slice_mem ht y).not.mpr hy)]
      rw [hInner, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
        real_volume_ball_positive_radius m (Real.sqrt_pos.2 (slice_radicand_pos ht)), indicator_of_mem ht]
      ring
    · have hInner : (fun y => H (t, y)) = fun _ => 0 := by
        funext y
        exact indicator_of_notMem (no_unitBall_slice ht y) _
      rw [hInner, integral_zero, indicator_of_notMem ht]
  calc
    _ = ∫ x, F x ∂μ := (integral_indicator measurableSet_ball).symm
    _ = ∫ p, H p ∂ν := by
      rw [hFH]
      exact hMP.integral_comp hEmb H
    _ = ∫ t, ∫ y, H (t, y) := integral_prod H hHInt
    _ = _ := by
      simp_rw [hSection]
      rw [integral_indicator measurableSet_Ioo, integral_mul_const]

end MathLibrary.GeometricMeasureTheory
