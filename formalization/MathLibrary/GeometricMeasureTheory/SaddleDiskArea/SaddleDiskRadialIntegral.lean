import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal Real

namespace MathLibrary.GeometricMeasureTheory

private abbrev SaddlePlane := EuclideanSpace ℝ (Fin 2)

/-- The Euclidean parameter region is the closed disk, as in the exercise. -/
def saddleDisk (R : ℝ) : Set SaddlePlane := closedBall 0 R

/-- The radial area density on the actual Euclidean parameter plane. -/
noncomputable def saddleAreaDensity (p : SaddlePlane) : ℝ := Real.sqrt (1+4*‖p‖^2)

theorem continuous_saddleAreaDensity : Continuous saddleAreaDensity := by
  unfold saddleAreaDensity
  fun_prop

/-- The source disk has exactly its ordinary planar Lebesgue area.

Math Workspace anchor: h-eba7465fb6f072bc
-/
theorem volume_saddleDisk {R : ℝ} (hR : 0 ≤ R) :
    (volume : Measure SaddlePlane) (saddleDisk R) = ENNReal.ofReal (π*R^2) := by
  rw [saddleDisk, InnerProductSpace.volume_closedBall_of_dim_even (k := 1)
    (by simp : Module.finrank ℝ SaddlePlane = 2*1)]
  simp only [finrank_euclideanSpace_fin,pow_one,Nat.factorial_one,Nat.cast_one,div_one]
  rw [← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (sq_nonneg R),mul_comm]

private theorem real_volume_saddle_unit_ball :
    (volume : Measure SaddlePlane).real (ball 0 1) = π := by
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := 1)
    (by simp : Module.finrank ℝ SaddlePlane = 2*1)]
  simp [Real.pi_nonneg]

/-- Polar integration of the continuous radial density over the actual closed disk.

Math Workspace anchor: h-eba7465fb6f072bc
-/
theorem saddleDisk_polar_integral {R : ℝ} (hR : 0 < R) :
    (∫ p in saddleDisk R, saddleAreaDensity p) =
      2*π * ∫ r in (0 : ℝ)..R, r*Real.sqrt (1+4*r^2) := by
  let f : ℝ → ℝ := (Iic R).indicator (fun r => Real.sqrt (1+4*r^2))
  have hDisk : (fun p : SaddlePlane => f ‖p‖) = (saddleDisk R).indicator saddleAreaDensity := by
    funext p
    have hMem : p ∈ saddleDisk R ↔ ‖p‖ ≤ R := by
      simp [saddleDisk, mem_closedBall,dist_zero_right]
    by_cases hp : ‖p‖ ≤ R
    · simp [f,saddleAreaDensity,hp,hMem.mpr hp]
    · have hNotMem : p ∉ saddleDisk R := fun h => hp (hMem.mp h)
      simp [f, hp, hNotMem]
  have hRadial : (fun r : ℝ => r * f r) = (Iic R).indicator (fun r => r * Real.sqrt (1+4*r^2)) := by
    funext r
    by_cases hr : r ≤ R <;> simp [f,hr]
  calc
    _ = ∫ p : SaddlePlane, f ‖p‖ := by
      rw [hDisk, integral_indicator (show MeasurableSet (saddleDisk R) from measurableSet_closedBall)]
    _ = 2 * π * (∫ r in Ioi (0 : ℝ), r * f r) := by
      rw [integral_fun_norm_addHaar (volume : Measure SaddlePlane) f,
        real_volume_saddle_unit_ball,finrank_euclideanSpace_fin]
      simp only [Nat.reduceSub,pow_one,nsmul_eq_mul,Nat.cast_ofNat,smul_eq_mul,mul_assoc]
    _ = _ := by rw [hRadial, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      intervalIntegral.integral_of_le hR.le]

private theorem saddleRadial_antiderivative (r : ℝ) :
    HasDerivAt (fun t : ℝ => (1+4*t^2)^(3/2 : ℝ)/12) (r*Real.sqrt (1+4*r^2)) r := by
  have hBase : HasDerivAt (fun t : ℝ => 1+4*t^2) (8*r) r := by
    convert (hasDerivAt_const r (1 : ℝ)).add (((hasDerivAt_id r).pow 2).const_mul 4) using 1
    simp only [id_eq]
    ring
  have h := (hBase.rpow_const (p := (3/2 : ℝ)) (Or.inr (by norm_num))).div_const 12
  convert h using 1
  rw [show (3/2 : ℝ)-1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
  ring

/-- The exact radial antiderivative evaluation in the textbook area formula.

Math Workspace anchor: h-eba7465fb6f072bc
-/
theorem saddleDisk_integral_closed_form {R : ℝ} (hR : 0 < R) :
    (∫ p in saddleDisk R, saddleAreaDensity p) =
      (π/6)*((1+4*R^2)^(3/2 : ℝ)-1) := by
  have hCont : Continuous (fun r : ℝ => r * Real.sqrt (1+4*r^2)) := by fun_prop
  rw [saddleDisk_polar_integral hR,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => saddleRadial_antiderivative r)
      (hCont.intervalIntegrable 0 R)]
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0),mul_zero,add_zero,Real.one_rpow]
  ring

/-- The density exceeds one away from the single Euclidean center.

Math Workspace anchor: h-eba7465fb6f072bc
-/
theorem saddleAreaDensity_gt_one {p : SaddlePlane} (hp : p ≠ 0) : 1 < saddleAreaDensity p := by
  apply (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr
  have hPos := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hp)
  norm_num
  linarith only [hPos]

/-- The strict pointwise inequality off a null singleton gives a strict
inequality after integrating on the positive-area disk.

Math Workspace anchor: h-eba7465fb6f072bc
-/
theorem saddleDisk_integral_gt_projection_area {R : ℝ} (hR : 0 < R) :
    π*R^2 < ∫ p in saddleDisk R, saddleAreaDensity p := by
  let ν := (volume : Measure SaddlePlane).restrict (saddleDisk R)
  have hFactor (p : SaddlePlane) : 1 ≤ saddleAreaDensity p := by
    have hBase : (1 : ℝ) ≤ 1+4*‖p‖^2 := by nlinarith only [sq_nonneg ‖p‖]
    simpa only [saddleAreaDensity,Real.sqrt_one] using Real.sqrt_le_sqrt hBase
  have hμ : 0 < ν univ := by
    dsimp only [ν]
    rw [Measure.restrict_apply_univ, volume_saddleDisk hR.le]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hInt : Integrable saddleAreaDensity ν :=
    continuous_saddleAreaDensity.continuousOn.integrableOn_compact (isCompact_closedBall (0 : SaddlePlane) R)
  have hDiskFinite : (volume : Measure SaddlePlane) (saddleDisk R) ≠ ∞ := by
    rw [volume_saddleDisk hR.le]
    exact ENNReal.ofReal_ne_top
  have hOne : Integrable (fun _ : SaddlePlane => (1 : ℝ)) ν := integrableOn_const hDiskFinite
  have hSupport : Function.support (fun p : SaddlePlane => saddleAreaDensity p - 1) =
      ({0} : Set SaddlePlane)ᶜ := by
    ext p
    by_cases hp : p = 0
    · simp [hp,saddleAreaDensity]
    · exact iff_of_true (sub_pos.mpr (saddleAreaDensity_gt_one hp)).ne' (by simpa only [mem_compl_iff,mem_singleton_iff] using hp)
  have hPos : 0 < ∫ p, (saddleAreaDensity p - 1) ∂ν := by
    apply (integral_pos_iff_support_of_nonneg (fun p => sub_nonneg.mpr (hFactor p)) (hInt.sub hOne)).mpr
    rw [hSupport, measure_compl (measurableSet_singleton _) (by simp), measure_singleton,tsub_zero]
    exact hμ
  rw [integral_sub hInt hOne, integral_const,smul_eq_mul,mul_one,measureReal_def] at hPos
  dsimp only [ν] at hPos
  rw [Measure.restrict_apply_univ,volume_saddleDisk hR.le,ENNReal.toReal_ofReal (by positivity)] at hPos
  exact sub_pos.mp hPos

end MathLibrary.GeometricMeasureTheory
