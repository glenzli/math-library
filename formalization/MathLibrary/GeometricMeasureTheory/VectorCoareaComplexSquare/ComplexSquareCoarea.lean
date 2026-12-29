import MathLibrary.GeometricMeasureTheory.VectorCoareaComplexSquare.ComplexSquareUnitDisk
import MathLibrary.GeometricMeasureTheory.HausdorffCore.HausdorffZero
import MathLibrary.GeometricMeasureTheory.HausdorffNormalization.NormalizedHausdorffMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open MeasureTheory Metric Set
open scoped ENNReal Real

namespace MathLibrary.GeometricMeasureTheory

/-- The unit-cube normalization preserves the zero-dimensional Hausdorff measure. -/
theorem normalizedHausdorffMeasure_zero_eq_hausdorffMeasure
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    (normalizedHausdorffMeasure 0 : Measure X) = Measure.hausdorffMeasure 0 := by
  have h := hausdorffCubeConstant_bounds 0
  have hOne : hausdorffCubeConstant 0 = 1 := le_antisymm (by simpa using h.2) h.1
  simp [normalizedHausdorffMeasure, hOne]

/-- The actual zero-dimensional normalized Hausdorff measure of a fiber equals its cardinality. -/
theorem complex_square_disk_fiber_hausdorff_zero_eq_multiplicity (t : ℂ) :
    normalizedHausdorffMeasure 0 (complexSquareDiskFiber t) =
      (complexSquareDiskMultiplicity t : ℝ≥0∞) := by
  let hFinite := complex_square_disk_fiber_finite t
  rw [normalizedHausdorffMeasure_zero_eq_hausdorffMeasure, complexSquareDiskMultiplicity,
    ncard_eq_toFinset_card _ hFinite, ← hausdorff_measure_zero_finset hFinite.toFinset, hFinite.coe_toFinset]

/-- Math Workspace anchor: h-7a949655e525b828
-/
theorem complex_square_disk_fiber_hausdorff_zero (t : ℂ) :
    normalizedHausdorffMeasure 0 (complexSquareDiskFiber t) =
      if t = 0 then 1 else if ‖t‖ < 1 then 2 else 0 := by
  classical
  rw [complex_square_disk_fiber_hausdorff_zero_eq_multiplicity, complex_square_disk_multiplicity]
  by_cases ht : t = 0 <;> by_cases hD : ‖t‖ < 1 <;>
    simp [ht, hD]

theorem complex_square_disk_fiber_measure_measurable :
    Measurable (fun t : ℂ => normalizedHausdorffMeasure 0 (complexSquareDiskFiber t)) := by
  simp_rw [complex_square_disk_fiber_hausdorff_zero]
  exact Measurable.ite (measurableSet_singleton (0 : ℂ)) measurable_const
    (Measurable.ite (isOpen_lt continuous_norm continuous_const).measurableSet
      measurable_const measurable_const)

theorem complex_square_disk_volume : volume complexSquareDisk = ENNReal.ofReal π := by
  rw [complexSquareDisk, Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]

/-- The isolated origin has the correct count and can be removed when integrating over planar volume. -/
theorem complex_square_disk_fiber_hausdorff_zero_ae :
    (fun t : ℂ => normalizedHausdorffMeasure 0 (complexSquareDiskFiber t)) =ᵐ[volume]
      complexSquareDisk.indicator (fun _ => (2 : ℝ≥0∞)) := by
  classical
  filter_upwards [(volume : Measure ℂ).ae_ne 0] with t ht
  have hMem : ‖t‖ < 1 ↔ t ∈ complexSquareDisk := by simp [complexSquareDisk, mem_ball, dist_zero_right]
  rw [complex_square_disk_fiber_hausdorff_zero, if_neg ht]
  by_cases hD : ‖t‖ < 1
  · rw [if_pos hD, indicator_of_mem (hMem.mp hD)]
  · rw [if_neg hD, indicator_of_notMem (mt hMem.mpr hD)]

/-- The fiber side integrates the actual normalized zero-dimensional measure over the entire plane.

Math Workspace anchor: h-a72bab3cc134dacc
-/
theorem complex_square_disk_fiber_lintegral :
    (∫⁻ t : ℂ, (∫⁻ _ in complexSquareDiskFiber t, 1 ∂(normalizedHausdorffMeasure 0)) ∂volume) =
      ENNReal.ofReal (2 * π) := by
  simp_rw [setLIntegral_one]
  rw [lintegral_congr_ae complex_square_disk_fiber_hausdorff_zero_ae,
    lintegral_indicator_const (s := complexSquareDisk) isOpen_ball.measurableSet, complex_square_disk_volume]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- The source-side polar substitution gives the radial integral with its radius factor. -/
theorem complex_square_disk_radial_integral :
    (∫ z in complexSquareDisk, (4 * ‖z‖ ^ 2 : ℝ) ∂volume) =
      (2 * π) * (∫ r in (0 : ℝ)..1, 4 * r ^ 3) := by
  let A := Ioo (0 : ℝ) 1 ×ˢ Ioo (-π) π
  have hTarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  have hA : MeasurableSet A := measurableSet_Ioo.prod measurableSet_Ioo
  have hSub : A ⊆ polarCoord.target := by
    rw [hTarget]
    rintro p ⟨hp, hθ⟩
    exact ⟨hp.1, hθ⟩
  have hIntegrands (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
      p.1 • complexSquareDisk.indicator (fun z : ℂ => 4 * ‖z‖ ^ 2) (Complex.polarCoord.symm p) =
        A.indicator (fun q : ℝ × ℝ => 4 * q.1 ^ 3) p := by
    rw [hTarget] at hp
    have hMem : Complex.polarCoord.symm p ∈ complexSquareDisk ↔ p ∈ A := by
      rw [complexSquareDisk, Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp.1]
      exact ⟨fun hr => ⟨⟨hp.1, hr⟩, hp.2⟩, fun h => h.1.2⟩
    by_cases h : p ∈ A
    · rw [indicator_of_mem h, indicator_of_mem (hMem.mpr h), smul_eq_mul,
        Complex.norm_polarCoord_symm, abs_of_pos hp.1]
      ring
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hMem.mp h), smul_zero]
  rw [← integral_indicator (show MeasurableSet complexSquareDisk from isOpen_ball.measurableSet),
    ← Complex.integral_comp_polarCoord_symm,
    setIntegral_congr_fun polarCoord.open_target.measurableSet hIntegrands,
    setIntegral_indicator hA, inter_eq_right.mpr hSub]
  have hRadial :
      (∫ r : ℝ in Ioo 0 1, 4 * r ^ 3 ∂volume) = ∫ r in (0 : ℝ)..1, 4 * r ^ 3 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hAngle : (∫ _ : ℝ in Ioo (-π) π, (1 : ℝ) ∂volume) = 2 * π := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),
      smul_eq_mul, mul_one]
    ring
  calc
    (∫ p in A, 4 * p.1 ^ 3 ∂volume)
      = ∫ p in A, (4 * p.1 ^ 3) * (1 : ℝ) ∂volume := by simp only [mul_one]
    _ = (∫ r : ℝ in Ioo 0 1, 4 * r ^ 3 ∂volume) * ∫ _ : ℝ in Ioo (-π) π, (1 : ℝ) ∂volume := by
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod_mul (fun r : ℝ => 4 * r ^ 3) (fun _ : ℝ => 1) _ _
    _ = _ := by rw [hRadial, hAngle, mul_comm]

theorem complex_square_disk_integral :
    (∫ z in complexSquareDisk, complexSquareRealJacobian z ∂volume) = 2 * π := by
  simp_rw [complex_square_real_jacobian]
  rw [complex_square_disk_radial_integral, intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-- Direct source-side coarea calculation for the genuine nonnegative Jacobian on the unit disk.

Math Workspace anchor: h-a72bab3cc134dacc
-/
theorem complex_square_disk_lintegral :
    (∫⁻ z in complexSquareDisk, ENNReal.ofReal (complexSquareRealJacobian z) ∂volume) =
      ENNReal.ofReal (2 * π) := by
  have hCont : Continuous (fun z : ℂ => 4 * ‖z‖ ^ 2) := by fun_prop
  have hInt : IntegrableOn (fun z : ℂ => 4 * ‖z‖ ^ 2) complexSquareDisk volume :=
    (hCont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall
  have hJ : IntegrableOn complexSquareRealJacobian complexSquareDisk volume := by
    rw [show complexSquareRealJacobian = (fun z : ℂ => 4 * ‖z‖ ^ 2) from funext complex_square_real_jacobian]
    exact hInt
  have hNonneg : 0 ≤ᵐ[(volume : Measure ℂ).restrict complexSquareDisk] complexSquareRealJacobian :=
    Filter.Eventually.of_forall fun z => by rw [complex_square_real_jacobian]; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hJ hNonneg, complex_square_disk_integral]

end MathLibrary.GeometricMeasureTheory
