import MathLibrary.GeometricMeasureTheory.CubicWeightedCurve.CubicCurveFibers
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Function MeasureTheory Set
open scoped ENNReal NNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "J" => Icc (-1 : ℝ) 1

private theorem cubicOrder : (-1 : ℝ) ≤ 1 := by norm_num

/-- The weighted area identity localized to any Borel subset of the genuine
image line, with the original polynomial density on the parameter side.

Math Workspace anchor: h-e7dba2eef01faaf0
-/
theorem cubicCurve_weighted_area_on_borel {B : Set ℝ} (hB : MeasurableSet B) :
    (∫⁻ t in J ∩ (fun r : ℝ => r^3) ⁻¹' B, ENNReal.ofReal (t^2 * (3 * t^2))) =
      ∫⁻ y in B, ENNReal.ofReal (cubicCurveDensity y) := by
  classical
  let p : ℝ → ℝ := fun t => t^3
  let A := p ⁻¹' B
  let w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t^2)
  let wB := A.indicator w
  have hp : Measurable p := measurable_id.pow_const 3
  have hA : MeasurableSet A := hB.preimage hp
  have hw : Measurable w := (measurable_id.pow_const 2).ennreal_ofReal
  have hwB : Measurable wB := hw.indicator hA
  have hArea := (lipschitz_curve_area_formula_Icc_weighted cubicOrder lipschitzWith_cubicCurve
    (A := J) measurableSet_Icc subset_rfl hwB).2
  have hTime : (∫⁻ t in J, wB t * ENNReal.ofReal (closedCurveSpeed cubicOrder cubicCurve t)) =
      ∫⁻ t in J ∩ A, ENNReal.ofReal (t^2 * (3 * t^2)) := by
    calc
      _ = ∫⁻ t in J, A.indicator (fun r => w r * ENNReal.ofReal (closedCurveSpeed cubicOrder cubicCurve r)) t := by
        refine lintegral_congr fun t => ?_
        by_cases ht : t ∈ A <;> simp [wB, ht]
      _ = ∫⁻ t in J ∩ A, w t * ENNReal.ofReal (closedCurveSpeed cubicOrder cubicCurve t) := by
        rw [lintegral_indicator hA, Measure.restrict_restrict hA, inter_comm A J]
      _ = _ := by
        refine setLIntegral_congr_fun (measurableSet_Icc.inter hA) fun t ht => ?_
        rw [cubicCurve_speed ht.1]
        exact (ENNReal.ofReal_mul (sq_nonneg t)).symm
  have hFiber (z : E₁) :
      (∑' t : closedCurveFiber cubicCurve J z, wB t.val.val) =
        B.indicator (fun y => ENNReal.ofReal (cubicCurveDensity y)) (euclideanLineCoordinate z) := by
    have hzValue (t : closedCurveFiber cubicCurve J z) : p t.val.val = euclideanLineCoordinate z := by
      rw [show p t.val.val = euclideanLineCoordinate (cubicCurve t.val) from (cubicCurve_coordinate _).symm]
      exact congrArg euclideanLineCoordinate t.property.2
    by_cases hz : euclideanLineCoordinate z ∈ B
    · rw [indicator_of_mem hz]
      calc
        _ = ∑' t : closedCurveFiber cubicCurve J z, w t.val.val := by
          refine tsum_congr fun t => ?_
          have ht : t.val.val ∈ A := by
            change p t.val.val ∈ B
            rwa [hzValue t]
          exact indicator_of_mem ht _
        _ = _ := by
          have hFiberEq := congrArg (fun z' : E₁ => ∑' t : closedCurveFiber cubicCurve J z', w t.val.val)
            (euclideanLineCoordinate.symm_apply_apply z)
          exact hFiberEq.symm.trans (cubicCurve_weightedFiber_eq_density (euclideanLineCoordinate z))
    · rw [indicator_of_notMem hz]
      have hZero (t : closedCurveFiber cubicCurve J z) : wB t.val.val = 0 := by
        have ht : t.val.val ∉ A := by
          change p t.val.val ∉ B
          rwa [hzValue t]
        exact indicator_of_notMem ht _
      simp only [hZero, tsum_zero]
  have hMeasure : MeasurePreserving euclideanLineCoordinate
      (Measure.hausdorffMeasure 1 : Measure E₁) (volume : Measure ℝ) := by
    refine ⟨euclideanLineCoordinate.continuous.measurable, ?_⟩
    exact (euclideanLineCoordinate.toIsometryEquiv.map_hausdorffMeasure 1).trans hausdorffMeasure_real
  calc
    _ = ∫⁻ t in J, wB t * ENNReal.ofReal (closedCurveSpeed cubicOrder cubicCurve t) := hTime.symm
    _ = ∫⁻ z : E₁, (∑' t : closedCurveFiber cubicCurve J z, wB t.val.val)
          ∂(Measure.hausdorffMeasure 1) := hArea
    _ = ∫⁻ z : E₁, B.indicator (fun y => ENNReal.ofReal (cubicCurveDensity y))
          (euclideanLineCoordinate z) ∂(Measure.hausdorffMeasure 1) := lintegral_congr hFiber
    _ = ∫⁻ y : ℝ, B.indicator (fun y => ENNReal.ofReal (cubicCurveDensity y)) y :=
      hMeasure.lintegral_comp (measurable_cubicCurveDensity.ennreal_ofReal.indicator hB)
    _ = _ := lintegral_indicator hB _

/-- The pushforward of the time measure weighted by `t²` times the true
speed has the specified density as a measure on the real Borel space.

Math Workspace anchor: h-e7dba2eef01faaf0
-/
theorem cubicCurve_weighted_speed_pushforward :
    Measure.map (fun t : ℝ => t^3)
      ((volume.restrict J).withDensity fun t => ENNReal.ofReal (t^2 * (3 * t^2))) =
      (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (cubicCurveDensity y)) := by
  ext B hB
  have hp : Measurable (fun t : ℝ => t^3) := measurable_id.pow_const 3
  rw [Measure.map_apply hp hB, withDensity_apply _ (hp hB), Measure.restrict_restrict (hp hB),
    inter_comm ((fun t : ℝ => t^3) ⁻¹' B) J, withDensity_apply _ hB]
  exact cubicCurve_weighted_area_on_borel hB

/-- The ordinary real time integral of the actual weighted speed equals
`6/5` by the integral of the fourth power.

Math Workspace anchor: h-396461fcd17d2f61
-/
theorem cubicCurve_parameter_integral :
    (∫ t in J, t^2 * closedCurveSpeed cubicOrder cubicCurve t) = (6 / 5 : ℝ) := by
  calc
    _ = ∫ t in J, 3 * t^4 := by
      refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      rw [cubicCurve_speed ht]
      ring
    _ = ∫ t in (-1 : ℝ)..1, 3 * t^4 := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le cubicOrder]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num

/-- Direct integration on the actual image gives twice the positive half
integral of the stated density, again equal to `6/5`.

Math Workspace anchor: h-396461fcd17d2f61
-/
theorem cubicCurve_density_integral :
    (∫ y : ℝ, cubicCurveDensity y) = 2 * (∫ y in (0 : ℝ)..1, y ^ (2 / 3 : ℝ)) ∧
      (∫ y : ℝ, cubicCurveDensity y) = (6 / 5 : ℝ) := by
  let q : ℝ → ℝ := fun y => |y| ^ (2 / 3 : ℝ)
  have hC : Continuous q :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (2 / 3 : ℝ))).comp continuous_abs
  have hOne : (0 : ℝ) ≤ 1 := by norm_num
  have hPos : (∫ y in (0 : ℝ)..1, q y) = ∫ y in (0 : ℝ)..1, y ^ (2 / 3 : ℝ) := by
    simp only [intervalIntegral.integral_of_le hOne]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    change |y| ^ (2 / 3 : ℝ) = y ^ (2 / 3 : ℝ)
    rw [abs_of_pos hy.1]
  have hNeg : (∫ y in (-1 : ℝ)..0, q y) = ∫ y in (0 : ℝ)..1, q y := by
    calc
      _ = ∫ y in -(1 : ℝ)..-(0 : ℝ), q y := by rw [neg_zero]
      _ = ∫ y in (0 : ℝ)..1, q (-y) := (intervalIntegral.integral_comp_neg (f := q)).symm
      _ = _ := by simp only [q, abs_neg]
  have hDensity : (∫ y : ℝ, cubicCurveDensity y) = 2 * (∫ y in (0 : ℝ)..1, y ^ (2 / 3 : ℝ)) := by
    calc
      _ = ∫ y in (-1 : ℝ)..1, q y := by
        change (∫ y, Set.indicator J q y) = _
        rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          intervalIntegral.integral_of_le cubicOrder]
      _ = (∫ y in (-1 : ℝ)..0, q y) + ∫ y in (0 : ℝ)..1, q y :=
        (intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable _ _)
          (hC.intervalIntegrable _ _)).symm
      _ = _ := by rw [hNeg, hPos, two_mul]
  refine ⟨hDensity, ?_⟩
  rw [hDensity, integral_rpow (Or.inl (by norm_num : -1 < (2 / 3 : ℝ)))]
  have hExp : (2 / 3 : ℝ) + 1 ≠ 0 := by norm_num
  rw [Real.one_rpow, Real.zero_rpow hExp]
  norm_num

/-- The zero-speed parameter maps to the actual origin and contributes
zero on both sides, with no atom in the genuine Hausdorff image measure.

Math Workspace anchor: h-396461fcd17d2f61
-/
theorem cubicCurve_zero_contribution :
    closedCurveSpeed cubicOrder cubicCurve 0 = 0 ∧
    cubicCurve ⟨0, by norm_num⟩ = 0 ∧ cubicCurveDensity 0 = 0 ∧
    (Measure.hausdorffMeasure 1 : Measure ℝ) {0} = 0 ∧
    (∫⁻ t in ({0} : Set ℝ), ENNReal.ofReal (t^2 * closedCurveSpeed cubicOrder cubicCurve t)) = 0 ∧
    (∫⁻ y in ({0} : Set ℝ), ENNReal.ofReal (cubicCurveDensity y)) = 0 := by
  have hJ : (0 : ℝ) ∈ J := by norm_num
  have hSpeed := cubicCurve_speed hJ
  have hDensity : cubicCurveDensity 0 = 0 := by
    rw [cubicCurveDensity, indicator_of_mem hJ, abs_zero, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  have hZero : (volume : Measure ℝ).restrict ({0} : Set ℝ) = 0 :=
    Measure.restrict_eq_zero.2 (measure_singleton _)
  refine ⟨by simpa using hSpeed, by simp [cubicCurve], hDensity,
    by rw [hausdorffMeasure_real, measure_singleton], ?_, ?_⟩
  · rw [hZero, lintegral_zero_measure]
  · rw [hZero, lintegral_zero_measure]

end MathLibrary.GeometricMeasureTheory
