import MathLibrary.GeometricMeasureTheory.FourCornerCantorDust.FourCornerCantorDust
import MathLibrary.GeometricMeasureTheory.FourCornerCantor.FourCornerCantorMeasureLower
import MathLibrary.GeometricMeasureTheory.CantorProductDirections.CantorSquareGeometry
import MathLibrary.GeometricMeasureTheory.BallMass.BallMassDistribution

/-! # Mass distribution on the actual four-corner Cantor set -/

open MeasureTheory Metric Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "quarterMeasure" => retentionCantorProbability (1 / 4 : ℝ)

local instance : IsProbabilityMeasure quarterMeasure :=
  isProbabilityMeasure_retentionCantorProbability (by norm_num) (by norm_num)

/-- The two independent fair base-four probabilities, transported to the two
orthogonal coordinate axes of the Euclidean plane. -/
noncomputable def fourCornerCantorDustProbability : Measure Plane :=
  (Measure.prod quarterMeasure quarterMeasure).map euclideanPlaneOfPair

instance fourCornerCantorDustProbability_isProbability :
    IsProbabilityMeasure fourCornerCantorDustProbability :=
  Measure.isProbabilityMeasure_map continuous_euclideanPlaneOfPair.measurable.aemeasurable

/-- The actual planar probability has independent quarter-retention coordinates. -/
theorem four_corner_cantor_dust_probability_rectangle {U V : Set ℝ}
    (hU : MeasurableSet U) (hV : MeasurableSet V) :
    fourCornerCantorDustProbability {p : Plane | p 0 ∈ U ∧ p 1 ∈ V} =
      quarterMeasure U * quarterMeasure V := by
  have h0 : Continuous (fun p : Plane => p 0) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have h1 : Continuous (fun p : Plane => p 1) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  have hRect : MeasurableSet {p : Plane | p 0 ∈ U ∧ p 1 ∈ V} :=
    (hU.preimage h0.measurable).inter (hV.preimage h1.measurable)
  rw [fourCornerCantorDustProbability,
    Measure.map_apply continuous_euclideanPlaneOfPair.measurable hRect]
  exact Measure.prod_prod U V

/-- The product probability gives mass one to the literal base-four dust. -/
theorem four_corner_cantor_dust_probability_full :
    fourCornerCantorDustProbability fourCornerCantorDust = 1 := by
  have hC : MeasurableSet fourCornerCantorSet := by
    rw [four_corner_cantor_set_eq_retention]
    exact (isClosed_retentionCantorSet _).measurableSet
  have hMass : quarterMeasure fourCornerCantorSet = 1 := by
    rw [four_corner_cantor_set_eq_retention]
    exact retentionCantorProbability_full (by norm_num) (by norm_num)
  rw [fourCornerCantorDust, four_corner_cantor_dust_probability_rectangle hC hC, hMass, mul_one]

/-- The two coordinate intervals of length twice the radius give linear
growth on any closed Euclidean ball. Large radii are controlled by total mass. -/
theorem four_corner_cantor_dust_closedBall_mass_le (x : Plane) {r : ℝ} (hr : 0 < r) :
    fourCornerCantorDustProbability (closedBall x r) ≤ ENNReal.ofReal (8 * r) := by
  by_cases hSmall : r < 1 / 8
  · have hSub : closedBall x r ⊆
        {p : Plane | p 0 ∈ Icc (x 0 - r) (x 0 + r) ∧ p 1 ∈ Icc (x 1 - r) (x 1 + r)} := by
      intro p hp
      have hCoord (i : Fin 2) : p i ∈ Icc (x i - r) (x i + r) := by
        have h := (PiLp.dist_apply_le p x i).trans (mem_closedBall.mp hp)
        rw [Real.dist_eq, abs_le] at h
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      exact ⟨hCoord 0, hCoord 1⟩
    let weight := 2 * (2 * r) ^ (1 / 2 : ℝ)
    have hWeight : 0 ≤ weight := by dsimp [weight]; positivity
    have hLine (y : ℝ) :
        quarterMeasure (Icc (y - r) (y + r)) ≤ ENNReal.ofReal weight := by
      have h := quarter_retention_interval_mass_bound
        (l := y - r) (u := y + r) (by linarith) (by linarith)
      rw [show y + r - (y - r) = 2 * r by ring] at h
      rw [ENNReal.ofReal_rpow_of_nonneg (show (0 : ℝ) ≤ 2 * r by positivity)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num)] at h
      simpa only [weight, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
        ENNReal.ofReal_ofNat] using h
    calc
      _ ≤ fourCornerCantorDustProbability
          {p : Plane | p 0 ∈ Icc (x 0 - r) (x 0 + r) ∧ p 1 ∈ Icc (x 1 - r) (x 1 + r)} :=
        measure_mono hSub
      _ = quarterMeasure (Icc (x 0 - r) (x 0 + r)) *
          quarterMeasure (Icc (x 1 - r) (x 1 + r)) :=
        four_corner_cantor_dust_probability_rectangle measurableSet_Icc measurableSet_Icc
      _ ≤ ENNReal.ofReal weight * ENNReal.ofReal weight :=
        mul_le_mul (hLine (x 0)) (hLine (x 1)) (zero_le _) (zero_le _)
      _ = _ := by
        rw [← ENNReal.ofReal_mul hWeight]
        congr 1
        dsimp [weight]
        calc
          (2 * (2 * r) ^ (1 / 2 : ℝ)) * (2 * (2 * r) ^ (1 / 2 : ℝ)) =
              4 * ((2 * r) ^ (1 / 2 : ℝ) * (2 * r) ^ (1 / 2 : ℝ)) := by ring
          _ = 8 * r := by
            rw [← Real.rpow_add (by positivity : 0 < 2 * r),
              show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
            ring
  · calc
      _ ≤ fourCornerCantorDustProbability univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal (8 * r) := by
        simpa only [ENNReal.ofReal_one] using
          ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 8 * r by linarith [le_of_not_gt hSmall])

private theorem four_corner_cantor_dust_growth (x : Plane) (r : ℝ) (hr : 0 < r) :
    fourCornerCantorDustProbability (closedBall x r) ≤ ENNReal.ofReal 8 * (ENNReal.ofReal r) ^ (1 : ℝ) := by
  simpa only [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 8 by norm_num), ENNReal.rpow_one] using
    four_corner_cantor_dust_closedBall_mass_le x hr

/-- The genuine product probability gives every singleton outer mass zero. -/
theorem four_corner_cantor_dust_singleton_mass_zero (x : Plane) :
    fourCornerCantorDustProbability {x} = 0 :=
  measure_singleton_eq_zero_of_closedBall_growth fourCornerCantorDustProbability zero_lt_one
    four_corner_cantor_dust_growth x

/-- A zero-diameter cover member has mass zero, even without measurability hypotheses.

Math Workspace anchor: h-75a64cef4e6fe916
-/
theorem four_corner_cantor_dust_zero_diameter_mass (U : Set Plane) (hU : ediam U = 0) :
    fourCornerCantorDustProbability U = 0 := by
  letI : NoAtoms fourCornerCantorDustProbability := ⟨four_corner_cantor_dust_singleton_mass_zero⟩
  exact (ediam_eq_zero_iff.mp hU).measure_zero fourCornerCantorDustProbability

private theorem four_corner_cantor_dust_mass_div_eight_le_content (U : Set Plane) :
    fourCornerCantorDustProbability U / 8 ≤ hausdorffContent 1 U := by
  simpa only [ENNReal.ofReal_ofNat] using
    hausdorffContent_lower_of_closedBall_growth fourCornerCantorDustProbability
      (A := 8) (s := 1) (by norm_num) zero_lt_one four_corner_cantor_dust_growth U

private theorem one_dimensional_content_le_ediam (U : Set Plane) :
    hausdorffContent 1 U ≤ ediam U := by
  have h := OuterMeasure.mkMetric'.pre_le (m := fun S : Set Plane => ediam S ^ (1 : ℝ))
    (show ediam U ≤ ⊤ from le_top)
  simpa only [hausdorffContent, ENNReal.rpow_one] using h

/-- The probability is bounded by eight times the diameter on every set. -/
theorem four_corner_cantor_dust_mass_le_ediam (U : Set Plane) :
    fourCornerCantorDustProbability U ≤ 8 * ediam U :=
  (ENNReal.div_le_iff' (by norm_num) (by norm_num)).mp
    ((four_corner_cantor_dust_mass_div_eight_le_content U).trans (one_dimensional_content_le_ediam U))

/-- The actual dust has one-dimensional Hausdorff content at least one eighth. -/
theorem four_corner_cantor_dust_content_lower :
    (1 / 8 : ℝ≥0∞) ≤ hausdorffContent 1 fourCornerCantorDust := by
  simpa only [four_corner_cantor_dust_probability_full] using
    four_corner_cantor_dust_mass_div_eight_le_content fourCornerCantorDust

/-- The same quantitative lower bound holds for ordinary Hausdorff measure. -/
theorem four_corner_cantor_dust_hausdorffMeasure_lower :
    (1 / 8 : ℝ≥0∞) ≤ (Measure.hausdorffMeasure 1 : Measure Plane) fourCornerCantorDust :=
  four_corner_cantor_dust_content_lower.trans (hausdorffContent_le_hausdorffMeasure 1 _)

/-- Every countable cover pays at least one eighth in the true diameter cost. -/
theorem four_corner_cantor_dust_cover_cost_lower (U : ℕ → Set Plane)
    (hCover : fourCornerCantorDust ⊆ ⋃ i, U i) : (1 / 8 : ℝ≥0∞) ≤ ∑' i, ediam (U i) := by
  calc
    _ ≤ hausdorffContent 1 fourCornerCantorDust := four_corner_cantor_dust_content_lower
    _ ≤ hausdorffContent 1 (⋃ i, U i) := measure_mono hCover
    _ ≤ ∑' i, hausdorffContent 1 (U i) := measure_iUnion_le U
    _ ≤ _ := ENNReal.tsum_le_tsum fun i => one_dimensional_content_le_ediam (U i)

end MathLibrary.GeometricMeasureTheory
