import MathLibrary.GeometricMeasureTheory.CantorProductDirections.CantorSquareGeometry
import MathLibrary.GeometricMeasureTheory.BallMass.BallMassDistribution

open MeasureTheory Metric Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The product of the two actual natural Cantor probabilities, transported
to the real Euclidean plane without changing either coordinate.

Math Workspace anchor: h-13dd066e1e3c4165
-/
noncomputable def cantorSquareProbability : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (dyadicCantorProbability.prod dyadicCantorProbability).map euclideanPlaneOfPair

instance cantorSquareProbability_isProbability : IsProbabilityMeasure cantorSquareProbability :=
  Measure.isProbabilityMeasure_map continuous_euclideanPlaneOfPair.measurable.aemeasurable

/-- The transported probability assigns mass one to the actual Cantor square.

Math Workspace anchor: h-13dd066e1e3c4165
-/
theorem cantorSquareProbability_cantorSquare : cantorSquareProbability cantorSquare = 1 := by
  rw [cantorSquareProbability, Measure.map_apply continuous_euclideanPlaneOfPair.measurable
    cantorSquare_isCompact.isClosed.measurableSet]
  change (dyadicCantorProbability.prod dyadicCantorProbability) (cantorSet ×ˢ cantorSet) = 1
  rw [Measure.prod_prod, dyadicCantorProbability_cantorSet, one_mul]

theorem cantorSquareProbability_compl : cantorSquareProbability cantorSquareᶜ = 0 := by
  rw [measure_compl cantorSquare_isCompact.isClosed.measurableSet (measure_ne_top _ _),
    cantorSquareProbability_cantorSquare, measure_univ, tsub_self]

/-- The two coordinate intervals of length (2r) bound every Euclidean
closed ball. The same expression bounds larger balls by total mass.

Math Workspace anchor: h-13dd066e1e3c4165
-/
theorem cantorSquareProbability_closedBall (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    cantorSquareProbability (closedBall x r) ≤ ENNReal.ofReal (4 * (2*r)^(2*cantorCriticalExponent)) := by
  let s := cantorCriticalExponent
  by_cases hSmall : r ≤ 1/2
  · have hPre : euclideanPlaneOfPair ⁻¹' closedBall x r ⊆
        Icc (x 0-r) (x 0+r) ×ˢ Icc (x 1-r) (x 1+r) := by
      intro p hp
      have hCoordinate (i : Fin 2) : euclideanPlaneOfPair p i ∈ Icc (x i-r) (x i+r) := by
        have h := (PiLp.dist_apply_le (euclideanPlaneOfPair p) x i).trans (mem_closedBall.mp hp)
        rw [Real.dist_eq, abs_le] at h
        exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
      exact ⟨hCoordinate 0,hCoordinate 1⟩
    have hLine (y : ℝ) : dyadicCantorProbability (Icc (y-r) (y+r)) ≤ ENNReal.ofReal (2*(2*r)^s) := by
      have h := dyadicCantorProbability_Icc_le_two_mul_rpow (a := y-r) (b := y+r)
        (by linarith only [hr]) (by linarith only [hSmall])
      rwa [show y+r-(y-r)=2*r by ring] at h
    rw [cantorSquareProbability, Measure.map_apply continuous_euclideanPlaneOfPair.measurable
      measurableSet_closedBall]
    calc
      _ ≤ (dyadicCantorProbability.prod dyadicCantorProbability)
          (Icc (x 0-r) (x 0+r) ×ˢ Icc (x 1-r) (x 1+r)) := measure_mono hPre
      _ ≤ ENNReal.ofReal (2*(2*r)^s) * ENNReal.ofReal (2*(2*r)^s) := by
        rw [Measure.prod_prod]
        exact mul_le_mul (hLine (x 0)) (hLine (x 1)) (zero_le _) (zero_le _)
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        change ENNReal.ofReal ((2*(2*r)^s)*(2*(2*r)^s)) = ENNReal.ofReal (4*(2*r)^(2*s))
        rw [two_mul s, Real.rpow_add (by positivity : 0 < 2*r)]
        congr 1
        ring
  · have hOne : 1 ≤ (2*r)^(2*s) := Real.one_le_rpow (by linarith only [lt_of_not_ge hSmall])
      (by exact mul_nonneg zero_le_two cantor_critical_exponent_pos.le)
    calc
      _ ≤ cantorSquareProbability univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal (4 * (2*r)^(2*s)) := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
          (show (1 : ℝ) ≤ 4 * (2*r)^(2*s) by linarith only [hOne])

theorem cantorSquareProbability_closedBall_growth (x : EuclideanSpace ℝ (Fin 2))
    {r : ℝ} (hr : 0 < r) :
    cantorSquareProbability (closedBall x r) ≤
      ENNReal.ofReal ((4 * (2 : ℝ)^(2*cantorCriticalExponent)) * r^(2*cantorCriticalExponent)) := by
  rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
  exact cantorSquareProbability_closedBall x hr

/-- The genuine product probability gives the lower dimension bound at (2s).

Math Workspace anchor: h-13dd066e1e3c4165
-/
theorem cantorSquare_dim_lower : ENNReal.ofReal (2 * cantorCriticalExponent) ≤ dimH cantorSquare := by
  have hPos : 0 < 2 * cantorCriticalExponent := by
    exact mul_pos zero_lt_two cantor_critical_exponent_pos
  have hNonzero : cantorSquareProbability ≠ 0 := Measure.measure_univ_ne_zero.mp (by
    rw [measure_univ]
    exact one_ne_zero)
  exact (ball_mass_distribution_content_measure_and_dim cantorSquareProbability
    cantorSquare_isCompact.isClosed.measurableSet cantorSquareProbability_compl hNonzero
    (show 0 < 4 * (2 : ℝ)^(2*cantorCriticalExponent) by positivity) hPos
    (fun x _ hr => cantorSquareProbability_closedBall_growth x hr)).2.2

end MathLibrary.GeometricMeasureTheory
