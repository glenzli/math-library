import MathLibrary.GeometricMeasureTheory.CantorCover.CantorCoverBounds
import MathLibrary.GeometricMeasureTheory.CantorIntervalMass.CantorIntervalMass
import MathLibrary.GeometricMeasureTheory.RieszBallCounting.RieszBallCounting

open MeasureTheory Metric Set
open scoped ENNReal Function

namespace MathLibrary.GeometricMeasureTheory

/-- The length of an actual retained interval at the given Cantor level. -/
noncomputable def cantorTriadicRadius (n : ℕ) : ℝ := (3⁻¹ : ℝ)^n

/-- The event that both independent samples lie in one actual Cantor cylinder at level `n`. -/
noncomputable def cantorSameCylinderPairs (n : ℕ) : Set (ℝ × ℝ) :=
  ⋃ w : Fin n → Bool, cantorWordCylinder w ×ˢ cantorWordCylinder w

private theorem cantorWordCylinder_pairwiseDisjoint (n : ℕ) :
    Pairwise (Disjoint on (cantorWordCylinder (n := n))) := by
  intro p q hpq
  refine disjoint_left.2 fun x hp hq => ?_
  have hsep := cantor_retained_interval_separation
    (show (List.ofFn p).length = (List.ofFn q).length by simp)
    (fun h => hpq (List.ofFn_injective h)) hp.2 hq.2
  rw [dist_self] at hsep
  exact (not_le_of_gt (by positivity : 0 < (3⁻¹ : ℝ)^(List.ofFn p).length)) hsep

/-- The exact probability of two independent fair Cantor samples in the same level-`n`
cylinder is `(1/2)^n`, obtained by summing the squares of the actual cylinder masses.

Math Workspace anchor: h-af081fba3c2e6f38
-/
theorem dyadicCantorProbability_prod_sameCylinderPairs (n : ℕ) :
    (dyadicCantorProbability.prod dyadicCantorProbability) (cantorSameCylinderPairs n) =
      (1 / 2 : ℝ≥0∞)^n := by
  classical
  have hRect : Pairwise (Disjoint on (fun w : Fin n → Bool => cantorWordCylinder w ×ˢ cantorWordCylinder w)) := by
    intro p q hpq
    exact disjoint_left.2 fun _ hp hq => disjoint_left.1 (cantorWordCylinder_pairwiseDisjoint n hpq) hp.1 hq.1
  have hMeas (w : Fin n → Bool) : MeasurableSet (cantorWordCylinder w ×ˢ cantorWordCylinder w) := by
    have h : MeasurableSet (cantorWordCylinder w) := isClosed_cantorSet.measurableSet.inter measurableSet_Icc
    exact h.prod h
  have hMass (w : Fin n → Bool) :
      (dyadicCantorProbability.prod dyadicCantorProbability) (cantorWordCylinder w ×ˢ cantorWordCylinder w) =
        (1/2 : ℝ≥0∞)^n * (1/2 : ℝ≥0∞)^n := by
    simp only [Measure.prod_prod, cantorWordCylinder, dyadicCantorProbability_cylinder, List.length_ofFn]
  rw [cantorSameCylinderPairs, measure_iUnion hRect hMeas]
  simp_rw [hMass]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow]
  have hTwo : (2 : ℝ≥0∞) * (1/2) = 1 := by
    rw [one_div, ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ∞)]
  rw [hTwo, one_pow, one_mul]

/-- The same-cylinder event gives the corresponding lower bound on the actual closed-ball count.

Math Workspace anchor: h-af081fba3c2e6f38
-/
theorem dyadicCantorProbability_closedBallCount_ge_level (n : ℕ) {r : ℝ} (hr : cantorTriadicRadius n ≤ r) :
    (1/2 : ℝ≥0∞)^n ≤ rieszClosedBallCount dyadicCantorProbability r := by
  rw [← dyadicCantorProbability_prod_sameCylinderPairs n, ← measure_prod_closedBallRelation_eq_rieszClosedBallCount]
  apply measure_mono
  intro z hz
  obtain ⟨w, hw⟩ := mem_iUnion.1 hz
  have hDiam : diam (cantorWordCylinder w) = cantorTriadicRadius n := by
    simpa only [cantorWordCylinder, List.length_ofFn, cantorTriadicRadius] using
      diam_cantor_cylinder (List.ofFn w)
  have hFinite : ediam (cantorWordCylinder w) ≠ ∞ := by
    simpa only [cantorWordCylinder, ediam_cantor_cylinder] using ENNReal.ofReal_ne_top
  exact (dist_le_diam_of_mem' hFinite hw.2 hw.1).trans (hDiam.trans_le hr)

private theorem cantorTriadicRadius_rpow_critical (n : ℕ) :
    ENNReal.ofReal (cantorTriadicRadius n) ^ cantorCriticalExponent = (1/2 : ℝ≥0∞)^n := by
  have hReal : (3⁻¹ : ℝ) ^ cantorCriticalExponent = 1/2 := by
    rw [Real.inv_rpow (by norm_num : 0 ≤ (3 : ℝ)), three_rpow_cantor_critical_exponent, one_div]
  have hBase : ENNReal.ofReal (3⁻¹ : ℝ) ^ cantorCriticalExponent = (1/2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_rpow_of_pos (by norm_num : 0 < (3⁻¹ : ℝ)), hReal,
      ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one]
    norm_num
  rw [cantorTriadicRadius, ENNReal.ofReal_pow (by norm_num : 0 ≤ (3⁻¹ : ℝ)),
    ← ENNReal.rpow_natCast_mul, mul_comm (n : ℝ) cantorCriticalExponent,
    ENNReal.rpow_mul, ENNReal.rpow_natCast, hBase]

/-- At every small positive radius, the actual Cantor pair count is at least half the radius to the critical exponent.

Math Workspace anchor: h-af081fba3c2e6f38
-/
theorem dyadicCantorProbability_closedBallCount_ge_half_rpow {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    ENNReal.ofReal r ^ cantorCriticalExponent / 2 ≤ rieszClosedBallCount dyadicCantorProbability r := by
  obtain ⟨n, ⟨hnlo, hnhi⟩, _⟩ := existsUnique_cantor_triadic_scale hr hr₁
  have hPow : ENNReal.ofReal r ^ cantorCriticalExponent ≤ (1/2 : ℝ≥0∞)^n := by
    rw [← cantorTriadicRadius_rpow_critical n]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hnhi.le) cantor_critical_exponent_pos.le
  calc
    _ ≤ (1/2 : ℝ≥0∞)^n / 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hPow (zero_le _)
    _ = (1/2 : ℝ≥0∞)^(n+1) := by rw [pow_succ, div_eq_mul_inv, one_div]
    _ ≤ _ := dyadicCantorProbability_closedBallCount_ge_level (n+1) hnlo

end MathLibrary.GeometricMeasureTheory
