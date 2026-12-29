import MathLibrary.GeometricMeasureTheory.ObliqueSquareSections.ObliqueSquarePushforward
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set
open scoped ENNReal Gradient

namespace MathLibrary.GeometricMeasureTheory

private abbrev SquarePlane := EuclideanSpace ℝ (Fin 2)

private theorem integrable_obliqueSquareDensity : Integrable obliqueSquareDensity := by
  apply continuous_obliqueSquareDensity.integrable_of_hasCompactSupport
  change IsCompact (closure (Function.support obliqueSquareDensity))
  apply (isCompact_Icc (a := (0 : ℝ)) (b := 3)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra h
  exact ht (obliqueSquareDensity_off_range h)

private theorem integral_density_first : (∫ t in (0 : ℝ)..1, obliqueSquareDensity t) = 1 / 4 := by
  have hDeriv (t : ℝ) : HasDerivAt (fun u : ℝ => u^2 / 4) (t / 2) t := by
    convert ((hasDerivAt_id t).pow 2).div_const 4 using 1
    simp only [id_eq]
    ring
  calc
    _ = ∫ t in (0 : ℝ)..1, t / 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact obliqueSquareDensity_on_first (by simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht)
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDeriv t)
        ((by fun_prop : Continuous (fun t : ℝ => t / 2)).intervalIntegrable _ _)]
      norm_num

private theorem integral_density_middle : (∫ t in (1 : ℝ)..2, obliqueSquareDensity t) = 1 / 2 := by
  calc
    _ = ∫ _ in (1 : ℝ)..2, (1 : ℝ) / 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact obliqueSquareDensity_on_middle (by simpa only [uIcc_of_le (show (1 : ℝ) ≤ 2 by norm_num)] using ht)
    _ = _ := by norm_num [intervalIntegral.integral_const, smul_eq_mul]

private theorem integral_density_last : (∫ t in (2 : ℝ)..3, obliqueSquareDensity t) = 1 / 4 := by
  have hDeriv (t : ℝ) : HasDerivAt (fun u : ℝ => 3 * u / 2 - u^2 / 4) ((3 - t) / 2) t := by
    convert (((hasDerivAt_id t).const_mul 3).div_const 2).sub (((hasDerivAt_id t).pow 2).div_const 4) using 1
    simp only [id_eq]
    ring
  calc
    _ = ∫ t in (2 : ℝ)..3, (3 - t) / 2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact obliqueSquareDensity_on_last (by simpa only [uIcc_of_le (show (2 : ℝ) ≤ 3 by norm_num)] using ht)
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDeriv t)
        ((by fun_prop : Continuous (fun t : ℝ => (3 - t) / 2)).intervalIntegrable _ _)]
      norm_num

private theorem obliqueSquarePushforward_apply_interval {a b : ℝ} (hab : a ≤ b) :
    obliqueSquarePushforward (Icc a b) = ENNReal.ofReal (∫ t in a..b, obliqueSquareDensity t) := by
  rw [obliqueSquarePushforward_eq_withDensity, withDensity_apply _ measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal integrable_obliqueSquareDensity.integrableOn
      (ae_of_all _ obliqueSquareDensity_nonneg),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

/-- Exact Borel masses of the three closed height intervals, whose shared endpoints have no mass.

Math Workspace anchor: h-45c3cad2e3a35f07
-/
theorem obliqueSquarePushforward_pieceMasses :
    obliqueSquarePushforward (Icc 0 1) = ENNReal.ofReal (1 / 4) ∧
    obliqueSquarePushforward (Icc 1 2) = ENNReal.ofReal (1 / 2) ∧
    obliqueSquarePushforward (Icc 2 3) = ENNReal.ofReal (1 / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [obliqueSquarePushforward_apply_interval (by norm_num), integral_density_first]
  · rw [obliqueSquarePushforward_apply_interval (by norm_num), integral_density_middle]
  · rw [obliqueSquarePushforward_apply_interval (by norm_num), integral_density_last]

/-- The density's ordinary integral agrees with the area of the actual Euclidean square.

Math Workspace anchor: h-45c3cad2e3a35f07
-/
theorem integral_obliqueSquareDensity : (∫ t : ℝ, obliqueSquareDensity t) = 1 := by
  have h := obliqueSquarePushforward_univ
  rw [obliqueSquarePushforward_eq_withDensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_obliqueSquareDensity
      (ae_of_all _ obliqueSquareDensity_nonneg)] at h
  have hReal := congrArg ENNReal.toReal h
  rwa [ENNReal.toReal_ofReal (integral_nonneg obliqueSquareDensity_nonneg), ENNReal.toReal_one] at hReal

/-- The ordinary area identity from section length divided by gradient norm.

Math Workspace anchor: h-45c3cad2e3a35f07
-/
theorem integral_obliqueSquareLength_div_gradient (p : SquarePlane) :
    (∫ t, (normalizedHausdorffMeasure 1 (obliqueSquareSection t)).toReal / ‖∇ obliqueSquareHeight p‖) =
      ((volume : Measure SquarePlane) (euclideanUnitCube 2)).toReal := by
  simp_rw [obliqueSquareSection_length_div_grad]
  rw [integral_obliqueSquareDensity, euclideanUnitCube_volume, ENNReal.toReal_one]

/-- The integral of intrinsic section length and the gradient-weighted volume both equal `√5`.

Math Workspace anchor: h-d97a8b14b41d4b7a
-/
theorem obliqueSquare_weighted_integrals :
    (∫ t, (normalizedHausdorffMeasure 1 (obliqueSquareSection t)).toReal) = Real.sqrt 5 ∧
    (∫ p in euclideanUnitCube 2, ‖∇ obliqueSquareHeight p‖) = Real.sqrt 5 := by
  constructor
  · simp_rw [obliqueSquareSection_length,
      ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg 5) (obliqueSquareDensity_nonneg _))]
    rw [integral_const_mul, integral_obliqueSquareDensity, mul_one]
  · simp_rw [norm_gradient_obliqueSquareHeight]
    rw [integral_const, measureReal_def, Measure.restrict_apply_univ, euclideanUnitCube_volume,
      ENNReal.toReal_one, one_smul]

end MathLibrary.GeometricMeasureTheory
