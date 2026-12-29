import MathLibrary.GeometricMeasureTheory.AtomicFlatFourPoint.AtomicFlatFourPointDecomposition
import MathLibrary.GeometricMeasureTheory.AtomicFlatFourPoint.AtomicFlatFourPointPairing
import MathLibrary.GeometricMeasureTheory.AtomicFlatFourPoint.FourPointSmoothFlatTest

/-! # The four-point flat norm and its exact test certificate -/

open Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The upper bound uses the segment from 1 to 0. The smooth-test lower
bound applies to every admissible compact normal real-line filling.

Math Workspace anchor: h-154cfd946396a85d
-/
theorem atomic_four_point_flat_norm_eq_three :
    realScaledFlatNorm 1 (realSignedMeasureCurrent atomicFourPointSource) = 3 := by
  refine le_antisymm atomic_four_point_flat_norm_le_three ?_
  have hThree : ENNReal.ofReal (3 : ℝ) = (3 : ℝ≥0∞) := by norm_num
  rw [← hThree]
  apply ofReal_le_real_scaled_flat_norm_of_approximating_tests (by norm_num : (0 : ℝ) < 1)
  intro ε hε
  obtain ⟨f, hSmooth, hCompact, hUnit, hSlope, hNear⟩ :=
    exists_smooth_real_flat_test_for_zero_four_one_ten hε
  let φ : RealLineCurrentTest := ⟨f, hSmooth, hCompact, subset_univ _⟩
  refine ⟨φ, hUnit, hSlope, ?_⟩
  rw [real_signed_measure_current_apply, atomic_four_point_source_test_integral]
  change 3 - ε ≤ f 0 + f 4 - (f 1 + f 10)
  linarith

/-- The explicit bounded Lipschitz function attains the same value. Its
pairing is the actual signed integral of the four atomic masses.

Math Workspace anchor: h-36c253450c08fbb4
-/
theorem atomic_four_point_test_attains_flat_norm :
    ENNReal.ofReal (bvSignedTestIntegral atomicFourPointSource atomicFourPointTest) =
      realScaledFlatNorm 1 (realSignedMeasureCurrent atomicFourPointSource) := by
  rw [atomic_four_point_certificate, atomic_four_point_flat_norm_eq_three]
  norm_num

end MathLibrary.GeometricMeasureTheory
