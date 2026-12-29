import MathLibrary.GeometricMeasureTheory.FractionalPolarVariation.BVSignedTestIntegral
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # The four-point Lipschitz certificate in Exercise 34.2 -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The four-point piecewise affine test, written as extrema of affine functions
so that its Lipschitz bound holds on the entire real line. -/
def atomicFourPointTest (x : ℝ) : ℝ :=
  min (max (min 1 (1 - x)) ((x - 1) / 3)) (max (-1) ((7 - x) / 3))

private theorem lipschitzWith_one_affine {a : ℝ} (ha : |a| ≤ 1) (b : ℝ) :
    LipschitzWith 1 (fun x : ℝ => a * x + b) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
    show a * x + b - (a * y + b) = a * (x - y) by ring, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg (x - y)) ha

theorem atomic_four_point_test_lipschitz : LipschitzWith 1 atomicFourPointTest := by
  have h₀ : LipschitzWith 1 (fun x : ℝ => 1 - x) := by
    convert lipschitzWith_one_affine (a := -1) (by norm_num) 1 using 1
    ext x
    ring
  have h₁ : LipschitzWith 1 (fun x : ℝ => (x - 1) / 3) := by
    convert lipschitzWith_one_affine (a := 1 / 3) (by norm_num) (-1 / 3) using 1
    ext x
    ring
  have h₂ : LipschitzWith 1 (fun x : ℝ => (7 - x) / 3) := by
    convert lipschitzWith_one_affine (a := -1 / 3) (by norm_num) (7 / 3) using 1
    ext x
    ring
  have h₃ : LipschitzWith 1 (fun x : ℝ => max (min 1 (1 - x)) ((x - 1) / 3)) := by
    simpa only [max_self] using (h₀.const_min 1).max h₁
  simpa only [atomicFourPointTest, max_self] using h₃.min (h₂.const_max (-1))

/-- The same function literally has the prescribed interpolating affine
pieces and is constant on each of the two exterior half-lines. -/
theorem atomic_four_point_test_piecewise (x : ℝ) :
    atomicFourPointTest x =
      if x ≤ 0 then 1 else if x ≤ 1 then 1 - x else if x ≤ 4 then (x - 1) / 3
        else if x ≤ 10 then (7 - x) / 3 else -1 := by
  unfold atomicFourPointTest
  by_cases h₀ : x ≤ 0
  · rw [if_pos h₀, min_eq_left (show (1 : ℝ) ≤ 1 - x by linarith),
      max_eq_left (show (x - 1) / 3 ≤ 1 by linarith),
      max_eq_right (show (-1 : ℝ) ≤ (7 - x) / 3 by linarith),
      min_eq_left (show (1 : ℝ) ≤ (7 - x) / 3 by linarith)]
  rw [if_neg h₀, min_eq_right (show 1 - x ≤ 1 by linarith)]
  by_cases h₁ : x ≤ 1
  · rw [if_pos h₁, max_eq_left (show (x - 1) / 3 ≤ 1 - x by linarith),
      max_eq_right (show (-1 : ℝ) ≤ (7 - x) / 3 by linarith),
      min_eq_left (show 1 - x ≤ (7 - x) / 3 by linarith)]
  rw [if_neg h₁, max_eq_right (show 1 - x ≤ (x - 1) / 3 by linarith)]
  by_cases h₄ : x ≤ 4
  · rw [if_pos h₄, max_eq_right (show (-1 : ℝ) ≤ (7 - x) / 3 by linarith),
      min_eq_left (show (x - 1) / 3 ≤ (7 - x) / 3 by linarith)]
  rw [if_neg h₄]
  by_cases h₁₀ : x ≤ 10
  · rw [if_pos h₁₀, max_eq_right (show (-1 : ℝ) ≤ (7 - x) / 3 by linarith),
      min_eq_right (show (7 - x) / 3 ≤ (x - 1) / 3 by linarith)]
  rw [if_neg h₁₀, max_eq_left (show (7 - x) / 3 ≤ -1 by linarith),
    min_eq_right (show (-1 : ℝ) ≤ (x - 1) / 3 by linarith)]

theorem atomic_four_point_test_abs_le_one (x : ℝ) : |atomicFourPointTest x| ≤ 1 := by
  rw [atomic_four_point_test_piecewise, abs_le]
  split_ifs <;> constructor <;> linarith

theorem atomic_four_point_test_values :
    atomicFourPointTest 0 = 1 ∧ atomicFourPointTest 1 = 0 ∧
      atomicFourPointTest 4 = 1 ∧ atomicFourPointTest 10 = -1 := by
  simp only [atomic_four_point_test_piecewise]
  norm_num

/-- The actual signed measure with positive atoms at 0 and 4 and negative
atoms at 1 and 10. -/
def atomicFourPointSource : SignedMeasure ℝ :=
  (Measure.dirac (0 : ℝ) + Measure.dirac 4).toSignedMeasure -
    (Measure.dirac (1 : ℝ) + Measure.dirac 10).toSignedMeasure

private theorem four_atomic_parts_mutuallySingular :
    (Measure.dirac (0 : ℝ) + Measure.dirac 4) ⟂ₘ (Measure.dirac (1 : ℝ) + Measure.dirac 10) := by
  refine ⟨{1, 10}, (MeasurableSet.singleton (10 : ℝ)).insert 1, ?_, ?_⟩ <;>
    norm_num [Measure.add_apply, Measure.dirac_apply, Set.indicator]

theorem atomic_four_point_source_jordan_parts :
    atomicFourPointSource.toJordanDecomposition.posPart = Measure.dirac 0 + Measure.dirac 4 ∧
      atomicFourPointSource.toJordanDecomposition.negPart = Measure.dirac 1 + Measure.dirac 10 := by
  let j : JordanDecomposition ℝ :=
    ⟨Measure.dirac 0 + Measure.dirac 4, Measure.dirac 1 + Measure.dirac 10,
      four_atomic_parts_mutuallySingular⟩
  have hj : atomicFourPointSource.toJordanDecomposition = j :=
    SignedMeasure.toJordanDecomposition_eq (show atomicFourPointSource = j.toSignedMeasure from rfl)
  rw [hj]
  exact ⟨rfl, rfl⟩

theorem atomic_four_point_source_test_integral (φ : ℝ → ℝ) :
    bvSignedTestIntegral atomicFourPointSource φ = φ 0 + φ 4 - (φ 1 + φ 10) := by
  obtain ⟨hp, hn⟩ := atomic_four_point_source_jordan_parts
  rw [bvSignedTestIntegral, hp, hn]
  rw [integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
    integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness))]
  simp only [integral_dirac]

/-- The actual four-atom integral of the explicit admissible test. -/
theorem atomic_four_point_certificate :
    bvSignedTestIntegral atomicFourPointSource atomicFourPointTest = 3 := by
  obtain ⟨h₀, h₁, h₄, h₁₀⟩ := atomic_four_point_test_values
  rw [atomic_four_point_source_test_integral, h₀, h₁, h₄, h₁₀]
  norm_num

end MathLibrary.GeometricMeasureTheory
