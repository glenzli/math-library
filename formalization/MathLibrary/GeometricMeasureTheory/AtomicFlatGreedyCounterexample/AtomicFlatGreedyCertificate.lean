import MathLibrary.GeometricMeasureTheory.FractionalPolarVariation.BVSignedTestIntegral
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # The genuine global test for the greedy counterexample in Exercise 34.3 -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The prescribed affine interpolation with constant exterior extensions,
written as extrema of unit-Lipschitz affine maps. -/
def atomicGreedyTest (x : ℝ) : ℝ :=
  min (max (3 / 5) (min 1 (1 - x))) (max (3 / 10) (6 / 5 - x))

private theorem lipschitzWith_one_reflection (a : ℝ) : LipschitzWith 1 (fun x : ℝ => a - x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
    show a - x - (a - y) = y - x by ring, abs_sub_comm y x]

theorem atomic_greedy_test_lipschitz : LipschitzWith 1 atomicGreedyTest := by
  let h₁ := ((lipschitzWith_one_reflection 1).const_min 1).const_max (3 / 5)
  let h₂ := (lipschitzWith_one_reflection (6 / 5)).const_max (3 / 10)
  simpa only [atomicGreedyTest, max_self] using h₁.min h₂

/-- The explicit test has exactly the three interpolating affine pieces
and the two constant tails used in the paired solution. -/
theorem atomic_greedy_test_piecewise (x : ℝ) :
    atomicGreedyTest x =
      if x ≤ 0 then 1 else if x ≤ 2 / 5 then 1 - x else if x ≤ 3 / 5 then 3 / 5
        else if x ≤ 9 / 10 then 6 / 5 - x else 3 / 10 := by
  unfold atomicGreedyTest
  by_cases h₀ : x ≤ 0
  · rw [if_pos h₀, min_eq_left (show (1 : ℝ) ≤ 1 - x by linarith),
      max_eq_right (show (3 / 5 : ℝ) ≤ 1 by norm_num),
      max_eq_right (show (3 / 10 : ℝ) ≤ 6 / 5 - x by linarith),
      min_eq_left (show (1 : ℝ) ≤ 6 / 5 - x by linarith)]
  rw [if_neg h₀, min_eq_right (show 1 - x ≤ 1 by linarith)]
  by_cases h₂ : x ≤ 2 / 5
  · rw [if_pos h₂, max_eq_right (show (3 / 5 : ℝ) ≤ 1 - x by linarith),
      max_eq_right (show (3 / 10 : ℝ) ≤ 6 / 5 - x by linarith),
      min_eq_left (show 1 - x ≤ 6 / 5 - x by linarith)]
  rw [if_neg h₂, max_eq_left (show 1 - x ≤ 3 / 5 by linarith)]
  by_cases h₃ : x ≤ 3 / 5
  · rw [if_pos h₃, max_eq_right (show (3 / 10 : ℝ) ≤ 6 / 5 - x by linarith),
      min_eq_left (show (3 / 5 : ℝ) ≤ 6 / 5 - x by linarith)]
  rw [if_neg h₃]
  by_cases h₉ : x ≤ 9 / 10
  · rw [if_pos h₉, max_eq_right (show (3 / 10 : ℝ) ≤ 6 / 5 - x by linarith),
      min_eq_right (show 6 / 5 - x ≤ 3 / 5 by linarith)]
  rw [if_neg h₉, max_eq_left (show 6 / 5 - x ≤ 3 / 10 by linarith),
    min_eq_right (show (3 / 10 : ℝ) ≤ 3 / 5 by norm_num)]

theorem atomic_greedy_test_range (x : ℝ) : atomicGreedyTest x ∈ Icc (3 / 10 : ℝ) 1 := by
  rw [atomic_greedy_test_piecewise]
  simp only [mem_Icc]
  split_ifs <;> constructor <;> linarith

theorem atomic_greedy_test_abs_le_one (x : ℝ) : |atomicGreedyTest x| ≤ 1 := by
  have hx := atomic_greedy_test_range x
  exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩

theorem atomic_greedy_test_values :
    atomicGreedyTest 0 = 1 ∧ atomicGreedyTest (2 / 5) = 3 / 5 ∧
      atomicGreedyTest (3 / 5) = 3 / 5 ∧ atomicGreedyTest (9 / 10) = 3 / 10 := by
  simp only [atomic_greedy_test_piecewise]
  norm_num

/-- The genuine signed measure of the four unit point masses. -/
def atomicGreedySource : SignedMeasure ℝ :=
  (Measure.dirac (0 : ℝ) + Measure.dirac (3 / 5)).toSignedMeasure -
    (Measure.dirac (2 / 5 : ℝ) + Measure.dirac (9 / 10)).toSignedMeasure

private theorem greedy_atomic_parts_mutuallySingular :
    (Measure.dirac (0 : ℝ) + Measure.dirac (3 / 5)) ⟂ₘ
      (Measure.dirac (2 / 5 : ℝ) + Measure.dirac (9 / 10)) := by
  refine ⟨{2 / 5, 9 / 10}, (MeasurableSet.singleton (9 / 10 : ℝ)).insert (2 / 5), ?_, ?_⟩ <;>
    norm_num [Measure.add_apply, Measure.dirac_apply, Set.indicator]

theorem atomic_greedy_source_jordan_parts :
    atomicGreedySource.toJordanDecomposition.posPart = Measure.dirac 0 + Measure.dirac (3 / 5) ∧
      atomicGreedySource.toJordanDecomposition.negPart = Measure.dirac (2 / 5) + Measure.dirac (9 / 10) := by
  let j : JordanDecomposition ℝ :=
    ⟨Measure.dirac 0 + Measure.dirac (3 / 5), Measure.dirac (2 / 5) + Measure.dirac (9 / 10),
      greedy_atomic_parts_mutuallySingular⟩
  have hj : atomicGreedySource.toJordanDecomposition = j :=
    SignedMeasure.toJordanDecomposition_eq (show atomicGreedySource = j.toSignedMeasure from rfl)
  rw [hj]
  exact ⟨rfl, rfl⟩

theorem atomic_greedy_source_test_integral (φ : ℝ → ℝ) :
    bvSignedTestIntegral atomicGreedySource φ = φ 0 + φ (3 / 5) - (φ (2 / 5) + φ (9 / 10)) := by
  obtain ⟨hp, hn⟩ := atomic_greedy_source_jordan_parts
  rw [bvSignedTestIntegral, hp, hn]
  rw [integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness)),
    integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness))]
  simp only [integral_dirac]

/-- The actual signed-measure integral of the original exact test. -/
theorem atomic_greedy_certificate :
    bvSignedTestIntegral atomicGreedySource atomicGreedyTest = 7 / 10 := by
  obtain ⟨h₀, h₂, h₃, h₉⟩ := atomic_greedy_test_values
  rw [atomic_greedy_source_test_integral, h₀, h₂, h₃, h₉]
  norm_num

end MathLibrary.GeometricMeasureTheory
