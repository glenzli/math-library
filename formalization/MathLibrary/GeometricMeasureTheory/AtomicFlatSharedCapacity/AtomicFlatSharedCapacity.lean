import MathLibrary.GeometricMeasureTheory.FractionalPolarVariation.BVSignedTestIntegral
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # A single positive unit shared by two possible pairings -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The original signed source with its positive atom at zero. -/
def atomicSharedCapacitySource : SignedMeasure ℝ :=
  (Measure.dirac (0 : ℝ)).toSignedMeasure -
    (Measure.dirac (2 / 5 : ℝ) + Measure.dirac (3 / 5)).toSignedMeasure

private theorem shared_capacity_parts_mutuallySingular :
    Measure.dirac (0 : ℝ) ⟂ₘ (Measure.dirac (2 / 5 : ℝ) + Measure.dirac (3 / 5)) := by
  refine ⟨{2 / 5, 3 / 5}, (MeasurableSet.singleton (3 / 5 : ℝ)).insert (2 / 5), ?_, ?_⟩ <;>
    norm_num [Measure.add_apply, Measure.dirac_apply, Set.indicator]

theorem atomic_shared_capacity_source_jordan_parts :
    atomicSharedCapacitySource.toJordanDecomposition.posPart = Measure.dirac 0 ∧
      atomicSharedCapacitySource.toJordanDecomposition.negPart = Measure.dirac (2 / 5) + Measure.dirac (3 / 5) := by
  let j : JordanDecomposition ℝ :=
    ⟨Measure.dirac 0, Measure.dirac (2 / 5) + Measure.dirac (3 / 5), shared_capacity_parts_mutuallySingular⟩
  have hj : atomicSharedCapacitySource.toJordanDecomposition = j :=
    SignedMeasure.toJordanDecomposition_eq (show atomicSharedCapacitySource = j.toSignedMeasure from rfl)
  rw [hj]
  exact ⟨rfl, rfl⟩

theorem atomic_shared_capacity_source_test_integral (φ : ℝ → ℝ) :
    bvSignedTestIntegral atomicSharedCapacitySource φ = φ 0 - φ (2 / 5) - φ (3 / 5) := by
  obtain ⟨hp, hn⟩ := atomic_shared_capacity_source_jordan_parts
  rw [bvSignedTestIntegral, hp, hn,
    integral_add_measure (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness))]
  simp only [integral_dirac, sub_sub]

def atomicSharedCapacityNegative : Fin 2 → ℝ := ![2 / 5, 3 / 5]

/-- Both amounts are nonnegative and share the same row capacity of one. -/
def AtomicSharedCapacityFeasible (z : Fin 2 → ℝ) : Prop :=
  (∀ j, 0 ≤ z j) ∧ ∑ j, z j ≤ 1

theorem atomic_shared_capacity_column_bound {z : Fin 2 → ℝ} (hz : AtomicSharedCapacityFeasible z)
    (j : Fin 2) : z j ≤ 1 :=
  (Finset.single_le_sum (fun k _ => hz.1 k) (Finset.mem_univ j)).trans hz.2

/-- The savings are the two unmatched unit charges minus the actual distance. -/
def atomicSharedCapacitySaving (j : Fin 2) : ℝ := 2 - dist (0 : ℝ) (atomicSharedCapacityNegative j)

def atomicSharedCapacityTotalSaving (z : Fin 2 → ℝ) : ℝ := ∑ j, atomicSharedCapacitySaving j * z j

/-- Unmatched mass plus actual travel cost with scale one. -/
def atomicSharedCapacityPairingCost (z : Fin 2 → ℝ) : ℝ :=
  3 - 2 * (∑ j, z j) + ∑ j, dist (0 : ℝ) (atomicSharedCapacityNegative j) * z j

theorem atomic_shared_capacity_distances :
    dist (0 : ℝ) (atomicSharedCapacityNegative 0) = 2 / 5 ∧
      dist (0 : ℝ) (atomicSharedCapacityNegative 1) = 3 / 5 := by
  norm_num [atomicSharedCapacityNegative, Real.dist_eq]

theorem atomic_shared_capacity_savings :
    atomicSharedCapacitySaving 0 = 8 / 5 ∧ atomicSharedCapacitySaving 1 = 7 / 5 ∧
      0 < atomicSharedCapacitySaving 1 ∧ atomicSharedCapacitySaving 1 < atomicSharedCapacitySaving 0 := by
  obtain ⟨h₀, h₁⟩ := atomic_shared_capacity_distances
  simp only [atomicSharedCapacitySaving, h₀, h₁]
  norm_num

theorem atomic_shared_capacity_total_saving_eq (z : Fin 2 → ℝ) :
    atomicSharedCapacityTotalSaving z = (8 / 5) * z 0 + (7 / 5) * z 1 := by
  obtain ⟨h₀, h₁, _, _⟩ := atomic_shared_capacity_savings
  simp only [atomicSharedCapacityTotalSaving, Fin.sum_univ_two, h₀, h₁]

theorem atomic_shared_capacity_cost_eq (z : Fin 2 → ℝ) :
    atomicSharedCapacityPairingCost z = 3 - atomicSharedCapacityTotalSaving z := by
  simp only [atomicSharedCapacityPairingCost, atomicSharedCapacityTotalSaving,
    atomicSharedCapacitySaving, Fin.sum_univ_two]
  ring

theorem atomic_shared_capacity_total_saving_le {z : Fin 2 → ℝ} (hz : AtomicSharedCapacityFeasible z) :
    atomicSharedCapacityTotalSaving z ≤ 8 / 5 := by
  have h := hz.2
  rw [Fin.sum_univ_two] at h
  rw [atomic_shared_capacity_total_saving_eq]
  linarith [hz.1 1]

/-- Holding the shared row expenditure fixed while moving the second amount
to the nearer edge lowers the real pairing cost by one fifth per unit moved. -/
theorem atomic_shared_capacity_shift_to_closer {z : Fin 2 → ℝ} (hz : AtomicSharedCapacityFeasible z) :
    AtomicSharedCapacityFeasible ![z 0 + z 1, 0] ∧
      atomicSharedCapacityPairingCost z - atomicSharedCapacityPairingCost ![z 0 + z 1, 0] = (1 / 5) * z 1 := by
  constructor
  · refine ⟨fun j => ?_, ?_⟩
    · fin_cases j <;> simp [add_nonneg (hz.1 0) (hz.1 1)]
    · simpa [Fin.sum_univ_two] using hz.2
  · simp [atomic_shared_capacity_cost_eq, atomic_shared_capacity_total_saving_eq]
    ring

/-- A feasible pairing reaches the minimum exactly when it uses the entire
positive unit on the first edge.

Math Workspace anchor: h-b6f6683c5c2353ff
-/
theorem atomic_shared_capacity_cost_eq_minimum_iff {z : Fin 2 → ℝ} (hz : AtomicSharedCapacityFeasible z) :
    atomicSharedCapacityPairingCost z = 7 / 5 ↔ z 0 = 1 ∧ z 1 = 0 := by
  have h := hz.2
  rw [Fin.sum_univ_two] at h
  rw [atomic_shared_capacity_cost_eq, atomic_shared_capacity_total_saving_eq]
  constructor
  · intro he
    have h₁ : z 1 = 0 := by linarith [hz.1 1]
    exact ⟨by linarith, h₁⟩
  · rintro ⟨h₀, h₁⟩
    rw [h₀, h₁]
    norm_num

theorem atomic_shared_capacity_optimal_pairing_feasible : AtomicSharedCapacityFeasible (![1, 0] : Fin 2 → ℝ) := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> norm_num
  · norm_num [Fin.sum_univ_two]

/-- Math Workspace anchor: h-dcc20bc7dfb7feb7
-/
theorem atomic_shared_capacity_pairing_minimum :
    IsLeast (atomicSharedCapacityPairingCost '' {z | AtomicSharedCapacityFeasible z}) (7 / 5) := by
  refine ⟨⟨![1, 0], atomic_shared_capacity_optimal_pairing_feasible, ?_⟩, ?_⟩
  · exact (atomic_shared_capacity_cost_eq_minimum_iff atomic_shared_capacity_optimal_pairing_feasible).2
      ⟨rfl, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [atomic_shared_capacity_cost_eq]
    linarith [atomic_shared_capacity_total_saving_le hz]

end MathLibrary.GeometricMeasureTheory
