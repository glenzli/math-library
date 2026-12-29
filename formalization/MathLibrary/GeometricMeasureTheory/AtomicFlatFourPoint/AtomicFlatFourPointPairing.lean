import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The four-entry partial-pairing problem in Exercise 34.2 -/

noncomputable section

open Set
open scoped BigOperators

namespace MathLibrary.GeometricMeasureTheory

def atomicFourPointPositive : Fin 2 → ℝ := ![0, 4]
def atomicFourPointNegative : Fin 2 → ℝ := ![1, 10]

/-- All entries are nonnegative and both row and column capacities are one. -/
def AtomicFourPointPairingFeasible (z : Fin 2 → Fin 2 → ℝ) : Prop :=
  (∀ i j, 0 ≤ z i j) ∧ (∀ i, ∑ j, z i j ≤ 1) ∧ (∀ j, ∑ i, z i j ≤ 1)

/-- Unmatched mass plus the actual transport distance costs at scale one. -/
def atomicFourPointPairingCost (z : Fin 2 → Fin 2 → ℝ) : ℝ :=
  4 - 2 * (∑ i, ∑ j, z i j) +
    ∑ i, ∑ j, dist (atomicFourPointPositive i) (atomicFourPointNegative j) * z i j

theorem atomic_four_point_distances :
    dist (atomicFourPointPositive 0) (atomicFourPointNegative 0) = 1 ∧
      dist (atomicFourPointPositive 0) (atomicFourPointNegative 1) = 10 ∧
      dist (atomicFourPointPositive 1) (atomicFourPointNegative 0) = 3 ∧
      dist (atomicFourPointPositive 1) (atomicFourPointNegative 1) = 6 := by
  norm_num [atomicFourPointPositive, atomicFourPointNegative, Real.dist_eq]

theorem atomic_four_point_pairing_cost_eq (z : Fin 2 → Fin 2 → ℝ) :
    atomicFourPointPairingCost z = 4 - z 0 0 + 8 * z 0 1 + z 1 0 + 4 * z 1 1 := by
  obtain ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩ := atomic_four_point_distances
  simp only [atomicFourPointPairingCost, Fin.sum_univ_two, h₀₀, h₀₁, h₁₀, h₁₁]
  ring

/-- Pair the full unit at positive atom 0 with negative atom 1. -/
def atomicFourPointOptimalPairing (i j : Fin 2) : ℝ :=
  if i = 0 ∧ j = 0 then 1 else 0

theorem atomic_four_point_optimal_pairing_feasible :
    AtomicFourPointPairingFeasible atomicFourPointOptimalPairing := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [atomicFourPointOptimalPairing]
  · fin_cases i <;> norm_num [atomicFourPointOptimalPairing, Fin.sum_univ_two]
  · fin_cases j <;> norm_num [atomicFourPointOptimalPairing, Fin.sum_univ_two]

private theorem atomic_four_point_first_entry_le_one {z : Fin 2 → Fin 2 → ℝ}
    (hz : AtomicFourPointPairingFeasible z) : z 0 0 ≤ 1 := by
  have hrow := hz.2.1 0
  rw [Fin.sum_univ_two] at hrow
  exact (le_add_of_nonneg_right (hz.1 0 1)).trans hrow

theorem atomic_four_point_pairing_cost_lower {z : Fin 2 → Fin 2 → ℝ}
    (hz : AtomicFourPointPairingFeasible z) : 3 ≤ atomicFourPointPairingCost z := by
  rw [atomic_four_point_pairing_cost_eq]
  linarith [atomic_four_point_first_entry_le_one hz, hz.1 0 1, hz.1 1 0, hz.1 1 1]

/-- Equality at the minimum uniquely determines the actual transport table. -/
theorem atomic_four_point_pairing_cost_eq_three_iff {z : Fin 2 → Fin 2 → ℝ}
    (hz : AtomicFourPointPairingFeasible z) :
    atomicFourPointPairingCost z = 3 ↔ z = atomicFourPointOptimalPairing := by
  constructor
  · intro hEq
    rw [atomic_four_point_pairing_cost_eq] at hEq
    have hcap := atomic_four_point_first_entry_le_one hz
    have hn₀₁ := hz.1 0 1
    have hn₁₀ := hz.1 1 0
    have hn₁₁ := hz.1 1 1
    have h₀₀ : z 0 0 = 1 := by linarith
    have h₀₁ : z 0 1 = 0 := by linarith
    have h₁₀ : z 1 0 = 0 := by linarith
    have h₁₁ : z 1 1 = 0 := by linarith
    funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [atomicFourPointOptimalPairing, h₀₀, h₀₁, h₁₀, h₁₁]
  · rintro rfl
    rw [atomic_four_point_pairing_cost_eq]
    norm_num [atomicFourPointOptimalPairing]

theorem atomic_four_point_pairing_minimum :
    IsLeast (atomicFourPointPairingCost '' {z | AtomicFourPointPairingFeasible z}) 3 := by
  refine ⟨⟨atomicFourPointOptimalPairing, atomic_four_point_optimal_pairing_feasible, ?_⟩, ?_⟩
  · exact (atomic_four_point_pairing_cost_eq_three_iff atomic_four_point_optimal_pairing_feasible).2 rfl
  · rintro _ ⟨z, hz, rfl⟩
    exact atomic_four_point_pairing_cost_lower hz

end MathLibrary.GeometricMeasureTheory
