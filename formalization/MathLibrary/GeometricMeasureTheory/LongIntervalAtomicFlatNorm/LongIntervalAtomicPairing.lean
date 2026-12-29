import MathLibrary.GeometricMeasureTheory.AtomicFlatFourPoint.AtomicFlatFourPointPairing

/-! # The true partial pairing and the clipped ordered distances in Exercise 35.3 -/

noncomputable section

open Set
open scoped BigOperators

namespace MathLibrary.GeometricMeasureTheory

def longIntervalAtomicPositive : Fin 2 → ℝ := ![0, 9]
def longIntervalAtomicNegative : Fin 2 → ℝ := ![19 / 2, 20]

/-- The original four distances in positive and negative position order. -/
theorem long_interval_atomic_distances :
    dist (longIntervalAtomicPositive 0) (longIntervalAtomicNegative 0) = 19 / 2 ∧
      dist (longIntervalAtomicPositive 0) (longIntervalAtomicNegative 1) = 20 ∧
      dist (longIntervalAtomicPositive 1) (longIntervalAtomicNegative 0) = 1 / 2 ∧
      dist (longIntervalAtomicPositive 1) (longIntervalAtomicNegative 1) = 11 := by
  norm_num [longIntervalAtomicPositive, longIntervalAtomicNegative, Real.dist_eq]

theorem long_interval_unique_short_pair (i j : Fin 2) :
    dist (longIntervalAtomicPositive i) (longIntervalAtomicNegative j) < 2 ↔ i = 1 ∧ j = 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [longIntervalAtomicPositive, longIntervalAtomicNegative, Real.dist_eq]

/-- Unmatched unit charges plus the true distance cost of the transported entries. -/
def longIntervalPairingCost (z : Fin 2 → Fin 2 → ℝ) : ℝ :=
  4 - 2 * (∑ i, ∑ j, z i j) +
    ∑ i, ∑ j, dist (longIntervalAtomicPositive i) (longIntervalAtomicNegative j) * z i j

theorem long_interval_pairing_cost_eq (z : Fin 2 → Fin 2 → ℝ) :
    longIntervalPairingCost z =
      4 + (15 / 2) * z 0 0 + 18 * z 0 1 - (3 / 2) * z 1 0 + 9 * z 1 1 := by
  obtain ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩ := long_interval_atomic_distances
  simp only [longIntervalPairingCost, Fin.sum_univ_two, h₀₀, h₀₁, h₁₀, h₁₁]
  ring

/-- The sole used pair matches positive atom 9 with negative atom 19/2. -/
def longIntervalOptimalPairing (i j : Fin 2) : ℝ := if i = 1 ∧ j = 0 then 1 else 0

theorem long_interval_optimal_pairing_feasible :
    AtomicFourPointPairingFeasible longIntervalOptimalPairing := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [longIntervalOptimalPairing]
  · fin_cases i <;> norm_num [longIntervalOptimalPairing, Fin.sum_univ_two]
  · fin_cases j <;> norm_num [longIntervalOptimalPairing, Fin.sum_univ_two]

private theorem long_interval_short_pair_capacity {z : Fin 2 → Fin 2 → ℝ}
    (hz : AtomicFourPointPairingFeasible z) : z 1 0 ≤ 1 := by
  have hrow := hz.2.1 1
  rw [Fin.sum_univ_two] at hrow
  exact (le_add_of_nonneg_right (hz.1 1 1)).trans hrow

theorem long_interval_optimal_pairing_cost :
    longIntervalPairingCost longIntervalOptimalPairing = 5 / 2 := by
  rw [long_interval_pairing_cost_eq]
  norm_num [longIntervalOptimalPairing]

theorem long_interval_pairing_cost_lower {z : Fin 2 → Fin 2 → ℝ}
    (hz : AtomicFourPointPairingFeasible z) : 5 / 2 ≤ longIntervalPairingCost z := by
  rw [long_interval_pairing_cost_eq]
  linarith [long_interval_short_pair_capacity hz, hz.1 0 0, hz.1 0 1, hz.1 1 1]

theorem long_interval_pairing_cost_eq_minimum_iff {z : Fin 2 → Fin 2 → ℝ}
    (hz : AtomicFourPointPairingFeasible z) :
    longIntervalPairingCost z = 5 / 2 ↔ z = longIntervalOptimalPairing := by
  constructor
  · intro hCost
    rw [long_interval_pairing_cost_eq] at hCost
    have hCap := long_interval_short_pair_capacity hz
    have hn₀₀ := hz.1 0 0
    have hn₀₁ := hz.1 0 1
    have hn₁₁ := hz.1 1 1
    have h₀₀ : z 0 0 = 0 := by linarith
    have h₀₁ : z 0 1 = 0 := by linarith
    have h₁₀ : z 1 0 = 1 := by linarith
    have h₁₁ : z 1 1 = 0 := by linarith
    funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [longIntervalOptimalPairing, h₀₀, h₀₁, h₁₀, h₁₁]
  · rintro rfl
    exact long_interval_optimal_pairing_cost

theorem long_interval_pairing_minimum :
    IsLeast (longIntervalPairingCost '' {z | AtomicFourPointPairingFeasible z}) (5 / 2) := by
  refine ⟨⟨longIntervalOptimalPairing, long_interval_optimal_pairing_feasible,
    long_interval_optimal_pairing_cost⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact long_interval_pairing_cost_lower hz

/-- The sum of the true distances for the two position-ordered pairs. -/
theorem long_interval_sorted_distance_sum :
    (∑ i, dist (longIntervalAtomicPositive i) (longIntervalAtomicNegative i)) = 41 / 2 := by
  obtain ⟨h₀, _, _, h₁⟩ := long_interval_atomic_distances
  rw [Fin.sum_univ_two, h₀, h₁]
  norm_num

/-- Applying scalar clipping separately to the two position-ordered distances. -/
def longIntervalSortedClippedCost : ℝ :=
  ∑ i, min 2 (dist (longIntervalAtomicPositive i) (longIntervalAtomicNegative i))

theorem long_interval_sorted_clipped_cost : longIntervalSortedClippedCost = 4 := by
  obtain ⟨h₀, _, _, h₁⟩ := long_interval_atomic_distances
  rw [longIntervalSortedClippedCost, Fin.sum_univ_two, h₀, h₁,
    min_eq_left (by norm_num : (2 : ℝ) ≤ 19 / 2), min_eq_left (by norm_num : (2 : ℝ) ≤ 11)]
  norm_num

theorem long_interval_sorted_clipped_cost_strict :
    longIntervalPairingCost longIntervalOptimalPairing < longIntervalSortedClippedCost := by
  rw [long_interval_optimal_pairing_cost, long_interval_sorted_clipped_cost]
  norm_num

end MathLibrary.GeometricMeasureTheory
