import MathLibrary.GeometricMeasureTheory.AtomicFlatFourPoint.AtomicFlatFourPointPairing

/-! # The actual partial-pairing problem for the greedy counterexample -/

noncomputable section

open Set
open scoped BigOperators

namespace MathLibrary.GeometricMeasureTheory

def atomicGreedyPositive : Fin 2 → ℝ := ![0, 3 / 5]
def atomicGreedyNegative : Fin 2 → ℝ := ![2 / 5, 9 / 10]

/-- The unpaired mass and actual Euclidean transport cost at scale one. -/
def atomicGreedyPairingCost (z : Fin 2 → Fin 2 → ℝ) : ℝ :=
  4 - 2 * (∑ i, ∑ j, z i j) +
    ∑ i, ∑ j, dist (atomicGreedyPositive i) (atomicGreedyNegative j) * z i j

theorem atomic_greedy_distances :
    dist (atomicGreedyPositive 0) (atomicGreedyNegative 0) = 2 / 5 ∧
      dist (atomicGreedyPositive 0) (atomicGreedyNegative 1) = 9 / 10 ∧
      dist (atomicGreedyPositive 1) (atomicGreedyNegative 0) = 1 / 5 ∧
      dist (atomicGreedyPositive 1) (atomicGreedyNegative 1) = 3 / 10 := by
  norm_num [atomicGreedyPositive, atomicGreedyNegative, Real.dist_eq]

/-- The unique closest pair is the positive point 3/5 and the negative point 2/5. -/
theorem atomic_greedy_nearest_pair (i j : Fin 2) :
    1 / 5 ≤ dist (atomicGreedyPositive i) (atomicGreedyNegative j) ∧
      (dist (atomicGreedyPositive i) (atomicGreedyNegative j) = 1 / 5 ↔ i = 1 ∧ j = 0) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [atomicGreedyPositive, atomicGreedyNegative, Real.dist_eq]

theorem atomic_greedy_pairing_cost_eq (z : Fin 2 → Fin 2 → ℝ) :
    atomicGreedyPairingCost z =
      4 - (8 / 5) * z 0 0 - (11 / 10) * z 0 1 - (9 / 5) * z 1 0 - (17 / 10) * z 1 1 := by
  obtain ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩ := atomic_greedy_distances
  simp only [atomicGreedyPairingCost, Fin.sum_univ_two, h₀₀, h₀₁, h₁₀, h₁₁]
  ring

/-- The straight-order matching. -/
def atomicGreedyOptimalPairing (i j : Fin 2) : ℝ := if i = j then 1 else 0

/-- The matching formed by exhausting the closest pair before matching the remainder. -/
def atomicGreedyClosestFirstPairing (i j : Fin 2) : ℝ := if i = j then 0 else 1

theorem atomic_greedy_optimal_pairing_feasible :
    AtomicFourPointPairingFeasible atomicGreedyOptimalPairing := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [atomicGreedyOptimalPairing]
  · fin_cases i <;> norm_num [atomicGreedyOptimalPairing, Fin.sum_univ_two]
  · fin_cases j <;> norm_num [atomicGreedyOptimalPairing, Fin.sum_univ_two]

theorem atomic_greedy_closest_first_pairing_feasible :
    AtomicFourPointPairingFeasible atomicGreedyClosestFirstPairing := by
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [atomicGreedyClosestFirstPairing]
  · fin_cases i <;> norm_num [atomicGreedyClosestFirstPairing, Fin.sum_univ_two]
  · fin_cases j <;> norm_num [atomicGreedyClosestFirstPairing, Fin.sum_univ_two]

private theorem relevant_greedy_capacities {z : Fin 2 → Fin 2 → ℝ}
    (hz : AtomicFourPointPairingFeasible z) :
    z 1 0 + z 1 1 ≤ 1 ∧ z 0 0 + z 1 0 ≤ 1 ∧ z 0 1 + z 1 1 ≤ 1 := by
  simpa only [Fin.sum_univ_two] using
    And.intro (hz.2.1 1) (And.intro (hz.2.2 0) (hz.2.2 1))

/-- The capacity constraints force the other edge when the nearest pair
has been used in full and the remaining match is completed. -/
theorem atomic_greedy_closest_first_forced {z : Fin 2 → Fin 2 → ℝ}
    (hz : AtomicFourPointPairingFeasible z) (hNear : z 1 0 = 1) (hComplete : ∑ j, z 0 j = 1) :
    z = atomicGreedyClosestFirstPairing := by
  obtain ⟨hrow, hcol, _⟩ := relevant_greedy_capacities hz
  rw [Fin.sum_univ_two] at hComplete
  have h₀₀ : z 0 0 = 0 := by linarith [hz.1 0 0]
  have h₁₁ : z 1 1 = 0 := by linarith [hz.1 1 1]
  have h₀₁ : z 0 1 = 1 := by linarith
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [atomicGreedyClosestFirstPairing, h₀₀, h₀₁, hNear, h₁₁]

theorem atomic_greedy_optimal_pairing_cost : atomicGreedyPairingCost atomicGreedyOptimalPairing = 7 / 10 := by
  rw [atomic_greedy_pairing_cost_eq]
  norm_num [atomicGreedyOptimalPairing]

theorem atomic_greedy_closest_first_pairing_cost :
    atomicGreedyPairingCost atomicGreedyClosestFirstPairing = 11 / 10 := by
  rw [atomic_greedy_pairing_cost_eq]
  norm_num [atomicGreedyClosestFirstPairing]

theorem atomic_greedy_pairing_cost_lower {z : Fin 2 → Fin 2 → ℝ}
    (hz : AtomicFourPointPairingFeasible z) : 7 / 10 ≤ atomicGreedyPairingCost z := by
  obtain ⟨hrow, hcol₀, hcol₁⟩ := relevant_greedy_capacities hz
  rw [atomic_greedy_pairing_cost_eq]
  linarith [hz.1 0 1, hz.1 1 0]

theorem atomic_greedy_pairing_cost_eq_minimum_iff {z : Fin 2 → Fin 2 → ℝ}
    (hz : AtomicFourPointPairingFeasible z) :
    atomicGreedyPairingCost z = 7 / 10 ↔ z = atomicGreedyOptimalPairing := by
  constructor
  · intro hcost
    rw [atomic_greedy_pairing_cost_eq] at hcost
    obtain ⟨hrow, hcol₀, hcol₁⟩ := relevant_greedy_capacities hz
    have hNon₀₁ := hz.1 0 1
    have hNon₁₀ := hz.1 1 0
    have h₀₀ : z 0 0 = 1 := by linarith
    have h₀₁ : z 0 1 = 0 := by linarith
    have h₁₀ : z 1 0 = 0 := by linarith
    have h₁₁ : z 1 1 = 1 := by linarith
    funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [atomicGreedyOptimalPairing, h₀₀, h₀₁, h₁₀, h₁₁]
  · rintro rfl
    exact atomic_greedy_optimal_pairing_cost

theorem atomic_greedy_pairing_minimum :
    IsLeast (atomicGreedyPairingCost '' {z | AtomicFourPointPairingFeasible z}) (7 / 10) := by
  refine ⟨⟨atomicGreedyOptimalPairing, atomic_greedy_optimal_pairing_feasible,
    atomic_greedy_optimal_pairing_cost⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact atomic_greedy_pairing_cost_lower hz

/-- Math Workspace anchor: h-ca1be67fb146d20c
-/
theorem atomic_greedy_closest_first_suboptimal :
    atomicGreedyPairingCost atomicGreedyOptimalPairing < atomicGreedyPairingCost atomicGreedyClosestFirstPairing := by
  rw [atomic_greedy_optimal_pairing_cost, atomic_greedy_closest_first_pairing_cost]
  norm_num

end MathLibrary.GeometricMeasureTheory
