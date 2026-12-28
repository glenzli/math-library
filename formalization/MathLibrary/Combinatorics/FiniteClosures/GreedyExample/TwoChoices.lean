import MathLibrary.Combinatorics.FiniteClosures.FeasibleGrowth.AccessibleFamilies
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic

/-! # Two-step greedy selection under one precedence constraint -/

namespace MathLibrary.Combinatorics.FiniteClosures.GreedyExample

open FeasibleGrowth

/-- The third attribute is available only after the first. -/
def feasibleSets : Finset (Finset (Fin 3)) :=
  Finset.univ.filter (fun A => (2 : Fin 3) ∈ A → (0 : Fin 3) ∈ A)

theorem example_antimatroid : IsAntimatroid feasibleSets := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · have check : ∀ A ∈ feasibleSets, ∀ B ∈ feasibleSets, A ∪ B ∈ feasibleSets := by decide
    intro A B first second
    exact check A first B second
  · have check : ∀ A ∈ feasibleSets, A.Nonempty → ∃ x ∈ A, A.erase x ∈ feasibleSets := by decide
    intro A feasible nonempty
    exact check A feasible nonempty

def Available (A : Finset (Fin 3)) (x : Fin 3) : Prop :=
  x ∉ A ∧ insert x A ∈ feasibleSets

def GreedyPick (w : Fin 3 → ℝ) (A : Finset (Fin 3)) (x : Fin 3) : Prop :=
  Available A x ∧ ∀ y, Available A y → w x ≤ w y

theorem available_start : ∀ x : Fin 3, Available ∅ x ↔ x = 0 ∨ x = 1 := by
  unfold Available
  decide

theorem available_after_second_attribute : ∀ x : Fin 3, Available {1} x ↔ x = 0 := by
  unfold Available
  decide

theorem greedy_first_iff (w : Fin 3 → ℝ) (cheaper : w 1 < w 0) (x : Fin 3) :
    GreedyPick w ∅ x ↔ x = 1 := by
  constructor
  · intro h
    rcases (available_start x).mp h.1 with rfl | second
    · exact (cheaper.not_ge (h.2 1 ((available_start 1).mpr (Or.inr rfl)))).elim
    · exact second
  · rintro rfl
    refine ⟨(available_start 1).mpr (Or.inr rfl), ?_⟩
    intro y candidate
    rcases (available_start y).mp candidate with rfl | rfl
    · exact cheaper.le
    · exact le_rfl

theorem greedy_second_iff (w : Fin 3 → ℝ) (x : Fin 3) : GreedyPick w {1} x ↔ x = 0 := by
  refine ⟨fun h => (available_after_second_attribute x).mp h.1, ?_⟩
  rintro rfl
  refine ⟨(available_after_second_attribute 0).mpr rfl, ?_⟩
  intro y candidate
  have same := (available_after_second_attribute y).mp candidate
  rw [same]

theorem feasible_pairs (A : Finset (Fin 3)) : A ∈ feasibleSets ∧ A.card = 2 ↔
    A = {0, 1} ∨ A = {0, 2} := by
  have check : ∀ B ∈ (Finset.univ : Finset (Fin 3)).powerset,
      B ∈ feasibleSets ∧ B.card = 2 ↔ B = {0, 1} ∨ B = {0, 2} := by decide
  exact check A (Finset.mem_powerset.mpr (Finset.subset_univ A))

def totalCost (w : Fin 3 → ℝ) (A : Finset (Fin 3)) : ℝ := A.sum w

private theorem cost_pair (w : Fin 3 → ℝ) {x y : Fin 3} (different : x ≠ y) :
    totalCost w {x, y} = w x + w y := Finset.sum_pair different

theorem greedy_cost (w : Fin 3 → ℝ) (cheaper : w 1 < w 0) {x y : Fin 3}
    (first : GreedyPick w ∅ x) (second : GreedyPick w {x} y) : totalCost w {y, x} = w 0 + w 1 := by
  have start := (greedy_first_iff w cheaper x).mp first
  subst x
  have finish := (greedy_second_iff w y).mp second
  subst y
  exact cost_pair w (by decide)

/-- The two genuinely feasible pairs give a best achievable cost. -/
theorem optimal_two_cost (w : Fin 3 → ℝ) :
    IsLeast {z : ℝ | ∃ A ∈ feasibleSets, A.card = 2 ∧ totalCost w A = z} (w 0 + min (w 1) (w 2)) := by
  refine ⟨?_, ?_⟩
  · rcases le_total (w 1) (w 2) with ordered | ordered
    · exact ⟨{0, 1}, by decide, by decide, by rw [cost_pair w (by decide), min_eq_left ordered]⟩
    · exact ⟨{0, 2}, by decide, by decide, by rw [cost_pair w (by decide), min_eq_right ordered]⟩
  · rintro z ⟨A, present, count, rfl⟩
    rcases (feasible_pairs A).mp ⟨present, count⟩ with rfl | rfl
    · rw [cost_pair w (by decide)]
      exact add_le_add (le_refl (w 0)) (min_le_left (w 1) (w 2))
    · rw [cost_pair w (by decide)]
      exact add_le_add (le_refl (w 0)) (min_le_right (w 1) (w 2))

theorem greedy_strict_failure (w : Fin 3 → ℝ) :
    w 0 + min (w 1) (w 2) < w 0 + w 1 ↔ w 2 < w 1 := by
  rw [add_lt_add_iff_left]
  simp

theorem greedy_cost_eq_optimal_iff (w : Fin 3 → ℝ) :
    w 0 + min (w 1) (w 2) = w 0 + w 1 ↔ w 1 ≤ w 2 := by
  constructor
  · intro same
    by_contra exceeds
    exact (ne_of_lt ((greedy_strict_failure w).mpr (lt_of_not_ge exceeds))) same
  · intro boundary
    rw [min_eq_left boundary]

end MathLibrary.Combinatorics.FiniteClosures.GreedyExample
