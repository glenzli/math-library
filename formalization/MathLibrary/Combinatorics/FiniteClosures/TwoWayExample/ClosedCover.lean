import MathLibrary.Combinatorics.FiniteClosures.DeletionProcesses.TerminalGenerators
import Mathlib.Order.Cover

/-! # A three-attribute closure with a cover of difference two -/

namespace MathLibrary.Combinatorics.FiniteClosures.TwoWayExample

open DeletionProcesses ExtremeGenerators

/-- The closed sets are exactly the four sets in the worked solution. -/
theorem twoWay_closed_iff (A : Finset (Fin 3)) : twoWayClosure.IsClosed A ↔
    A = ∅ ∨ A = {2} ∨ A = {0, 1} ∨ A = Finset.univ := by
  rw [twoWayClosure.isClosed_iff]
  change twoWayClosure A = A ↔ A = ∅ ∨ A = {2} ∨ A = {0, 1} ∨ A = Finset.univ
  have check : ∀ B ∈ (Finset.univ : Finset (Fin 3)).powerset,
      twoWayClosure B = B ↔ B = ∅ ∨ B = {2} ∨ B = {0, 1} ∨ B = Finset.univ := by decide
  exact check A (Finset.mem_powerset.mpr (Finset.subset_univ A))

/-- There is a genuine cover in the closed-set order with two new points. -/
theorem twoWay_two_point_cover : ∃ C D : twoWayClosure.Closeds,
    C.1 = ∅ ∧ D.1 = {0, 1} ∧ C ⋖ D ∧ (D.1 \ C.1).card = 2 := by
  let C : twoWayClosure.Closeds := ⟨∅, (twoWay_closed_iff _).mpr (Or.inl rfl)⟩
  let D : twoWayClosure.Closeds := ⟨{0, 1}, (twoWay_closed_iff _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  refine ⟨C, D, rfl, rfl, ?_, by decide⟩
  apply covBy_iff_lt_and_eq_or_eq.mpr
  refine ⟨?_, ?_⟩
  · change (∅ : Finset (Fin 3)) ⊂ {0, 1}
    decide
  · intro E _ upper
    change E.1 ⊆ ({0, 1} : Finset (Fin 3)) at upper
    rcases (twoWay_closed_iff E.1).mp E.2 with empty | independent | pair | all
    · exact Or.inl (Subtype.ext empty)
    · exact ((by decide : ¬ ({2} : Finset (Fin 3)) ⊆ {0, 1}) (independent ▸ upper)).elim
    · exact Or.inr (Subtype.ext pair)
    · exact ((by decide : ¬ (Finset.univ : Finset (Fin 3)) ⊆ {0, 1}) (all ▸ upper)).elim

/-- From the empty closed background, the first two attributes generate one another. -/
theorem twoWay_empty_background_witness : twoWayClosure.IsClosed ∅ ∧
    (0 : Fin 3) ∉ (∅ : Finset (Fin 3)) ∧ (1 : Fin 3) ∉ (∅ : Finset (Fin 3)) ∧
    (0 : Fin 3) ≠ 1 ∧ 0 ∈ twoWayClosure {1} ∧ 1 ∈ twoWayClosure {0} := by
  exact ⟨(twoWay_closed_iff _).mpr (Or.inl rfl), by decide⟩

theorem twoWay_not_antiExchange : ¬ AntiExchange twoWayClosure := by
  intro exchange
  obtain ⟨closed, outA, outB, distinct, fromB, fromA⟩ := twoWay_empty_background_witness
  exact exchange ∅ closed 0 1 distinct outA outB fromB fromA

end MathLibrary.Combinatorics.FiniteClosures.TwoWayExample
