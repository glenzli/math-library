import MathLibrary.Combinatorics.DifferenceSets.Development
import MathLibrary.Combinatorics.DifferenceSets.WorkedExamples.Cyclic
import Mathlib.Tactic.FinCases

/-!
# A difference-set table and development boundary examples

The table uses the original three-point block over the residues modulo 7.
The development statements include singleton blocks and a periodic block
over the residues modulo 6.
-/

namespace MathLibrary.Combinatorics.DifferenceSets.DevelopmentBoundary

open WorkedExamples (block7)
open scoped Pointwise

/-- All ordered triples of distinct entries and their difference in Example 1.1. -/
theorem block7_ordered_difference_table :
    (((block7 ×ˢ block7).filter fun p => p.1 ≠ p.2).image fun p => (p.1, p.2, p.1 - p.2)) =
      {(0, 1, 6), (0, 3, 4), (1, 0, 1), (1, 3, 5), (3, 0, 3), (3, 1, 2)} := by
  decide

section Translates

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The development of the empty set consists of one block. -/
theorem empty_development [Fintype G] :
    development (∅ : Finset G) = {∅} := by
  simpa only [development, Finset.vadd_finset_empty] using
    Finset.image_const (Finset.univ_nonempty : (Finset.univ : Finset G).Nonempty) (∅ : Finset G)

/-- The development of the whole group also consists of one block. -/
theorem full_development [Fintype G] :
    development (Finset.univ : Finset G) = {Finset.univ} := by
  simpa only [development, Finset.vadd_finset_univ] using
    Finset.image_const (Finset.univ_nonempty : (Finset.univ : Finset G).Nonempty) (Finset.univ : Finset G)

/-- Distinct shifts of a single point give distinct blocks. -/
theorem singleton_shifts_injective {D : Finset G} (hD : D.card = 1) :
    Function.Injective (fun s : G => s +ᵥ D) := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hD
  intro s t heq
  simp only [Finset.vadd_finset_singleton, Finset.singleton_inj, vadd_eq_add] at heq
  exact add_right_cancel heq

/-- The development of a singleton gives every singleton of the group. -/
theorem singleton_development_mem_iff [Fintype G] {D : Finset G} (hD : D.card = 1)
    (B : Finset G) : B ∈ development D ↔ B.card = 1 := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hD
  constructor
  · intro hB
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hB
    rw [Finset.vadd_finset_singleton, Finset.card_singleton]
  · intro hB
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hB
    apply Finset.mem_image.mpr
    refine ⟨b - a, Finset.mem_univ _, ?_⟩
    rw [Finset.vadd_finset_singleton, vadd_eq_add, sub_add_cancel]

end Translates

/-- The periodic block on the even residues modulo 6. -/
def even6 : Finset (ZMod 6) := {0, 2, 4}

theorem even6_nonzero_period : (2 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) +ᵥ even6 = even6 := by
  decide

/-- Even differences occur three times and odd differences do not occur. -/
theorem even6_difference_count (t : ZMod 6) :
    differenceCount even6 t = if Even t.val then 3 else 0 := by
  fin_cases t <;> decide

end MathLibrary.Combinatorics.DifferenceSets.DevelopmentBoundary
