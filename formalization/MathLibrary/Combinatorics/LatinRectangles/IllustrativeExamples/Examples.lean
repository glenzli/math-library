import MathLibrary.Combinatorics.LatinRectangles.BoundaryExamples.Completion
import MathLibrary.Combinatorics.LatinRectangles.PrescribedEntry.Completion

namespace MathLibrary.Combinatorics.LatinRectangles.IllustrativeExamples

open BoundaryExamples

/-- Choosing 2 in the first column forces the fourth, third, and second entries
in that order. -/
theorem cyclic_third_row_of_first_entry (f : Fin 4 → Fin 4) (hf : Function.Injective f)
    (hfree : ∀ j, IsCandidate cyclic_two_row_rectangle j (f j)) (hfirst : f 0 = 2) :
    f = ![2, 3, 0, 1] := by
  obtain ⟨_, h₁, h₂, h₃⟩ := cyclic_two_row_rectangle_candidates
  have hfourth : f 3 = 1 := ((h₃ _).mp (hfree 3)).resolve_right
    (fun h ↦ (by decide : (3 : Fin 4) ≠ 0) (hf (h.trans hfirst.symm)))
  have hthird : f 2 = 0 := ((h₂ _).mp (hfree 2)).resolve_right
    (fun h ↦ (by decide : (2 : Fin 4) ≠ 3) (hf (h.trans hfourth.symm)))
  have hsecond : f 1 = 3 := ((h₁ _).mp (hfree 1)).resolve_left
    (fun h ↦ (by decide : (1 : Fin 4) ≠ 2) (hf (h.trans hthird.symm)))
  funext j
  fin_cases j <;> assumption

/-- The displayed full square, with the original row and column labels. -/
def cyclic_four_completion (p : Fin 4 × Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3], ![1, 2, 3, 0], ![2, 3, 0, 1], ![3, 0, 1, 2]] p.1 p.2

/-- The displayed square is Latin and extends the two prescribed rows. After
the third row, the remaining candidate in every column is the fourth-row entry. -/
theorem cyclic_four_completion_data :
    LatinSquares.IsLatinSquare cyclic_four_completion ∧
      (∀ (i : Fin 2) j, cyclic_four_completion (i.castLE (by decide), j) =
        cyclic_two_row_rectangle i j) ∧
      (∀ j, cyclic_four_completion (2, j) = ![2, 3, 0, 1] j) ∧
      (∀ j, cyclic_four_completion (3, j) = ![3, 0, 1, 2] j) ∧
      (∀ j s, IsCandidate (Fin.snoc cyclic_two_row_rectangle ![2, 3, 0, 1]) j s ↔
        s = ![3, 0, 1, 2] j) := by
  refine ⟨?_, by decide, by decide, by decide, ?_⟩
  · unfold LatinSquares.IsLatinSquare Function.Bijective Function.Injective Function.Surjective
    decide
  · unfold IsCandidate
    decide

/-- The order-two partial square has 0 at the top left and 1 at the bottom right. -/
def diagonal_partial_square : PartialSquare 2 := fun p ↦
  ![![some 0, none], ![none, some 1]] p.1 p.2

/-- Both filled rows and columns satisfy the local no-repeat condition. -/
theorem diagonal_partial_square_locally_latin : IsLocallyLatin diagonal_partial_square := by
  unfold IsLocallyLatin
  decide

/-- The first row forces 1 in the top-right cell and the last column forces 0
there. Hence the locally valid diagonal cannot be extended. -/
theorem diagonal_partial_square_cannot_complete :
    ¬ ∃ L : Fin 2 × Fin 2 → Fin 2,
      LatinSquares.IsLatinSquare L ∧ ExtendsPartialSquare diagonal_partial_square L := by
  rintro ⟨L, hL, h⟩
  have h₀₀ : L (0, 0) = 0 := h (0, 0) 0 (by decide)
  have h₁₁ : L (1, 1) = 1 := h (1, 1) 1 (by decide)
  have hcases : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hrow : L (0, 1) = 1 := (hcases _).resolve_left
    (fun he ↦ (by decide : (1 : Fin 2) ≠ 0) ((hL.1 0).1 (he.trans h₀₀.symm)))
  have hcolumn : L (0, 1) = 0 := (hcases _).resolve_right
    (fun he ↦ (by decide : (0 : Fin 2) ≠ 1) ((hL.2 1).1 (he.trans h₁₁.symm)))
  exact (by decide : (1 : Fin 2) ≠ 0) (hrow.symm.trans hcolumn)

end MathLibrary.Combinatorics.LatinRectangles.IllustrativeExamples
