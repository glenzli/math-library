import MathLibrary.Topology.SimplicialPrism.WordPrism
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The cyclic matching on the boundary of a triangle
-/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.Topology.DiscreteMorse

open SimplicialPrism
open scoped Matrix

private def nextVertex : Fin 3 → Fin 3 := ![1, 2, 0]

private def vertexCoefficient (v : Fin 3) : Chains (Fin 3) →+ ℤ :=
  FreeAbelianGroup.lift fun word => if word = [v] then 1 else 0

/-- The matched block reads the coefficients of the ordinary boundaries of the three
cyclically oriented edges, with edge j directed from j to the next vertex.

Math Workspace anchor: h-412d7ad13c93a997 -/
def cyclicTriangleBlock : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => vertexCoefficient i (boundary (word [j, nextVertex j]))

private theorem vertexCoefficient_word (v : Fin 3) (s : List (Fin 3)) :
    vertexCoefficient v (word s) = if s = [v] then 1 else 0 :=
  FreeAbelianGroup.lift_apply_of _ _

/-- The cyclically oriented triangle has the stated integral incidence matrix.

Math Workspace anchor: h-412d7ad13c93a997 -/
theorem cyclicTriangleBlock_eq :
    cyclicTriangleBlock = !![-1, 0, 1; 1, -1, 0; 0, 1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [cyclicTriangleBlock, nextVertex, boundaryOn,
    vertexCoefficient_word, Fin.ext_iff]

/-- Each separate proposed pair has a unit incidence coefficient.

Math Workspace anchor: h-412d7ad13c93a997 -/
theorem cyclicTriangleBlock_diagonal (i : Fin 3) : cyclicTriangleBlock i i = -1 := by
  rw [cyclicTriangleBlock_eq]
  fin_cases i <;> rfl

/-- The diagonal coefficients of the paired block are units over the integers.

Math Workspace anchor: h-412d7ad13c93a997 -/
theorem cyclicTriangleBlock_diagonal_unit (i : Fin 3) : IsUnit (cyclicTriangleBlock i i) := by
  rw [cyclicTriangleBlock_diagonal]
  exact isUnit_one.neg

/-- The sum of all three oriented edges is sent to zero.

Math Workspace anchor: h-412d7ad13c93a997 -/
theorem cyclicTriangleBlock_annihilates_one :
    cyclicTriangleBlock *ᵥ (fun _ : Fin 3 => (1 : ℤ)) = 0 := by
  rw [cyclicTriangleBlock_eq]
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The cyclic matching's incidence block cannot have an inverse over the integers.

Math Workspace anchor: h-412d7ad13c93a997 -/
theorem cyclicTriangleBlock_no_left_inverse :
    ¬ ∃ L : Matrix (Fin 3) (Fin 3) ℤ, L * cyclicTriangleBlock = 1 := by
  rintro ⟨L, inverse⟩
  let ones : Fin 3 → ℤ := fun _ => 1
  have collapsed : ones = 0 := by
    calc
      ones = (L * cyclicTriangleBlock) *ᵥ ones := by rw [inverse, Matrix.one_mulVec]
      _ = L *ᵥ (cyclicTriangleBlock *ᵥ ones) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [cyclicTriangleBlock_annihilates_one, Matrix.mulVec_zero]
  exact one_ne_zero (congrFun collapsed 0)

/-- The arrows reverse the proposed vertex-edge pairs and retain the other incidences.

Math Workspace anchor: h-412d7ad13c93a997 -/
def cyclicTriangleReversedArrow : Sum (Fin 3) (Fin 3) → Sum (Fin 3) (Fin 3) → Prop
  | .inl i, .inr j => i = j ∧ cyclicTriangleBlock i j ≠ 0
  | .inr j, .inl i => i ≠ j ∧ cyclicTriangleBlock i j ≠ 0
  | _, _ => False

private theorem reversed_matched_arrow (i : Fin 3) :
    cyclicTriangleReversedArrow (.inl i) (.inr i) := by
  refine ⟨rfl, ?_⟩
  rw [cyclicTriangleBlock_diagonal]
  decide

private theorem downward_other_arrow (i : Fin 3) :
    cyclicTriangleReversedArrow (.inr i) (.inl (nextVertex i)) := by
  change nextVertex i ≠ i ∧ cyclicTriangleBlock (nextVertex i) i ≠ 0
  rw [cyclicTriangleBlock_eq]
  fin_cases i <;> decide

/-- The matching graph contains the genuine alternating cycle through all three edges.

Math Workspace anchor: h-412d7ad13c93a997 -/
theorem cyclicTriangle_alternating_cycle :
    Relation.TransGen cyclicTriangleReversedArrow (.inl 0) (.inl 0) := by
  have first := Relation.TransGen.single (reversed_matched_arrow 0)
  have second := first.tail (downward_other_arrow 0)
  have third := second.tail (reversed_matched_arrow 1)
  have fourth := third.tail (downward_other_arrow 1)
  have fifth := fourth.tail (reversed_matched_arrow 2)
  exact fifth.tail (downward_other_arrow 2)

/-- The failure of the acyclicity hypothesis comes from this explicit closed nonempty path.

Math Workspace anchor: h-412d7ad13c93a997 -/
theorem cyclicTriangle_not_acyclic :
    ¬ ∀ cell, ¬ Relation.TransGen cyclicTriangleReversedArrow cell cell :=
  fun acyclic => acyclic (.inl 0) cyclicTriangle_alternating_cycle

/-- Neither strict triangular direction is possible under a common order of the three pairs.

Math Workspace anchor: h-412d7ad13c93a997 -/
theorem cyclicTriangle_no_triangular_order :
    (¬ ∃ rank : Fin 3 → ℕ, ∀ i j, i ≠ j → cyclicTriangleBlock i j ≠ 0 → rank j < rank i) ∧
    (¬ ∃ rank : Fin 3 → ℕ, ∀ i j, i ≠ j → cyclicTriangleBlock i j ≠ 0 → rank i < rank j) := by
  have e01 : (1 : Fin 3) ≠ 0 ∧ cyclicTriangleBlock 1 0 ≠ 0 := downward_other_arrow 0
  have e12 : (2 : Fin 3) ≠ 1 ∧ cyclicTriangleBlock 2 1 ≠ 0 := downward_other_arrow 1
  have e20 : (0 : Fin 3) ≠ 2 ∧ cyclicTriangleBlock 0 2 ≠ 0 := downward_other_arrow 2
  constructor
  · rintro ⟨rank, increasing⟩
    exact (lt_irrefl (rank 0)) ((increasing 1 0 e01.1 e01.2).trans
      ((increasing 2 1 e12.1 e12.2).trans (increasing 0 2 e20.1 e20.2)))
  · rintro ⟨rank, decreasing⟩
    exact (lt_irrefl (rank 0)) ((decreasing 0 2 e20.1 e20.2).trans
      ((decreasing 2 1 e12.1 e12.2).trans (decreasing 1 0 e01.1 e01.2)))

end MathLibrary.Topology.DiscreteMorse
