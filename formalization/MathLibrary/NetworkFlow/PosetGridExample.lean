import MathLibrary.Combinatorics.ChainDecompositions.CompositeExamples.WidthsAndHeights

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.PosetChains.GridExample

open MathLibrary.Combinatorics.ChainDecompositions
open CompositeExamples

abbrev Grid := Fin 2 × Fin 3

/-- The maximal antichain in the solution to Exercise 12.1. -/
def answerAntichain : Finset Grid := {(1, 1), (0, 2)}

/-- The longest chain in the solution to Exercise 12.1. -/
def answerChain : Finset Grid := {(0, 0), (0, 1), (0, 2), (1, 2)}

/-- The two rows are the fibers of the first coordinate. -/
noncomputable def rows : Dilworth.ChainPartition (whole Grid) 2 :=
  firstCoordinatePartition (m := 2) (n := 3) (by decide)

theorem rows_label (p : whole Grid) : rows.label p = p.val.1 := rfl

/-- Partition the grid into the four fibers of the coordinate sum. -/
noncomputable def rankLayers : Mirsky.AntichainPartition Grid 4 :=
  gridRankPartition (m := 2) (n := 3) (by decide) (by decide)

theorem rank_layers_exact (i : Fin 4) (p : Grid) :
    p ∈ rankLayers.block i ↔ p.1.val + p.2.val = i.val := by
  change rankLayers.label p = i ↔ p.1.val + p.2.val = i.val
  exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩

/-- Exercise 12.1, the actual displayed antichain and chain have cardinalities two and four.

Math Workspace anchor: h-138b6377b0607314 -/
theorem answer_witnesses : IsAntichain (· ≤ ·) (answerAntichain : Set Grid) ∧ answerAntichain.card = 2 ∧
    IsChain (· ≤ ·) (answerChain : Set Grid) ∧ answerChain.card = 4 := by
  refine ⟨?_, by decide, ?_, by decide⟩
  · change ∀ x : Grid, x ∈ answerAntichain → ∀ y : Grid, y ∈ answerAntichain → x ≠ y → ¬ x ≤ y
    decide
  · change ∀ x : Grid, x ∈ answerChain → ∀ y : Grid, y ∈ answerChain → x ≠ y → x ≤ y ∨ y ≤ x
    decide

/-- Exercise 12.1, grid width, height, and optimal chain and antichain partition counts.

Math Workspace anchor: h-e4c77b5fb325734b -/
theorem answer_optimal_counts : finiteWidth Grid = 2 ∧ Mirsky.height Grid = 4 ∧
    IsLeast {k : ℕ | Nonempty (Dilworth.ChainPartition (whole Grid) k)} 2 ∧
    IsLeast {k : ℕ | Nonempty (Mirsky.AntichainPartition Grid k)} 4 := by
  exact ⟨grid_width (m := 2) (n := 3) (by decide) (by decide),
    grid_height (m := 2) (n := 3) (by decide) (by decide),
    grid_optimal_counts (m := 2) (n := 3) (by decide) (by decide)⟩

end MathLibrary.NetworkFlow.PosetChains.GridExample
