import MathLibrary.Combinatorics.ChainDecompositions.Exercises.SmallPartitions
import MathLibrary.Combinatorics.ChainDecompositions.MatchingWitnesses.AntichainFromCover

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.PosetChains

open MathLibrary.Combinatorics.ChainDecompositions

universe u

/-- Proposition 12.1, maximum matching on all strict comparisons determines the least chain count.

Math Workspace anchor: h-bf36108bb016745e -/
theorem least_chain_count_from_matching (P : Type u) [PartialOrder P] [Fintype P] :
    ∃ ν : ℕ, IsGreatest {m : ℕ | ∃ M : StrictMatching P, M.edges.card = m} ν ∧
      IsLeast {c : ℕ | Nonempty (IndexedChainPartition P (Fin c))} (Fintype.card P - ν) :=
  least_chain_count_of_maximum_matching P

/-- Theorem 12.2, the vertices surviving a minimum cover form a maximum antichain attaining
the least chain count from the same matching and cover.

Math Workspace anchor: h-a36dfea9637aefa5 -/
theorem matching_cover_gives_dilworth (P : Type u) [PartialOrder P] [Fintype P] :
    ∃ M : BipartiteMatching (fun x y : P => x < y), ∃ C : BipartiteCover (fun x y : P => x < y),
      M.edges.card = C.size ∧
      (∀ N : BipartiteMatching (fun x y : P => x < y), N.edges.card ≤ M.edges.card) ∧
      (∀ D : BipartiteCover (fun x y : P => x < y), C.size ≤ D.size) ∧
      IsGreatest {k : ℕ | ∃ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = k}
        (MatchingWitnesses.uncovered C).card ∧
      IsLeast {k : ℕ | Nonempty (IndexedChainPartition P (Fin k))} (MatchingWitnesses.uncovered C).card := by
  obtain ⟨M, C, same, maximal, minimal, _, widest, fewest, _⟩ :=
    MatchingWitnesses.konig_chain_antichain_witnesses (P := P)
  exact ⟨M, C, same, maximal, minimal, widest, fewest⟩

/-- Proposition 12.3, the longest-ending-chain layers give the least antichain count.

Math Workspace anchor: h-fef6e2552f228cb2 -/
theorem least_antichain_count_from_height (P : Type u) [PartialOrder P] [Finite P] :
    IsLeast {k : ℕ | Nonempty (Mirsky.AntichainPartition P k)} (Mirsky.height P) :=
  Mirsky.mirsky

namespace FivePointExercise

open Exercises.FivePoints
open Point

/-! The established five-point order calls the middle point `u` and the top points `c`, `d`.
In Exercise 12.3 these are named `c`, `d`, `e`, respectively. -/

/-- The strict-comparison witness adds the edge from the second bottom point to the second top point. -/
def allComparisonsWitness : StrictMatching Point where
  edges := {(a, u), (u, c), (b, d)}
  strict := by decide
  unique_target := by decide
  unique_source := by decide

/-- The actual two-chain partition in the solution, written in the established five-point model. -/
def answerPartition : IndexedChainPartition Point (Fin 2) where
  part := fun x => match x with
    | a | u | c => 0
    | b | d => 1
  onto := by decide
  comparable := by decide

/-- The answer's two blocks are exactly the three-point path and the two-point path. -/
theorem answer_partition_blocks :
    {x | answerPartition.part x = 0} = ({a, u, c} : Set Point) ∧
    {x | answerPartition.part x = 1} = ({b, d} : Set Point) := by
  constructor <;> ext x <;> cases x <;> decide

/-- Every edge in the answer's strict matching is a consecutive link of the two displayed chains.

Math Workspace anchor: h-1bac675c5310c41a -/
theorem answer_partition_matching : answerPartition.toMatching.edges = allComparisonsWitness.edges := by
  ext e
  obtain ⟨x, y⟩ := e
  change answerPartition.toMatching.Step x y ↔ (x, y) ∈ allComparisonsWitness.edges
  rw [answerPartition.toMatching_step_iff]
  exact (by decide : ∀ x y : Point, (x < y ∧ answerPartition.part x = answerPartition.part y ∧
    ∀ z : Point, answerPartition.part z = answerPartition.part x → ¬ (x < z ∧ z < y)) ↔
      (x, y) ∈ allComparisonsWitness.edges) x y

/-- Exercise 12.3, the answer's comparison matching and chain partition realize the true optima.

Math Workspace anchor: h-82500d1b42e00048 -/
theorem exercise_optima :
    IsGreatest {k : ℕ | ∃ M : StrictMatching Point, UsesCovers M ∧ M.edges.card = k} 2 ∧
    IsGreatest {k : ℕ | ∃ M : StrictMatching Point, M.edges.card = k} 3 ∧
    allComparisonsWitness.edges.card = 3 ∧
    IsLeast {k : ℕ | Nonempty (IndexedChainPartition Point (Fin k))} 2 ∧
    Fintype.card Point - 2 = 3 :=
  ⟨cover_matching_maximum, strict_matching_maximum, by decide, minimum_chain_count, count_from_covers⟩

end FivePointExercise

end MathLibrary.NetworkFlow.PosetChains
