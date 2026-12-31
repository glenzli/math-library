import MathLibrary.NetworkFlow.PfaffianVertexReversal
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open SimpleGraph

namespace MathLibrary.NetworkFlow.OrientedPfaffian.LeafedSquare

abbrev Vertex := Fin 6

private def isEdge (i j : Vertex) : Prop :=
  (i.val < 4 ∧ j.val < 4 ∧ ((i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val)) ∨
    (i = 4 ∧ j.val < 4) ∨ (j = 4 ∧ i.val < 4) ∨ (i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 0)

private instance (i j : Vertex) : Decidable (isEdge i j) := by unfold isEdge; infer_instance

/-- The corners are numbered clockwise from the leaf's neighbor. Vertex 4 is the center and
vertex 5 is the leaf attached at corner 0. -/
def graph : SimpleGraph Vertex where
  Adj := isEdge
  symm := fun i j => (by decide : ∀ u v, isEdge u v → isEdge v u) i j
  loopless := ⟨by decide⟩

private instance (i j : Vertex) : Decidable (graph.Adj i j) := inferInstanceAs (Decidable (isEdge i j))

/-- The original four-cycle, clockwise. -/
def corner (i : Fin 4) : Vertex := i.castLE (by decide)

/-- Each bounded face has its two successive corners and then the center. -/
def triangle (i : Fin 4) : Fin 3 → Vertex := ![corner i, corner (finRotate 4 i), 4]

theorem outer_is_walk : ∀ i : Fin 4, graph.Adj (corner i) (corner (finRotate 4 i)) := by decide

theorem triangles_are_walks :
    ∀ (i : Fin 4) (j : Fin 3), graph.Adj (triangle i j) (triangle i (finRotate 3 j)) := by decide

private def bit (b : Bool) : ℕ := if b then 1 else 0

private theorem complementary_bits (b : Bool) : bit (!b) + bit b = 1 := by cases b <;> decide

private theorem rotate_triangle (orientation : Vertex → Vertex → Bool) (i : Fin 4) :
    boundaryAgreement (triangle i) orientation =
      bit (orientation (corner i) (corner (finRotate 4 i))) +
        bit (orientation (corner (finRotate 4 i)) 4) + bit (orientation 4 (corner i)) := by
  change (∑ j : Fin 3, bit (orientation (triangle i j) (triangle i (finRotate 3 j)))) = _
  have h₀ : finRotate 3 0 = 1 := by decide
  have h₁ : finRotate 3 1 = 2 := by decide
  have h₂ : finRotate 3 2 = 0 := by decide
  rw [Fin.sum_univ_three, h₀, h₁, h₂]
  simp [triangle]

/-- If all four bounded faces have odd agreement counts, the outer square has an even count.

Math Workspace anchor: h-f12c22916b7531c8 -/
theorem outer_agreement_even (orientation : Vertex → Vertex → Bool)
    (hOrientation : ∀ {i j : Vertex}, graph.Adj i j → orientation j i = !(orientation i j))
    (hFaces : ∀ i : Fin 4, boundaryAgreement (triangle i) orientation % 2 = 1) :
    boundaryAgreement corner orientation % 2 = 0 := by
  let outer (i : Fin 4) := bit (orientation (corner i) (corner (finRotate 4 i)))
  let outgoing (i : Fin 4) := bit (orientation 4 (corner i))
  let incoming (i : Fin 4) := bit (orientation (corner i) 4)
  have hSpokes : ∀ i : Fin 4, graph.Adj 4 (corner i) := by decide
  have hBalance (i : Fin 4) : incoming i + outgoing i = 1 := by
    change bit (orientation (corner i) 4) + bit (orientation 4 (corner i)) = 1
    rw [hOrientation (hSpokes i)]
    exact complementary_bits _
  have hInternal : (∑ i, incoming i) + (∑ i, outgoing i) = 4 := by
    rw [← Finset.sum_add_distrib]
    simp [hBalance]
  have hFaceSum : (∑ i : Fin 4, boundaryAgreement (triangle i) orientation) =
      boundaryAgreement corner orientation + 4 := by
    simp only [rotate_triangle, Finset.sum_add_distrib]
    change (∑ i, outer i) + (∑ i, incoming (finRotate 4 i)) + (∑ i, outgoing i) = (∑ i, outer i) + 4
    rw [Equiv.sum_comp (finRotate 4) incoming, add_assoc, hInternal]
  have hEven : (∑ i : Fin 4, boundaryAgreement (triangle i) orientation) % 2 = 0 := by
    rw [Fin.sum_univ_four]
    have h₀ := hFaces 0
    have h₁ := hFaces 1
    have h₂ := hFaces 2
    have h₃ := hFaces 3
    omega
  rw [hFaceSum] at hEven
  omega

private theorem center_neighbors : ∀ v : Vertex, graph.Adj 4 v → v.val < 4 := by decide

/-- A perfect matching cannot match every corner to another corner, since the center has
no neighbor outside those four vertices. -/
theorem not_all_corners_matched_inside {M : graph.Subgraph} (hM : M.IsPerfectMatching) :
    ¬ (∀ i : Vertex, i.val < 4 → ∃ j : Vertex, j.val < 4 ∧ M.Adj i j) := by
  intro h
  obtain ⟨i, hi, _⟩ := hM.1 (hM.2 4)
  obtain ⟨j, hj, hij⟩ := h i (center_neighbors i (M.adj_sub hi))
  have hEq : j = 4 := hM.1.eq_of_adj_left hij (M.symm hi)
  rw [hEq] at hj
  exact (Nat.lt_irrefl 4) hj

/-- Neither of the alternating pairs of edges of the original square can be part of a perfect matching. -/
theorem square_not_alternating {M : graph.Subgraph} (hM : M.IsPerfectMatching) :
    ¬ ((M.Adj 0 1 ∧ M.Adj 2 3) ∨ (M.Adj 1 2 ∧ M.Adj 3 0)) := by
  rintro (⟨h01, h23⟩ | ⟨h12, h30⟩)
  · apply not_all_corners_matched_inside hM
    intro i hi
    fin_cases i
    · exact ⟨1, by decide, h01⟩
    · exact ⟨0, by decide, M.symm h01⟩
    · exact ⟨3, by decide, h23⟩
    · exact ⟨2, by decide, M.symm h23⟩
    all_goals contradiction
  · apply not_all_corners_matched_inside hM
    intro i hi
    fin_cases i
    · exact ⟨3, by decide, M.symm h30⟩
    · exact ⟨2, by decide, h12⟩
    · exact ⟨1, by decide, M.symm h12⟩
    · exact ⟨0, by decide, h30⟩
    all_goals contradiction

private def mate : Vertex → Vertex := ![5, 4, 3, 2, 1, 0]

private theorem mate_is_edge : ∀ v, graph.Adj v (mate v) := by decide

private theorem mate_involutive : ∀ v, mate (mate v) = v := by decide

/-- Match the leaf to corner 0, the center to corner 1, and the two remaining corners. -/
def witness : graph.Subgraph where
  Adj i j := mate i = j
  verts := Set.univ
  adj_sub := by rintro i j rfl; exact mate_is_edge i
  edge_vert := fun _ => Set.mem_univ _
  symm := by rintro i j rfl; exact mate_involutive i

theorem witness_perfect : witness.IsPerfectMatching := by
  refine ⟨?_, ?_⟩
  · intro v _
    exact ⟨mate v, rfl, fun w h => (show mate v = w from h).symm⟩
  · intro v
    change v ∈ (Set.univ : Set Vertex)
    exact Set.mem_univ v

end MathLibrary.NetworkFlow.OrientedPfaffian.LeafedSquare
