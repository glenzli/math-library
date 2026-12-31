import MathLibrary.NetworkFlow.PfaffianVertexReversal
import MathLibrary.NetworkFlow.TutteMatrixPolynomialExamples
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open SimpleGraph Matrix

namespace MathLibrary.NetworkFlow.OrientedPfaffian.Ladder

open TutteMatrix

abbrev Vertex := Fin 6

private def horizontal (i j : Vertex) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5)

private def vertical (i j : Vertex) : Prop :=
  (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 5)

private def ascendingEdge (i j : Vertex) : Prop := horizontal i j ∨ vertical i j

private instance (i j : Vertex) : Decidable (ascendingEdge i j) := by
  unfold ascendingEdge horizontal vertical
  infer_instance

/-- Top row 0,1,2 and bottom row 3,4,5, with three rungs and four horizontal edges. -/
def graph : SimpleGraph Vertex where
  Adj i j := ascendingEdge i j ∨ ascendingEdge j i
  symm := fun _ _ => Or.symm
  loopless := ⟨by decide⟩

private instance (i j : Vertex) : Decidable (graph.Adj i j) :=
  inferInstanceAs (Decidable (ascendingEdge i j ∨ ascendingEdge j i))

/-- All four horizontal edges point to the right. The three rungs point down, up, down. -/
def orientation (i j : Vertex) : Bool :=
  decide (ascendingEdge i j ∧ ¬ (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1))

def leftFace : Fin 4 → Vertex := ![0, 1, 4, 3]

def rightFace : Fin 4 → Vertex := ![1, 2, 5, 4]

theorem orientation_and_faces :
    (∀ i j, graph.Adj i j → orientation j i = !(orientation i j)) ∧
      (∀ i : Fin 4, graph.Adj (leftFace i) (leftFace (finRotate 4 i)) ∧
        graph.Adj (rightFace i) (rightFace (finRotate 4 i))) ∧
      boundaryAgreement leftFace orientation = 1 ∧ boundaryAgreement rightFace orientation = 3 := by
  decide

private def mate : Fin 3 → Vertex → Vertex :=
  ![![3, 4, 5, 0, 1, 2], ![1, 0, 5, 4, 3, 2], ![3, 2, 1, 0, 5, 4]]

private theorem mate_adj : ∀ k v, graph.Adj v (mate k v) := by decide

private theorem mate_involutive : ∀ k v, mate k (mate k v) = v := by decide

/-- The three matchings, in the order all rungs, horizontal pair on the left, horizontal pair on the right. -/
def matching (k : Fin 3) : graph.Subgraph where
  verts := Set.univ
  Adj i j := mate k i = j
  adj_sub := by rintro i j rfl; exact mate_adj k i
  edge_vert := fun _ => Set.mem_univ _
  symm := by rintro i j rfl; exact mate_involutive k i

theorem matching_perfect (k : Fin 3) : (matching k).IsPerfectMatching := by
  refine ⟨?_, fun _ => Set.mem_univ _⟩
  intro v _
  exact ⟨mate k v, rfl, fun w h => (show mate k v = w from h).symm⟩

private theorem eq_matching_of_mates {M : graph.Subgraph} (hM : M.IsPerfectMatching) (k : Fin 3)
    (h : ∀ i, M.Adj i (mate k i)) : matching k = M := by
  apply SimpleGraph.Subgraph.ext
  · ext i
    exact iff_of_true ((matching_perfect k).2 i) (hM.2 i)
  · funext i j
    apply propext
    change mate k i = j ↔ M.Adj i j
    constructor
    · rintro rfl
      exact h i
    · exact hM.1.eq_of_adj_left (h i)

private theorem neighbors0 : ∀ j : Vertex, graph.Adj 0 j → j = 1 ∨ j = 3 := by decide
private theorem neighbors1 : ∀ j : Vertex, graph.Adj 1 j → j = 0 ∨ j = 2 ∨ j = 4 := by decide
private theorem neighbors2 : ∀ j : Vertex, graph.Adj 2 j → j = 1 ∨ j = 5 := by decide
private theorem neighbors3 : ∀ j : Vertex, graph.Adj 3 j → j = 0 ∨ j = 4 := by decide
private theorem neighbors4 : ∀ j : Vertex, graph.Adj 4 j → j = 1 ∨ j = 3 ∨ j = 5 := by decide

private theorem matching_covered (M : graph.Subgraph) (hM : M.IsPerfectMatching) :
    ∃ k : Fin 3, matching k = M := by
  obtain ⟨p, hp, _⟩ := hM.1 (hM.2 0)
  rcases neighbors0 p (M.adj_sub hp) with rfl | rfl
  · have h25 : M.Adj 2 5 := by
      obtain ⟨q, hq, _⟩ := hM.1 (hM.2 2)
      rcases neighbors2 q (M.adj_sub hq) with rfl | rfl
      · exact (by decide : (2 : Vertex) ≠ 0) (hM.1.eq_of_adj_left (M.symm hq) (M.symm hp)) |>.elim
      · exact hq
    have h34 : M.Adj 3 4 := by
      obtain ⟨q, hq, _⟩ := hM.1 (hM.2 3)
      rcases neighbors3 q (M.adj_sub hq) with rfl | rfl
      · exact (by decide : (3 : Vertex) ≠ 1) (hM.1.eq_of_adj_left (M.symm hq) hp) |>.elim
      · exact hq
    refine ⟨1, eq_matching_of_mates hM 1 ?_⟩
    intro i
    fin_cases i
    exacts [hp, M.symm hp, h25, h34, M.symm h34, M.symm h25]
  · obtain ⟨q, hq, _⟩ := hM.1 (hM.2 1)
    rcases neighbors1 q (M.adj_sub hq) with rfl | rfl | rfl
    · exact (by decide : (1 : Vertex) ≠ 3) (hM.1.eq_of_adj_left (M.symm hq) hp) |>.elim
    · have h45 : M.Adj 4 5 := by
        obtain ⟨r, hr, _⟩ := hM.1 (hM.2 4)
        rcases neighbors4 r (M.adj_sub hr) with rfl | rfl | rfl
        · exact (by decide : (4 : Vertex) ≠ 2) (hM.1.eq_of_adj_left (M.symm hr) hq) |>.elim
        · exact (by decide : (4 : Vertex) ≠ 0) (hM.1.eq_of_adj_left (M.symm hr) (M.symm hp)) |>.elim
        · exact hr
      refine ⟨2, eq_matching_of_mates hM 2 ?_⟩
      intro i
      fin_cases i
      exacts [hp, hq, M.symm hq, M.symm hp, h45, M.symm h45]
    · have h25 : M.Adj 2 5 := by
        obtain ⟨r, hr, _⟩ := hM.1 (hM.2 2)
        rcases neighbors2 r (M.adj_sub hr) with rfl | rfl
        · exact (by decide : (2 : Vertex) ≠ 4) (hM.1.eq_of_adj_left (M.symm hr) hq) |>.elim
        · exact hr
      refine ⟨0, eq_matching_of_mates hM 0 ?_⟩
      intro i
      fin_cases i
      exacts [hp, hq, h25, M.symm hp, M.symm hq, M.symm h25]

private theorem matching_injective : Function.Injective matching := by
  intro k l h
  have hSame (i : Vertex) : mate k i = mate l i := by
    have hAdj : (matching l).Adj i (mate k i) := h ▸ (show (matching k).Adj i (mate k i) from rfl)
    exact (show mate l i = mate k i from hAdj).symm
  exact (by decide : ∀ k l : Fin 3, mate k 0 = mate l 0 → mate k 1 = mate l 1 → k = l) k l (hSame 0) (hSame 1)

/-- An enumeration of the actual perfect matchings by their three named patterns. -/
noncomputable def matchingEquiv : Fin 3 ≃ PerfectMatchings graph :=
  Equiv.ofBijective (fun k => ⟨matching k, matching_perfect k⟩)
    ⟨fun _ _ h => matching_injective (congrArg Subtype.val h), by
      intro M
      obtain ⟨k, hk⟩ := matching_covered M.val M.property
      exact ⟨k, Subtype.ext hk⟩⟩

theorem matching_count : Nat.card (PerfectMatchings graph) = 3 := by
  simpa using (Nat.card_congr matchingEquiv).symm

structure Weights (R : Type*) where
  v₁ : R
  v₂ : R
  v₃ : R
  a₁ : R
  a₂ : R
  b₁ : R
  b₂ : R

variable {R : Type*} [CommRing R]

/-- Weighted oriented adjacency matrix, with the middle rung pointing upwards. -/
def ladderMatrix (w : Weights R) : Matrix Vertex Vertex R :=
  !![0, w.a₁, 0, w.v₁, 0, 0;
     -w.a₁, 0, w.a₂, 0, -w.v₂, 0;
     0, -w.a₂, 0, 0, 0, w.v₃;
     -w.v₁, 0, 0, 0, w.b₁, 0;
     0, w.v₂, 0, -w.b₁, 0, w.b₂;
     0, 0, -w.v₃, 0, -w.b₂, 0]

private def upperUnsigned (w : Weights R) (i j : Vertex) : R :=
  if i = 1 ∧ j = 4 then w.v₂ else ladderMatrix w i j

theorem ladderMatrix_of_orientation (w : Weights R) (i j : Vertex) :
    ladderMatrix w i j = if graph.Adj i j then
      if orientation i j then upperUnsigned w (min i j) (max i j) else -upperUnsigned w (min i j) (max i j)
    else 0 := by
  fin_cases i <;> fin_cases j <;> simp [ladderMatrix, graph, ascendingEdge, horizontal, vertical,
    upperUnsigned, orientation]

private noncomputable def chosenPartner (M : PerfectMatchings graph) (i : Vertex) : Vertex :=
  (M.property.1 (M.property.2 i)).exists.choose

/-- The weight of an actual matching, counting each edge at its smaller vertex. -/
noncomputable def weightOfMatching (w : Weights R) (M : PerfectMatchings graph) : R :=
  ∏ i : Vertex, if i < chosenPartner M i then upperUnsigned w i (chosenPartner M i) else 1

/-- The weighted sum over all perfect matchings of the ladder graph. -/
noncomputable def weightedSum (w : Weights R) : R := by
  letI : Fintype (PerfectMatchings graph) := Fintype.ofFinite _
  exact ∑ M : PerfectMatchings graph, weightOfMatching w M

private theorem weight_of_named_matching (w : Weights R) (k : Fin 3) :
    weightOfMatching w (matchingEquiv k) = ∏ i : Vertex, if i < mate k i then upperUnsigned w i (mate k i) else 1 := by
  apply Finset.prod_congr rfl
  intro i _
  have hAdj : (matching k).Adj i (chosenPartner (matchingEquiv k) i) :=
    ((matchingEquiv k).property.1 ((matchingEquiv k).property.2 i)).exists.choose_spec
  have hp : chosenPartner (matchingEquiv k) i = mate k i :=
    (show mate k i = chosenPartner (matchingEquiv k) i from hAdj).symm
  rw [hp]

/-- Math Workspace anchor: h-e2159b359a3fe499 -/
theorem weighted_sum_formula (w : Weights R) :
    weightedSum w = w.v₁ * w.v₂ * w.v₃ + w.a₁ * w.b₁ * w.v₃ + w.v₁ * w.a₂ * w.b₂ := by
  letI : Fintype (PerfectMatchings graph) := Fintype.ofFinite _
  unfold weightedSum
  rw [← Equiv.sum_comp matchingEquiv (weightOfMatching w)]
  simp [weight_of_named_matching, Fin.sum_univ_three, Fin.prod_univ_succ, mate, upperUnsigned, ladderMatrix]
  ring

private def afterDeleting (j : Fin 5) (i : Fin 4) : Vertex := (j.succAbove i).succ

/-- The fifteen terms of the six-vertex Pfaffian, grouped by the partner of the first vertex. -/
def pfaffianSix (A : Matrix Vertex Vertex R) : R :=
  ∑ j : Fin 5, (-1 : R) ^ j.val * A 0 j.succ *
    pfaffianFour (A.submatrix (afterDeleting j) (afterDeleting j))

theorem ladder_pfaffian (w : Weights R) :
    pfaffianSix (ladderMatrix w) = w.v₁ * w.v₂ * w.v₃ + w.a₁ * w.b₁ * w.v₃ + w.v₁ * w.a₂ * w.b₂ := by
  simp [pfaffianSix, Fin.sum_univ_succ, ladderMatrix, pfaffian_four_formula, Matrix.submatrix_apply,
    afterDeleting, Fin.succAbove]
  ring

theorem unit_pfaffian : pfaffianSix (ladderMatrix (⟨1, 1, 1, 1, 1, 1, 1⟩ : Weights ℤ)) = 3 := by
  norm_num [ladder_pfaffian]

end MathLibrary.NetworkFlow.OrientedPfaffian.Ladder
