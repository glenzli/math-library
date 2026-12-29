import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Nodes.Scale
import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Weights.Low

/-! # Candidate and nonzero-weight nodes in the two-dimensional exercise -/

open Finset

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

/-- Math Workspace anchor: h-16c16aa8901c1244
The exact two-dimensional candidate counts for the three specified levels. -/
theorem sparse_candidate_counts :
    (candidateNodes 2 1).card = 8 ∧
      (candidateNodes 2 2).card = 17 ∧ (candidateNodes 2 3).card = 37 := by
  rw [candidateNodes_card, candidateNodes_card, candidateNodes_card]
  decide

noncomputable section

/-- The actual merged coefficient of a rational node is its indicator's quadrature value. -/
def sparseOneWeight (z : Fin 2 → ℚ) : ℝ := by
  classical
  exact twoDimensionalRule 1 (fun x y => if x = (z 0 : ℝ) ∧ y = (z 1 : ℝ) then 1 else 0)

/-- The four edge midpoints of the unit square. -/
def edgeMidpoints : Finset (Fin 2 → ℚ) :=
  {![0, 1 / 2], ![1 / 2, 0], ![1, 1 / 2], ![1 / 2, 1]}

private theorem indicator_at (z : Fin 2 → ℚ) (a b : ℚ) :
    (((a : ℝ) = (z 0 : ℝ)) ∧ ((b : ℝ) = (z 1 : ℝ))) ↔ z = ![a, b] := by
  constructor
  · rintro ⟨ha, hb⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact_mod_cast ha.symm
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact_mod_cast hb.symm
  · rintro rfl
    simp

private theorem sparseOneWeight_formula (z : Fin 2 → ℚ) :
    sparseOneWeight z =
      ((if z = ![(0 : ℚ), 1 / 2] then (1 : ℝ) else 0) +
       (if z = ![(1 / 2 : ℚ), 0] then (1 : ℝ) else 0) +
       (if z = ![(1 : ℚ), 1 / 2] then (1 : ℝ) else 0) +
       (if z = ![(1 / 2 : ℚ), 1] then (1 : ℝ) else 0)) / 4 := by
  classical
  rw [sparseOneWeight, sparse_one_midpoints]
  have condition (a b : ℚ) :
      (if (a : ℝ) = (z 0 : ℝ) ∧ (b : ℝ) = (z 1 : ℝ) then (1 : ℝ) else 0) =
        if z = ![a, b] then 1 else 0 :=
    if_congr (indicator_at z a b) rfl rfl
  have h0 := condition 0 (1 / 2)
  have h1 := condition (1 / 2) 0
  have h2 := condition 1 (1 / 2)
  have h3 := condition (1 / 2) 1
  push_cast at h0 h1 h2 h3
  rw [h0, h1, h2, h3]

private theorem tuple_eq {a b c d : ℚ} : ![a, b] = ![c, d] ↔ a = c ∧ b = d := by
  refine ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  rfl

private theorem midpoint_vert (a : ℚ) (ha : a = 0 ∨ a = 1) :
    ![a, 1 / 2] ∈ candidateNodes 2 1 := by
  rw [candidateNodes, mem_biUnion]
  refine ⟨![0, 1], mem_levelIndices.mpr (by decide), Fintype.mem_piFinset.mpr ?_⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rcases ha with rfl | rfl
    · exact mem_dyadicGrid.mpr ⟨0, by decide, by norm_num⟩
    · exact mem_dyadicGrid.mpr ⟨1, by decide, by norm_num⟩
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact mem_dyadicGrid.mpr ⟨1, by decide, by norm_num⟩

private theorem midpoint_horz (b : ℚ) (hb : b = 0 ∨ b = 1) :
    ![1 / 2, b] ∈ candidateNodes 2 1 := by
  rw [candidateNodes, mem_biUnion]
  refine ⟨![1, 0], mem_levelIndices.mpr (by decide), Fintype.mem_piFinset.mpr ?_⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact mem_dyadicGrid.mpr ⟨1, by decide, by norm_num⟩
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rcases hb with rfl | rfl
    · exact mem_dyadicGrid.mpr ⟨0, by decide, by norm_num⟩
    · exact mem_dyadicGrid.mpr ⟨1, by decide, by norm_num⟩

/-- Math Workspace anchor: h-48abdd713cd2b615
Precisely the four edge midpoints have nonzero merged weights at L=1. -/
theorem sparse_one_nonzero_nodes :
    ((candidateNodes 2 1).filter (fun z => sparseOneWeight z ≠ 0)).card = 4 ∧
      ∀ z ∈ edgeMidpoints, sparseOneWeight z = 1 / 4 := by
  classical
  have count : edgeMidpoints.card = 4 := by
    norm_num [edgeMidpoints, Finset.card_insert_of_notMem, tuple_eq]
  have all_in : edgeMidpoints ⊆ candidateNodes 2 1 := by
    intro z hz
    have members := hz
    simp only [edgeMidpoints, mem_insert, mem_singleton] at members
    rcases members with rfl | rfl | rfl | rfl
    · exact midpoint_vert 0 (Or.inl rfl)
    · exact midpoint_horz 0 (Or.inl rfl)
    · exact midpoint_vert 1 (Or.inr rfl)
    · exact midpoint_horz 1 (Or.inr rfl)
  have right_values (z : Fin 2 → ℚ) (hz : z ∈ edgeMidpoints) : sparseOneWeight z = 1 / 4 := by
    simp only [edgeMidpoints, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    all_goals rw [sparseOneWeight_formula]
    all_goals norm_num [tuple_eq]
  refine ⟨?_, right_values⟩
  suffices (candidateNodes 2 1).filter (fun z => sparseOneWeight z ≠ 0) = edgeMidpoints by
    rw [this, count]
  ext z
  rw [mem_filter]
  refine ⟨fun ⟨_, nonzero⟩ => ?_, fun hz => ⟨all_in hz, (right_values z hz).symm ▸ (by norm_num)⟩⟩
  by_contra! absent
  simp only [edgeMidpoints, mem_insert, mem_singleton, not_or] at absent
  rcases absent with ⟨h₀, h₁, h₂, h₃⟩
  apply nonzero
  rw [sparseOneWeight_formula]
  simp only [if_neg h₀, if_neg h₁, if_neg h₂, if_neg h₃, add_zero, zero_div]

end
end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
