import MathLibrary.NetworkFlow.NetworkSimplexTriangleExamples

/-! # Four-vertex paired tree-basis exercises -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open MathLibrary.NetworkFlow
open Network NetworkSimplexTriangleExamples

namespace MathLibrary.NetworkFlow.NetworkSimplexTreeExercises

private theorem vec4_third {A : Type*} (a b c d : A) : ![a, b, c, d] (2 : Fin 4) = c := rfl
private theorem vec4_fourth {A : Type*} (a b c d : A) : ![a, b, c, d] (3 : Fin 4) = d := rfl
attribute [local simp] vec4_third vec4_fourth

private theorem sum_fin4 {A : Type*} [AddCommMonoid A] (f : Fin 4 → A) :
    ∑ i, f i = f 0 + (f 1 + f 2 + f 3) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_three]
  rfl

private theorem arc_route {V E : Type*} (G : Network V E) {tree : Set E} {e : E} (mem : e ∈ tree) :
    G.UndirectedArcReachable tree (G.tail e) (G.head e) :=
  .single ⟨e, mem, .inl ⟨rfl, rfl⟩⟩

/-- Math Workspace anchor: h-7ab5713b91916008 -/
def leafGraph : Network (Fin 4) (Fin 4) :=
  ⟨![0, 2, 1, 0], ![1, 1, 3, 3]⟩

/-- Math Workspace anchor: h-7ab5713b91916008 -/
def leafTree : Set (Fin 4) := {0, 1, 2}

/-- Math Workspace anchor: h-7ab5713b91916008 -/
theorem leafTree_spanning : leafGraph.IsSpanningArcTree leafTree := by
  apply spanning_of_arc_cuts leafGraph leafTree 1
    (fun e v => if e = 0 then decide (v = 0) else if e = 1 then decide (v = 2) else decide (v = 3))
  · intro a ha
    fin_cases a <;> norm_num [leafGraph, leafTree, Fin.ext_iff] at *
  · intro a ha b hb unequal
    fin_cases a <;> fin_cases b <;> norm_num [leafGraph, leafTree, Fin.ext_iff] at *
  · intro v
    fin_cases v
    · exact leafGraph.reachable_undirected_symm (arc_route leafGraph (e := 0) (by simp [leafTree]))
    · exact .refl
    · exact leafGraph.reachable_undirected_symm (arc_route leafGraph (e := 1) (by simp [leafTree]))
    · exact arc_route leafGraph (e := 2) (by simp [leafTree])

/-- Exercise 8.1. The leaf equations produce the flow on the actual four
labelled arcs, and the tree-potential certificate gives the minimum cost.

Math Workspace anchor: h-7ab5713b91916008 -/
theorem exercise_81 :
    let supply : Fin 4 → ℝ := ![2, -1, 3, -4]
    let upper : Fin 4 → ℝ := fun _ => 5
    let cost : Fin 4 → ℝ := ![2, 1, 3, 6]
    let flow : Fin 4 → ℝ := ![2, 3, 4, 0]
    let pot : Fin 4 → ℝ := ![0, 2, 1, 5]
    leafGraph.fillTreeFlow leafTree 0 supply = flow ∧
      leafGraph.IsFeasibleTreeBasis leafTree 0 upper supply flow ∧ leafGraph.TreePotential leafTree cost pot ∧
      leafGraph.reduced_cost cost pot 3 = 1 ∧ flow_cost cost flow = 19 ∧
      ∀ f, leafGraph.FeasibleDemandFlow 0 upper supply f → flow_cost cost flow ≤ flow_cost cost f := by
  intro supply upper cost flow pot
  have feasible : leafGraph.FeasibleDemandFlow 0 upper supply flow := by
    refine ⟨fun e => ?_, fun v => ?_⟩
    · fin_cases e <;> norm_num [flow, upper]
    · fin_cases v <;>
        (norm_num [leafGraph, divergence, outflow, inflow, sum_fin4, flow, supply]; norm_num [Fin.ext_iff])
  have outsideZero (e : Fin 4) (outside : e ∉ leafTree) : flow e = (0 : Fin 4 → ℝ) e := by
    fin_cases e
    · exact (outside (by simp [leafTree])).elim
    · exact (outside (by simp [leafTree])).elim
    · exact (outside (by simp [leafTree])).elim
    · rfl
  have computed := leafGraph.fillTreeFlow_eq_of_divergence leafTree_spanning.forest outsideZero feasible.2
  have basis : leafGraph.IsFeasibleTreeBasis leafTree 0 upper supply flow :=
    ⟨leafTree_spanning, feasible, fun e outside => .inl (outsideZero e outside)⟩
  have potential : leafGraph.TreePotential leafTree cost pot := by
    intro a mem
    fin_cases a
    · norm_num [leafGraph, reduced_cost, cost, pot]
    · norm_num [leafGraph, reduced_cost, cost, pot]
    · norm_num [leafGraph, reduced_cost, cost, pot]
    · simp [leafTree, Fin.ext_iff] at mem
  have reduced : leafGraph.reduced_cost cost pot 3 = 1 := by norm_num [leafGraph, reduced_cost, cost, pot]
  have total : flow_cost cost flow = 19 := by norm_num [flow_cost, sum_fin4, cost, flow]
  refine ⟨computed.symm, basis, potential, reduced, total, ?_⟩
  apply leafGraph.optimal_of_tree_basis_certificate basis potential
  intro a outside
  fin_cases a
  · exact (outside (by simp [leafTree])).elim
  · exact (outside (by simp [leafTree])).elim
  · exact (outside (by simp [leafTree])).elim
  · change (flow 3 = 0 → 0 ≤ leafGraph.reduced_cost cost pot 3) ∧
      (flow 3 = upper 3 → leafGraph.reduced_cost cost pot 3 ≤ 0)
    rw [reduced]
    norm_num [flow, upper]

/-- Math Workspace anchor: h-5f885a25fcaf4952 -/
def assignmentGraph : Network (Fin 4) (Fin 4) :=
  ⟨![0, 0, 1, 1], ![2, 3, 2, 3]⟩

/-- Math Workspace anchor: h-5f885a25fcaf4952 -/
def assignmentTreeAY : Set (Fin 4) := {0, 1, 3}
/-- Math Workspace anchor: h-5f885a25fcaf4952 -/
def assignmentTreeBX : Set (Fin 4) := {0, 2, 3}
/-- Math Workspace anchor: h-5f885a25fcaf4952 -/
def assignmentPositive : Set (Fin 4) := {0, 3}

private def matchingSide (v : Fin 4) : Bool := decide (v = 0 ∨ v = 2)

/-- Math Workspace anchor: h-5f885a25fcaf4952 -/
theorem assignmentTreeAY_spanning : assignmentGraph.IsSpanningArcTree assignmentTreeAY := by
  apply spanning_of_arc_cuts assignmentGraph assignmentTreeAY 0
    (fun e v => if e = 0 then decide (v = 2) else if e = 1 then matchingSide v else decide (v = 1))
  · intro a ha
    fin_cases a <;> norm_num [assignmentGraph, assignmentTreeAY, matchingSide, Fin.ext_iff] at *
  · intro a ha b hb unequal
    fin_cases a <;> fin_cases b <;> norm_num [assignmentGraph, assignmentTreeAY, matchingSide, Fin.ext_iff] at *
  · intro v
    fin_cases v
    · exact .refl
    · exact (arc_route assignmentGraph (e := 1) (by simp [assignmentTreeAY])).trans
        (assignmentGraph.reachable_undirected_symm (arc_route assignmentGraph (e := 3) (by simp [assignmentTreeAY])))
    · exact arc_route assignmentGraph (e := 0) (by simp [assignmentTreeAY])
    · exact arc_route assignmentGraph (e := 1) (by simp [assignmentTreeAY])

/-- Math Workspace anchor: h-5f885a25fcaf4952 -/
theorem assignmentTreeBX_spanning : assignmentGraph.IsSpanningArcTree assignmentTreeBX := by
  apply spanning_of_arc_cuts assignmentGraph assignmentTreeBX 0
    (fun e v => if e = 0 then decide (v = 0) else if e = 2 then matchingSide v else decide (v = 3))
  · intro a ha
    fin_cases a <;> norm_num [assignmentGraph, assignmentTreeBX, matchingSide, Fin.ext_iff] at *
  · intro a ha b hb unequal
    fin_cases a <;> fin_cases b <;> norm_num [assignmentGraph, assignmentTreeBX, matchingSide, Fin.ext_iff] at *
  · intro v
    have rootToB : assignmentGraph.UndirectedArcReachable assignmentTreeBX 0 1 :=
      (arc_route assignmentGraph (e := 0) (by simp [assignmentTreeBX])).trans
        (assignmentGraph.reachable_undirected_symm (arc_route assignmentGraph (e := 2) (by simp [assignmentTreeBX])))
    fin_cases v
    · exact .refl
    · exact rootToB
    · exact arc_route assignmentGraph (e := 0) (by simp [assignmentTreeBX])
    · exact rootToB.trans (arc_route assignmentGraph (e := 3) (by simp [assignmentTreeBX]))

private theorem matching_connected_iff (u v : Fin 4) :
    assignmentGraph.UndirectedArcReachable assignmentPositive u v ↔ matchingSide u = matchingSide v := by
  constructor
  · intro walk
    have sameSide (a : Fin 4) (ha : a ∈ assignmentPositive) :
        matchingSide (assignmentGraph.tail a) = matchingSide (assignmentGraph.head a) := by
      fin_cases a <;> norm_num [assignmentGraph, assignmentPositive, matchingSide, Fin.ext_iff] at *
    induction walk with
    | refl => rfl
    | tail _ step previous =>
        obtain ⟨a, ha, travel⟩ := step
        have same := sameSide a ha
        rcases travel with forward | backward
        · exact previous.trans (by simpa only [forward.1, forward.2] using same)
        · exact previous.trans (by simpa only [backward.1, backward.2] using same.symm)
  · fin_cases u <;> fin_cases v <;> first
    | exact fun _ => .refl
    | exact fun _ => arc_route assignmentGraph (e := 0) (by simp [assignmentPositive])
    | exact fun _ => arc_route assignmentGraph (e := 3) (by simp [assignmentPositive])
    | exact fun _ => assignmentGraph.reachable_undirected_symm
        (arc_route assignmentGraph (e := 0) (by simp [assignmentPositive]))
    | exact fun _ => assignmentGraph.reachable_undirected_symm
        (arc_route assignmentGraph (e := 3) (by simp [assignmentPositive]))
    | intro different
      norm_num [matchingSide, Fin.ext_iff] at different

/-- The two positive arcs have two genuine components, with their original
vertex labels.

Math Workspace anchor: h-5f885a25fcaf4952 -/
theorem assignment_positive_components :
    assignmentGraph.arcComponent assignmentPositive 0 = {0, 2} ∧
      assignmentGraph.arcComponent assignmentPositive 1 = {1, 3} := by
  constructor <;> ext v <;>
    rw [assignmentGraph.mem_arcComponent, matching_connected_iff] <;>
    fin_cases v <;> norm_num [matchingSide, Fin.ext_iff]

private theorem assignment_basis {tree : Set (Fin 4)} (spanning : assignmentGraph.IsSpanningArcTree tree)
    (first : 0 ∈ tree) (last : 3 ∈ tree) :
    assignmentGraph.IsFeasibleTreeBasis tree 0 (fun _ => 3) ![1, 1, -1, -1] ![1, 0, 0, 1] := by
  refine ⟨spanning, ⟨fun a => ?_, fun v => ?_⟩, fun a outside => ?_⟩
  · fin_cases a <;> norm_num
  · fin_cases v <;>
      (norm_num [assignmentGraph, divergence, outflow, inflow, sum_fin4]; norm_num [Fin.ext_iff])
  · fin_cases a
    · exact (outside first).elim
    · exact .inl rfl
    · exact .inl rfl
    · exact (outside last).elim

/-- Exercise 8.4. Both distinct degenerate trees certify the same optimum,
while the strict positive support has two separate components.

Math Workspace anchor: h-5f885a25fcaf4952 -/
theorem exercise_84 :
    let flow : Fin 4 → ℝ := ![1, 0, 0, 1]
    let supply : Fin 4 → ℝ := ![1, 1, -1, -1]
    let upper : Fin 4 → ℝ := fun _ => 3
    let cost : Fin 4 → ℝ := ![1, 3, 1, 1]
    let pAY : Fin 4 → ℝ := ![0, 2, 1, 3]
    let pBX : Fin 4 → ℝ := ![0, 0, 1, 1]
    assignmentTreeAY ≠ assignmentTreeBX ∧
      assignmentGraph.IsFeasibleTreeBasis assignmentTreeAY 0 upper supply flow ∧
      assignmentGraph.IsFeasibleTreeBasis assignmentTreeBX 0 upper supply flow ∧
      assignmentGraph.TreePotential assignmentTreeAY cost pAY ∧
      assignmentGraph.TreePotential assignmentTreeBX cost pBX ∧
      assignmentGraph.reduced_cost cost pAY 2 = 2 ∧ assignmentGraph.reduced_cost cost pBX 1 = 2 ∧
      {e | 0 < flow e} = assignmentPositive ∧ ¬ assignmentGraph.IsSpanningArcTree assignmentPositive ∧
      (∀ f, assignmentGraph.FeasibleDemandFlow 0 upper supply f → flow_cost cost flow ≤ flow_cost cost f) := by
  intro flow supply upper cost pAY pBX
  have different : assignmentTreeAY ≠ assignmentTreeBX := by
    intro same
    have inAY : (1 : Fin 4) ∈ assignmentTreeAY := by simp [assignmentTreeAY]
    rw [same] at inAY
    norm_num [assignmentTreeBX, Fin.ext_iff] at inAY
  have bAY : assignmentGraph.IsFeasibleTreeBasis assignmentTreeAY 0 upper supply flow :=
    assignment_basis assignmentTreeAY_spanning (by simp [assignmentTreeAY]) (by simp [assignmentTreeAY])
  have bBX : assignmentGraph.IsFeasibleTreeBasis assignmentTreeBX 0 upper supply flow :=
    assignment_basis assignmentTreeBX_spanning (by simp [assignmentTreeBX]) (by simp [assignmentTreeBX])
  have tAY : assignmentGraph.TreePotential assignmentTreeAY cost pAY := by
    intro a mem
    fin_cases a
    · norm_num [assignmentGraph, reduced_cost, cost, pAY]
    · norm_num [assignmentGraph, reduced_cost, cost, pAY]
    · simp [assignmentTreeAY, Fin.ext_iff] at mem
    · norm_num [assignmentGraph, reduced_cost, cost, pAY]
  have tBX : assignmentGraph.TreePotential assignmentTreeBX cost pBX := by
    intro a mem
    fin_cases a
    · norm_num [assignmentGraph, reduced_cost, cost, pBX]
    · simp [assignmentTreeBX, Fin.ext_iff] at mem
    · norm_num [assignmentGraph, reduced_cost, cost, pBX]
    · norm_num [assignmentGraph, reduced_cost, cost, pBX]
  have rAY : assignmentGraph.reduced_cost cost pAY 2 = 2 := by
    norm_num [assignmentGraph, reduced_cost, cost, pAY]
  have rBX : assignmentGraph.reduced_cost cost pBX 1 = 2 := by
    norm_num [assignmentGraph, reduced_cost, cost, pBX]
  have positive : {e | 0 < flow e} = assignmentPositive := by
    ext a
    fin_cases a <;> norm_num [flow, assignmentPositive, Fin.ext_iff, Set.mem_setOf_eq]
  have notSpanning : ¬ assignmentGraph.IsSpanningArcTree assignmentPositive := by
    intro tree
    have cross := (matching_connected_iff 0 1).mp (tree.connected 0 1)
    norm_num [matchingSide, Fin.ext_iff] at cross
  refine ⟨different, bAY, bBX, tAY, tBX, rAY, rBX, positive, notSpanning, ?_⟩
  apply assignmentGraph.optimal_of_tree_basis_certificate bAY tAY
  intro a outside
  fin_cases a
  · exact (outside (by simp [assignmentTreeAY])).elim
  · exact (outside (by simp [assignmentTreeAY])).elim
  · change (flow 2 = 0 → 0 ≤ assignmentGraph.reduced_cost cost pAY 2) ∧
      (flow 2 = upper 2 → assignmentGraph.reduced_cost cost pAY 2 ≤ 0)
    rw [rAY]
    norm_num [flow, upper]
  · exact (outside (by simp [assignmentTreeAY])).elim

end MathLibrary.NetworkFlow.NetworkSimplexTreeExercises
