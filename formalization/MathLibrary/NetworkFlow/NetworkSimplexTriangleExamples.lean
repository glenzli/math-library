import MathLibrary.NetworkFlow.NetworkSimplexPivot
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Actual triangle pivots in Chapter 8 -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open MathLibrary.NetworkFlow
open Network

namespace MathLibrary.NetworkFlow.NetworkSimplexTriangleExamples

/-- Verify a finite labelled tree by giving a connecting route from one root
and a separating cut for each individual deleted original arc.

Math Workspace anchor: h-fa970bf405c6dcb3 -/
theorem spanning_of_arc_cuts {V E : Type*} (G : Network V E) (tree : Set E) (root : V)
    (side : E → V → Bool)
    (separate : ∀ a ∈ tree, side a (G.tail a) ≠ side a (G.head a))
    (closed : ∀ a ∈ tree, ∀ b ∈ tree, b ≠ a → side a (G.tail b) = side a (G.head b))
    (connected : ∀ v, G.UndirectedArcReachable tree root v) :
    G.IsSpanningArcTree tree := by
  refine ⟨?_, fun u v => (G.reachable_undirected_symm (connected u)).trans (connected v)⟩
  intro a ha deletedWalk
  have preserve {u v : V} (walk : G.UndirectedArcReachable (tree \ {a}) u v) :
      side a u = side a v := by
    induction walk with
    | refl => rfl
    | tail _ step previous =>
        obtain ⟨b, hb, orientation⟩ := step
        have same := closed a ha b hb.1 (by simpa using hb.2)
        rcases orientation with reversed | original
        · exact previous.trans (by simpa only [reversed.1, reversed.2] using same)
        · exact previous.trans (by simpa only [original.1, original.2] using same.symm)
  exact separate a ha (preserve deletedWalk).symm

private theorem vec3_last {A : Type*} (a b c : A) : ![a, b, c] (2 : Fin 3) = c := rfl
attribute [local simp] vec3_last

/-- Math Workspace anchor: h-fa970bf405c6dcb3 -/
def triangle : Network (Fin 3) (Fin 3) :=
  ⟨![0, 1, 0], ![1, 2, 2]⟩

/-- Math Workspace anchor: h-fa970bf405c6dcb3 -/
def firstTree : Set (Fin 3) := {0, 1}
/-- Math Workspace anchor: h-fa970bf405c6dcb3 -/
def keepFirstTree : Set (Fin 3) := {0, 2}
/-- Math Workspace anchor: h-fa970bf405c6dcb3 -/
def keepSecondTree : Set (Fin 3) := {1, 2}

private theorem arc_route {tree : Set (Fin 3)} {a : Fin 3} (mem : a ∈ tree) :
    triangle.UndirectedArcReachable tree (triangle.tail a) (triangle.head a) :=
  .single ⟨a, mem, .inl ⟨rfl, rfl⟩⟩

/-- Math Workspace anchor: h-fa970bf405c6dcb3 -/
theorem firstTree_spanning : triangle.IsSpanningArcTree firstTree := by
  apply spanning_of_arc_cuts triangle firstTree 0
    (fun a v => if a = 0 then decide (v = 0) else decide (v = 2))
  · intro a mem
    fin_cases a <;> norm_num [firstTree, triangle, Fin.ext_iff] at *
  · intro a mem b other diff
    fin_cases a <;> fin_cases b <;> norm_num [firstTree, triangle, Fin.ext_iff] at *
  · intro v
    fin_cases v
    · exact .refl
    · exact arc_route (a := 0) (by simp [firstTree])
    · exact (arc_route (a := 0) (by simp [firstTree])).trans
        (arc_route (a := 1) (by simp [firstTree]))

/-- Math Workspace anchor: h-fa970bf405c6dcb3 -/
theorem keepFirstTree_spanning : triangle.IsSpanningArcTree keepFirstTree := by
  apply spanning_of_arc_cuts triangle keepFirstTree 0
    (fun a v => if a = 0 then decide (v = 1) else decide (v = 2))
  · intro a mem
    fin_cases a <;> norm_num [keepFirstTree, triangle, Fin.ext_iff] at *
  · intro a mem b other diff
    fin_cases a <;> fin_cases b <;> norm_num [keepFirstTree, triangle, Fin.ext_iff] at *
  · intro v
    fin_cases v
    · exact .refl
    · exact arc_route (a := 0) (by simp [keepFirstTree])
    · exact arc_route (a := 2) (by simp [keepFirstTree])

/-- Math Workspace anchor: h-fa970bf405c6dcb3 -/
theorem keepSecondTree_spanning : triangle.IsSpanningArcTree keepSecondTree := by
  apply spanning_of_arc_cuts triangle keepSecondTree 2
    (fun a v => if a = 1 then decide (v = 1) else decide (v = 0))
  · intro a mem
    fin_cases a <;> norm_num [keepSecondTree, triangle, Fin.ext_iff] at *
  · intro a mem b other diff
    fin_cases a <;> fin_cases b <;> norm_num [keepSecondTree, triangle, Fin.ext_iff] at *
  · intro v
    fin_cases v
    · exact triangle.reachable_undirected_symm (arc_route (a := 2) (by simp [keepSecondTree]))
    · exact triangle.reachable_undirected_symm (arc_route (a := 1) (by simp [keepSecondTree]))
    · exact .refl

private theorem entering_outside : (2 : Fin 3) ∉ firstTree := by
  norm_num [firstTree, Fin.ext_iff]

private theorem exchange_first : insert (2 : Fin 3) (firstTree \ {0}) = keepSecondTree := by
  ext a
  fin_cases a <;> norm_num [firstTree, keepSecondTree, Fin.ext_iff]

private theorem exchange_second : insert (2 : Fin 3) (firstTree \ {1}) = keepFirstTree := by
  ext a
  fin_cases a <;> norm_num [firstTree, keepFirstTree, Fin.ext_iff]

/-- Math Workspace anchor: h-fa970bf405c6dcb3 -/
noncomputable def triangleDirection (forward : Bool) : Fin 3 → ℝ :=
  triangle.fundamentalDirection firstTree 2 forward

/-- Math Workspace anchor: h-fa970bf405c6dcb3 -/
theorem triangle_direction (forward : Bool) :
    triangleDirection forward =
      ![-orientationSign forward, -orientationSign forward, orientationSign forward] := by
  symm
  apply triangle.fundamental_direction_unique firstTree_spanning.forest forward
  · refine ⟨fun a outside => ?_, fun v => ?_⟩
    · exfalso
      apply outside
      fin_cases a <;> norm_num [firstTree, Fin.ext_iff]
    · fin_cases v <;> simp [triangle, divergence, outflow, inflow, Fin.sum_univ_three]
  · rfl

/-- Math Workspace anchor: h-fa970bf405c6dcb3 -/
theorem triangle_slacks_forward (lower upper flow : Fin 3 → ℝ) :
    pivotSlack lower upper flow (triangleDirection true) =
      ![flow 0 - lower 0, flow 1 - lower 1, upper 2 - flow 2] := by
  funext a
  fin_cases a
  · norm_num [pivotSlack, triangle_direction, orientationSign]
  · norm_num [pivotSlack, triangle_direction, orientationSign]
  · norm_num [pivotSlack, triangle_direction, orientationSign]
    rfl

/-- Math Workspace anchor: h-fa970bf405c6dcb3 -/
theorem triangle_slacks_reverse (lower upper flow : Fin 3 → ℝ) :
    pivotSlack lower upper flow (triangleDirection false) =
      ![upper 0 - flow 0, upper 1 - flow 1, flow 2 - lower 2] := by
  funext a
  fin_cases a
  · norm_num [pivotSlack, triangle_direction, orientationSign]
  · norm_num [pivotSlack, triangle_direction, orientationSign]
  · norm_num [pivotSlack, triangle_direction, orientationSign]
    rfl

private theorem moves (forward : Bool) (a : Fin 3) : triangleDirection forward a ≠ 0 := by
  fin_cases a <;> cases forward <;> norm_num [triangle_direction, orientationSign]

/-- Math Workspace anchor: h-fa970bf405c6dcb3 -/
theorem triangle_limit (lower upper flow : Fin 3 → ℝ) (forward : Bool) :
    let d := triangleDirection forward
    let slack := pivotSlack lower upper flow d
    pivotLimit lower upper flow d = min (slack 0) (min (slack 1) (slack 2)) := by
  intro d slack
  apply le_antisymm
  · exact le_min (pivotLimit_le_slack (moves forward 0))
      (le_min (pivotLimit_le_slack (moves forward 1)) (pivotLimit_le_slack (moves forward 2)))
  · apply (le_pivotLimit_iff ⟨0, mem_pivotMovingArcs.mpr (moves forward 0)⟩ _).mpr
    intro a _
    fin_cases a
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)

private theorem triangle_feasible {lower upper flow supply : Fin 3 → ℝ}
    (bounds : ∀ a, lower a ≤ flow a ∧ flow a ≤ upper a)
    (first : flow 0 + flow 2 = supply 0) (middle : flow 1 - flow 0 = supply 1)
    (last : -(flow 1 + flow 2) = supply 2) :
    triangle.FeasibleDemandFlow lower upper supply flow := by
  refine ⟨bounds, fun v => ?_⟩
  fin_cases v
  · simpa [triangle, divergence, outflow, inflow, Fin.sum_univ_three] using first
  · simpa [triangle, divergence, outflow, inflow, Fin.sum_univ_three] using middle
  · simpa [triangle, divergence, outflow, inflow, Fin.sum_univ_three] using last

private theorem first_bounded {lower upper flow supply : Fin 3 → ℝ}
    (feasible : triangle.FeasibleDemandFlow lower upper supply flow)
    (bound : flow 2 = lower 2 ∨ flow 2 = upper 2) :
    triangle.IsFeasibleTreeBasis firstTree lower upper supply flow := by
  refine ⟨firstTree_spanning, feasible, fun a outside => ?_⟩
  fin_cases a
  · exact (outside (by simp [firstTree])).elim
  · exact (outside (by simp [firstTree])).elim
  · exact bound

private theorem triangle_cost (cost flow : Fin 3 → ℝ) :
    flow_cost cost flow = cost 0 * flow 0 + (cost 1 * flow 1 + cost 2 * flow 2) := by
  simp [flow_cost, Fin.sum_univ_three, add_assoc]

private theorem feasible_220 :
    triangle.FeasibleDemandFlow 0 (fun _ => 3) ![2, 0, -2] ![2, 2, 0] := by
  apply triangle_feasible
  · intro a
    fin_cases a <;> norm_num
  all_goals norm_num

/-- Worked example 8.3 on the original labelled triangle.

Math Workspace anchor: h-fa970bf405c6dcb3 -/
theorem worked_example_83 :
    let cost : Fin 3 → ℝ := ![2, 3, 1]
    let before : Fin 3 → ℝ := ![2, 2, 0]
    let supply : Fin 3 → ℝ := ![2, 0, -2]
    let upper : Fin 3 → ℝ := fun _ => 3
    let d := triangleDirection true
    let after := pivotedFlow 0 upper before d
    let oldPot : Fin 3 → ℝ := ![0, 2, 5]
    let nextPot : Fin 3 → ℝ := ![0, 2, 1]
    triangle.fillTreeFlow firstTree 0 supply = before ∧ triangle.TreePotential firstTree cost oldPot ∧
      triangle.reduced_cost cost oldPot 2 = -4 ∧
      pivotSlack 0 upper before d = ![2, 2, 3] ∧ pivotLimit 0 upper before d = 2 ∧
      after = ![0, 0, 2] ∧ triangle.IsFeasibleTreeBasis keepFirstTree 0 upper supply after ∧
      triangle.TreePotential keepFirstTree cost nextPot ∧ triangle.reduced_cost cost nextPot 1 = 4 ∧
      flow_cost cost after = 2 ∧
      ∀ g, triangle.FeasibleDemandFlow 0 upper supply g → flow_cost cost after ≤ flow_cost cost g := by
  intro cost before supply upper d after oldPot nextPot
  have old : triangle.IsFeasibleTreeBasis firstTree 0 upper supply before := first_bounded feasible_220 (.inl rfl)
  have initial : triangle.fillTreeFlow firstTree 0 supply = before := by
    symm
    apply triangle.fillTreeFlow_eq_of_divergence firstTree_spanning.forest _ old.feasible.2
    intro a outside
    fin_cases a
    · exact (outside (by simp [firstTree])).elim
    · exact (outside (by simp [firstTree])).elim
    · rfl
  have oldCosts : triangle.TreePotential firstTree cost oldPot := by
    intro a h
    fin_cases a
    · norm_num [triangle, reduced_cost, cost, oldPot]
    · norm_num [triangle, reduced_cost, cost, oldPot]
    · simp [firstTree, Fin.ext_iff] at h
  have oldReduced : triangle.reduced_cost cost oldPot 2 = -4 := by
    norm_num [triangle, reduced_cost, cost, oldPot]
  have slacks : pivotSlack 0 upper before d = ![2, 2, 3] := by
    change pivotSlack 0 upper before (triangleDirection true) = _
    rw [triangle_slacks_forward]
    funext a
    fin_cases a <;> norm_num [before, upper]
  have limit : pivotLimit 0 upper before d = 2 := by
    change pivotLimit 0 upper before (triangleDirection true) = _
    rw [triangle_limit, slacks]
    norm_num [min_def]
  have actual : after = ![0, 0, 2] := by
    funext a
    change before a + pivotLimit 0 upper before d * d a = _
    rw [limit]
    fin_cases a <;> norm_num [d, triangle_direction, orientationSign, before]
  have newBasis : triangle.IsFeasibleTreeBasis keepFirstTree 0 upper supply after := by
    rw [← exchange_second]
    apply triangle.pivot_with_tree_blocker old entering_outside (by simp [firstTree]) true (moves true 1)
    change pivotLimit 0 upper before d = pivotSlack 0 upper before d 1
    rw [limit, slacks]
    rfl
  have newCosts : triangle.TreePotential keepFirstTree cost nextPot := by
    intro a h
    fin_cases a
    · norm_num [triangle, reduced_cost, cost, nextPot]
    · simp [keepFirstTree, Fin.ext_iff] at h
    · norm_num [triangle, reduced_cost, cost, nextPot]
  have newReduced : triangle.reduced_cost cost nextPot 1 = 4 := by
    norm_num [triangle, reduced_cost, cost, nextPot]
  have total : flow_cost cost after = 2 := by
    rw [actual, triangle_cost]
    norm_num [cost]
  refine ⟨initial, oldCosts, oldReduced, slacks, limit, actual, newBasis, newCosts, newReduced, total, ?_⟩
  apply triangle.optimal_of_tree_basis_certificate newBasis newCosts
  intro a outside
  fin_cases a
  · exact (outside (by simp [keepFirstTree])).elim
  · change (after 1 = 0 → 0 ≤ triangle.reduced_cost cost nextPot 1) ∧
      (after 1 = upper 1 → triangle.reduced_cost cost nextPot 1 ≤ 0)
    rw [newReduced, actual]
    norm_num [upper]
  · exact (outside (by simp [keepFirstTree])).elim

/-- The paired solution of exercise 8.2, including the retained tree and exact cost.

Math Workspace anchor: h-309ec482b304281a -/
theorem exercise_82 :
    let upper : Fin 3 → ℝ := ![5, 5, 1]
    let cost : Fin 3 → ℝ := ![2, 2, 1]
    let supply : Fin 3 → ℝ := ![3, 0, -3]
    let before : Fin 3 → ℝ := ![3, 3, 0]
    let pot : Fin 3 → ℝ := ![0, 2, 4]
    let d := triangleDirection true
    let after := pivotedFlow 0 upper before d
    triangle.IsFeasibleTreeBasis firstTree 0 upper supply before ∧ triangle.TreePotential firstTree cost pot ∧
      triangle.reduced_cost cost pot 2 = -3 ∧
      pivotSlack 0 upper before d = ![3, 3, 1] ∧ pivotLimit 0 upper before d = 1 ∧
      (∀ a, pivotSlack 0 upper before d a = pivotLimit 0 upper before d → a = 2) ∧
      after = ![2, 2, 1] ∧ triangle.IsFeasibleTreeBasis firstTree 0 upper supply after ∧
      flow_cost cost before = 12 ∧ flow_cost cost after = 9 ∧
      ∀ g, triangle.FeasibleDemandFlow 0 upper supply g → flow_cost cost after ≤ flow_cost cost g := by
  intro upper cost supply before pot d after
  have old : triangle.IsFeasibleTreeBasis firstTree 0 upper supply before := by
    refine first_bounded ?_ (.inl ?_)
    · apply triangle_feasible
      · intro a
        fin_cases a <;> norm_num [before, upper]
      all_goals norm_num [before, supply]
    · norm_num [before]
  have treeCosts : triangle.TreePotential firstTree cost pot := by
    intro a ha
    fin_cases a
    · norm_num [triangle, reduced_cost, cost, pot]
    · norm_num [triangle, reduced_cost, cost, pot]
    · simp [firstTree, Fin.ext_iff] at ha
  have reduced : triangle.reduced_cost cost pot 2 = -3 := by norm_num [triangle, reduced_cost, cost, pot]
  have slacks : pivotSlack 0 upper before d = ![3, 3, 1] := by
    change pivotSlack 0 upper before (triangleDirection true) = _
    rw [triangle_slacks_forward]
    funext a
    fin_cases a <;> norm_num [before, upper]
  have limit : pivotLimit 0 upper before d = 1 := by
    change pivotLimit 0 upper before (triangleDirection true) = _
    rw [triangle_limit, slacks]
    norm_num [min_def]
  have onlyBlocker (a : Fin 3) :
      pivotSlack 0 upper before d a = pivotLimit 0 upper before d → a = 2 := by
    rw [slacks, limit]
    fin_cases a <;> norm_num [Fin.ext_iff]
  have actual : after = ![2, 2, 1] := by
    funext a
    change before a + pivotLimit 0 upper before d * d a = _
    rw [limit]
    fin_cases a <;> norm_num [d, triangle_direction, orientationSign, before]
  have improving : triangle.ImprovingEnteringDirection 0 upper cost before pot 2 true := by
    norm_num [ImprovingEnteringDirection, reduced, orientationSign, before]
  have blocks : pivotLimit 0 upper before d = pivotSlack 0 upper before d 2 := by rw [limit, slacks]; rfl
  have newBasis : triangle.IsFeasibleTreeBasis firstTree 0 upper supply after :=
    (triangle.pivot_flip_entering_bound old entering_outside improving blocks).2
  have oldCost : flow_cost cost before = 12 := by norm_num [triangle_cost, cost, before]
  have newCost : flow_cost cost after = 9 := by rw [actual]; norm_num [triangle_cost, cost]
  refine ⟨old, treeCosts, reduced, slacks, limit, onlyBlocker, actual, newBasis, oldCost, newCost, ?_⟩
  apply triangle.optimal_of_tree_basis_certificate newBasis treeCosts
  intro a outside
  fin_cases a
  · exact (outside (by simp [firstTree])).elim
  · exact (outside (by simp [firstTree])).elim
  · change (after 2 = 0 → 0 ≤ triangle.reduced_cost cost pot 2) ∧
      (after 2 = upper 2 → triangle.reduced_cost cost pot 2 ≤ 0)
    rw [reduced, actual]
    norm_num [upper]

/-- The paired solution of exercise 8.3, where entering means decreasing the
flow on the direct original arc.

Math Workspace anchor: h-f1c332eb26491916 -/
theorem exercise_83 :
    let upper : Fin 3 → ℝ := ![2, 4, 2]
    let cost : Fin 3 → ℝ := ![1, 1, 5]
    let supply : Fin 3 → ℝ := ![3, 0, -3]
    let before : Fin 3 → ℝ := ![1, 1, 2]
    let oldPot : Fin 3 → ℝ := ![0, 1, 2]
    let newPot : Fin 3 → ℝ := ![0, 4, 5]
    let d := triangleDirection false
    let after := pivotedFlow 0 upper before d
    triangle.IsFeasibleTreeBasis firstTree 0 upper supply before ∧ triangle.TreePotential firstTree cost oldPot ∧
      triangle.reduced_cost cost oldPot 2 = 3 ∧
      pivotSlack 0 upper before d = ![1, 3, 2] ∧ pivotLimit 0 upper before d = 1 ∧
      (∀ a, pivotSlack 0 upper before d a = pivotLimit 0 upper before d → a = 0) ∧
      after = ![2, 2, 1] ∧ triangle.IsFeasibleTreeBasis keepSecondTree 0 upper supply after ∧
      triangle.TreePotential keepSecondTree cost newPot ∧ triangle.reduced_cost cost newPot 0 = -3 ∧
      flow_cost cost after = 9 ∧
      ∀ g, triangle.FeasibleDemandFlow 0 upper supply g → flow_cost cost after ≤ flow_cost cost g := by
  intro upper cost supply before oldPot newPot d after
  have old : triangle.IsFeasibleTreeBasis firstTree 0 upper supply before := by
    refine first_bounded ?_ (.inr ?_)
    · apply triangle_feasible
      · intro a
        fin_cases a <;> norm_num [before, upper]
      all_goals norm_num [before, supply]
    · norm_num [before, upper]
  have treeCosts : triangle.TreePotential firstTree cost oldPot := by
    intro a ha
    fin_cases a
    · norm_num [triangle, reduced_cost, cost, oldPot]
    · norm_num [triangle, reduced_cost, cost, oldPot]
    · simp [firstTree, Fin.ext_iff] at ha
  have reduced : triangle.reduced_cost cost oldPot 2 = 3 := by norm_num [triangle, reduced_cost, cost, oldPot]
  have slacks : pivotSlack 0 upper before d = ![1, 3, 2] := by
    change pivotSlack 0 upper before (triangleDirection false) = _
    rw [triangle_slacks_reverse]
    funext a
    fin_cases a <;> norm_num [before, upper]
  have limit : pivotLimit 0 upper before d = 1 := by
    change pivotLimit 0 upper before (triangleDirection false) = _
    rw [triangle_limit, slacks]
    norm_num [min_def]
  have onlyBlocker (a : Fin 3) :
      pivotSlack 0 upper before d a = pivotLimit 0 upper before d → a = 0 := by
    rw [slacks, limit]
    fin_cases a <;> norm_num [Fin.ext_iff]
  have actual : after = ![2, 2, 1] := by
    funext a
    change before a + pivotLimit 0 upper before d * d a = _
    rw [limit]
    fin_cases a <;> norm_num [d, triangle_direction, orientationSign, before]
  have newBasis : triangle.IsFeasibleTreeBasis keepSecondTree 0 upper supply after := by
    rw [← exchange_first]
    apply triangle.pivot_with_tree_blocker old entering_outside (by simp [firstTree]) false (moves false 0)
    change pivotLimit 0 upper before d = pivotSlack 0 upper before d 0
    rw [limit, slacks]
    rfl
  have newTreeCosts : triangle.TreePotential keepSecondTree cost newPot := by
    intro a ha
    fin_cases a
    · simp [keepSecondTree, Fin.ext_iff] at ha
    · norm_num [triangle, reduced_cost, cost, newPot]
    · norm_num [triangle, reduced_cost, cost, newPot]
  have newReduced : triangle.reduced_cost cost newPot 0 = -3 := by
    norm_num [triangle, reduced_cost, cost, newPot]
  have newCost : flow_cost cost after = 9 := by rw [actual]; norm_num [triangle_cost, cost]
  refine ⟨old, treeCosts, reduced, slacks, limit, onlyBlocker, actual, newBasis, newTreeCosts, newReduced, newCost, ?_⟩
  apply triangle.optimal_of_tree_basis_certificate newBasis newTreeCosts
  intro a outside
  fin_cases a
  · change (after 0 = 0 → 0 ≤ triangle.reduced_cost cost newPot 0) ∧
      (after 0 = upper 0 → triangle.reduced_cost cost newPot 0 ≤ 0)
    rw [newReduced, actual]
    norm_num [upper]
  · exact (outside (by simp [keepSecondTree])).elim
  · exact (outside (by simp [keepSecondTree])).elim

private theorem triangle_zero_flow (f : Fin 3 → ℝ)
    (feasible : triangle.FeasibleDemandFlow 0 (fun _ => 2) 0 f) : f = 0 := by
  have atFirst := feasible.2 0
  have atMiddle := feasible.2 1
  simp [triangle, divergence, outflow, inflow, Fin.sum_univ_three] at atFirst atMiddle
  have nonnegFirst := (feasible.1 0).1
  have nonnegLast := (feasible.1 2).1
  have z0 : f 0 = 0 := by
    change 0 ≤ f 2 at nonnegLast
    change 0 ≤ f 0 at nonnegFirst
    linarith
  have z1 : f 1 = 0 := by linarith
  have z2 : f 2 = 0 := by linarith
  funext a
  fin_cases a
  · exact z0
  · exact z1
  · exact z2

/-- Worked example 8.4: the original flow was already optimal, but only the
new tree potential gives the sign certificate.

Math Workspace anchor: h-819fddd36bb9a1c0 -/
theorem worked_example_84 :
    let cost : Fin 3 → ℝ := ![0, 0, -1]
    let upper : Fin 3 → ℝ := fun _ => 2
    let d := triangleDirection true
    let after := pivotedFlow 0 upper 0 d
    let newPot : Fin 3 → ℝ := ![0, -1, -1]
    triangle.IsFeasibleTreeBasis firstTree 0 upper 0 0 ∧ triangle.TreePotential firstTree cost 0 ∧
      (∀ g, triangle.FeasibleDemandFlow 0 upper 0 g → g = 0) ∧
      triangle.reduced_cost cost 0 2 = -1 ∧ pivotSlack 0 upper 0 d = ![0, 0, 2] ∧
      pivotLimit 0 upper 0 d = 0 ∧ after = 0 ∧
      triangle.IsFeasibleTreeBasis keepSecondTree 0 upper 0 after ∧
      triangle.TreePotential keepSecondTree cost newPot ∧ triangle.reduced_cost cost newPot 0 = 1 ∧
      (∀ g, triangle.FeasibleDemandFlow 0 upper 0 g → flow_cost cost after ≤ flow_cost cost g) := by
  intro cost upper d after newPot
  have old : triangle.IsFeasibleTreeBasis firstTree 0 upper 0 0 := by
    apply first_bounded _ (.inl rfl)
    apply triangle_feasible
    · intro a
      norm_num [upper]
    all_goals simp
  have treeCosts : triangle.TreePotential firstTree cost 0 := by
    intro a ha
    fin_cases a
    · norm_num [triangle, reduced_cost, cost]
    · norm_num [triangle, reduced_cost, cost]
    · simp [firstTree, Fin.ext_iff] at ha
  have reduced : triangle.reduced_cost cost 0 2 = -1 := by norm_num [triangle, reduced_cost, cost]
  have slacks : pivotSlack 0 upper 0 d = ![0, 0, 2] := by
    change pivotSlack 0 upper 0 (triangleDirection true) = _
    rw [triangle_slacks_forward]
    funext a
    fin_cases a <;> norm_num [upper]
  have limit : pivotLimit 0 upper 0 d = 0 := by
    change pivotLimit 0 upper 0 (triangleDirection true) = _
    rw [triangle_limit, slacks]
    norm_num [min_def]
  have actual : after = 0 := by simp [after, pivotedFlow, limit]
  have newBasis : triangle.IsFeasibleTreeBasis keepSecondTree 0 upper 0 after := by
    rw [← exchange_first]
    apply triangle.pivot_with_tree_blocker old entering_outside (by simp [firstTree]) true (moves true 0)
    change pivotLimit 0 upper 0 d = pivotSlack 0 upper 0 d 0
    rw [limit, slacks]
    rfl
  have newTreeCosts : triangle.TreePotential keepSecondTree cost newPot := by
    intro a ha
    fin_cases a
    · simp [keepSecondTree, Fin.ext_iff] at ha
    · norm_num [triangle, reduced_cost, cost, newPot]
    · norm_num [triangle, reduced_cost, cost, newPot]
  have newReduced : triangle.reduced_cost cost newPot 0 = 1 := by
    norm_num [triangle, reduced_cost, cost, newPot]
  refine ⟨old, treeCosts, triangle_zero_flow, reduced, slacks, limit, actual, newBasis, newTreeCosts,
    newReduced, ?_⟩
  apply triangle.optimal_of_tree_basis_certificate newBasis newTreeCosts
  intro a outside
  fin_cases a
  · change (after 0 = 0 → 0 ≤ triangle.reduced_cost cost newPot 0) ∧
      (after 0 = upper 0 → triangle.reduced_cost cost newPot 0 ≤ 0)
    rw [newReduced, actual]
    norm_num [upper]
  · exact (outside (by simp [keepSecondTree])).elim
  · exact (outside (by simp [keepSecondTree])).elim

end MathLibrary.NetworkFlow.NetworkSimplexTriangleExamples
