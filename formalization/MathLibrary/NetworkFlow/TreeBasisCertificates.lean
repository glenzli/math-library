import MathLibrary.NetworkFlow.FreeArcForest

/-! # Normalized tree potentials and the tree basis stopping certificate -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} (G : Network V E)

/-- Connected and acyclic after forgetting orientation, with original arc identities
retained in the reachability relation.

Math Workspace anchor: h-69d0d911612b379b -/
structure IsSpanningArcTree (tree : Set E) : Prop where
  forest : G.UndirectedForest tree
  connected : ∀ u v, G.UndirectedArcReachable tree u v

/-- A tree potential makes every tree arc's reduced cost zero.

Math Workspace anchor: h-69d0d911612b379b -/
def TreePotential (tree : Set E) (cost : E → ℝ) (potential : V → ℝ) : Prop :=
  ∀ e ∈ tree, G.reduced_cost cost potential e = 0

/-- A uniform shift preserves each reduced cost, including the costs outside the tree.

Math Workspace anchor: h-69d0d911612b379b -/
theorem reduced_cost_shift (cost : E → ℝ) (potential : V → ℝ) (shift : ℝ) (e : E) :
    G.reduced_cost cost (fun v => potential v + shift) e =
      G.reduced_cost cost potential e := by
  simp only [reduced_cost]
  ring

/-- The difference of two tree potentials is constant on the connected tree.

Math Workspace anchor: h-69d0d911612b379b -/
theorem tree_potential_difference {tree : Set E} (spanning : G.IsSpanningArcTree tree)
    {cost : E → ℝ} {p q : V → ℝ} (hp : G.TreePotential tree cost p)
    (hq : G.TreePotential tree cost q) (u v : V) : p v - q v = p u - q u := by
  have walk := spanning.connected u v
  induction walk with
  | refl => rfl
  | tail _ step ih =>
      obtain ⟨e, he, ⟨tail, head⟩ | ⟨tail, head⟩⟩ := step
      all_goals
        have first := hp e he
        have second := hq e he
        simp only [reduced_cost, tail, head] at first second
        linarith

variable [Fintype E] [DecidableEq V]

private theorem supported_divergence_unique [Fintype V] {tree : Set E}
    (forest : G.UndirectedForest tree) {f g : E → ℝ}
    (offTree : ∀ e ∉ tree, f e = g e)
    (same : ∀ v, G.divergence f v = G.divergence g v) : f = g := by
  have difference : G.BalancedDirection tree (f - g) := by
    refine ⟨fun e he => sub_eq_zero.mpr (offTree e he), fun v => ?_⟩
    rw [G.divergence_sub, same, sub_self]
  exact sub_eq_zero.mp (G.balanced_direction_eq_zero_of_forest forest difference)

private theorem divergence_unit [DecidableEq E] (e : E) (v : V) :
    G.divergence (fun a => if a = e then 1 else 0) v =
      (if G.tail e = v then 1 else 0) - (if G.head e = v then 1 else 0) := by
  have endpoint_sum (endpoint : E → V) :
      (∑ a, if endpoint a = v then (if a = e then (1 : ℝ) else 0) else 0) =
        (if endpoint e = v then 1 else 0) := by
    rw [Fintype.sum_eq_single e]
    · simp
    · intro a other
      simp [other]
  simp only [divergence, outflow, inflow, endpoint_sum]

private theorem flow_cost_unit_add [DecidableEq E] (cost f : E → ℝ) (e : E) :
    flow_cost cost (f + fun a => if a = e then 1 else 0) =
      flow_cost cost f + cost e := by
  simp only [flow_cost, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_eq_single e]
  · simp
  · intro a other
    simp [other]

/-- Root-normalized tree potentials exist and are unique. The signed unit transport
from the root along the tree gives the potential by its cost.

Math Workspace anchor: h-69d0d911612b379b -/
theorem existsUnique_normalized_tree_potential [Fintype V] {tree : Set E}
    (spanning : G.IsSpanningArcTree tree) (root : V) (cost : E → ℝ) :
    ∃! p : V → ℝ, p root = 0 ∧ G.TreePotential tree cost p := by
  classical
  have family (v : V) :
      ∃ d : E → ℝ, (∀ a ∉ tree, d a = 0) ∧
        ∀ w, G.divergence d w = (if root = w then 1 else 0) - (if v = w then 1 else 0) :=
    G.exists_undirected_transport_direction (spanning.connected root v)
  choose route facts using family
  have rootZero : route root = 0 := by
    apply G.balanced_direction_eq_zero_of_forest spanning.forest
    exact ⟨(facts root).1, fun w => ((facts root).2 w).trans (sub_self _)⟩
  have extend (e : E) (he : e ∈ tree) :
      route (G.head e) = route (G.tail e) + (fun a => if a = e then 1 else 0) := by
    apply G.supported_divergence_unique spanning.forest
    · intro a outside
      have different : a ≠ e := fun same => outside (same.symm ▸ he)
      simp [different, (facts (G.head e)).1 a outside, (facts (G.tail e)).1 a outside]
    · intro w
      change G.divergence (route (G.head e)) w =
        G.divergence (fun a => route (G.tail e) a + (if a = e then 1 else 0)) w
      rw [G.divergence_add, G.divergence_unit, (facts (G.head e)).2, (facts (G.tail e)).2]
      ring
  let potential : V → ℝ := fun v => flow_cost cost (route v)
  have atRoot : potential root = 0 := by simp [potential, rootZero, flow_cost]
  have onTree : G.TreePotential tree cost potential := by
    intro e he
    change cost e + flow_cost cost (route (G.tail e)) - flow_cost cost (route (G.head e)) = 0
    rw [extend e he, flow_cost_unit_add]
    ring
  refine ⟨potential, ⟨atRoot, onTree⟩, fun other h => ?_⟩
  funext v
  have equalDiff := G.tree_potential_difference spanning h.2 onTree root v
  rw [h.1, atRoot, sub_self] at equalDiff
  exact sub_eq_zero.mp equalDiff

/-- A feasible tree basis fixes every arc outside a spanning tree at one of its
bounds. Tree arcs can themselves be at a bound.

Math Workspace anchor: h-89ba7fffcf115dd8 -/
structure IsFeasibleTreeBasis (tree : Set E) (lower upper : E → ℝ)
    (supply : V → ℝ) (flow : E → ℝ) : Prop where
  spanning : G.IsSpanningArcTree tree
  feasible : G.FeasibleDemandFlow lower upper supply flow
  nonTreeBounds : ∀ e ∉ tree, flow e = lower e ∨ flow e = upper e

/-- Proposition 8.2. Signs on the non-tree arcs, together with zero reduced costs
on the tree, certify a global optimum among all feasible demand flows.

Math Workspace anchor: h-89ba7fffcf115dd8 -/
theorem optimal_of_tree_basis_certificate [Fintype V] {tree : Set E}
    {lower upper cost flow : E → ℝ} {supply potential : V → ℝ}
    (basis : G.IsFeasibleTreeBasis tree lower upper supply flow)
    (treeCosts : G.TreePotential tree cost potential)
    (outside : ∀ e ∉ tree, (flow e = lower e → 0 ≤ G.reduced_cost cost potential e) ∧
      (flow e = upper e → G.reduced_cost cost potential e ≤ 0)) :
    ∀ competitor, G.FeasibleDemandFlow lower upper supply competitor →
      flow_cost cost flow ≤ flow_cost cost competitor := by
  apply G.optimal_of_residual_reduced_costs basis.feasible
  rw [G.residual_reduced_costs_iff_signs]
  intro e
  by_cases onTree : e ∈ tree
  · rw [treeCosts e onTree]
    simp
  · obtain lowerBound | upperBound := basis.nonTreeBounds e onTree
    · refine ⟨fun _ => (outside e onTree).1 lowerBound, fun live => ?_⟩
      exact (ne_of_lt live lowerBound.symm).elim
    · refine ⟨fun live => ?_, fun _ => (outside e onTree).2 upperBound⟩
      exact (ne_of_lt live upperBound).elim

end MathLibrary.NetworkFlow.Network
