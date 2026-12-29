import MathLibrary.NetworkFlow.TreeBasisStateCount
import MathLibrary.NetworkFlow.NetworkSimplexTriangleExamples

/-! # Strict descent and the finite bound for a nondegenerate simplex run -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (G : Network V E)

/-- A genuine change of a feasible tree state uses the actual fundamental
direction, maximal step, and one of the original tree/mark update rules.

Math Workspace anchor: h-e99c93926beb54e7 -/
def IsNetworkSimplexStep (lower upper cost : E → ℝ) (tree nextTree : Finset E)
    (flow nextFlow : E → ℝ) : Prop :=
  ∃ entering forward potential, entering ∉ tree ∧ G.TreePotential (↑tree : Set E) cost potential ∧
    G.ImprovingEnteringDirection lower upper cost flow potential entering forward ∧
    let d := G.fundamentalDirection (↑tree : Set E) entering forward
    let θ := pivotLimit lower upper flow d
    nextFlow = pivotedFlow lower upper flow d ∧
      ((nextTree = tree ∧ θ = pivotSlack lower upper flow d entering ∧
          ∀ a ∈ tree, d a ≠ 0 → θ ≠ pivotSlack lower upper flow d a) ∨
       ∃ a ∈ tree, d a ≠ 0 ∧ θ = pivotSlack lower upper flow d a ∧
         nextTree = insert entering (tree.erase a))

/-- A negative reduced cost in an admissible entering orientation always admits
a next feasible tree state.

Math Workspace anchor: h-e99c93926beb54e7 -/
theorem exists_network_simplex_successor {lower upper cost flow : E → ℝ} {supply potential : V → ℝ}
    {tree : Finset E} (basis : G.IsFeasibleTreeBasis (↑tree : Set E) lower upper supply flow)
    (treeCosts : G.TreePotential (↑tree : Set E) cost potential) {entering : E}
    (outside : entering ∉ tree) {forward : Bool}
    (improving : G.ImprovingEnteringDirection lower upper cost flow potential entering forward) :
    ∃ nextTree nextFlow,
      G.IsNetworkSimplexStep lower upper cost tree nextTree flow nextFlow ∧
        G.IsFeasibleTreeBasis (↑nextTree : Set E) lower upper supply nextFlow := by
  let d := G.fundamentalDirection (↑tree : Set E) entering forward
  let θ := pivotLimit lower upper flow d
  let nextFlow := pivotedFlow lower upper flow d
  by_cases hasTree : ∃ a ∈ tree, d a ≠ 0 ∧ θ = pivotSlack lower upper flow d a
  · obtain ⟨a, ha, used, hit⟩ := hasTree
    let nextTree := insert entering (tree.erase a)
    have feasible := G.pivot_with_tree_blocker basis outside ha forward used hit
    refine ⟨nextTree, nextFlow,
      ⟨entering, forward, potential, outside, treeCosts, improving, rfl, .inr ⟨a, ha, used, hit, rfl⟩⟩, ?_⟩
    simpa [nextTree, Finset.coe_insert, Finset.coe_erase] using feasible
  · have entryHit : θ = pivotSlack lower upper flow d entering :=
      (G.fundamental_pivot_blocker_cases basis outside forward).resolve_left hasTree
    have none (a : E) (ha : a ∈ tree) (moves : d a ≠ 0) : θ ≠ pivotSlack lower upper flow d a :=
      fun hit => hasTree ⟨a, ha, moves, hit⟩
    exact ⟨tree, nextFlow, ⟨entering, forward, potential, outside, treeCosts, improving, rfl,
      .inl ⟨rfl, entryHit, none⟩⟩, (G.pivot_flip_entering_bound basis outside improving entryHit).2⟩

/-- If all tree arcs are strictly between their bounds, the actual bottleneck
in an improving entering direction is positive.

Math Workspace anchor: h-e99c93926beb54e7 -/
theorem pivot_limit_pos_of_tree_interior {lower upper cost flow : E → ℝ} {supply potential : V → ℝ}
    {tree : Finset E} (basis : G.IsFeasibleTreeBasis (↑tree : Set E) lower upper supply flow)
    {entering : E} (outside : entering ∉ tree) {forward : Bool}
    (improving : G.ImprovingEnteringDirection lower upper cost flow potential entering forward)
    (strict : ∀ a, lower a < upper a)
    (interior : ∀ a ∈ tree, lower a < flow a ∧ flow a < upper a) :
    0 < pivotLimit lower upper flow (G.fundamentalDirection (↑tree : Set E) entering forward) := by
  classical
  let d := G.fundamentalDirection (↑tree : Set E) entering forward
  have direction : G.BalancedDirection (insert entering (↑tree : Set E)) d :=
    (G.fundamental_direction_correct basis.spanning outside forward).1
  obtain ⟨a, moving, hit⟩ :=
    (G.fundamental_pivot_bottleneck basis.spanning basis.feasible outside forward).2.2.2
  change 0 < pivotLimit lower upper flow d
  rw [hit]
  by_cases isEntry : a = entering
  · subst a
    exact G.entering_pivot_slack_pos basis outside improving (strict entering)
  · have onTree : a ∈ tree := by
      by_contra absent
      exact moving (direction.1 a (by simp [isEntry, absent]))
    unfold pivotSlack
    split_ifs
    · exact sub_pos.mpr (interior a onTree).2
    · exact sub_pos.mpr (interior a onTree).1

/-- The strict objective descent in exercise 8.5 holds for every actual pivot
under its stated nondegeneracy condition.

Math Workspace anchor: h-e99c93926beb54e7 -/
theorem network_simplex_step_strict_descent {lower upper cost flow nextFlow : E → ℝ} {supply : V → ℝ}
    {tree nextTree : Finset E}
    (basis : G.IsFeasibleTreeBasis (↑tree : Set E) lower upper supply flow)
    (strict : ∀ a, lower a < upper a)
    (interior : ∀ a ∈ tree, lower a < flow a ∧ flow a < upper a)
    (step : G.IsNetworkSimplexStep lower upper cost tree nextTree flow nextFlow) :
    flow_cost cost nextFlow < flow_cost cost flow := by
  obtain ⟨entering, forward, p, outside, treeCosts, improving, after, _⟩ := step
  rw [after]
  exact G.fundamental_pivot_improves_of_pos basis.spanning treeCosts outside improving
    (G.pivot_limit_pos_of_tree_interior basis outside improving strict interior)

/-- A run of genuine pivots through nondegenerate tree states cannot revisit
an encoded state. Its number of visited states is bounded by the binomial count
of spanning-tree label choices and the binary bound marks.

Math Workspace anchor: h-e99c93926beb54e7 -/
theorem nondegenerate_network_simplex_state_bound (root : V)
    {lower upper cost : E → ℝ} {supply : V → ℝ} (strict : ∀ a, lower a < upper a)
    {steps : ℕ} (trees : Fin (steps + 1) → Finset E) (flows : Fin (steps + 1) → E → ℝ)
    (basis : ∀ i, G.IsFeasibleTreeBasis (↑(trees i) : Set E) lower upper supply (flows i))
    (interior : ∀ i a, a ∈ trees i → lower a < flows i a ∧ flows i a < upper a)
    (pivots : ∀ i : Fin steps,
      G.IsNetworkSimplexStep lower upper cost (trees i.castSucc) (trees i.succ) (flows i.castSucc) (flows i.succ)) :
    steps + 1 ≤ (Fintype.card E).choose (Fintype.card V - 1) *
      2 ^ (Fintype.card E + 1 - Fintype.card V) := by
  classical
  let score : Fin (steps + 1) → ℝ := fun i => flow_cost cost (flows i)
  have descent : StrictAnti score := Fin.strictAnti_iff_succ_lt.mpr
    fun i => G.network_simplex_step_strict_descent (basis i.castSucc) strict (interior i.castSucc) (pivots i)
  let code (i : Fin (steps + 1)) := G.encodeTreeBasis root (trees i) (basis i)
  have injective : Function.Injective code := by
    intro i j equal
    have same := G.equal_flow_of_equal_tree_basis_code root (basis i) (basis j) equal
    exact descent.injective (congrArg (flow_cost cost) same)
  have bound := Fintype.card_le_of_injective code injective
  rw [Fintype.card_fin, card_tree_basis_codes] at bound
  have positive : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
  have exponent : Fintype.card E - (Fintype.card V - 1) =
      Fintype.card E + 1 - Fintype.card V := by omega
  rwa [exponent] at bound

/-- If the algorithm cannot take a genuine step, the available normalized tree
potential supplies the stopping certificate.

Math Workspace anchor: h-e99c93926beb54e7 -/
theorem terminal_network_simplex_basis_optimal (root : V) {lower upper cost flow : E → ℝ} {supply : V → ℝ}
    {tree : Finset E} (basis : G.IsFeasibleTreeBasis (↑tree : Set E) lower upper supply flow)
    (terminal : ¬ ∃ nextTree nextFlow,
      G.IsNetworkSimplexStep lower upper cost tree nextTree flow nextFlow ∧
        G.IsFeasibleTreeBasis (↑nextTree : Set E) lower upper supply nextFlow) :
    ∀ g, G.FeasibleDemandFlow lower upper supply g → flow_cost cost flow ≤ flow_cost cost g := by
  obtain ⟨potential, ⟨_, treeCosts⟩, _⟩ :=
    G.existsUnique_normalized_tree_potential basis.spanning root cost
  apply G.optimal_of_tree_basis_certificate basis treeCosts
  intro a outside
  by_contra bad
  obtain ⟨forward, improving⟩ := G.improving_direction_of_bad_sign bad
  exact terminal (G.exists_network_simplex_successor basis treeCosts outside improving)

end MathLibrary.NetworkFlow.Network

namespace MathLibrary.NetworkFlow.NetworkSimplexTriangleExamples

open Network

/-- The original degenerate example violates the strict-interior hypothesis
and its genuine pivot leaves the objective unchanged.

Math Workspace anchor: h-e99c93926beb54e7 -/
theorem exercise_85_degenerate_example :
    ¬ (∀ a ∈ firstTree, (0 : ℝ) < (0 : Fin 3 → ℝ) a ∧ (0 : Fin 3 → ℝ) a < 2) ∧
      pivotLimit 0 (fun _ => 2) 0 (triangleDirection true) = 0 ∧
      flow_cost ![0, 0, -1] (pivotedFlow 0 (fun _ => 2) 0 (triangleDirection true)) =
        flow_cost (E := Fin 3) ![0, 0, -1] 0 := by
  obtain ⟨_, _, _, _, _, zero, unchanged, _, _, _, _⟩ := worked_example_84
  refine ⟨?_, zero, congrArg (flow_cost ![0, 0, -1]) unchanged⟩
  intro interior
  have contradiction := (interior 0 (by simp [firstTree])).1
  exact (lt_irrefl (0 : ℝ)) contradiction

end MathLibrary.NetworkFlow.NetworkSimplexTriangleExamples
