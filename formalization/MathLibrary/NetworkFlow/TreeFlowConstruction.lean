import MathLibrary.NetworkFlow.TreeBasisCertificates

/-! # The unique tree flow and its bridge-cut formula -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} (G : Network V E)

/-- Math Workspace anchor: h-ef11bea4abe312bc -/
theorem reachable_undirected_symm {allowed : Set E} {u v : V}
    (walk : G.UndirectedArcReachable allowed u v) : G.UndirectedArcReachable allowed v u := by
  induction walk with
  | refl => exact .refl
  | tail _ step back =>
      obtain ⟨e, mem, forward | reverse⟩ := step
      · exact (Relation.ReflTransGen.single (r := G.undirectedArcAdj allowed) ⟨e, mem, .inr forward⟩).trans back
      · exact (Relation.ReflTransGen.single (r := G.undirectedArcAdj allowed) ⟨e, mem, .inl reverse⟩).trans back

/-- Math Workspace anchor: h-ef11bea4abe312bc -/
theorem reachable_undirected_mono {allowed larger : Set E} (incl : allowed ⊆ larger) {u v : V}
    (walk : G.UndirectedArcReachable allowed u v) : G.UndirectedArcReachable larger u v := by
  induction walk with
  | refl => exact .refl
  | tail _ step walked =>
      obtain ⟨e, mem, ends⟩ := step
      exact walked.tail ⟨e, incl mem, ends⟩

variable [Fintype V]

/-- The vertices connected to the root by the specified original arc labels.

Math Workspace anchor: h-ef11bea4abe312bc -/
noncomputable def arcComponent (allowed : Set E) (root : V) : Finset V := by
  classical
  exact Finset.univ.filter (G.UndirectedArcReachable allowed root)

/-- Math Workspace anchor: h-ef11bea4abe312bc -/
theorem mem_arcComponent {allowed : Set E} {root v : V} :
    v ∈ G.arcComponent allowed root ↔ G.UndirectedArcReachable allowed root v := by
  classical
  simp [arcComponent]

/-- Math Workspace anchor: h-ef11bea4abe312bc -/
theorem arcComponent_closed {allowed : Set E} (root : V) {e : E} (mem : e ∈ allowed) :
    G.tail e ∈ G.arcComponent allowed root ↔ G.head e ∈ G.arcComponent allowed root := by
  rw [G.mem_arcComponent, G.mem_arcComponent]
  exact ⟨fun h => h.tail ⟨e, mem, .inl ⟨rfl, rfl⟩⟩,
    fun h => h.tail ⟨e, mem, .inr ⟨rfl, rfl⟩⟩⟩

variable [Fintype E] [DecidableEq V]

/-- If an inserted edge is the only possible crossing, its signed value equals
the net supply on its tail component.

Math Workspace anchor: h-ef11bea4abe312bc -/
theorem sum_divergence_arcComponent_insert {allowed : Set E} {e : E} {f : E → ℝ}
    (separate : ¬ G.UndirectedArcReachable allowed (G.tail e) (G.head e))
    (supported : ∀ a ∉ insert e allowed, f a = 0) :
    (∑ v ∈ G.arcComponent allowed (G.tail e), G.divergence f v) = f e := by
  classical
  let S := G.arcComponent allowed (G.tail e)
  have tailInside : G.tail e ∈ S := G.mem_arcComponent.mpr .refl
  have headOutside : G.head e ∉ S := fun inside => separate (G.mem_arcComponent.mp inside)
  have leaves : e ∈ G.leaving S := by simp [leaving, tailInside, headOutside]
  have leaveValue : ∑ a ∈ G.leaving S, f a = f e := by
    apply Finset.sum_eq_single_of_mem e leaves
    intro a crossing distinct
    apply supported a
    have shape : G.tail a ∈ S ∧ G.head a ∉ S := by simpa [leaving] using crossing
    rintro membership
    rcases Set.mem_insert_iff.mp membership with equal | original
    · exact distinct equal
    · exact shape.2 ((G.arcComponent_closed (G.tail e) original).mp shape.1)
  have enterValue : ∑ a ∈ G.entering S, f a = 0 := by
    apply Finset.sum_eq_zero
    intro a crossing
    apply supported a
    have shape : G.tail a ∉ S ∧ G.head a ∈ S := by simpa [entering] using crossing
    rintro membership
    rcases Set.mem_insert_iff.mp membership with equal | original
    · exact shape.1 (equal.symm ▸ tailInside)
    · exact shape.1 ((G.arcComponent_closed (G.tail e) original).mpr shape.2)
  change (∑ v ∈ S, G.divergence f v) = f e
  rw [G.sum_divergence_eq_cut, leaveValue, enterValue, sub_zero]

/-- The value on an original tree arc is its tail-side component's total net supply.

Math Workspace anchor: h-ef11bea4abe312bc -/
theorem bridge_flow_from_divergence {tree : Set E} (forest : G.UndirectedForest tree)
    {e : E} (mem : e ∈ tree) {f : E → ℝ} (supported : ∀ a ∉ tree, f a = 0) :
    f e = ∑ v ∈ G.arcComponent (tree \ {e}) (G.tail e), G.divergence f v := by
  symm
  apply G.sum_divergence_arcComponent_insert
  · intro walk
    exact forest e mem (G.reachable_undirected_symm walk)
  · intro a outside
    apply supported a
    intro belongs
    by_cases same : a = e
    · exact outside (Set.mem_insert_iff.mpr (.inl same))
    · exact outside (Set.mem_insert_iff.mpr (.inr ⟨belongs, by simpa using same⟩))

omit [Fintype V] in
private theorem divergence_finset_sum {I : Type*} (vertices : Finset I) (f : I → E → ℝ)
    (v : V) : G.divergence (∑ i ∈ vertices, f i) v = ∑ i ∈ vertices, G.divergence (f i) v := by
  classical
  induction vertices using Finset.induction_on with
  | empty => simp [divergence, outflow, inflow]
  | insert i indices outside previous =>
      rw [Finset.sum_insert outside, Finset.sum_insert outside]
      change G.divergence (fun e => f i e + (∑ a ∈ indices, f a) e) v = _
      rw [G.divergence_add, previous]

/-- A connected set of original arcs supports every real supply vector of total zero.

Math Workspace anchor: h-ef11bea4abe312bc -/
theorem exists_supported_flow_of_connected {allowed : Set E}
    (connected : ∀ u v, G.UndirectedArcReachable allowed u v)
    (root : V) (supply : V → ℝ) (balanced : ∑ v, supply v = 0) :
    ∃ f : E → ℝ, (∀ a ∉ allowed, f a = 0) ∧ ∀ v, G.divergence f v = supply v := by
  classical
  have unit (v : V) :
      ∃ f : E → ℝ, (∀ a ∉ allowed, f a = 0) ∧
        ∀ w, G.divergence f w = (if v = w then 1 else 0) - (if root = w then 1 else 0) :=
    G.exists_undirected_transport_direction (connected v root)
  choose routes property using unit
  refine ⟨∑ x, supply x • routes x, fun a outside => ?_, fun v => ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun x _ => by rw [(property x).1 a outside, mul_zero]
  · rw [G.divergence_finset_sum]
    simp only [G.divergence_smul, (property _).2, mul_sub, Finset.sum_sub_distrib]
    simp [mul_ite, balanced]

/-- The prescribed arc values, restricted to arcs outside the tree.

Math Workspace anchor: h-ef11bea4abe312bc -/
noncomputable def fixedNonTreeFlow (tree : Set E) (fixed : E → ℝ) : E → ℝ := by
  classical
  exact fun e => if e ∈ tree then 0 else fixed e

/-- Construct the real tree flow after subtracting the prescribed non-tree flow.
On each tree arc use the actual component cut after deletion of that arc.

Math Workspace anchor: h-ef11bea4abe312bc -/
noncomputable def fillTreeFlow (tree : Set E) (fixed : E → ℝ) (supply : V → ℝ) : E → ℝ := by
  classical
  exact fun e =>
    if e ∈ tree then
      ∑ v ∈ G.arcComponent (tree \ {e}) (G.tail e), (supply v - G.divergence (fixedNonTreeFlow tree fixed) v)
    else fixed e

/-- Math Workspace anchor: h-ef11bea4abe312bc -/
theorem fillTreeFlow_eq_of_divergence {tree : Set E} (forest : G.UndirectedForest tree)
    {fixed f : E → ℝ} {supply : V → ℝ} (outside : ∀ e ∉ tree, f e = fixed e)
    (net : ∀ v, G.divergence f v = supply v) : f = G.fillTreeFlow tree fixed supply := by
  classical
  let g := fixedNonTreeFlow tree fixed
  have supported : ∀ a ∉ tree, (f - g) a = 0 := by
    intro a ha
    simp [g, fixedNonTreeFlow, ha, outside a ha]
  funext e
  by_cases mem : e ∈ tree
  · have h := G.bridge_flow_from_divergence forest mem supported
    simpa [fillTreeFlow, mem, g, fixedNonTreeFlow, G.divergence_sub, net] using h
  · simp [fillTreeFlow, mem, outside e mem]

/-- The cut construction has the prescribed divergence and the prescribed
off-tree values. The unique solution need not satisfy the bounds.

Math Workspace anchor: h-ef11bea4abe312bc -/
theorem fillTreeFlow_correct {tree : Set E} (spanning : G.IsSpanningArcTree tree)
    (root : V) (fixed : E → ℝ) (supply : V → ℝ) (balanced : ∑ v, supply v = 0) :
    let f := G.fillTreeFlow tree fixed supply
    (∀ e ∉ tree, f e = fixed e) ∧ ∀ v, G.divergence f v = supply v := by
  classical
  let off := fixedNonTreeFlow tree fixed
  let residual : V → ℝ := fun v => supply v - G.divergence off v
  have total : ∑ v, residual v = 0 := by
    simp [residual, Finset.sum_sub_distrib, balanced, G.sum_divergence_eq_zero]
  obtain ⟨part, partOutside, partNet⟩ :=
    G.exists_supported_flow_of_connected spanning.connected root residual total
  have fixedValues : ∀ e ∉ tree, (off + part) e = fixed e := by
    intro e outside
    simp [off, fixedNonTreeFlow, outside, partOutside e outside]
  have net : ∀ v, G.divergence (off + part) v = supply v := by
    intro v
    change G.divergence (fun e => off e + part e) v = supply v
    rw [G.divergence_add, partNet]
    dsimp [residual]
    ring
  rw [← G.fillTreeFlow_eq_of_divergence spanning.forest fixedValues net]
  exact ⟨fixedValues, net⟩

/-- Math Workspace anchor: h-ef11bea4abe312bc -/
theorem existsUnique_fixed_tree_flow {tree : Set E} (spanning : G.IsSpanningArcTree tree)
    (root : V) (fixed : E → ℝ) (supply : V → ℝ) (balanced : ∑ v, supply v = 0) :
    ∃! f : E → ℝ, (∀ e ∉ tree, f e = fixed e) ∧ ∀ v, G.divergence f v = supply v :=
  ⟨G.fillTreeFlow tree fixed supply, G.fillTreeFlow_correct spanning root fixed supply balanced,
    fun _ properties => G.fillTreeFlow_eq_of_divergence spanning.forest properties.1 properties.2⟩

omit [Fintype V] in
/-- In the leaf equation the only remaining incident tree variable is determined
with the sign given by the original direction of its arc.

Math Workspace anchor: h-ef11bea4abe312bc -/
theorem supported_leaf_value {tree : Set E} {e : E} {leaf : V} {f : E → ℝ}
    (supported : ∀ a ∉ tree, f a = 0) (incident : G.tail e = leaf ∨ G.head e = leaf)
    (distinct : G.tail e ≠ G.head e)
    (other : ∀ a ∈ tree, a ≠ e → G.tail a ≠ leaf ∧ G.head a ≠ leaf) :
    f e = if G.tail e = leaf then G.divergence f leaf else -G.divergence f leaf := by
  classical
  have evaluate (ends : E → V) (absent : ∀ a ∈ tree, a ≠ e → ends a ≠ leaf) :
      (∑ a, if ends a = leaf then f a else 0) = if ends e = leaf then f e else 0 := by
    rw [Fintype.sum_eq_single e]
    intro a different
    by_cases mem : a ∈ tree
    · simp [absent a mem different]
    · simp [supported a mem]
  rw [divergence, outflow, inflow,
    evaluate G.tail (fun a ha different => (other a ha different).1),
    evaluate G.head (fun a ha different => (other a ha different).2)]
  rcases incident with tail | head
  · have notHead : G.head e ≠ leaf := fun h => distinct (tail.trans h.symm)
    simp [tail, notHead]
  · have notTail : G.tail e ≠ leaf := fun h => distinct (h.trans head.symm)
    simp [notTail, head]

omit [Fintype V] in
/-- Erasing a fixed leaf arc removes precisely its signed contribution from the
specified net supply. The remaining vector is supported on the erased forest.

Math Workspace anchor: h-ef11bea4abe312bc -/
theorem erase_leaf_flow [DecidableEq E] {tree : Set E} {e : E} {leaf : V} {f : E → ℝ}
    (supported : ∀ a ∉ tree, f a = 0) (incident : G.tail e = leaf ∨ G.head e = leaf)
    (distinct : G.tail e ≠ G.head e)
    (other : ∀ a ∈ tree, a ≠ e → G.tail a ≠ leaf ∧ G.head a ≠ leaf) :
    let amount := if G.tail e = leaf then G.divergence f leaf else -G.divergence f leaf
    let fixed : E → ℝ := fun a => if a = e then amount else 0
    (∀ a ∉ tree \ {e}, (f - fixed) a = 0) ∧
      (∀ v, G.divergence (f - fixed) v = G.divergence f v - G.divergence fixed v) ∧
      G.divergence (f - fixed) leaf = 0 := by
  classical
  let amount := if G.tail e = leaf then G.divergence f leaf else -G.divergence f leaf
  let fixed : E → ℝ := fun a => if a = e then amount else 0
  have value : f e = amount := G.supported_leaf_value supported incident distinct other
  have zeroOutside (a : E) (outside : a ∉ tree \ {e}) : (f - fixed) a = 0 := by
    by_cases same : a = e
    · subst a
      simp [fixed, value]
    · have notTree : a ∉ tree := fun h => outside ⟨h, by simpa using same⟩
      simp [fixed, same, supported a notTree]
  refine ⟨zeroOutside, G.divergence_sub f fixed, ?_⟩
  have endpoint_zero (ends : E → V) (absent : ∀ a ∈ tree, a ≠ e → ends a ≠ leaf) :
      (∑ a, if ends a = leaf then (f - fixed) a else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    by_cases h : a ∈ tree \ {e}
    · have different : a ≠ e := by simpa using h.2
      simp [absent a h.1 different]
    · simp [zeroOutside a h]
  change G.divergence (f - fixed) leaf = 0
  rw [divergence, outflow, inflow,
    endpoint_zero G.tail (fun a ha different => (other a ha different).1),
    endpoint_zero G.head (fun a ha different => (other a ha different).2), sub_zero]

/-- An edge joining two different components preserves the labelled forest.

Math Workspace anchor: h-ef11bea4abe312bc -/
theorem forest_insert_of_separate {tree : Set E} (forest : G.UndirectedForest tree) {e : E}
    (separate : ¬ G.UndirectedArcReachable tree (G.tail e) (G.head e)) :
    G.UndirectedForest (insert e tree) := by
  refine (G.undirectedForest_iff_balanced_directions_zero _).mpr ?_
  intro f direction
  have edgeZero : f e = 0 := by
    rw [← G.sum_divergence_arcComponent_insert separate direction.1]
    simp [direction.2]
  apply G.balanced_direction_eq_zero_of_forest forest
  refine ⟨fun a outside => ?_, direction.2⟩
  by_cases equal : a = e
  · simpa [equal] using edgeZero
  · exact direction.1 a (by simp [equal, outside])

/-- Extend any labelled forest to a spanning tree of the connected original graph.

Math Workspace anchor: h-ef11bea4abe312bc -/
theorem exists_spanning_tree_extension
    (connected : ∀ u v, G.UndirectedArcReachable Set.univ u v)
    {tree : Set E} (forest : G.UndirectedForest tree) :
    ∃ larger : Set E, tree ⊆ larger ∧ G.IsSpanningArcTree larger := by
  classical
  have process (arcs : Finset E) {t : Set E} (acyclic : G.UndirectedForest t) :
      ∃ larger : Set E, t ⊆ larger ∧ G.UndirectedForest larger ∧
        ∀ a ∈ arcs, G.UndirectedArcReachable larger (G.tail a) (G.head a) := by
    induction arcs using Finset.induction_on generalizing t with
    | empty => exact ⟨t, Set.Subset.rfl, acyclic, by simp⟩
    | insert e remaining _ previous =>
        by_cases joined : G.UndirectedArcReachable t (G.tail e) (G.head e)
        · obtain ⟨larger, incl, noCycle, covers⟩ := previous acyclic
          refine ⟨larger, incl, noCycle, fun a membership => ?_⟩
          rcases Finset.mem_insert.mp membership with rfl | other
          · exact G.reachable_undirected_mono incl joined
          · exact covers a other
        · obtain ⟨larger, incl, noCycle, covers⟩ := previous (G.forest_insert_of_separate acyclic joined)
          refine ⟨larger, (Set.subset_insert e t).trans incl, noCycle, fun a membership => ?_⟩
          rcases Finset.mem_insert.mp membership with rfl | other
          · exact .single ⟨a, incl (Set.mem_insert a t), .inl ⟨rfl, rfl⟩⟩
          · exact covers a other
  obtain ⟨larger, incl, noCycle, covers⟩ := process Finset.univ forest
  refine ⟨larger, incl, ⟨noCycle, fun u v => ?_⟩⟩
  have walk := connected u v
  induction walk with
  | refl => exact .refl
  | tail _ step walked =>
      obtain ⟨e, _, ⟨tail, head⟩ | ⟨tail, head⟩⟩ := step
      · exact walked.trans (by simpa only [tail, head] using covers e (Finset.mem_univ e))
      · exact walked.trans (by simpa only [tail, head] using
          G.reachable_undirected_symm (covers e (Finset.mem_univ e)))

/-- Every extreme point in the bounded flow polytope admits a feasible tree basis.

Math Workspace anchor: h-ef11bea4abe312bc -/
theorem extreme_has_feasible_tree_basis
    (connected : ∀ u v, G.UndirectedArcReachable Set.univ u v)
    {lower upper f : E → ℝ} {supply : V → ℝ}
    (feasible : f ∈ G.flowPolytope lower upper supply)
    (extreme : f ∈ (G.flowPolytope lower upper supply).extremePoints ℝ) :
    ∃ tree : Set E, G.IsFeasibleTreeBasis tree lower upper supply f := by
  have forest := (G.extreme_iff_free_arcs_forest feasible).mp extreme
  obtain ⟨tree, incl, span⟩ := G.exists_spanning_tree_extension connected forest
  refine ⟨tree, span, feasible, fun e outside => ?_⟩
  have bounds := feasible.1 e
  by_contra! none
  exact outside (incl ⟨lt_of_le_of_ne bounds.1 none.1.symm, lt_of_le_of_ne bounds.2 none.2⟩)

end MathLibrary.NetworkFlow.Network
