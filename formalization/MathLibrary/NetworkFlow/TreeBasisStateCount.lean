import MathLibrary.NetworkFlow.TreeFlowConstruction
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Counting labelled tree bases using the cardinality of a Mathlib tree -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.Network

variable {V E : Type*} (G : Network V E)

/-- The simple graph of a labelled forest. A loop is impossible in the forest;
distinct forest labels also cannot have the same unordered endpoints.

Math Workspace anchor: h-e99c93926beb54e7 -/
def forestSimpleGraph (tree : Set E) (forest : G.UndirectedForest tree) : SimpleGraph V where
  Adj := G.undirectedArcAdj tree
  symm := by
    intro u v adj
    rcases adj with ⟨e, he, forward | reverse⟩
    · exact ⟨e, he, .inr forward⟩
    · exact ⟨e, he, .inl reverse⟩
  loopless := ⟨by
    intro v adj
    rcases adj with ⟨e, he, forward | reverse⟩
    all_goals
      have same : G.head e = G.tail e := by aesop
      exact forest e he (by rw [same])⟩

/-- No two labels in the forest collapse to the same unoriented edge.

Math Workspace anchor: h-e99c93926beb54e7 -/
theorem forest_edge_label_injective {tree : Set E} (forest : G.UndirectedForest tree)
    {a b : E} (ha : a ∈ tree) (hb : b ∈ tree)
    (equal : s(G.tail a, G.head a) = s(G.tail b, G.head b)) : a = b := by
  by_contra different
  apply forest a ha
  have bAllowed : b ∈ tree \ {a} := ⟨hb, by simpa using (fun h : b = a => different h.symm)⟩
  rcases Sym2.eq_iff.mp equal with ⟨tail, head⟩ | ⟨tail, head⟩
  · exact .single ⟨b, bAllowed, .inr ⟨tail.symm, head.symm⟩⟩
  · exact .single ⟨b, bAllowed, .inl ⟨head.symm, tail.symm⟩⟩

/-- The labelled spanning tree becomes a genuine Mathlib simple-graph tree.

Math Workspace anchor: h-e99c93926beb54e7 -/
theorem spanning_arc_tree_isTree {tree : Set E} (spanning : G.IsSpanningArcTree tree)
    (root : V) : (G.forestSimpleGraph tree spanning.forest).IsTree := by
  let H := G.forestSimpleGraph tree spanning.forest
  change H.IsTree
  haveI : Nonempty V := ⟨root⟩
  have connected : H.Connected :=
    SimpleGraph.Connected.mk (fun u v => (H.reachable_iff_reflTransGen u v).mpr (spanning.connected u v))
  refine ⟨connected, ?_⟩
  apply H.isAcyclic_iff_forall_adj_isBridge.mpr
  have eachEdge (a : E) (ha : a ∈ tree) : H.IsBridge s(G.tail a, G.head a) := by
    apply (H.isBridge_iff).mpr
    refine ⟨⟨a, ha, .inl ⟨rfl, rfl⟩⟩, fun route => ?_⟩
    let removed := H.deleteEdges {s(G.tail a, G.head a)}
    change removed.Reachable (G.tail a) (G.head a) at route
    have walk := (removed.reachable_iff_reflTransGen (G.tail a) (G.head a)).mp route
    have lift {u v : V} (walk : Relation.ReflTransGen removed.Adj u v) :
        G.UndirectedArcReachable (tree \ {a}) u v := by
      induction walk with
      | refl => exact .refl
      | tail _ step previous =>
          have checked := SimpleGraph.deleteEdges_adj.mp step
          obtain ⟨b, hb, endpoints⟩ := checked.1
          have unequal : b ≠ a := by
            intro h
            subst b
            exact checked.2 (Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr endpoints).symm)
          exact previous.tail ⟨b, ⟨hb, by simpa using unequal⟩, endpoints⟩
    exact spanning.forest a ha (G.reachable_undirected_symm (lift walk))
  intro u v adjacent
  obtain ⟨a, ha, ends⟩ := adjacent
  have endpoints := Sym2.eq_iff.mpr ends
  exact endpoints ▸ eachEdge a ha

variable [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
/-- A labelled spanning tree has exactly one fewer original arcs than vertices.
The edge labels are put in bijection with the edge set before applying Mathlib's
simple-tree edge count.

Math Workspace anchor: h-e99c93926beb54e7 -/
theorem spanning_arc_tree_card {tree : Finset E} (spanning : G.IsSpanningArcTree (↑tree : Set E))
    (root : V) : tree.card = Fintype.card V - 1 := by
  classical
  let H := G.forestSimpleGraph (↑tree : Set E) spanning.forest
  let edges : tree → H.edgeSet := fun a =>
    ⟨s(G.tail a.1, G.head a.1), (SimpleGraph.mem_edgeSet (G := H)).mpr ⟨a.1, a.2, .inl ⟨rfl, rfl⟩⟩⟩
  have inj : Function.Injective edges := by
    intro a b equal
    apply Subtype.ext
    exact G.forest_edge_label_injective spanning.forest a.2 b.2 (congrArg Subtype.val equal)
  have surj : Function.Surjective edges := by
    intro e
    obtain ⟨⟨u, v⟩, endpoints⟩ := Sym2.mk_surjective e.1
    change s(u, v) = e.1 at endpoints
    have member : s(u, v) ∈ H.edgeSet := by rw [endpoints]; exact e.2
    have adj := (SimpleGraph.mem_edgeSet (G := H)).mp member
    obtain ⟨a, ha, orientation⟩ := adj
    refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
    exact (Sym2.eq_iff.mpr orientation).trans endpoints
  have cardEquiv := Fintype.card_congr (Equiv.ofBijective edges ⟨inj, surj⟩)
  have cardTree := (G.spanning_arc_tree_isTree spanning root).card_edgeFinset
  change H.edgeFinset.card + 1 = Fintype.card V at cardTree
  rw [← SimpleGraph.card_edgeSet (G := H), ← cardEquiv] at cardTree
  have h : tree.card + 1 = Fintype.card V := by simpa using cardTree
  omega

/-- Codes consist of a subset of exactly the tree's cardinality and one bound
bit for each original arc outside it.

Math Workspace anchor: h-e99c93926beb54e7 -/
abbrev TreeBasisCode (E : Type*) [Fintype E] [DecidableEq E] (treeSize : ℕ) :=
  Σ t : (Finset.univ : Finset E).powersetCard treeSize, {e : E // e ∉ t.1} → Bool

/-- Math Workspace anchor: h-e99c93926beb54e7 -/
theorem card_tree_basis_codes (treeSize : ℕ) :
    Fintype.card (TreeBasisCode E treeSize) =
      (Fintype.card E).choose treeSize * 2 ^ (Fintype.card E - treeSize) := by
  classical
  have each (t : (Finset.univ : Finset E).powersetCard treeSize) :
      Fintype.card ({e : E // e ∉ t.1} → Bool) = 2 ^ (Fintype.card E - treeSize) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl]
    have size : t.1.card = treeSize := (Finset.mem_powersetCard.mp t.2).2
    simp [size]
  unfold TreeBasisCode
  rw [Fintype.card_sigma]
  simp [each, Finset.card_powersetCard]

variable [DecidableEq V]

/-- Encode the labels of the actual tree and the selected bound of each arc
outside it. Bound bits are sufficient even when a tree arc is tight.

Math Workspace anchor: h-e99c93926beb54e7 -/
noncomputable def encodeTreeBasis (root : V) (tree : Finset E) {lower upper flow : E → ℝ}
    {supply : V → ℝ} (basis : G.IsFeasibleTreeBasis (↑tree : Set E) lower upper supply flow) :
    TreeBasisCode E (Fintype.card V - 1) := by
  classical
  exact ⟨⟨tree, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, G.spanning_arc_tree_card basis.spanning root⟩⟩,
    fun e => decide (flow e.1 = upper e.1)⟩

/-- A code determines the flow, using the already verified tree-flow
reconstruction theorem after recovering the off-tree values.

Math Workspace anchor: h-e99c93926beb54e7 -/
theorem equal_flow_of_equal_tree_basis_code (root : V)
    {t u : Finset E} {lower upper f g : E → ℝ} {supply : V → ℝ}
    (first : G.IsFeasibleTreeBasis (↑t : Set E) lower upper supply f)
    (second : G.IsFeasibleTreeBasis (↑u : Set E) lower upper supply g)
    (equal : G.encodeTreeBasis root t first = G.encodeTreeBasis root u second) :
    f = g := by
  classical
  have trees : t = u := congrArg (fun code => code.1.1) equal
  subst u
  have bitsEq : (fun e : {e // e ∉ t} => decide (f e.1 = upper e.1)) =
      (fun e : {e // e ∉ t} => decide (g e.1 = upper e.1)) := by
    exact eq_of_heq (Sigma.mk.inj_iff.mp equal).2
  have recover (x l h : ℝ) (atBound : x = l ∨ x = h) :
      x = if (decide (x = h) : Bool) then h else l := by
    by_cases high : x = h
    · simp [high]
    · simpa [high] using atBound.resolve_right high
  have offTree (a : E) (ha : a ∉ t) : g a = f a := by
    have same := congrFun bitsEq ⟨a, ha⟩
    change decide (f a = upper a) = decide (g a = upper a) at same
    rw [recover (g a) (lower a) (upper a) (second.nonTreeBounds a ha),
      recover (f a) (lower a) (upper a) (first.nonTreeBounds a ha), same]
  have fFormula := G.fillTreeFlow_eq_of_divergence first.spanning.forest (fun _ _ => rfl) first.feasible.2
  have gFormula := G.fillTreeFlow_eq_of_divergence first.spanning.forest offTree second.feasible.2
  exact fFormula.trans gFormula.symm

end MathLibrary.NetworkFlow.Network
