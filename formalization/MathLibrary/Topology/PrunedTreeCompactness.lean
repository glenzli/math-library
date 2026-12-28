import MathLibrary.Topology.ClosedPrefixTrees
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Finite.Lattice

/-!
# Compactness of pruned prefix-tree branch spaces

The tree, ordinary forward words, and genuine Baire branch space are
those of ClosedPrefixTrees. We use the standard compactness criterion
for closed subsets of products but prove the tree-specific step.
-/

open Set Topology
open MathLibrary.Topology.ClosedPrefixTrees

namespace MathLibrary.Topology.PrunedTreeCompactness

def children (T : PrefixTree) (s : List ℕ) : Set ℕ := {k | s ++ [k] ∈ T.nodes}

def Pruned (T : PrefixTree) : Prop :=
  T.nodes.Nonempty ∧ ∀ s ∈ T.nodes, (children T s).Nonempty

private theorem word_eq_ofFn (x : ℕ → ℕ) (n : ℕ) :
    word x n = List.ofFn (fun i : Fin n => x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [word_succ, ih, List.ofFn_succ']
    simp [List.concat_eq_append]

/-- Math Workspace anchor: h-2543a2c942216d42 every node in a nonempty directly pruned tree extends to an actual branch. -/
theorem exists_branch_prefix (T : PrefixTree) (hT : Pruned T)
    (s : List ℕ) (hs : s ∈ T.nodes) : ∃ x ∈ branches T, word x s.length = s := by
  classical
  let next : {t // t ∈ T.nodes} → ℕ := fun t => (hT.2 t.val t.property).choose
  have hn (t : {t // t ∈ T.nodes}) : t.val ++ [next t] ∈ T.nodes :=
    (hT.2 t.val t.property).choose_spec
  let go : ℕ → {t // t ∈ T.nodes} :=
    Nat.rec ⟨s,hs⟩ (fun _ t => ⟨t.val ++ [next t], hn t⟩)
  let x : ℕ → ℕ := fun i => if hi : i < s.length then s[i] else next (go (i-s.length))
  have hx : word x s.length = s := by
    calc
      word x s.length = List.ofFn (fun i : Fin s.length => x i) := word_eq_ofFn _ _
      _ = List.ofFn s.get := by
        congr 1
        funext i
        simp [x, i.isLt]
      _ = s := List.ofFn_get s
  have hg : ∀ n, word x (s.length+n) = (go n).val := by
    intro n
    induction n with
    | zero => simpa [go] using hx
    | succ n ih =>
      rw [Nat.add_succ, word_succ, ih]
      have he : x (s.length+n) = next (go n) := by
        have hi : ¬ s.length+n < s.length := by omega
        simp [x, hi]
      rw [he]
  refine ⟨x, ?_, hx⟩
  intro m
  have hm : m ≤ s.length+m := by omega
  exact T.prefix_closed (word_prefix x hm) (hg m ▸ (go m).property)

theorem branches_nonempty (T : PrefixTree) (hT : Pruned T) : (branches T).Nonempty := by
  obtain ⟨s, hs⟩ := hT.1
  obtain ⟨x,hx,_⟩ := exists_branch_prefix T hT s hs
  exact ⟨x,hx⟩

/-- Math Workspace anchor: h-2543a2c942216d42 for a nonempty tree, direct-child pruning is equivalent to realizing all nodes. -/
theorem pruned_iff_realized (T : PrefixTree) (hT : T.nodes.Nonempty) :
    Pruned T ↔ ∀ s ∈ T.nodes, ∃ x ∈ branches T, word x s.length = s := by
  constructor
  · exact exists_branch_prefix T
  · intro h
    refine ⟨hT, fun s hs => ?_⟩
    obtain ⟨x, hx, hxs⟩ := h s hs
    refine ⟨x s.length, ?_⟩
    change s ++ [x s.length] ∈ T.nodes
    simpa only [word_succ, hxs] using hx (s.length+1)

/-- Math Workspace anchor: h-2543a2c942216d42 a pruned tree is precisely the tree of its branch space. -/
theorem nodes_eq_realized (T : PrefixTree) (hT : Pruned T) :
    T.nodes = (treeOfSet (branches T)).nodes := by
  ext s
  constructor
  · intro hs
    obtain ⟨x,hx,hw⟩ := exists_branch_prefix T hT s hs
    exact ⟨x,hw,hx⟩
  · rintro ⟨x,hw,hx⟩
    exact hw ▸ hx s.length

private theorem children_eq_eval (T : PrefixTree) (hT : Pruned T)
    (s : List ℕ) :
    children T s = (fun x : ℕ → ℕ => x s.length) '' (branches T ∩ wordCylinder s) := by
  ext k
  constructor
  · intro hk
    obtain ⟨x,hx,hw⟩ := exists_branch_prefix T hT (s ++ [k]) hk
    have he : word x s.length ++ [x s.length] = s ++ [k] := by
      simpa only [List.length_append, List.length_singleton, word_succ] using hw
    have hword : word x s.length = s := by
      simpa using congrArg List.dropLast he
    have hcoord : x s.length = k := by
      simpa using congrArg List.getLast? he
    exact ⟨x,⟨hx,hword⟩,hcoord⟩
  · rintro ⟨x,⟨hx,hw⟩,rfl⟩
    change word x s.length = s at hw
    change s ++ [x s.length] ∈ T.nodes
    simpa only [word_succ, hw] using hx (s.length+1)

private def prefixes (T : PrefixTree) (n : ℕ) : Set (List ℕ) :=
  (fun x => word x n) '' branches T

private theorem prefixes_subset_nodes (T : PrefixTree) (n : ℕ) :
    prefixes T n ⊆ T.nodes := by
  rintro s ⟨x,hx,rfl⟩
  exact hx n

private theorem finite_prefixes (T : PrefixTree)
    (hF : ∀ s ∈ T.nodes, (children T s).Finite) (n : ℕ) :
    (prefixes T n).Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton ([] : List ℕ)).subset
    rintro s ⟨x,hx,rfl⟩
    simp
  | succ n ih =>
    have hfin : (⋃ s ∈ prefixes T n, (fun k => s ++ [k]) '' children T s).Finite :=
      ih.biUnion (fun s hs => (hF s (prefixes_subset_nodes T n hs)).image _)
    apply hfin.subset
    rintro s ⟨x,hx,rfl⟩
    apply Set.mem_iUnion₂.mpr
    refine ⟨word x n, ⟨x,hx,rfl⟩, ?_⟩
    exact ⟨x n, by simpa only [word_succ] using hx (n+1), (word_succ x n).symm⟩

/-- Math Workspace anchor: h-2543a2c942216d42 the actual full node levels of a finitely branching pruned tree are finite. -/
theorem finite_levels (T : PrefixTree) (hT : Pruned T)
    (hF : ∀ s ∈ T.nodes, (children T s).Finite) (n : ℕ) :
    ({s ∈ T.nodes | s.length = n} : Set (List ℕ)).Finite := by
  apply (finite_prefixes T hF n).subset
  rintro s ⟨hs,hlen⟩
  obtain ⟨x,hx,hw⟩ := exists_branch_prefix T hT s hs
  exact ⟨x,hx,hlen ▸ hw⟩

/-- Math Workspace anchor: h-2543a2c942216d42 actual Baire branches are compact iff each node has finitely many children. -/
theorem isCompact_branches_iff (T : PrefixTree) (hT : Pruned T) :
    IsCompact (branches T) ↔ ∀ s ∈ T.nodes, (children T s).Finite := by
  constructor
  · intro hc s hs
    rw [children_eq_eval T hT s]
    exact ((hc.inter_right (wordCylinder_isClopen s).isClosed).image
      (continuous_apply s.length)).finite_of_discrete
  · intro hF
    apply (Pi.isCompact_iff_of_isClosed (isClosed_branches T)).mpr
    intro n
    apply isCompact_iff_finite.mpr
    have hfin : (⋃ s ∈ prefixes T n, children T s).Finite :=
      (finite_prefixes T hF n).biUnion (fun s hs => hF s (prefixes_subset_nodes T n hs))
    apply hfin.subset
    rintro k ⟨x,hx,rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨word x n, ⟨x,hx,rfl⟩, by simpa only [word_succ] using hx (n+1)⟩

end MathLibrary.Topology.PrunedTreeCompactness
