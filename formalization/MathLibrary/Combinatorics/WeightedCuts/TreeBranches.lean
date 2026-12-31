import MathLibrary.Combinatorics.WeightedCuts.TreeCutPath

/-! # Branches incident to a vertex of a tree -/

set_option autoImplicit false
set_option warningAsError true

open SimpleGraph

namespace MathLibrary.Combinatorics.WeightedCuts

variable {V : Type*} {G : SimpleGraph V}

/-- The branch containing a non-root vertex, indexed by the first neighbor
on the unique simple walk from the root. -/
noncomputable def rootBranch (hG : G.IsTree) (p z : V) (hz : z ≠ p) :
    G.neighborSet p :=
  let walk := (hG.existsUnique_path p z).exists.choose
  ⟨walk.snd, walk.adj_snd (Walk.not_nil_of_ne hz.symm)⟩

variable [Fintype V]

/-- The branch at an incident edge consists of the actual component on the
neighbor's side after deleting that edge. -/
noncomputable def rooted_branch (G : SimpleGraph V) (p q : V) : Finset V :=
  deleted_side G s(p, q) q

theorem mem_rooted_branch (G : SimpleGraph V) {p q z : V} :
    z ∈ rooted_branch G p q ↔ (G.deleteEdges {s(p, q)}).Reachable q z :=
  mem_deleted_side G

theorem mem_rooted_branch_self (G : SimpleGraph V) (p q : V) :
    q ∈ rooted_branch G p q :=
  (mem_rooted_branch G).mpr SimpleGraph.Reachable.rfl

theorem root_not_mem_rooted_branch (hG : G.IsTree) {p q : V} (hpq : G.Adj p q) :
    p ∉ rooted_branch G p q :=
  fun h => delete_edge_not_reachable hG hpq ((mem_rooted_branch G).mp h).symm

variable [DecidableEq V]

/-- An actual deleted-edge branch is selected by the second vertex of the
simple path from the root. -/
theorem mem_rooted_branch_iff_eq_snd (hG : G.IsTree) {p q z : V}
    (hpq : G.Adj p q) (path : G.Walk p z) (hpath : path.IsPath) (hz : z ≠ p) :
    z ∈ rooted_branch G p q ↔ q = path.snd := by
  constructor
  · intro h
    have hreach := (mem_rooted_branch G).mp h
    apply hpath.eq_snd_of_mem_edges
    apply path.mem_edges_of_not_reachable_deleteEdges
    intro hroot
    exact delete_edge_not_reachable hG hpq (hroot.trans hreach.symm)
  · intro h
    have hedge : s(p, q) ∈ path.edges := by
      rw [h]
      exact path.mk_start_snd_mem_edges (Walk.not_nil_of_ne hz.symm)
    have hzout : z ∉ deleted_side G s(p, q) p := by
      rcases path_edge_separates hG path hpath hedge with hleft | hright
      · exact hleft.2
      · exact (hright.2 ((mem_deleted_side G).mpr SimpleGraph.Reachable.rfl)).elim
    change z ∈ deleted_side G s(p, q) q
    rw [deleted_sides_complement hG hpq, Finset.mem_compl]
    exact hzout

theorem mem_rooted_branch_iff_rootBranch (hG : G.IsTree) {p q z : V}
    (hpq : G.Adj p q) (hz : z ≠ p) :
    z ∈ rooted_branch G p q ↔ q = (rootBranch hG p z hz).val :=
  mem_rooted_branch_iff_eq_snd hG hpq (hG.existsUnique_path p z).exists.choose
    (hG.existsUnique_path p z).exists.choose_spec hz

theorem mem_rooted_branch_rootBranch (hG : G.IsTree) {p z : V} (hz : z ≠ p) :
    z ∈ rooted_branch G p (rootBranch hG p z hz).val :=
  (mem_rooted_branch_iff_rootBranch hG (rootBranch hG p z hz).property hz).mpr rfl

theorem rooted_branch_disjoint (hG : G.IsTree) {p q r : V}
    (hpq : G.Adj p q) (hpr : G.Adj p r) (hqr : q ≠ r) :
    Disjoint (rooted_branch G p q) (rooted_branch G p r) := by
  apply Finset.disjoint_left.mpr
  intro z hzq hzr
  have hz : z ≠ p := fun heq => root_not_mem_rooted_branch hG hpq (heq ▸ hzq)
  have hq := (mem_rooted_branch_iff_rootBranch hG hpq hz).mp hzq
  have hr := (mem_rooted_branch_iff_rootBranch hG hpr hz).mp hzr
  exact hqr (hq.trans hr.symm)

/-- An old edge disjoint from the root lies within a single branch. -/
theorem rootBranch_eq_of_adj (hG : G.IsTree) {p x y : V}
    (hx : x ≠ p) (hy : y ≠ p) (hxy : G.Adj x y) :
    rootBranch hG p x hx = rootBranch hG p y hy := by
  let b := rootBranch hG p x hx
  have hne : s(x, y) ≠ s(p, b.val) := by
    intro h
    rcases (Sym2.mk_eq_mk_iff (p := (x, y)) (q := (p, b.val))).mp h with heq | heq
    · exact hx (congrArg Prod.fst heq)
    · exact hy (congrArg Prod.snd heq)
  have hxy' : (G.deleteEdges {s(p, b.val)}).Adj x y :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hxy, fun he => hne (Set.mem_singleton_iff.mp he)⟩
  have hreach : (G.deleteEdges {s(p, b.val)}).Reachable b.val x :=
    (mem_rooted_branch G).mp (mem_rooted_branch_rootBranch hG hx)
  have hymem : y ∈ rooted_branch G p b.val :=
    (mem_rooted_branch G).mpr (hreach.trans hxy'.reachable)
  exact Subtype.ext ((mem_rooted_branch_iff_rootBranch hG b.property hy).mp hymem)

end MathLibrary.Combinatorics.WeightedCuts
