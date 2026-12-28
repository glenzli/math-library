import Mathlib.Topology.MetricSpace.PiNat

/-!
# Forward finite words and closed Baire branch spaces

The source uses the conventional left-to-right order and appending on the
right. Mathlib's restrictions store the newest coordinate at the head, so
we reverse them explicitly. The empty tree is allowed.
-/

open Set Topology TopologicalSpace

namespace MathLibrary.Topology.ClosedPrefixTrees

def word (x : ℕ → ℕ) (n : ℕ) : List ℕ := (PiNat.res x n).reverse

@[simp] theorem word_zero (x : ℕ → ℕ) : word x 0 = [] := rfl

@[simp] theorem word_length (x : ℕ → ℕ) (n : ℕ) : (word x n).length = n := by
  simp [word]

theorem word_succ (x : ℕ → ℕ) (n : ℕ) : word x (n+1) = word x n ++ [x n] := by
  simp [word]

theorem word_eq_word {x y : ℕ → ℕ} {n : ℕ} :
    word x n = word y n ↔ ∀ i < n, x i = y i := by
  change (PiNat.res x n).reverse = (PiNat.res y n).reverse ↔ _
  rw [List.reverse_inj, PiNat.res_eq_res]

theorem word_prefix (x : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) :
    word x m <+: word x n := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ n h ih =>
    rw [word_succ]
    exact ih.trans (List.prefix_append _ _)

structure PrefixTree where
  nodes : Set (List ℕ)
  prefix_closed : ∀ {s t}, s <+: t → t ∈ nodes → s ∈ nodes

theorem PrefixTree.empty_mem (T : PrefixTree) (hT : T.nodes.Nonempty) : [] ∈ T.nodes := by
  obtain ⟨s, hs⟩ := hT
  exact T.prefix_closed (show [] <+: s from ⟨s, rfl⟩) hs

def wordCylinder (s : List ℕ) : Set (ℕ → ℕ) :=
  {x | word x s.length = s}

theorem wordCylinder_eq_cylinder (x : ℕ → ℕ) (n : ℕ) :
    wordCylinder (word x n) = PiNat.cylinder x n := by
  ext y
  rw [PiNat.mem_cylinder_iff]
  change word y (word x n).length = word x n ↔ _
  rw [word_length, word_eq_word]

theorem wordCylinder_isClopen (s : List ℕ) : IsClopen (wordCylinder s) := by
  rcases eq_empty_or_nonempty (wordCylinder s) with h | ⟨x,hx⟩
  · rw [h]
    exact isClopen_empty
  · change word x s.length = s at hx
    rw [← hx, wordCylinder_eq_cylinder]
    constructor
    · rw [PiNat.cylinder_eq_pi]
      exact isClosed_set_pi (fun _ _ => isClosed_singleton)
    · exact PiNat.isOpen_cylinder (fun _ => ℕ) x s.length

def branches (T : PrefixTree) : Set (ℕ → ℕ) :=
  {x | ∀ n, word x n ∈ T.nodes}

/-- Math Workspace anchor: h-2d365bea1b6f0073 the branch space of any prefix tree is closed. -/
theorem isClosed_branches (T : PrefixTree) : IsClosed (branches T) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ¬ ∀ n, word x n ∈ T.nodes at hx
  push Not at hx
  obtain ⟨n, hn⟩ := hx
  have hOpen := PiNat.isOpen_cylinder (fun _ => ℕ) x n
  refine Filter.mem_of_superset (hOpen.mem_nhds (PiNat.self_mem_cylinder x n)) ?_
  intro y hy
  change ¬ ∀ m, word y m ∈ T.nodes
  intro hm
  have heq : word y n = word x n := word_eq_word.mpr (PiNat.mem_cylinder_iff.mp hy)
  exact hn (heq ▸ hm n)

/-- Math Workspace anchor: h-2d365bea1b6f0073 all and only the finite words met by a set form its prefix tree. -/
def treeOfSet (F : Set (ℕ → ℕ)) : PrefixTree where
  nodes := {s | (wordCylinder s ∩ F).Nonempty}
  prefix_closed := by
    intro s t hst ht
    obtain ⟨x, hxt, hxF⟩ := ht
    change word x t.length = t at hxt
    refine ⟨x, ?_, hxF⟩
    change word x s.length = s
    have hp : word x s.length <+: t := hxt ▸ word_prefix x hst.length_le
    calc
      word x s.length = t.take s.length := by
        simpa only [word_length] using List.prefix_iff_eq_take.mp hp
      _ = s := (List.prefix_iff_eq_take.mp hst).symm

theorem subset_branches_treeOfSet (F : Set (ℕ → ℕ)) : F ⊆ branches (treeOfSet F) := by
  intro x hx n
  exact ⟨x, by simp [wordCylinder], hx⟩

/-- Math Workspace anchor: h-2d365bea1b6f0073 the branch space of all realized finite prefixes is precisely the closure. -/
theorem branches_treeOfSet (F : Set (ℕ → ℕ)) : branches (treeOfSet F) = closure F := by
  apply Subset.antisymm
  · intro x hx
    by_contra hn
    obtain ⟨n, hn⟩ := PiNat.exists_disjoint_cylinder (E := fun _ => ℕ) isClosed_closure hn
    obtain ⟨y, hy, hyF⟩ := hx n
    rw [wordCylinder_eq_cylinder] at hy
    exact Set.disjoint_left.mp hn (subset_closure hyF) hy
  · exact closure_minimal (subset_branches_treeOfSet F) (isClosed_branches _)

/-- Math Workspace anchor: h-2d365bea1b6f0073 the closed subsets of Baire space are exactly the branch spaces. -/
theorem closed_iff_branch_space (F : Set (ℕ → ℕ)) :
    IsClosed F ↔ ∃ T : PrefixTree, F = branches T := by
  constructor
  · intro hF
    exact ⟨treeOfSet F, hF.closure_eq.symm.trans (branches_treeOfSet F).symm⟩
  · rintro ⟨T,rfl⟩
    exact isClosed_branches T

end MathLibrary.Topology.ClosedPrefixTrees
