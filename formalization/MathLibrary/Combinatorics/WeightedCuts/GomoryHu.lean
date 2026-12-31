import MathLibrary.Combinatorics.WeightedCuts.BlockSplit
import MathLibrary.Combinatorics.WeightedCuts.CompatibleCuts
import MathLibrary.Combinatorics.WeightedCuts.TreeBranches
import Mathlib.Data.Fintype.EquivFin

/-! # Existence of a Gomory–Hu cut tree -/

set_option autoImplicit false
set_option warningAsError true

open SimpleGraph

namespace MathLibrary.Combinatorics.WeightedCuts
universe u

variable {V B : Type u} [Fintype V] [DecidableEq V] [Fintype B]
    {c : Capacity V}

/-- When every block is a singleton, transport the actual deletion cuts and
edge weights along the resulting bijection.

Math Workspace anchor: h-8ba37b3870e29441 -/
noncomputable def BlockCutTree.toCutTree (T : BlockCutTree c B)
    (hinj : Function.Injective T.block) : CutTree c := by
  let equiv : V ≃ B := Equiv.ofBijective T.block ⟨hinj, T.onto⟩
  let H : SimpleGraph V := T.graph.comap T.block
  have iso : H ≃g T.graph := SimpleGraph.Iso.comap equiv T.graph
  have hreach (a b x y : V) :
      (H.deleteEdges {s(a, b)}).Reachable x y ↔
        (T.graph.deleteEdges {s(T.block a, T.block b)}).Reachable (T.block x) (T.block y) := by
    refine reachable_after_delete_edge_iff_of_projection
      (H := H) (G := T.graph) T.block s(a, b) s(T.block a, T.block b) ?_ ?_ ?_ ?_ x y
    · intro l r heq
      have hlr := hinj heq
      subst r
      exact Reachable.rfl
    · intro q r hqr
      obtain ⟨l, hl⟩ := T.onto q
      obtain ⟨r', hr⟩ := T.onto r
      refine ⟨l, r', hl, hr, ?_⟩
      change T.graph.Adj (T.block l) (T.block r')
      rwa [hl, hr]
    · intro l r h
      exact Or.inl h
    · intro l r _
      exact ⟨fun h => congrArg (Sym2.map T.block) h, fun h => Sym2.map.injective hinj h⟩
  have hcut {a b : V} (hab : H.Adj a b) :
      c.cut (deleted_side H s(a, b) a) = T.weight (Sym2.map T.block s(a, b)) := by
    have hside :
        deleted_side H s(a, b) a =
          pull T.block (deleted_side T.graph s(T.block a, T.block b) (T.block a)) := by
      ext z
      rw [mem_deleted_side H, mem_pull T.block, mem_deleted_side T.graph]
      exact hreach a b a z
    rw [hside]
    exact T.deletion_cut (a := T.block a) (b := T.block b) hab
  refine {
    graph := H
    is_tree := iso.isTree_iff.mpr T.isTree
    weight := fun e => T.weight (Sym2.map T.block e)
    weight_nonneg := ?_
    edge_cut := hcut
    edge_min := ?_ }
  · refine Sym2.ind (f := fun e => e ∈ H.edgeSet → 0 ≤ T.weight (Sym2.map T.block e)) ?_
    intro a b he
    have hab : H.Adj a b := he
    rw [← hcut hab]
    exact c.between_nonneg _ _
  · intro a b hab
    exact T.pair_min (x := a) (y := b) hab rfl rfl hab.ne

namespace BlockCutTree

variable (T : BlockCutTree c B)

private theorem exists_least_pair (p : B)
    (hex : ∃ s t, T.block s = p ∧ T.block t = p ∧ s ≠ t) :
    ∃ (s t : V) (hst : s ≠ t), T.block s = p ∧ T.block t = p ∧
      ∀ {x y}, T.block x = p → T.block y = p →
        ∀ (hxy : x ≠ y), c.min_cut hst ≤ c.min_cut hxy := by
  classical
  let P := {q : V × V // T.block q.1 = p ∧ T.block q.2 = p ∧ q.1 ≠ q.2}
  letI : Fintype P := Fintype.ofFinite P
  let value (q : P) := c.min_cut q.2.2.2
  let values := Finset.univ.image value
  have hn : values.Nonempty := by
    obtain ⟨s, t, hs, ht, hst⟩ := hex
    let q : P := ⟨(s, t), hs, ht, hst⟩
    exact ⟨value q, Finset.mem_image_of_mem value (Finset.mem_univ q)⟩
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (Finset.min'_mem values hn)
  refine ⟨q.1.1, q.1.2, q.2.2.2, q.2.1, q.2.2.1, ?_⟩
  intro x y hx hy hxy
  let r : P := ⟨(x, y), hx, hy, hxy⟩
  have hm : value r ∈ values := Finset.mem_image_of_mem value (Finset.mem_univ r)
  exact hq.le.trans (Finset.min'_le values _ hm)

private theorem exists_refined (p : B)
    (hex : ∃ s t, T.block s = p ∧ T.block t = p ∧ s ≠ t) :
    Nonempty (BlockCutTree c (Option B)) := by
  classical
  obtain ⟨s, t, hst, hs, ht, hleast⟩ := T.exists_least_pair p hex
  letI : Fintype (T.graph.neighborSet p) := Fintype.ofFinite _
  let branch (q : T.graph.neighborSet p) := pull T.block (rooted_branch T.graph p q.val)
  let ns : Finset (T.graph.neighborSet p) := Finset.univ
  let branches := ns.toList.map branch
  have hdisj : branches.Pairwise Disjoint := by
    apply List.pairwise_map.mpr
    apply (List.nodup_iff_pairwise_ne.mp ns.nodup_toList).imp
    intro q r hqr
    have hd := rooted_branch_disjoint T.isTree q.property r.property
      (fun h => hqr (Subtype.ext h))
    exact Finset.disjoint_left.mpr fun x hx hy =>
      Finset.disjoint_left.mp hd ((mem_pull T.block).mp hx) ((mem_pull T.block).mp hy)
  have houtside : ∀ A ∈ branches, s ∉ A ∧ t ∉ A := by
    intro A hA
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hA
    have hroot := root_not_mem_rooted_branch T.isTree q.property
    have exclude (x : V) (hxp : T.block x = p) : x ∉ branch q := by
      intro hx
      have hm : T.block x ∈ rooted_branch T.graph p q.val := (mem_pull T.block).mp hx
      rw [hxp] at hm
      exact hroot hm
    exact ⟨exclude s hs, exclude t ht⟩
  have hblocks : ∀ A ∈ branches, c.MinimumCutBlock A := by
    intro A hA
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hA
    obtain ⟨a, ha⟩ := T.onto p
    obtain ⟨b, hb⟩ := T.onto q.val
    have hab : a ≠ b := fun h => q.property.ne (ha.symm.trans ((congrArg T.block h).trans hb))
    have hcut : c.cut (branch q) = T.weight s(p, q.val) := by
      have h := T.deletion_cut q.property.symm
      rwa [Sym2.eq_swap (a := q.val) (b := p)] at h
    refine ⟨a, b, hab, ?_, ?_, hcut.trans (T.pair_min q.property ha hb hab).symm⟩
    · intro hx
      have hm : T.block a ∈ rooted_branch T.graph p q.val := (mem_pull T.block).mp hx
      rw [ha] at hm
      exact (root_not_mem_rooted_branch T.isTree q.property) hm
    · apply (mem_pull T.block).mpr
      change T.block b ∈ rooted_branch T.graph p q.val
      rw [hb]
      exact mem_rooted_branch_self T.graph p q.val
  obtain ⟨X, hX, hWhole⟩ := c.exists_min_cut_compatible hst branches hdisj houtside hblocks
  have hBranch (q : T.graph.neighborSet p) : branch q ⊆ X ∨ Disjoint (branch q) X :=
    hWhole _ (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr (Finset.mem_univ q), rfl⟩)
  let side (z : B) : Bool :=
    if hz : z ≠ p then decide (Disjoint (branch (rootBranch T.isTree p z hz)) X) else false
  have hSide (z : B) (hz : z ≠ p) :
      side z = decide (Disjoint (branch (rootBranch T.isTree p z hz)) X) := dif_pos hz
  refine ⟨T.refine p X side hst hs ht hX (fun hx hy hxy => hleast hx hy hxy) ?_ ?_⟩
  · intro x hx
    rw [hSide _ hx]
    let q := rootBranch T.isTree p (T.block x) hx
    have hmem : x ∈ branch q := (mem_pull T.block).mpr (mem_rooted_branch_rootBranch T.isTree hx)
    change decide (Disjoint (branch q) X) = false ↔ x ∈ X
    rcases hBranch q with hsub | hd
    · have hnot : ¬ Disjoint (branch q) X :=
        fun h => Finset.disjoint_left.mp h hmem (hsub hmem)
      simp [hnot, hsub hmem]
    · have hnot : x ∉ X := fun h => Finset.disjoint_left.mp hd hmem h
      simp [hd, hnot]
  · intro a b hab ha hb
    rw [hSide a ha, hSide b hb, rootBranch_eq_of_adj T.isTree ha hb hab]

private theorem complete (n : ℕ) :
    ∀ (B : Type u) [Fintype B] (_T : BlockCutTree c B),
      Fintype.card V - Fintype.card B = n → Nonempty (CutTree c) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro B _ T hn
      by_cases hb : Function.Injective T.block
      · exact ⟨T.toCutTree hb⟩
      · have hlt := Fintype.card_lt_of_surjective_not_injective T.block T.onto hb
        obtain ⟨s, t, hst, hne⟩ := Function.not_injective_iff.mp hb
        obtain ⟨T'⟩ := T.exists_refined (T.block s) ⟨s, t, rfl, hst.symm, hne⟩
        have hstep : Fintype.card V - Fintype.card (Option B) < n := by
          rw [Fintype.card_option, ← hn]
          omega
        exact ih _ hstep (Option B) T' rfl

end BlockCutTree

/-- Every capacity on a nonempty finite vertex set admits a cut tree with
actual minimum-cut certificates for its deleted edges.

Math Workspace anchor: h-8ba37b3870e29441 -/
theorem Capacity.exists_gomory_hu_cut_tree [Nonempty V] (c : Capacity V) :
    Nonempty (CutTree c) := by
  classical
  let T : BlockCutTree c (PUnit.{u + 1}) :=
    { block := fun _ => PUnit.unit
      onto := fun x => ⟨Classical.arbitrary V, Subsingleton.elim _ x⟩
      graph := ⊥
      isTree := ⟨connected_bot_iff.mpr ⟨inferInstance, inferInstance⟩, isAcyclic_bot⟩
      weight := fun _ => 0
      deletion_cut := fun h => ((SimpleGraph.bot_adj _ _).mp h).elim
      pair_min := fun h => ((SimpleGraph.bot_adj _ _).mp h).elim }
  exact BlockCutTree.complete _ _ T rfl

end MathLibrary.Combinatorics.WeightedCuts
