import MathLibrary.Combinatorics.WeightedCuts.VertexSplit
import MathLibrary.Combinatorics.WeightedCuts.TreeCutPath

/-! # Preservation of the block cut tree invariant by one compatible split -/

set_option autoImplicit false
set_option warningAsError true

open SimpleGraph

namespace MathLibrary.Combinatorics.WeightedCuts

universe u

variable {V B : Type u} [Fintype V] [DecidableEq V] [Fintype B]

/-- Pull a collection of blocks back to its actual original vertices. -/
noncomputable def pull (f : V → B) (S : Finset B) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => f x ∈ S)

omit [DecidableEq V] [Fintype B] in
theorem mem_pull (f : V → B) {S : Finset B} {x : V} : x ∈ pull f S ↔ f x ∈ S := by
  classical
  simp [pull]

theorem pull_compl [DecidableEq B] (f : V → B) (S : Finset B) :
    pull f Sᶜ = (pull f S)ᶜ := by
  ext x
  simp only [mem_pull, Finset.mem_compl]

/-- A tree on nonempty blocks with the deletion and endpoint certificates. -/
structure BlockCutTree (c : Capacity V) (B : Type u) [Fintype B] where
  block : V → B
  onto : Function.Surjective block
  graph : SimpleGraph B
  isTree : graph.IsTree
  weight : Sym2 B → ℝ
  deletion_cut : ∀ {a b}, graph.Adj a b →
    c.cut (pull block (deleted_side graph s(a, b) a)) = weight s(a, b)
  pair_min : ∀ {a b} {x y}, graph.Adj a b → block x = a → block y = b →
    ∀ (hxy : x ≠ y), c.min_cut hxy = weight s(a, b)

namespace BlockCutTree

open VertexSplit

variable [DecidableEq B] {c : Capacity V} (T : BlockCutTree c B)

private def splitBlock (p : B) (X : Finset V) (x : V) : Option B :=
  if T.block x = p ∧ x ∉ X then none else some (T.block x)

private theorem contract_splitBlock (p : B) (X : Finset V) (x : V) :
    contract p (T.splitBlock p X x) = T.block x := by
  unfold splitBlock
  split
  · next h => exact h.1.symm
  · rfl

private def color (p : B) (side : B → Bool) : Option B → Bool
  | none => true
  | some b => if b = p then false else side b

omit [Fintype V] [DecidableEq V] [Fintype B] in
private theorem color_liftEnd (p : B) (side : B → Bool) (a b : B) :
    color p side (liftEnd p side a b) = if a = p then side b else side a := by
  by_cases h : a = p
  · cases hq : side b <;> simp [liftEnd, color, h, hq]
  · simp [liftEnd, color, h]

private theorem color_splitBlock (p : B) (X : Finset V) (side : B → Bool)
    (hOutside : ∀ x, T.block x ≠ p → (side (T.block x) = false ↔ x ∈ X)) (x : V) :
    color p side (T.splitBlock p X x) = false ↔ x ∈ X := by
  by_cases hl : T.block x = p
  · by_cases hx : x ∈ X <;> simp [splitBlock, color, hl, hx]
  · simpa [splitBlock, color, hl] using hOutside x hl

private theorem color_eq_of_lift (p : B) (side : B → Bool)
    (hInternal : ∀ {a b}, T.graph.Adj a b → a ≠ p → b ≠ p → side a = side b)
    {x y : Option B} {e : Sym2 B} (he : e ∈ T.graph.edgeSet)
    (hxy : liftEdge p side e = s(x, y)) :
    color p side x = color p side y := by
  revert he hxy
  refine Sym2.ind (f := fun e => e ∈ T.graph.edgeSet →
    liftEdge p side e = s(x, y) → color p side x = color p side y) ?_ e
  intro a b hab heq
  change T.graph.Adj a b at hab
  have hlift : color p side (liftEnd p side a b) = color p side (liftEnd p side b a) := by
    simp only [color_liftEnd]
    by_cases ha : a = p
    · have hb : b ≠ p := fun hb => hab.ne (ha.trans hb.symm)
      simp [ha, hb]
    · by_cases hb : b = p
      · simp [ha, hb]
      · simpa [ha, hb] using hInternal hab ha hb
  change s(liftEnd p side a b, liftEnd p side b a) = s(x, y) at heq
  rcases (Sym2.mk_eq_mk_iff (p := (liftEnd p side a b, liftEnd p side b a))
    (q := (x, y))).mp heq with h | h
  · exact (congrArg (color p side) (congrArg Prod.fst h).symm).trans
      (hlift.trans (congrArg (color p side) (congrArg Prod.snd h)))
  · exact (congrArg (color p side) (congrArg Prod.snd h).symm).trans
      (hlift.symm.trans (congrArg (color p side) (congrArg Prod.fst h)))

private theorem color_eq_of_reachable_delete_new (p : B) (side : B → Bool)
    (hInternal : ∀ {a b}, T.graph.Adj a b → a ≠ p → b ≠ p → side a = side b)
    {x y : Option B}
    (h : ((splitGraph p side T.graph).deleteEdges {newEdge p}).Reachable x y) :
    color p side x = color p side y := by
  obtain ⟨path⟩ := h
  induction path with
  | nil => rfl
  | @cons a b _ hab _ ih =>
      obtain ⟨hab, hne⟩ := SimpleGraph.deleteEdges_adj.mp hab
      rcases adj_cases p side T.graph hab with ⟨hold, hlift⟩ | hnew
      · exact (T.color_eq_of_lift p side hInternal hold hlift.symm).trans ih
      · exact (hne (Set.mem_singleton_iff.mpr hnew)).elim

private theorem pull_delete_new_left (p : B) (X : Finset V) (side : B → Bool)
    (hOutside : ∀ x, T.block x ≠ p → (side (T.block x) = false ↔ x ∈ X))
    (hInternal : ∀ {a b}, T.graph.Adj a b → a ≠ p → b ≠ p → side a = side b) :
    pull (T.splitBlock p X) (deleted_side (splitGraph p side T.graph) (newEdge p) (some p)) = X := by
  have hTree := isTree_splitGraph p side T.graph T.isTree
  have hJoin := new_adj p side T.graph
  have hLeft : color p side (some p) = false := by simp [color]
  ext x
  simp only [mem_pull, mem_deleted_side]
  rw [← T.color_splitBlock p X side hOutside x]
  constructor
  · intro h
    exact (T.color_eq_of_reachable_delete_new p side hInternal h).symm.trans hLeft
  · intro h
    by_contra hLeftReach
    have hLeftMem : T.splitBlock p X x ∉
        deleted_side (splitGraph p side T.graph) s(some p, none) (some p) :=
      fun hmem => hLeftReach ((mem_deleted_side _).mp hmem)
    have hRightMem : T.splitBlock p X x ∈
        deleted_side (splitGraph p side T.graph) s(some p, none) none := by
      rwa [deleted_sides_complement hTree hJoin, Finset.mem_compl]
    have hRightReach := (mem_deleted_side _).mp hRightMem
    have hColor : true = color p side (T.splitBlock p X x) :=
      T.color_eq_of_reachable_delete_new p side hInternal hRightReach
    exact Bool.noConfusion (hColor.trans h)

private theorem pull_delete_old (p : B) (X : Finset V) (side : B → Bool)
    {a b : Option B} (hab : T.graph.Adj (contract p a) (contract p b)) :
    pull (T.splitBlock p X) (deleted_side (splitGraph p side T.graph)
      (liftEdge p side s(contract p a, contract p b)) a) =
      pull T.block (deleted_side T.graph s(contract p a, contract p b) (contract p a)) := by
  ext x
  simp only [mem_pull, mem_deleted_side]
  rw [reachable_delete_liftEdge p side T.graph hab, T.contract_splitBlock]

/-- A compatible split at a minimum pair preserves both cut-tree invariants. -/
noncomputable def refine (p : B) (X : Finset V) (side : B → Bool)
    {s t : V} (hst : s ≠ t) (hs : T.block s = p) (ht : T.block t = p)
    (hX : c.IsMinimumCut hst X)
    (hleast : ∀ {x y}, T.block x = p → T.block y = p →
      ∀ (hxy : x ≠ y), c.min_cut hst ≤ c.min_cut hxy)
    (hOutside : ∀ x, T.block x ≠ p → (side (T.block x) = false ↔ x ∈ X))
    (hInternal : ∀ {a b}, T.graph.Adj a b → a ≠ p → b ≠ p → side a = side b) :
    BlockCutTree c (Option B) := by
  classical
  let H := splitGraph p side T.graph
  let w : Sym2 (Option B) → ℝ := fun e =>
    if e = newEdge p then c.min_cut hst else T.weight (Sym2.map (contract p) e)
  have wNew : w (newEdge p) = c.min_cut hst := if_pos rfl
  have wOld {e : Sym2 B} (he : e ∈ T.graph.edgeSet) :
      w (liftEdge p side e) = T.weight e := by
    simp only [w, if_neg (liftEdge_ne_newEdge p side T.graph he), contract_liftEdge]
  have hLeft := T.pull_delete_new_left p X side hOutside hInternal
  have hRight : pull (T.splitBlock p X) (deleted_side H (newEdge p) none) = Xᶜ := by
    change pull (T.splitBlock p X) (deleted_side H s(some p, none) none) = Xᶜ
    rw [deleted_sides_complement (isTree_splitGraph p side T.graph T.isTree)
      (new_adj p side T.graph), pull_compl]
    exact congrArg (fun S : Finset V => Sᶜ) hLeft
  refine ⟨T.splitBlock p X, ?_, H, isTree_splitGraph p side T.graph T.isTree, w, ?_, ?_⟩
  · intro b
    cases b with
    | none => exact ⟨t, by simp [splitBlock, ht, hX.2.1]⟩
    | some b =>
        by_cases h : b = p
        · exact ⟨s, by simp [splitBlock, hs, hX.1, h]⟩
        · obtain ⟨x, hx⟩ := T.onto b
          exact ⟨x, by simp [splitBlock, hx, h]⟩
  · intro a b hab
    rcases adj_cases p side T.graph hab with ⟨hold, hlift⟩ | hnew
    · rw [hlift, T.pull_delete_old p X side hold, wOld hold]
      exact T.deletion_cut hold
    · rw [hnew, wNew]
      rcases (Sym2.mk_eq_mk_iff (p := (a, b)) (q := (some p, none))).mp hnew with h | h
      · have ha : a = some p := congrArg Prod.fst h
        rw [ha, hLeft]
        exact hX.2.2
      · have ha : a = none := congrArg Prod.fst h
        rw [ha, hRight, c.cut_compl]
        exact hX.2.2
  · intro a b x y hab hx hy hxy
    have hxBlock : T.block x = contract p a := by rw [← T.contract_splitBlock p X x, hx]
    have hyBlock : T.block y = contract p b := by rw [← T.contract_splitBlock p X y, hy]
    rcases adj_cases p side T.graph hab with ⟨hold, hlift⟩ | hnew
    · rw [hlift, wOld hold]
      exact T.pair_min hold hxBlock hyBlock hxy
    · rw [hnew, wNew]
      have hmem z : color p side (T.splitBlock p X z) = false ↔ z ∈ X :=
        T.color_splitBlock p X side hOutside z
      rcases (Sym2.mk_eq_mk_iff (p := (a, b)) (q := (some p, none))).mp hnew with h | h
      · have ha : a = some p := congrArg Prod.fst h
        have hb : b = none := congrArg Prod.snd h
        have hx' : x ∈ X := (hmem x).mp (by simp [hx, ha, color])
        have hy' : y ∉ X := fun h => by simpa [hy, hb, color] using (hmem y).mpr h
        rw [ha] at hxBlock
        rw [hb] at hyBlock
        exact le_antisymm ((c.min_cut_le_cut hxy hx' hy').trans_eq hX.2.2)
          (hleast hxBlock hyBlock hxy)
      · have ha : a = none := congrArg Prod.fst h
        have hb : b = some p := congrArg Prod.snd h
        have hy' : y ∈ X := (hmem y).mp (by simp [hy, hb, color])
        have hx' : x ∉ X := fun h => by simpa [hx, ha, color] using (hmem x).mpr h
        rw [ha] at hxBlock
        rw [hb] at hyBlock
        exact le_antisymm ((c.min_cut_le_cut_of_reverse hxy hy' hx').trans_eq hX.2.2)
          (hleast hxBlock hyBlock hxy)

end BlockCutTree

end MathLibrary.Combinatorics.WeightedCuts
