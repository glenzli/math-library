import MathLibrary.NetworkFlow.MaximalDeficiencySets
import Mathlib.Combinatorics.SimpleGraph.Hasse

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph

namespace MathLibrary.NetworkFlow.TutteDeficiency.ThreeVertexPath

private abbrev threePath : SimpleGraph (Fin 3) := pathGraph 3

private theorem edge01 : threePath.Adj 0 1 := pathGraph_adj.mpr (by decide)
private theorem edge12 : threePath.Adj 1 2 := pathGraph_adj.mpr (by decide)

private def leftEdge : threePath.Subgraph := threePath.subgraphOfAdj edge01
private def rightEdge : threePath.Subgraph := threePath.subgraphOfAdj edge12

private theorem left_unmatched : leftEdge.vertsᶜ = ({2} : Set (Fin 3)) := by
  ext i
  exact (by decide : ∀ j : Fin 3, ¬ (j = 0 ∨ j = 1) ↔ j = 2) i

private theorem right_unmatched : rightEdge.vertsᶜ = ({0} : Set (Fin 3)) := by
  ext i
  exact (by decide : ∀ j : Fin 3, ¬ (j = 1 ∨ j = 2) ↔ j = 0) i

private theorem odd_empty : oddCount threePath ∅ = 1 := by
  rw [oddCount, Set.compl_empty]
  let K := threePath.induce (Set.univ : Set (Fin 3))
  letI := ((induceUnivIso threePath).connected_iff.mpr (pathGraph_connected 2)).preconnected.subsingleton_connectedComponent
  have hle : K.oddComponents.ncard ≤ 1 := Set.ncard_le_one_of_subsingleton _
  have ho : Odd K.oddComponents.ncard := K.odd_ncard_oddComponents.mpr (by simp [Nat.odd_iff])
  change K.oddComponents.ncard = 1
  rw [Nat.odd_iff] at ho
  omega

private theorem bot_odd_components_ncard {V : Type*} [Finite V] :
    (⊥ : SimpleGraph V).oddComponents.ncard = Nat.card V := by
  let G : SimpleGraph V := ⊥
  have hAll : G.oddComponents = Set.univ := by
    refine Set.eq_univ_of_forall fun C => C.ind fun v => ?_
    have he : (G.connectedComponentMk v).supp = {v} := by
      ext x
      simp [G, reachable_bot]
    change Odd (G.connectedComponentMk v).supp.ncard
    simp [he]
  have hf : Function.Bijective G.connectedComponentMk := by
    refine ⟨fun x y h => reachable_bot.mp (ConnectedComponent.exact h), fun C => ?_⟩
    exact C.ind (fun v => ⟨v, rfl⟩)
  change G.oddComponents.ncard = Nat.card V
  rw [hAll, Set.ncard_univ]
  exact (Nat.card_congr (Equiv.ofBijective G.connectedComponentMk hf)).symm

private theorem odd_middle : oddCount threePath ({1} : Set (Fin 3)) = 2 := by
  let T : Set (Fin 3) := {1}
  have hBot : threePath.induce Tᶜ = ⊥ := by
    apply bot_unique
    intro x y h
    have hNo : ∀ a b : Fin 3, a ≠ 1 → b ≠ 1 → ¬ (a.val + 1 = b.val ∨ b.val + 1 = a.val) := by decide
    exact (hNo x.val y.val x.property y.property (pathGraph_adj.mp h)).elim
  change (threePath.induce Tᶜ).oddComponents.ncard = 2
  rw [hBot, bot_odd_components_ncard, Nat.card_coe_set_eq]
  have hcard := Set.ncard_add_ncard_compl T
  have hT : T.ncard = 1 := Set.ncard_singleton _
  rw [hT, Nat.card_fin] at hcard
  omega

/-- The three-vertex path has deficiency one, attained by deleting no vertices. -/
theorem deficiency_and_empty : deficiency (pathGraph 3) = 1 ∧ IsDeficiencySet (pathGraph 3) ∅ := by
  have hl := odd_count_le_deleted_add_deficiency threePath ∅
  simp [odd_empty] at hl
  have hu := deficiency_le_unmatched (Subgraph.IsMatching.subgraphOfAdj edge01)
  change deficiency threePath ≤ leftEdge.vertsᶜ.ncard at hu
  rw [left_unmatched, Set.ncard_singleton] at hu
  have hd : deficiency threePath = 1 := le_antisymm hu hl
  exact ⟨hd, by simp [IsDeficiencySet, odd_empty, hd]⟩

/-- The middle vertex by itself forms an inclusion-maximal witness. -/
theorem middle_maximal_deficiency_set : IsMaximalDeficiencySet (pathGraph 3) ({1} : Set (Fin 3)) := by
  have hd := deficiency_and_empty.1
  refine ⟨by simp [IsDeficiencySet, odd_middle, hd], ?_⟩
  intro T hT heq
  have hsize := Set.ncard_lt_ncard hT
  rw [Set.ncard_singleton] at hsize
  let K := threePath.induce Tᶜ
  have hsurj : Function.Surjective K.connectedComponentMk := fun C => C.ind (fun v => ⟨v, rfl⟩)
  have hle : oddCount threePath T ≤ Tᶜ.ncard := calc
    _ ≤ Nat.card K.ConnectedComponent := Set.ncard_le_card _
    _ ≤ Nat.card (Tᶜ : Set (Fin 3)) := Nat.card_le_card_of_surjective _ hsurj
    _ = _ := Nat.card_coe_set_eq _
  have hsum := Set.ncard_add_ncard_compl T
  rw [Nat.card_fin] at hsum
  change (oddCount threePath T : ℤ) - T.ncard = deficiency threePath at heq
  omega

private theorem maximum_is_edge (M : MaximumMatchings threePath) : M.val = leftEdge ∨ M.val = rightEdge := by
  have hsize := Set.ncard_add_ncard_compl M.val.verts
  change M.val.verts.ncard + unmatched M.val = Nat.card (Fin 3) at hsize
  have hu := M.property.2.trans deficiency_and_empty.1
  rw [hu, Nat.card_fin] at hsize
  have hsize : M.val.verts.ncard = 2 := by omega
  obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite M.val.verts)).mp (by omega)
  obtain ⟨y, hxy, _⟩ := M.property.1 hx
  have hg := M.val.adj_sub hxy
  have hsub := SimpleGraph.subgraphOfAdj_le_of_adj M.val hxy
  have hcard : ({x, y} : Set (Fin 3)).ncard = 2 := Set.ncard_pair hg.ne
  have hverts : ({x, y} : Set (Fin 3)) = M.val.verts :=
    Set.eq_of_subset_of_ncard_le hsub.1 (hsize.trans_le hcard.ge)
  have hM : M.val = threePath.subgraphOfAdj hg := by
    refine le_antisymm ?_ hsub
    rw [Subgraph.subgraphOfAdj_eq_induce, hverts]
    exact M.val.le_induce_top_verts
  have hedge : ∀ a b : Fin 3, a.val + 1 = b.val ∨ b.val + 1 = a.val →
      a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 ∨ a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1 := by decide
  rcases hedge x y (pathGraph_adj.mp hg) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hM
  · exact Or.inl (hM.trans (SimpleGraph.subgraphOfAdj_symm edge01))
  · exact Or.inr hM
  · exact Or.inr (hM.trans (SimpleGraph.subgraphOfAdj_symm edge12))

private def leftMaximum : MaximumMatchings threePath :=
  ⟨leftEdge, Subgraph.IsMatching.subgraphOfAdj edge01, by
    simp [unmatched, left_unmatched, deficiency_and_empty.1]⟩

private def rightMaximum : MaximumMatchings threePath :=
  ⟨rightEdge, Subgraph.IsMatching.subgraphOfAdj edge12, by
    simp [unmatched, right_unmatched, deficiency_and_empty.1]⟩

/-- The maximum matchings are exactly the two individual edges of the three-vertex path. -/
theorem maximum_matching_count : Nat.card (MaximumMatchings (pathGraph 3)) = 2 := by
  let f : Bool → MaximumMatchings threePath := fun b => if b then leftMaximum else rightMaximum
  have hne : leftMaximum ≠ rightMaximum := by
    intro h
    have he := congrArg (fun M : MaximumMatchings threePath => M.val.vertsᶜ) h
    change leftEdge.vertsᶜ = rightEdge.vertsᶜ at he
    simp [left_unmatched, right_unmatched] at he
  have hb : Function.Bijective f := by
    refine ⟨fun b c h => ?_, fun M => ?_⟩
    · cases b <;> cases c <;> simp_all [f, Ne.symm hne]
    · rcases maximum_is_edge M with h | h
      · exact ⟨true, Subtype.ext h.symm⟩
      · exact ⟨false, Subtype.ext h.symm⟩
  simpa using (Nat.card_congr (Equiv.ofBijective f hb)).symm

theorem maximum_matching_one_edge (M : MaximumMatchings (pathGraph 3)) : M.val.edgeSet.ncard = 1 := by
  rcases maximum_is_edge M with h | h
  · simp [h, leftEdge]
  · simp [h, rightEdge]

/-- Exercise 17.1, precisely the endpoints can be left unmatched by a maximum matching.

Math Workspace anchor: h-5b25138725fd7cd5 -/
theorem maximum_leaves_iff_endpoint (v : Fin 3) :
    (∃ M : MaximumMatchings (pathGraph 3), v ∉ M.val.verts) ↔ v ≠ 1 := by
  constructor
  · rintro ⟨M, hm⟩
    have hx : v ∈ M.val.vertsᶜ := hm
    rcases maximum_is_edge M with h | h
    · rw [h, left_unmatched, Set.mem_singleton_iff] at hx
      subst v
      decide
    · rw [h, right_unmatched, Set.mem_singleton_iff] at hx
      subst v
      decide
  · intro hv
    rcases (by decide : ∀ u : Fin 3, u ≠ 1 → u = 0 ∨ u = 2) v hv with rfl | rfl
    · exact ⟨rightMaximum, show (0 : Fin 3) ∈ rightEdge.vertsᶜ by simp [right_unmatched]⟩
    · exact ⟨leftMaximum, show (2 : Fin 3) ∈ leftEdge.vertsᶜ by simp [left_unmatched]⟩

theorem empty_not_maximal : ¬ IsMaximalDeficiencySet (pathGraph 3) ∅ := by
  intro h
  exact h.2 _ (by simp) middle_maximal_deficiency_set.1

end MathLibrary.NetworkFlow.TutteDeficiency.ThreeVertexPath
