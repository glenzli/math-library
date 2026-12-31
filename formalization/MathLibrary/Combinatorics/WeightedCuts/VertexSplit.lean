import MathLibrary.Combinatorics.WeightedCuts.GraphProjection
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Option

/-! # Splitting a tree vertex and transporting the existing deletions -/

set_option autoImplicit false
set_option warningAsError true

open SimpleGraph

namespace MathLibrary.Combinatorics.WeightedCuts.VertexSplit

variable {B : Type*} [DecidableEq B] (p : B) (side : B → Bool)

/-- Contract the newly added edge to the original vertex. -/
def contract (x : Option B) : B := x.getD p

/-- Lift an endpoint of an old edge according to the side of its other endpoint. -/
def liftEnd (x y : B) : Option B :=
  if x = p ∧ side y = true then none else some x

@[simp] theorem contract_liftEnd (x y : B) :
    contract p (liftEnd p side x y) = x := by
  unfold liftEnd
  split
  · next h => exact h.1.symm
  · rfl

/-- Lift an unordered old edge, respecting the simultaneous choice of its endpoints. -/
def liftEdge : Sym2 B → Sym2 (Option B) :=
  Sym2.lift ⟨fun x y => s(liftEnd p side x y, liftEnd p side y x),
    fun _ _ => Sym2.eq_swap⟩

@[simp] theorem contract_liftEdge (e : Sym2 B) :
    Sym2.map (contract p) (liftEdge p side e) = e := by
  induction e using Sym2.ind with
  | h x y =>
      change s(contract p (liftEnd p side x y), contract p (liftEnd p side y x)) = _
      simp only [contract_liftEnd]

theorem liftEdge_injective : Function.Injective (liftEdge p side) := by
  intro e f h
  simpa only [contract_liftEdge] using congrArg (Sym2.map (contract p)) h

/-- The added edge joins the two copies of the split vertex. -/
def newEdge : Sym2 (Option B) := s(some p, none)

omit [DecidableEq B] in
theorem contract_newEdge : Sym2.map (contract p) (newEdge p) = s(p, p) := rfl

variable (G : SimpleGraph B)

theorem liftEdge_ne_newEdge {e : Sym2 B} (he : e ∈ G.edgeSet) :
    liftEdge p side e ≠ newEdge p := by
  intro h
  have projected := congrArg (Sym2.map (contract p)) h
  rw [contract_liftEdge, contract_newEdge] at projected
  exact G.not_isDiag_of_mem_edgeSet he (by rw [projected, Sym2.mk_isDiag_iff])

/-- Replace the vertex by two copies, attaching old edges to either copy and adding
the single edge between the copies. -/
def splitGraph : SimpleGraph (Option B) :=
  SimpleGraph.fromEdgeSet (liftEdge p side '' G.edgeSet ∪ {newEdge p})

theorem edgeSet_splitGraph :
    (splitGraph p side G).edgeSet = liftEdge p side '' G.edgeSet ∪ {newEdge p} := by
  rw [splitGraph, SimpleGraph.edgeSet_fromEdgeSet]
  apply sdiff_eq_left.mpr
  rw [Set.disjoint_left]
  intro e he hdiag
  obtain ⟨f, hf, rfl⟩ | hnew := he
  · exact G.not_isDiag_of_mem_edgeSet hf (by
      have projected := (Sym2.mem_diagSet.mp hdiag).map (f := contract p)
      simpa only [contract_liftEdge] using projected)
  · rw [Set.mem_singleton_iff.mp hnew] at hdiag
    exact Option.some_ne_none p (Sym2.mk_isDiag_iff.mp (Sym2.mem_diagSet.mp hdiag))

theorem new_adj : (splitGraph p side G).Adj (some p) none :=
  (SimpleGraph.fromEdgeSet_adj _).mpr ⟨Or.inr rfl, Option.some_ne_none p⟩

theorem lift_adj {x y : B} (h : G.Adj x y) :
    (splitGraph p side G).Adj (liftEnd p side x y) (liftEnd p side y x) := by
  apply (SimpleGraph.fromEdgeSet_adj _).mpr
  refine ⟨Or.inl ⟨s(x, y), h, rfl⟩, ?_⟩
  intro same
  exact h.ne (by simpa only [contract_liftEnd] using congrArg (contract p) same)

theorem project_adj ⦃x y : Option B⦄ (h : (splitGraph p side G).Adj x y) :
    G.Adj (contract p x) (contract p y) ∨ contract p x = contract p y := by
  have hraw := ((SimpleGraph.fromEdgeSet_adj _).mp h).1
  obtain ⟨e, he, heq⟩ | hnew := hraw
  · left
    change s(contract p x, contract p y) ∈ G.edgeSet
    rw [← Sym2.map_mk, ← heq, contract_liftEdge]
    exact he
  · right
    apply Sym2.mk_isDiag_iff.mp
    rw [← Sym2.map_mk, Set.mem_singleton_iff.mp hnew, contract_newEdge,
      Sym2.mk_isDiag_iff]

/-- Every adjacency is either the unique lift of a projected old edge or
the new joining edge. -/
theorem adj_cases {x y : Option B} (h : (splitGraph p side G).Adj x y) :
    (G.Adj (contract p x) (contract p y) ∧
      s(x, y) = liftEdge p side s(contract p x, contract p y)) ∨ s(x, y) = newEdge p := by
  have hraw := ((SimpleGraph.fromEdgeSet_adj _).mp h).1
  obtain ⟨e, he, heq⟩ | hnew := hraw
  · have h_proj : s(contract p x, contract p y) = e := by
      rw [← Sym2.map_mk, ← heq, contract_liftEdge]
    refine Or.inl ⟨?_, by rw [h_proj, heq]⟩
    change s(contract p x, contract p y) ∈ G.edgeSet
    rwa [h_proj]
  · exact Or.inr (Set.mem_singleton_iff.mp hnew)

omit [DecidableEq B] in
theorem fiber_reachable {K : SimpleGraph (Option B)} (hnew : K.Adj (some p) none)
    ⦃x y : Option B⦄ (h : contract p x = contract p y) : K.Reachable x y := by
  cases x with
  | none =>
      cases y with
      | none => exact SimpleGraph.Reachable.rfl
      | some b =>
          change p = b at h
          subst b
          exact hnew.symm.reachable
  | some a =>
      cases y with
      | none =>
          change a = p at h
          subst a
          exact hnew.reachable
      | some b =>
          change a = b at h
          subst b
          exact SimpleGraph.Reachable.rfl

theorem reachable_splitGraph (x y : Option B) :
    (splitGraph p side G).Reachable x y ↔ G.Reachable (contract p x) (contract p y) :=
  reachable_iff_of_projection (contract p) (fiber_reachable p (new_adj p side G))
    (fun {x y} h => ⟨liftEnd p side x y, liftEnd p side y x,
      contract_liftEnd p side x y, contract_liftEnd p side y x, lift_adj p side G h⟩)
    (project_adj p side G) x y

theorem reachable_delete_liftEdge {e : Sym2 B} (he : e ∈ G.edgeSet) (x y : Option B) :
    ((splitGraph p side G).deleteEdges {liftEdge p side e}).Reachable x y ↔
      (G.deleteEdges {e}).Reachable (contract p x) (contract p y) := by
  have hnew : ((splitGraph p side G).deleteEdges {liftEdge p side e}).Adj (some p) none :=
    SimpleGraph.deleteEdges_adj.mpr ⟨new_adj p side G, fun h =>
      liftEdge_ne_newEdge p side G he (Set.mem_singleton_iff.mp h).symm⟩
  refine reachable_after_delete_edge_iff_of_projection
    (contract p) (liftEdge p side e) e (fiber_reachable p hnew)
    (fun {a b} h => ⟨liftEnd p side a b, liftEnd p side b a,
      contract_liftEnd p side a b, contract_liftEnd p side b a, lift_adj p side G h⟩)
    (project_adj p side G) ?_ x y
  intro a b hab
  have hraw := ((SimpleGraph.fromEdgeSet_adj _).mp hab).1
  obtain ⟨f, _, hf⟩ | hjoin := hraw
  · rw [← Sym2.map_mk, ← hf, contract_liftEdge]
    exact ⟨fun h => liftEdge_injective p side h, congrArg (liftEdge p side)⟩
  · have hj : s(a, b) = newEdge p := Set.mem_singleton_iff.mp hjoin
    rw [← Sym2.map_mk, hj, contract_newEdge]
    have hne : s(p, p) ≠ e := by
      intro h
      exact G.not_isDiag_of_mem_edgeSet he (by rw [← h, Sym2.mk_isDiag_iff])
    exact ⟨fun h => (liftEdge_ne_newEdge p side G he h.symm).elim, fun h => (hne h).elim⟩

theorem isTree_splitGraph [Fintype B] (hG : G.IsTree) : (splitGraph p side G).IsTree := by
  have hdisj : Disjoint (liftEdge p side '' G.edgeSet) ({newEdge p} : Set (Sym2 (Option B))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨e, he, rfl⟩ hf
    exact liftEdge_ne_newEdge p side G he (Set.mem_singleton_iff.mp hf)
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨SimpleGraph.Connected.mk ?_, ?_⟩
  · intro x y
    exact (reachable_splitGraph p side G x y).mpr (hG.connected _ _)
  · rw [Nat.card_coe_set_eq, edgeSet_splitGraph, Set.ncard_union_eq hdisj,
      Set.ncard_image_of_injective _ (liftEdge_injective p side), Set.ncard_singleton]
    have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hG).2
    rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hcard
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← hcard]

end MathLibrary.Combinatorics.WeightedCuts.VertexSplit
