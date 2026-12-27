import MathLibrary.ModelTheory.RandomGraphExtensionTheory
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Completing a simple graph by adjoining finite requests

A vertex either belongs to the input graph or names a pair of finite lists.
The new vertex sees precisely the positive list among the vertices already
present. Each member of either list has smaller size than the new vertex,
which provides the stages of the construction.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u

/-- The original vertices and the vertices built from finite requests. -/
inductive GraphExtensionVertex (V : Type u)
  | old : V → GraphExtensionVertex V
  | request : List (GraphExtensionVertex V) → List (GraphExtensionVertex V) → GraphExtensionVertex V

namespace GraphExtensionVertex

private theorem smaller_of_positive {V : Type u} {x : GraphExtensionVertex V}
    {positive negative : List (GraphExtensionVertex V)} (mem : x ∈ positive) :
    sizeOf x < sizeOf (request positive negative) :=
  (List.sizeOf_lt_of_mem mem).trans (by simp; omega)

private theorem smaller_of_negative {V : Type u} {x : GraphExtensionVertex V}
    {positive negative : List (GraphExtensionVertex V)} (mem : x ∈ negative) :
    sizeOf x < sizeOf (request positive negative) :=
  (List.sizeOf_lt_of_mem mem).trans (by simp)

private def completionAdj {V : Type u} (G : SimpleGraph V) :
    GraphExtensionVertex V → GraphExtensionVertex V → Prop
  | old x, old y => G.Adj x y
  | old x, request positive _ => old x ∈ positive
  | request positive _, old y => old y ∈ positive
  | x@(request positive _), y@(request otherPositive _) => y ∈ positive ∨ x ∈ otherPositive

/-- The extension graph retains the old adjacency and adds edges selected by
each finite request. -/
def completion {V : Type u} (G : SimpleGraph V) : SimpleGraph (GraphExtensionVertex V) where
  Adj := completionAdj G
  symm := by
    intro x y
    cases x <;> cases y <;> simp [completionAdj, G.adj_comm, or_comm]
  loopless := ⟨fun x => by
    cases x with
    | old x => exact G.loopless.irrefl x
    | request positive negative =>
      change ¬ ((request positive negative ∈ positive) ∨ (request positive negative ∈ positive))
      rintro (mem | mem) <;> exact (Nat.lt_irrefl _) (smaller_of_positive mem)⟩

/-- The old-vertex embedding reflects as well as preserves adjacency. -/
def oldEmbedding (V : Type u) : V ↪ GraphExtensionVertex V :=
  ⟨old, fun _ _ h => old.inj h⟩

theorem oldEmbedding_adj_iff {V : Type u} (G : SimpleGraph V) (a b : V) :
    (completion G).Adj (oldEmbedding V a) (oldEmbedding V b) ↔ G.Adj a b :=
  Iff.rfl

/-- Math Workspace anchor: h-66c096ad6db46087 (简单图的模型伴侣). -/
theorem completion_has_graph_extension_property {V : Type u} (G : SimpleGraph V) :
    GraphExtensionProperty (completion G) := by
  classical
  intro U W disjoint
  let p := U.toList
  let q := W.toList
  let x := request p q
  refine ⟨x, ?_, ?_⟩
  · intro y hy
    have inP : y ∈ p := Finset.mem_toList.mpr hy
    have older := smaller_of_positive (negative := q) inP
    refine ⟨fun eq => (Nat.lt_irrefl _) (eq ▸ older), ?_⟩
    cases y with
    | old a => exact inP
    | request yp yn => exact Or.inl inP
  · intro y hy
    have inQ : y ∈ q := Finset.mem_toList.mpr hy
    have older := smaller_of_negative (positive := p) inQ
    have notInP : y ∉ p := fun mem =>
      Finset.disjoint_left.mp disjoint (Finset.mem_toList.mp mem) hy
    refine ⟨fun eq => (Nat.lt_irrefl _) (eq ▸ older), ?_⟩
    cases y with
    | old a => exact notInP
    | request yp yn =>
      rintro (forward | reverse)
      · exact notInP forward
      · exact (Nat.lt_asymm older) (smaller_of_positive reverse)

end GraphExtensionVertex

/-- Math Workspace anchor: h-6985ef2c5aec8495 (接上三点路的两个端点).
The request for the two endpoints of a three-point path adds exactly the
two endpoint edges among the three original vertices. -/
theorem path_endpoint_request_adds_fourth_vertex :
    let G := SimpleGraph.pathGraph 3
    let H := GraphExtensionVertex.completion G
    let old := GraphExtensionVertex.oldEmbedding (Fin 3)
    let w := GraphExtensionVertex.request [old 0, old 2] [old 1]
    (∀ v : Fin 3, w ≠ old v) ∧ H.Adj w (old 0) ∧ H.Adj w (old 2) ∧ ¬ H.Adj w (old 1) ∧
      H.Adj (old 0) (old 1) ∧ H.Adj (old 1) (old 2) ∧ ¬ H.Adj (old 0) (old 2) := by
  simp only [GraphExtensionVertex.oldEmbedding, Function.Embedding.coeFn_mk]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v h
    cases h
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)
  · change GraphExtensionVertex.old (1 : Fin 3) ∉
      [GraphExtensionVertex.old 0, GraphExtensionVertex.old 2]
    simp
  · change (SimpleGraph.pathGraph 3).Adj 0 1
    rw [SimpleGraph.pathGraph_adj]
    decide
  · change (SimpleGraph.pathGraph 3).Adj 1 2
    rw [SimpleGraph.pathGraph_adj]
    decide
  · change ¬ (SimpleGraph.pathGraph 3).Adj 0 2
    rw [SimpleGraph.pathGraph_adj]
    decide

end MathLibrary.ModelTheory
