import Mathlib.ModelTheory.Graph
import Mathlib.ModelTheory.Complexity
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Quantifier preservation for concrete graph formulas

Induced-subgraph embeddings preserve the truth of atomic adjacency in both
directions. The examples exhibit the different behavior of two-step walks,
degree at most one and degree exactly one.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u v

/-- Interpret a graph formula in the first-order structure attached to a graph. -/
def holdsInSimpleGraph {V : Type u} {α : Type v} (G : SimpleGraph V)
    (φ : Language.graph.Formula α) (a : α → V) : Prop :=
  letI := G.structure
  φ.Realize a

/-- The counterexamples below use ordinary small nonempty simple graphs. -/
def equivalentInSimpleGraphs {α : Type v} (φ ψ : Language.graph.Formula α) : Prop :=
  ∀ (V : Type) [Nonempty V] (G : SimpleGraph V) (a : α → V),
    holdsInSimpleGraph G φ a ↔ holdsInSimpleGraph G ψ a

private def adjacencyEmbedding {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V ↪ W)
    (preserves : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y) :
    letI := G.structure
    letI := H.structure
    V ↪[Language.graph] W := by
  letI := G.structure
  letI := H.structure
  exact
    { toEmbedding := f
      map_fun' := fun {_} fn => Empty.elim fn
      map_rel' := fun {_} r xs => by
        cases r
        exact preserves (xs 0) (xs 1) }

private theorem existential_holds_in_larger_induced_graph {V : Type u} {W : Type v}
    {α : Type} {φ : Language.graph.Formula α} (fragment : φ.IsExistential)
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V ↪ W)
    (induced : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y) (a : α → V) :
    holdsInSimpleGraph G φ a → holdsInSimpleGraph H φ (f ∘ a) := by
  letI := G.structure
  letI := H.structure
  let e := adjacencyEmbedding G H f induced
  have transfer := fragment.realize_embedding e (v := a) (xs := default)
  rw [Unique.eq_default (e ∘ (default : Fin 0 → V))] at transfer
  exact transfer

private theorem universal_holds_in_smaller_induced_graph {V : Type u} {W : Type v}
    {α : Type} {φ : Language.graph.Formula α} (fragment : φ.IsUniversal)
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V ↪ W)
    (induced : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y) (a : α → V) :
    holdsInSimpleGraph H φ (f ∘ a) → holdsInSimpleGraph G φ a := by
  letI := G.structure
  letI := H.structure
  let e := adjacencyEmbedding G H f induced
  have transfer := fragment.realize_embedding e (v := a) (xs := default)
  rw [Unique.eq_default (e ∘ (default : Fin 0 → V))] at transfer
  exact transfer

/-- There is a two-step walk from the first named vertex to the second. -/
def twoHopFormula : Language.graph.Formula (Fin 2) :=
  let left : Language.graph.Term (Fin 2 ⊕ Fin 1) := .var (Sum.inl 0)
  let right : Language.graph.Term (Fin 2 ⊕ Fin 1) := .var (Sum.inl 1)
  let mid : Language.graph.Term (Fin 2 ⊕ Fin 1) := .var (Sum.inr 0)
  (adj.boundedFormula₂ left mid ⊓ adj.boundedFormula₂ mid right).ex

theorem twoHopFormula_isExistential : twoHopFormula.IsExistential :=
  BoundedFormula.IsExistential.ex ((BoundedFormula.IsAtomic.rel _ _).isQF.inf
    (BoundedFormula.IsAtomic.rel _ _).isQF).isExistential

private theorem realizes_twoHopFormula {V : Type u} (G : SimpleGraph V) (a : Fin 2 → V) :
    holdsInSimpleGraph G twoHopFormula a ↔ ∃ y : V, G.Adj (a 0) y ∧ G.Adj y (a 1) := by
  letI := G.structure
  simp only [holdsInSimpleGraph, twoHopFormula, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr, Fin.snoc_zero]
  rfl

private def pathEnds : Fin 2 ↪ Fin 3 :=
  ⟨![0,2], by decide⟩

private theorem path_ends_comap :
    ∀ x y : Fin 2, (SimpleGraph.pathGraph 3).Adj (pathEnds x) (pathEnds y) ↔
      (⊥ : SimpleGraph (Fin 2)).Adj x y := by
  intro x y
  rw [SimpleGraph.pathGraph_adj]
  fin_cases x <;> fin_cases y <;> decide

/-- Math Workspace anchor: h-2fe3813fa25a1d6b (The two induced-subgraph interpretations).
The path endpoints lose their two-step witness in the induced edgeless pair.
This excludes every universally quantified equivalent formula. -/
theorem two_hop_path_obstructs_universal_equivalence :
    holdsInSimpleGraph (SimpleGraph.pathGraph 3) twoHopFormula (![0,2]) ∧
    ¬ holdsInSimpleGraph (⊥ : SimpleGraph (Fin 2)) twoHopFormula id ∧
    ¬ ∃ ψ : Language.graph.Formula (Fin 2), ψ.IsUniversal ∧ equivalentInSimpleGraphs twoHopFormula ψ := by
  have pathTruth : holdsInSimpleGraph (SimpleGraph.pathGraph 3) twoHopFormula (![0,2]) := by
    apply (realizes_twoHopFormula _ _).mpr
    refine ⟨1, ?_, ?_⟩ <;> rw [SimpleGraph.pathGraph_adj] <;> decide
  have missing : ¬ holdsInSimpleGraph (⊥ : SimpleGraph (Fin 2)) twoHopFormula id := by
    rw [realizes_twoHopFormula]
    simp
  refine ⟨pathTruth,missing,?_⟩
  rintro ⟨ψ,universal,equiv⟩
  have inLarger := (equiv (Fin 3) (SimpleGraph.pathGraph 3) (![0,2])).mp pathTruth
  have inSmaller := universal_holds_in_smaller_induced_graph universal
    (⊥ : SimpleGraph (Fin 2)) (SimpleGraph.pathGraph 3) pathEnds path_ends_comap id inLarger
  exact missing ((equiv (Fin 2) ⊥ id).mpr inSmaller)

/-- Math Workspace anchor: h-2fe3813fa25a1d6b (Edge reflection is necessary).
A bijection of graph vertices can preserve edges without reflecting them. -/
theorem edgeless_pair_map_does_not_reflect_edges :
    ∃ e : Fin 2 ↪ Fin 2,
      (∀ v w, (⊥ : SimpleGraph (Fin 2)).Adj v w → (⊤ : SimpleGraph (Fin 2)).Adj (e v) (e w)) ∧
      ¬ (∀ v w, (⊤ : SimpleGraph (Fin 2)).Adj (e v) (e w) →
        (⊥ : SimpleGraph (Fin 2)).Adj v w) := by
  refine ⟨Function.Embedding.refl _, by simp, fun all => ?_⟩
  have edge : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  exact all 0 1 edge

private def graphX (n : ℕ) : Language.graph.Term (Unit ⊕ Fin n) := .var (Sum.inl ())

/-- At most one neighbor is expressed by two universal quantifiers. -/
def atMostOneNeighborFormula : Language.graph.Formula Unit :=
  let y : Language.graph.Term (Unit ⊕ Fin 2) := .var (Sum.inr 0)
  let z : Language.graph.Term (Unit ⊕ Fin 2) := .var (Sum.inr 1)
  (((adj.boundedFormula₂ (graphX 2) y) ⊓ (adj.boundedFormula₂ (graphX 2) z)).imp
    (BoundedFormula.equal y z)).all.all

theorem atMostOneNeighborFormula_isUniversal : atMostOneNeighborFormula.IsUniversal :=
  ((((BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF).imp
    (BoundedFormula.IsAtomic.equal _ _).isQF).isUniversal.all).all

/-- A vertex has exactly one neighbor when there is a neighbor and all
neighbors are equal to the witness. -/
def exactlyOneNeighborFormula : Language.graph.Formula Unit :=
  let y : Language.graph.Term (Unit ⊕ Fin 1) := .var (Sum.inr 0)
  let y' : Language.graph.Term (Unit ⊕ Fin 2) := .var (Sum.inr 0)
  let z : Language.graph.Term (Unit ⊕ Fin 2) := .var (Sum.inr 1)
  ((adj.boundedFormula₂ (graphX 1) y) ⊓
    ((adj.boundedFormula₂ (graphX 2) z).imp (BoundedFormula.equal z y')).all).ex

private theorem realizes_atMostOneNeighborFormula {V : Type u} (G : SimpleGraph V) (x : V) :
    holdsInSimpleGraph G atMostOneNeighborFormula (fun _ => x) ↔
      ∀ y z, G.Adj x y → G.Adj x z → y = z := by
  letI := G.structure
  simp only [holdsInSimpleGraph, atMostOneNeighborFormula, Formula.Realize, graphX,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_rel₂, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Fin.snoc, and_imp]
  rfl

private theorem realizes_exactlyOneNeighborFormula {V : Type u} (G : SimpleGraph V) (x : V) :
    holdsInSimpleGraph G exactlyOneNeighborFormula (fun _ => x) ↔ ∃! y, G.Adj x y := by
  letI := G.structure
  simp only [holdsInSimpleGraph, exactlyOneNeighborFormula, Formula.Realize, graphX,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_rel₂,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.snoc]
  rfl

private def firstPair : Fin 2 ↪ Fin 3 :=
  ⟨![0,1],by decide⟩

private def singletonIntoEdge : Unit ↪ Fin 2 :=
  ⟨fun _ => 1, fun _ _ _ => Subsingleton.elim _ _⟩

private theorem firstPair_induced (a b : Fin 2) :
    (SimpleGraph.pathGraph 3).Adj (firstPair a) (firstPair b) ↔
      (SimpleGraph.pathGraph 2).Adj a b := by
  simp only [SimpleGraph.pathGraph_adj]
  fin_cases a <;> fin_cases b <;> decide

private theorem singletonIntoEdge_induced (a b : Unit) :
    (SimpleGraph.pathGraph 2).Adj (singletonIntoEdge a) (singletonIntoEdge b) ↔
      (⊥ : SimpleGraph Unit).Adj a b := by
  simp [singletonIntoEdge]

/-- Math Workspace anchor: h-5ef8f428568c1fe2 (The universal neighbor bound).
The at-most-one-neighbor formula is universal and is destroyed by adding a second neighbor. -/
theorem at_most_one_neighbor_not_equivalent_to_existential :
    atMostOneNeighborFormula.IsUniversal ∧
      ¬ ∃ ψ : Language.graph.Formula Unit, ψ.IsExistential ∧
        equivalentInSimpleGraphs atMostOneNeighborFormula ψ := by
  refine ⟨atMostOneNeighborFormula_isUniversal,?_⟩
  rintro ⟨ψ,existential,equiv⟩
  have once : holdsInSimpleGraph (SimpleGraph.pathGraph 2) atMostOneNeighborFormula (fun _ => 1) :=
    (realizes_atMostOneNeighborFormula _ _).mpr (by simp only [SimpleGraph.pathGraph_adj]; decide)
  have twice : ¬ holdsInSimpleGraph (SimpleGraph.pathGraph 3) atMostOneNeighborFormula (fun _ => 1) := by
    rw [realizes_atMostOneNeighborFormula]
    simp only [SimpleGraph.pathGraph_adj]
    decide
  have smallψ := (equiv _ _ _).mp once
  have largeψ := existential_holds_in_larger_induced_graph existential
    (SimpleGraph.pathGraph 2) (SimpleGraph.pathGraph 3) firstPair firstPair_induced (fun _ => 1) smallψ
  exact twice ((equiv _ _ _).mpr largeψ)

/-- Math Workspace anchor: h-deaea04e5bd20731 (The two failures of preservation).
Exactly one neighbor is preserved in neither direction along induced embeddings. -/
theorem exactly_one_neighbor_neither_existential_nor_universal :
    (¬ ∃ ψ : Language.graph.Formula Unit, ψ.IsExistential ∧
      equivalentInSimpleGraphs exactlyOneNeighborFormula ψ) ∧
    (¬ ∃ ψ : Language.graph.Formula Unit, ψ.IsUniversal ∧
      equivalentInSimpleGraphs exactlyOneNeighborFormula ψ) := by
  have edge : holdsInSimpleGraph (SimpleGraph.pathGraph 2) exactlyOneNeighborFormula (fun _ => 1) := by
    rw [realizes_exactlyOneNeighborFormula]
    simp only [SimpleGraph.pathGraph_adj, ExistsUnique]
    decide
  constructor
  · rintro ⟨ψ,existential,equiv⟩
    have fails : ¬ holdsInSimpleGraph (SimpleGraph.pathGraph 3) exactlyOneNeighborFormula (fun _ => 1) := by
      rw [realizes_exactlyOneNeighborFormula]
      simp only [SimpleGraph.pathGraph_adj, ExistsUnique]
      decide
    have φSmall := (equiv _ _ _).mp edge
    have φLarge := existential_holds_in_larger_induced_graph existential
      (SimpleGraph.pathGraph 2) (SimpleGraph.pathGraph 3) firstPair firstPair_induced (fun _ => 1) φSmall
    exact fails ((equiv _ _ _).mpr φLarge)
  · rintro ⟨ψ,universal,equiv⟩
    have fails : ¬ holdsInSimpleGraph (⊥ : SimpleGraph Unit) exactlyOneNeighborFormula (fun _ => ()) := by
      rw [realizes_exactlyOneNeighborFormula]
      simp
    have φEdge := (equiv _ _ _).mp edge
    have φPoint := universal_holds_in_smaller_induced_graph universal (⊥ : SimpleGraph Unit)
      (SimpleGraph.pathGraph 2) singletonIntoEdge singletonIntoEdge_induced (fun _ => ()) φEdge
    exact fails ((equiv _ _ _).mpr φPoint)

end MathLibrary.ModelTheory
