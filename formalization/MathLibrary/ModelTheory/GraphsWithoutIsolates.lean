import MathLibrary.ModelTheory.RandomGraphModelCompanion
import MathLibrary.ModelTheory.GraphFormulaPreservation

/-!
# Simple graphs without isolated vertices

Adjoining a private leaf to each isolated vertex gives an induced extension
without isolated vertices. An edge embeds in a triangle, where its endpoints
gain a common neighbor.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language Structure

namespace MathLibrary.ModelTheory

universe u

/-- Every vertex has a neighbor. -/
def noIsolatedVerticesSentence : Language.graph.Sentence :=
  let x : Language.graph.Term (Empty ⊕ Fin 2) := .var (.inr 0)
  let y : Language.graph.Term (Empty ⊕ Fin 2) := .var (.inr 1)
  (adj.boundedFormula₂ x y).ex.all

def noIsolatedVerticesTheory : Language.graph.Theory :=
  Theory.simpleGraph ∪ {noIsolatedVerticesSentence}

instance {M : Type u} [Language.graph.Structure M] [M ⊨ noIsolatedVerticesTheory] :
    M ⊨ Theory.simpleGraph := (inferInstance : M ⊨ noIsolatedVerticesTheory).mono Set.subset_union_left

theorem realizes_no_isolated_vertices_sentence {M : Type u} [Language.graph.Structure M]
    [M ⊨ Theory.simpleGraph] :
    M ⊨ noIsolatedVerticesSentence ↔ ∀ v : M, ∃ w : M, (simpleGraphOfStructure M).Adj v w := by
  simp only [noIsolatedVerticesSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inr]
  rfl

private theorem model_no_isolated_vertices {M : Type u} [Language.graph.Structure M]
    [M ⊨ Theory.simpleGraph] (neighbors : ∀ v : M, ∃ w : M, (simpleGraphOfStructure M).Adj v w) :
    M ⊨ noIsolatedVerticesTheory :=
  ⟨fun σ mem => by
    rcases mem with sg | singleton
    · exact (inferInstance : M ⊨ Theory.simpleGraph).realize_of_mem σ sg
    · obtain rfl := Set.mem_singleton_iff.mp singleton
      exact realizes_no_isolated_vertices_sentence.mpr neighbors⟩

/-- The isolated old vertices index the new leaves. -/
def IsolatedVertex {V : Type u} (G : SimpleGraph V) :=
  {v : V // ∀ w, ¬ G.Adj v w}

private def leafAdj {V : Type u} (G : SimpleGraph V) :
    V ⊕ IsolatedVertex G → V ⊕ IsolatedVertex G → Prop
  | .inl v, .inl w => G.Adj v w
  | .inl v, .inr w => v = w.val
  | .inr v, .inl w => w = v.val
  | .inr _, .inr _ => False

/-- The induced extension that adds one private leaf at every isolated vertex. -/
def attachLeavesAtIsolatedVertices {V : Type u} (G : SimpleGraph V) :
    SimpleGraph (V ⊕ IsolatedVertex G) where
  Adj := leafAdj G
  symm := by
    intro v w
    cases v <;> cases w <;> simp [leafAdj, G.adj_comm]
  loopless := ⟨fun x => by
    cases x with
    | inl v => exact G.loopless.irrefl v
    | inr _ => exact id⟩

theorem private_leaves_remove_isolates {V : Type u} (G : SimpleGraph V) :
    ∀ v, ∃ w, (attachLeavesAtIsolatedVertices G).Adj v w := by
  classical
  intro v
  cases v with
  | inl v =>
    by_cases neighbors : ∃ w, G.Adj v w
    · obtain ⟨w, adj⟩ := neighbors
      exact ⟨.inl w, adj⟩
    · let leaf : IsolatedVertex G := ⟨v, fun w adj => neighbors ⟨w, adj⟩⟩
      exact ⟨.inr leaf, rfl⟩
  | inr leaf => exact ⟨.inl leaf.val, rfl⟩

theorem graphs_embed_in_graphs_without_isolates : ModelsEmbed Theory.simpleGraph noIsolatedVerticesTheory := by
  intro A
  let G := simpleGraphOfStructure A
  let V := A ⊕ IsolatedVertex G
  let H := attachLeavesAtIsolatedVertices G
  letI : Language.graph.Structure V := H.structure
  letI : V ⊨ Theory.simpleGraph := simpleGraph_model H
  haveI : V ⊨ noIsolatedVerticesTheory := by
    apply model_no_isolated_vertices
    rw [SimpleGraph.simpleGraphOfStructure]
    exact private_leaves_remove_isolates G
  letI : Nonempty V := ⟨.inl (Classical.choice (inferInstance : Nonempty A))⟩
  let B := Theory.ModelType.of noIsolatedVerticesTheory V
  let e : A ↪[Language.graph] B :=
    { toEmbedding := ⟨Sum.inl, Sum.inl_injective⟩
      map_fun' := fun {_} symbol => Empty.elim symbol
      map_rel' := by
        intro n r xs
        cases r
        change RelMap adj ![xs 0, xs 1] ↔ RelMap adj xs
        have tuple : (![xs 0, xs 1] : Fin 2 → A) = xs := by
          funext i
          fin_cases i <;> rfl
        rw [tuple] }
  exact ⟨B, ⟨e⟩⟩

theorem graphs_without_isolates_have_same_universal_consequences :
    universalConsequences Theory.simpleGraph = universalConsequences noIsolatedVerticesTheory := by
  apply (universalConsequences_eq_iff_mutual_embeddings _ _).mpr
  refine ⟨graphs_embed_in_graphs_without_isolates, ?_⟩
  intro A
  exact ⟨Theory.ModelType.of Theory.simpleGraph (A : Type), ⟨Embedding.refl _ _⟩⟩

/-- Math Workspace anchor: h-c55fa4dd06073f9f (没有孤立点的模型伴侣). -/
theorem graphs_without_isolates_model_companion :
    ModelCompanion noIsolatedVerticesTheory graphExtensionTheory := by
  refine ⟨graph_extension_theory_model_complete, ?_, ?_⟩
  · intro A
    exact simple_graphs_model_companion.2.1 (Theory.ModelType.of Theory.simpleGraph (A : Type))
  · intro A
    have property : GraphExtensionProperty (simpleGraphOfStructure A) :=
      graph_extension_theory_iff_property.mp A.is_model
    haveI : A ⊨ noIsolatedVerticesTheory := model_no_isolated_vertices (by
      intro v
      obtain ⟨w, connected, _⟩ := property {v} ∅ (by simp)
      exact ⟨w, (simpleGraphOfStructure A).symm ((connected v (by simp)).2)⟩)
    exact ⟨Theory.ModelType.of noIsolatedVerticesTheory (A : Type), ⟨Embedding.refl _ _⟩⟩

section CompleteGraphs

private local instance (M : Type) : Language.graph.Structure M :=
  (⊤ : SimpleGraph M).structure

private local instance (M : Type) : M ⊨ Theory.simpleGraph :=
  simpleGraph_model ⊤

private local instance (M : Type) [Nontrivial M] : M ⊨ noIsolatedVerticesTheory := by
  apply model_no_isolated_vertices
  rw [SimpleGraph.simpleGraphOfStructure]
  intro v
  obtain ⟨w, diff⟩ := exists_ne v
  exact ⟨w, diff.symm⟩

private theorem realizes_common_neighbor_in_complete_graph {M : Type}
    (a : Fin 2 → M) :
    twoHopFormula.Realize a ↔ ∃ x : M, a 0 ≠ x ∧ x ≠ a 1 := by
  simp only [twoHopFormula, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.snoc_zero]
  rfl

/-- Math Workspace anchor: h-c55fa4dd06073f9f (没有孤立点的模型伴侣).
A complete edge and a complete triangle both lack isolated vertices. Their
induced embedding fails to reflect the existence of a common neighbor. -/
theorem graphs_without_isolates_not_model_complete : ¬ ModelComplete noIsolatedVerticesTheory := by
  intro complete
  let A := Theory.ModelType.of noIsolatedVerticesTheory (Fin 2)
  let B := Theory.ModelType.of noIsolatedVerticesTheory (Fin 3)
  let f : Fin 2 ↪ Fin 3 := ⟨![0, 1], by decide⟩
  let e : A ↪[Language.graph] B :=
    { toEmbedding := f
      map_fun' := fun {_} symbol => Empty.elim symbol
      map_rel' := by
        intro n r xs
        cases r
        change f (xs 0) ≠ f (xs 1) ↔ xs 0 ≠ xs 1
        exact f.injective.ne_iff }
  let a : Fin 2 → Fin 2 := id
  have missed : ¬ twoHopFormula.Realize a := by
    rintro truth
    obtain ⟨x, low, high⟩ := (realizes_common_neighbor_in_complete_graph a).mp truth
    fin_cases x
    · exact low rfl
    · exact high rfl
  have added : twoHopFormula.Realize (e ∘ a) := by
    apply (realizes_common_neighbor_in_complete_graph _).mpr
    refine ⟨(2 : Fin 3), ?_, ?_⟩
    · change (0 : Fin 3) ≠ 2
      decide
    · change (2 : Fin 3) ≠ 1
      decide
  obtain ⟨j, h⟩ := complete A B e
  have eq : (j : Fin 2 → Fin 3) = e := funext h
  exact missed ((j.map_formula twoHopFormula a).mp (eq.symm ▸ added))

end CompleteGraphs

end MathLibrary.ModelTheory
