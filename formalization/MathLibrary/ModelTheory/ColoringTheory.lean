import Mathlib.ModelTheory.Satisfiability

/-!
# First-order compactness for graph coloring

A vertex has a constant symbol, and a color has a unary predicate. An edge
gives a sentence disallowing any common color, including when both vertices
are the same.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u w

/-- Proper coloring works for relations that can include loops. -/
def ProperVertexColoring {V : Type u} {C : Type w} (E : V → V → Prop) (χ : V → C) : Prop :=
  ∀ ⦃v w : V⦄, E v w → χ v ≠ χ w

/-- A palette suffices if some function into it separates every edge. -/
def VertexColorable {V : Type u} (E : V → V → Prop) (k : ℕ) : Prop :=
  ∃ χ : V → Fin k, ProperVertexColoring E χ

/-- Math Workspace anchor: h-8eca93ad3bd6b873 (A loop obstructs the finite palette).
A loop obstructs every palette, including on the singleton induced subgraph. -/
theorem loop_obstructs_coloring {V : Type u} {E : V → V → Prop} {v : V} (loop : E v v) (k : ℕ) :
    ¬ VertexColorable E k ∧
      ¬ VertexColorable (fun a b : ({v} : Set V) => E a.val b.val) k := by
  refine ⟨fun ⟨_, colors⟩ => colors loop rfl, fun ⟨_, colors⟩ => ?_⟩
  let point : ({v} : Set V) := ⟨v, rfl⟩
  exact colors (v := point) (w := point) loop rfl

/-- An empty vertex set has a coloring for every palette. -/
theorem empty_is_vertexColorable {E : Empty → Empty → Prop} (k : ℕ) : VertexColorable E k :=
  ⟨Empty.elim, fun {v} => Empty.elim v⟩

/-- One color suffices exactly when the edge relation is empty. -/
theorem vertexColorable_one_iff {V : Type u} (E : V → V → Prop) :
    VertexColorable E 1 ↔ ∀ v w, ¬ E v w := by
  constructor
  · rintro ⟨χ, proper⟩ v w edge
    exact proper edge (Subsingleton.elim (χ v) (χ w))
  · exact fun emptyEdges => ⟨fun _ => 0, fun {v w} edge => (emptyEdges v w edge).elim⟩

/-- The only function symbols in the coloring language are names for vertices. -/
inductive ColoringFunction (V : Type u) : ℕ → Type u
  | vertex (v : V) : ColoringFunction V 0

/-- The only relation symbols in the coloring language are unary color predicates. -/
inductive ColoringRelation (k : ℕ) : ℕ → Type
  | color (i : Fin k) : ColoringRelation k 1

/-- The graph supplies the edge sentences, so no edge symbol is needed in the language. -/
def coloringLanguage (V : Type u) (k : ℕ) : Language.{u,0} :=
  ⟨ColoringFunction V, ColoringRelation k⟩

/-- The language constant naming a vertex. -/
def coloringName {V : Type u} {k : ℕ} (v : V) : (coloringLanguage V k).Constants :=
  ColoringFunction.vertex v

private def coloredBy {V : Type u} {k : ℕ} {n : ℕ}
    (c : Fin k) (x : (coloringLanguage V k).Term (Empty ⊕ Fin n)) :
    (coloringLanguage V k).BoundedFormula Empty n :=
  Relations.boundedFormula₁ (L := coloringLanguage V k) (.color c) x

/-- The first sentence asserts that each element is colored in exactly one way. -/
noncomputable def exactlyOneColor (V : Type u) (k : ℕ) : (coloringLanguage V k).Sentence :=
  let x : (coloringLanguage V k).Term (Empty ⊕ Fin 1) := .var (Sum.inr 0)
  ((BoundedFormula.iSup (fun i : Fin k => coloredBy i x)) ⊓
    (BoundedFormula.iInf (fun p : {p : Fin k × Fin k // p.1 < p.2} =>
      ((coloredBy p.val.1 x) ⊓ (coloredBy p.val.2 x)).not))).all

/-- The sentence for an edge requires the colors of its endpoint names to differ. -/
noncomputable def edgeColorSentence {V : Type u} (k : ℕ) (v w : V) :
    (coloringLanguage V k).Sentence :=
  BoundedFormula.iInf (fun i : Fin k =>
    ((coloredBy i (coloringName v).term) ⊓ (coloredBy i (coloringName w).term)).not)

/-- The theory consists of the color sentence together with all edge sentences. -/
noncomputable def coloringTheory {V : Type u} (E : V → V → Prop) (k : ℕ) :
    (coloringLanguage V k).Theory :=
  {exactlyOneColor V k} ∪
    Set.range (fun p : {p : V × V // E p.1 p.2} => edgeColorSentence k p.val.1 p.val.2)

/-- The interpretation of one color predicate at a point. -/
def hasColor {V : Type u} {k : ℕ} {N : Type w} [(coloringLanguage V k).Structure N]
    (i : Fin k) (a : N) : Prop :=
  Structure.RelMap (L := coloringLanguage V k) (.color i) ![a]

/-- The interpretation of a vertex name. -/
def namedPoint {V : Type u} {k : ℕ} {N : Type w} [(coloringLanguage V k).Structure N]
    (v : V) : N :=
  constantMap (L := coloringLanguage V k) (M := N) (coloringName (k := k) v)

theorem realize_exactlyOneColor {V : Type u} {k : ℕ} {N : Type w}
    [(coloringLanguage V k).Structure N] :
    N ⊨ exactlyOneColor V k ↔ ∀ a : N, ∃! i : Fin k, hasColor (V := V) i a := by
  simp only [exactlyOneColor, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_inf, BoundedFormula.realize_iSup, BoundedFormula.realize_iInf,
    BoundedFormula.realize_not, coloredBy, BoundedFormula.realize_rel₁, Term.realize_var,
    Sum.elim_inr, Fin.snoc_zero, hasColor]
  constructor
  · intro all a
    obtain ⟨⟨i, hi⟩, disjoint⟩ := all a
    refine ⟨i,hi,fun j hj => ?_⟩
    rcases lt_trichotomy j i with lt | eq | gt
    · exact (disjoint ⟨(j,i),lt⟩ ⟨hj,hi⟩).elim
    · exact eq
    · exact (disjoint ⟨(i,j),gt⟩ ⟨hi,hj⟩).elim
  · intro all a
    obtain ⟨i,hi,unique⟩ := all a
    refine ⟨⟨i,hi⟩, fun p ⟨h₁,h₂⟩ => ?_⟩
    exact p.property.ne ((unique _ h₁).trans (unique _ h₂).symm)

theorem realize_edgeColorSentence {V : Type u} {k : ℕ} {N : Type w}
    [(coloringLanguage V k).Structure N] (v w : V) :
    N ⊨ edgeColorSentence k v w ↔
      ∀ i : Fin k, ¬ (hasColor (V := V) i (namedPoint (k := k) v : N) ∧ hasColor (V := V) i (namedPoint (k := k) w : N)) := by
  simp only [edgeColorSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_iInf,
    BoundedFormula.realize_not, BoundedFormula.realize_inf, coloredBy,
    BoundedFormula.realize_rel₁, Term.realize_constants, hasColor, namedPoint]

/-- Interpret vertex names by points and the color predicates by the fibers of the assigned colors. -/
@[implicit_reducible] def coloringPartitionStructure {V : Type u} {k : ℕ} {N : Type w}
    (names : V → N) (colors : N → Fin k) : (coloringLanguage V k).Structure N where
  funMap | .vertex v => fun _ => names v
  RelMap | .color i => fun x => colors (x 0) = i

/-- A partition model realizes the color sentence, with the prescribed colors on named points. -/
theorem coloringPartitionStructure_exactlyOne {V : Type u} {k : ℕ} {N : Type w}
    (names : V → N) (colors : N → Fin k) :
    letI := coloringPartitionStructure names colors
    N ⊨ exactlyOneColor V k := by
  letI := coloringPartitionStructure names colors
  apply realize_exactlyOneColor.mpr
  intro a
  exact ⟨colors a, rfl, fun _ h => h.symm⟩

theorem coloringPartitionStructure_edge {V : Type u} {k : ℕ} {N : Type w}
    (names : V → N) (colors : N → Fin k) (v w : V) :
    letI := coloringPartitionStructure names colors
    N ⊨ edgeColorSentence k v w ↔ colors (names v) ≠ colors (names w) := by
  letI := coloringPartitionStructure names colors
  rw [realize_edgeColorSentence]
  change (∀ i : Fin k, ¬ (colors (names v) = i ∧ colors (names w) = i)) ↔ _
  exact ⟨fun all eq => all _ ⟨rfl, eq.symm⟩, fun ne _ both => ne (both.1.trans both.2.symm)⟩

/-- Such a partition is a model precisely when the named points define a proper coloring. -/
theorem coloringPartitionStructure_model {V : Type u} {k : ℕ} {N : Type w}
    (E : V → V → Prop) (names : V → N) (colors : N → Fin k) :
    letI := coloringPartitionStructure names colors
    N ⊨ coloringTheory E k ↔ ProperVertexColoring E (colors ∘ names) := by
  letI := coloringPartitionStructure names colors
  constructor
  · intro model v w edge
    exact (coloringPartitionStructure_edge names colors v w).mp
      (model.realize_of_mem _ (Or.inr ⟨⟨(v,w),edge⟩, rfl⟩))
  · intro proper
    constructor
    rintro φ (one | ⟨p,rfl⟩)
    · obtain rfl := Set.mem_singleton_iff.mp one
      exact coloringPartitionStructure_exactlyOne names colors
    · exact (coloringPartitionStructure_edge names colors p.val.1 p.val.2).mpr (proper p.property)

/-- Math Workspace anchor: h-6d3cef538ba7d3e5 (Exact model-coloring correspondence).
Every nonempty model yields a coloring, and a coloring gives a model whose carrier is the palette. -/
theorem coloringTheory_satisfiable_iff {V : Type u} (E : V → V → Prop) {k : ℕ} (hk : 0 < k) :
    (coloringTheory E k).IsSatisfiable ↔ VertexColorable E k := by
  classical
  constructor
  · rintro ⟨N⟩
    have colors := (realize_exactlyOneColor (V := V) (k := k) (N := N)).mp
      (N.is_model.realize_of_mem _ (Or.inl rfl))
    have colorFor (v : V) : ∃ i : Fin k, hasColor (V := V) i (namedPoint (k := k) v : N) :=
      (colors _).exists
    choose χ has using colorFor
    refine ⟨χ, fun {v w} edge equal => ?_⟩
    have edgeTruth := N.is_model.realize_of_mem (edgeColorSentence k v w)
      (Or.inr ⟨⟨(v,w),edge⟩,rfl⟩)
    have separated := (realize_edgeColorSentence (k := k) v w).mp edgeTruth
    exact separated (χ v) ⟨has v, equal.symm ▸ has w⟩
  · rintro ⟨χ, proper⟩
    letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    letI := coloringPartitionStructure χ id
    haveI : (Fin k) ⊨ coloringTheory E k := (coloringPartitionStructure_model E χ id).mpr proper
    exact Theory.Model.isSatisfiable (M := Fin k) (T := coloringTheory E k)

private theorem finite_fragment_of_coloringTheory {V : Type u} {E : V → V → Prop}
    {k : ℕ} (hk : 0 < k)
    (localColorings : ∀ F : Finset V, VertexColorable (fun v w : F => E v.val w.val) k) :
    (coloringTheory E k).IsFinitelySatisfiable := by
  classical
  intro Γ included
  let Edges := {p : V × V // E p.1 p.2}
  let sentence (p : Edges) := edgeColorSentence k p.val.1 p.val.2
  let support (φ : (coloringLanguage V k).Sentence) : Finset V :=
    if belongs : φ ∈ Set.range sentence then
      {(Classical.choose belongs).val.1, (Classical.choose belongs).val.2}
    else ∅
  let F := Γ.biUnion support
  obtain ⟨onF, onF_proper⟩ := localColorings F
  let asName (v : V) : Fin k := if h : v ∈ F then onF ⟨v,h⟩ else ⟨0,hk⟩
  letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  letI := coloringPartitionStructure asName id
  haveI : Fin k ⊨ (Γ : (coloringLanguage V k).Theory) := by
    constructor
    intro φ hφ
    by_cases edge : φ ∈ Set.range sentence
    · let p := Classical.choose edge
      have identifies : sentence p = φ := Classical.choose_spec edge
      have inF (x : V) (hx : x ∈ ({p.val.1,p.val.2} : Finset V)) : x ∈ F := by
        refine Finset.mem_biUnion.mpr ⟨φ,hφ,?_⟩
        simpa only [support, dif_pos edge] using hx
      have hv : p.val.1 ∈ F := inF _ (by simp)
      have hw : p.val.2 ∈ F := inF _ (by simp)
      rw [← identifies]
      apply (coloringPartitionStructure_edge asName id p.val.1 p.val.2).mpr
      simpa only [id, asName, dif_pos hv, dif_pos hw] using
        onF_proper (v := ⟨p.val.1,hv⟩) (w := ⟨p.val.2,hw⟩) p.property
    · rcases included hφ with only | other
      · obtain rfl := Set.mem_singleton_iff.mp only
        exact coloringPartitionStructure_exactlyOne asName id
      · exact (edge other).elim
  exact Theory.Model.isSatisfiable (M := Fin k) (T := (Γ : (coloringLanguage V k).Theory))

/-- Math Workspace anchor: h-04a873d100f403c1 (Graph coloring by compactness).
For a fixed nonempty finite palette, every finite induced subgraph can be colored
if and only if the entire graph can be colored. Loops require no separate hypothesis. -/
theorem vertexColorable_iff_all_finite_induced {V : Type u} (E : V → V → Prop)
    {k : ℕ} (hk : 0 < k) :
    VertexColorable E k ↔ ∀ F : Finset V, VertexColorable (fun v w : F => E v.val w.val) k := by
  constructor
  · rintro ⟨χ, proper⟩ F
    exact ⟨fun x => χ x.val, fun {v w} edge => proper (v := v.val) (w := w.val) edge⟩
  · intro finite
    apply (coloringTheory_satisfiable_iff E hk).mp
    exact Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr (finite_fragment_of_coloringTheory hk finite)

end MathLibrary.ModelTheory
