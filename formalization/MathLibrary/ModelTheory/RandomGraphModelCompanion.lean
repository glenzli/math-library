import MathLibrary.ModelTheory.GraphExtensionCompletion
import MathLibrary.ModelTheory.ModelCompanionUniqueness
import Mathlib.Tactic.FinCases

/-!
# Elementary embeddings between graphs with the extension property

The equality and adjacency data of a finite tuple determine the truth of a
graph formula. Every new element either repeats a tuple entry or requests a
fresh finite adjacency pattern, so the extension property handles quantifiers.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language Structure

namespace MathLibrary.ModelTheory

universe u v w

/-- Two tuples have the same equality and adjacency data. -/
structure SameGraphTupleType {V : Type u} {W : Type v} {ι : Type w}
    (G : SimpleGraph V) (H : SimpleGraph W) (a : ι → V) (b : ι → W) : Prop where
  equality : ∀ i j, a i = a j ↔ b i = b j
  adjacency : ∀ i j, G.Adj (a i) (a j) ↔ H.Adj (b i) (b j)

namespace SameGraphTupleType

variable {V : Type u} {W : Type v} {ι : Type w} {G : SimpleGraph V} {H : SimpleGraph W}
variable {a : ι → V} {b : ι → W}

theorem symm (same : SameGraphTupleType G H a b) : SameGraphTupleType H G b a :=
  ⟨fun i j => (same.equality i j).symm, fun i j => (same.adjacency i j).symm⟩

theorem comp {κ : Type*} (same : SameGraphTupleType G H a b) (f : κ → ι) :
    SameGraphTupleType G H (a ∘ f) (b ∘ f) :=
  ⟨fun i j => same.equality (f i) (f j), fun i j => same.adjacency (f i) (f j)⟩

/-- The same finite tuple type survives the addition of one corresponding
coordinate. -/
theorem exists_extend [Fintype ι] (same : SameGraphTupleType G H a b)
    (extension : GraphExtensionProperty H) (x : V) :
    ∃ y : W, SameGraphTupleType G H (Sum.elim a (fun _ : Unit => x))
      (Sum.elim b (fun _ : Unit => y)) := by
  classical
  by_cases repeats : ∃ i, x = a i
  · obtain ⟨i, ix⟩ := repeats
    have aa : a ∘ Sum.elim id (fun _ : Unit => i) = Sum.elim a (fun _ : Unit => x) := by
      funext slot
      cases slot with
      | inl _ => rfl
      | inr _ => exact ix.symm
    have bb : b ∘ Sum.elim id (fun _ : Unit => i) = Sum.elim b (fun _ : Unit => b i) := by
      funext slot
      cases slot <;> rfl
    have lifted := same.comp (Sum.elim id (fun _ : Unit => i))
    rw [aa, bb] at lifted
    exact ⟨b i, lifted⟩
  let U := (Finset.univ.filter (fun i => G.Adj x (a i))).image b
  let N := (Finset.univ.filter (fun i => ¬ G.Adj x (a i))).image b
  have disjoint : Disjoint U N := Finset.disjoint_left.mpr (by
    intro z inU inN
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp inU
    obtain ⟨j, hj, eq⟩ := Finset.mem_image.mp inN
    have sourceEq := (same.equality j i).mpr eq
    exact (Finset.mem_filter.mp hj).2 (sourceEq.symm ▸ (Finset.mem_filter.mp hi).2))
  obtain ⟨y, positive, negative⟩ := extension U N disjoint
  have facts (i : ι) : y ≠ b i ∧ (G.Adj x (a i) ↔ H.Adj y (b i)) := by
    by_cases edge : G.Adj x (a i)
    · have mem : b i ∈ U :=
        Finset.mem_image_of_mem b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, edge⟩)
      exact ⟨(positive _ mem).1, iff_of_true edge (positive _ mem).2⟩
    · have mem : b i ∈ N :=
        Finset.mem_image_of_mem b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, edge⟩)
      exact ⟨(negative _ mem).1, iff_of_false edge (negative _ mem).2⟩
  refine ⟨y, ⟨?_, ?_⟩⟩
  · rintro (i | i) (j | j)
    · exact same.equality i j
    · exact iff_of_false (fun h => repeats ⟨i, h.symm⟩) (facts i).1.symm
    · exact iff_of_false (fun h => repeats ⟨j, h⟩) (facts j).1
    · exact iff_of_true rfl rfl
  · rintro (i | i) (j | j)
    · exact same.adjacency i j
    · change G.Adj (a i) x ↔ H.Adj (b i) y
      rw [G.adj_comm (a i) x, H.adj_comm (b i) y]
      exact (facts i).2
    · exact (facts j).2
    · exact iff_of_false (G.loopless.irrefl x) (H.loopless.irrefl y)

end SameGraphTupleType

private def splitLastSlot {α : Type w} {n : ℕ} :
    α ⊕ Fin (n + 1) → (α ⊕ Fin n) ⊕ Unit
  | .inl a => .inl (.inl a)
  | .inr i => Fin.lastCases (.inr ()) (fun k => .inl (.inr k)) i

private theorem splitLastSlot_realizes {M : Type u} {α : Type w} {n : ℕ}
    (a : α → M) (xs : Fin n → M) (x : M) :
    Sum.elim (Sum.elim a xs) (fun _ : Unit => x) ∘ splitLastSlot =
      Sum.elim a (Fin.snoc xs x) := by
  funext slot
  cases slot with
  | inl _ => rfl
  | inr i =>
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [splitLastSlot, Fin.snoc_last]
    · simp [splitLastSlot, Fin.snoc_castSucc]

private def graphTermVariable {α : Type w} : Language.graph.Term α → α
  | .var i => i
  | .func f _ => Empty.elim f

private theorem realize_graph_term {M : Type u} [Language.graph.Structure M] {α : Type w}
    (t : Language.graph.Term α) (a : α → M) : t.realize a = a (graphTermVariable t) := by
  cases t with
  | var _ => rfl
  | func f _ => exact Empty.elim f

/-- Truth over graphs with the extension property is determined by the
equality and adjacency data of the finite assignment. -/
theorem realizes_bounded_formula_of_same_graph_tuple_type {V : Type u} {W : Type v}
    {α : Type w} [Finite α] {n : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    (extensionG : GraphExtensionProperty G) (extensionH : GraphExtensionProperty H)
    (φ : Language.graph.BoundedFormula α n) {a : α → V} {b : α → W}
    {xs : Fin n → V} {ys : Fin n → W}
    (same : SameGraphTupleType G H (Sum.elim a xs) (Sum.elim b ys)) :
    @BoundedFormula.Realize Language.graph V G.structure α n φ a xs ↔
      @BoundedFormula.Realize Language.graph W H.structure α n φ b ys := by
  letI := G.structure
  letI := H.structure
  classical
  letI := Fintype.ofFinite α
  induction φ with
  | falsum => rfl
  | equal s t =>
    simp only [BoundedFormula.Realize, realize_graph_term]
    exact same.equality _ _
  | rel r terms =>
    cases r
    change G.Adj ((terms 0).realize (Sum.elim a xs)) ((terms 1).realize (Sum.elim a xs)) ↔
      H.Adj ((terms 0).realize (Sum.elim b ys)) ((terms 1).realize (Sum.elim b ys))
    simp only [realize_graph_term]
    exact same.adjacency _ _
  | imp p q hp hq =>
    simp only [BoundedFormula.Realize, hp same, hq same]
  | all p ih =>
    change (∀ x, p.Realize a (Fin.snoc xs x)) ↔ ∀ y, p.Realize b (Fin.snoc ys y)
    constructor
    · intro all y
      obtain ⟨x, both⟩ := same.symm.exists_extend extensionG y
      have compares := both.symm.comp splitLastSlot
      rw [splitLastSlot_realizes, splitLastSlot_realizes] at compares
      exact (ih compares).mp (all x)
    · intro all x
      obtain ⟨y, both⟩ := same.exists_extend extensionH x
      have compares := both.comp splitLastSlot
      rw [splitLastSlot_realizes, splitLastSlot_realizes] at compares
      exact (ih compares).mpr (all y)

/-- The graph extension theory is model complete. -/
theorem graph_extension_theory_model_complete : ModelComplete graphExtensionTheory := by
  intro A B e
  let G := simpleGraphOfStructure A
  let H := simpleGraphOfStructure B
  have extensionG : GraphExtensionProperty G :=
    graph_extension_theory_iff_property.mp A.is_model
  have extensionH : GraphExtensionProperty H :=
    graph_extension_theory_iff_property.mp B.is_model
  refine ⟨⟨e, ?_⟩, fun _ => rfl⟩
  intro n φ a
  have data : SameGraphTupleType G H a (e ∘ a) := by
    refine ⟨fun i j => e.injective.eq_iff.symm, ?_⟩
    intro i j
    change RelMap adj ![a i, a j] ↔ RelMap adj ![e (a i), e (a j)]
    have args : (e ∘ (![a i, a j] : Fin 2 → A)) = ![e (a i), e (a j)] := by
      funext k
      fin_cases k <;> rfl
    rw [← args]
    exact (e.map_rel adj ![a i, a j]).symm
  have expanded := data.comp (Sum.elim id (Fin.elim0 : Fin 0 → Fin n))
  have ha : a ∘ Sum.elim id (Fin.elim0 : Fin 0 → Fin n) =
      Sum.elim a (default : Fin 0 → A) := by
    funext i
    cases i with
    | inl _ => rfl
    | inr no => exact Fin.elim0 no
  have hb : (e ∘ a) ∘ Sum.elim id (Fin.elim0 : Fin 0 → Fin n) =
      Sum.elim (e ∘ a) (default : Fin 0 → B) := by
    funext i
    cases i with
    | inl _ => rfl
    | inr no => exact Fin.elim0 no
  rw [ha, hb] at expanded
  have same := realizes_bounded_formula_of_same_graph_tuple_type extensionG extensionH φ expanded
  change @BoundedFormula.Realize Language.graph A G.structure _ _ φ a default ↔
    @BoundedFormula.Realize Language.graph B H.structure _ _ φ (e ∘ a) default at same
  have sameG : G.structure = (inferInstance : Language.graph.Structure A) :=
    structure_simpleGraphOfStructure
  have sameH : H.structure = (inferInstance : Language.graph.Structure B) :=
    structure_simpleGraphOfStructure
  rw [sameG, sameH] at same
  exact same.symm

/-- Math Workspace anchor: h-66c096ad6db46087 (简单图的模型伴侣). -/
theorem simple_graphs_model_companion :
    ModelCompanion Theory.simpleGraph graphExtensionTheory := by
  refine ⟨graph_extension_theory_model_complete, ?_, ?_⟩
  · intro A
    let G := simpleGraphOfStructure A
    let H := GraphExtensionVertex.completion G
    letI : Language.graph.Structure (GraphExtensionVertex A) := H.structure
    letI : GraphExtensionVertex A ⊨ Theory.simpleGraph := simpleGraph_model H
    haveI : GraphExtensionVertex A ⊨ graphExtensionTheory := by
      apply graph_extension_theory_iff_property.mpr
      rw [SimpleGraph.simpleGraphOfStructure]
      exact GraphExtensionVertex.completion_has_graph_extension_property G
    letI : Nonempty (GraphExtensionVertex A) :=
      ⟨GraphExtensionVertex.old (Classical.choice (inferInstance : Nonempty A))⟩
    let B := Theory.ModelType.of graphExtensionTheory (GraphExtensionVertex A)
    let e : A ↪[Language.graph] B :=
      { toEmbedding := GraphExtensionVertex.oldEmbedding A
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
  · intro A
    exact ⟨Theory.ModelType.of Theory.simpleGraph (A : Type), ⟨Embedding.refl _ _⟩⟩

end MathLibrary.ModelTheory
