import Mathlib.ModelTheory.Graph
import Mathlib.ModelTheory.Complexity

/-!
# First-order extension axioms for simple graphs

A consistent finite list requests adjacency to some vertices and
nonadjacency to the others. The extension sentence supplies a new vertex
realizing the list.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language Structure

namespace MathLibrary.ModelTheory

universe u

/-- Every pair of disjoint finite sets has a fresh vertex adjacent to the
first set and nonadjacent to the second. -/
def GraphExtensionProperty {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ U W : Finset V, Disjoint U W → ∃ x : V,
    (∀ y ∈ U, x ≠ y ∧ G.Adj x y) ∧ (∀ y ∈ W, x ≠ y ∧ ¬ G.Adj x y)

private noncomputable def compatibleFlagsFormula {n : ℕ} (flags : Fin n → Bool) :
    Language.graph.Formula (Empty ⊕ Fin n) :=
  Formula.iInf (fun ij : Fin n × Fin n =>
    if flags ij.1 = flags ij.2 then ⊤
    else ((Term.var (.inr ij.1)).equal (Term.var (.inr ij.2))).not)

private noncomputable def newVertexMatrix {n : ℕ} (flags : Fin n → Bool) :
    Language.graph.BoundedFormula (Empty ⊕ Fin n) 1 :=
  BoundedFormula.iInf (fun i : Fin n =>
    let point : Language.graph.Term ((Empty ⊕ Fin n) ⊕ Fin 1) := .var (.inr 0)
    let param : Language.graph.Term ((Empty ⊕ Fin n) ⊕ Fin 1) := .var (.inl (.inr i))
    let edge := adj.boundedFormula₂ point param
    (point.bdEqual param).not ⊓ (if flags i then edge else edge.not))

/-- For a given finite pattern, every compatible parameter tuple has a fresh
vertex realizing that pattern. -/
noncomputable def graphExtensionSentence (n : ℕ) (flags : Fin n → Bool) :
    Language.graph.Sentence :=
  ((compatibleFlagsFormula flags).imp (newVertexMatrix flags).ex).iAlls (Fin n)

/-- The first-order theory of simple graphs satisfying every extension sentence. -/
def graphExtensionTheory : Language.graph.Theory :=
  Theory.simpleGraph ∪ {sentence | ∃ (n : ℕ) (flags : Fin n → Bool), graphExtensionSentence n flags = sentence}

instance {M : Type u} [Language.graph.Structure M] [M ⊨ graphExtensionTheory] :
    M ⊨ Theory.simpleGraph := (inferInstance : M ⊨ graphExtensionTheory).mono Set.subset_union_left

private theorem realizes_compatible_flags {M : Type u} [Language.graph.Structure M]
    {n : ℕ} (flags : Fin n → Bool) (a : Empty ⊕ Fin n → M) :
    (compatibleFlagsFormula flags).Realize a ↔
      ∀ i j, flags i ≠ flags j → a (.inr i) ≠ a (.inr j) := by
  rw [compatibleFlagsFormula, Formula.realize_iInf]
  constructor
  · intro truth i j diff
    simpa [diff] using truth (i, j)
  · intro truth ⟨i, j⟩
    by_cases h : flags i = flags j
    · simp [h]
    · simpa [h] using truth i j h

private theorem realizes_new_vertex_matrix {M : Type u} [Language.graph.Structure M]
    {n : ℕ} (flags : Fin n → Bool) (a : Empty ⊕ Fin n → M) (x : M) :
    (newVertexMatrix flags).Realize a (Fin.snoc default x) ↔
      ∀ i, x ≠ a (.inr i) ∧ (RelMap adj ![x, a (.inr i)] ↔ flags i = true) := by
  rw [newVertexMatrix, BoundedFormula.realize_iInf]
  apply forall_congr'
  intro i
  cases flags i <;>
    simp [BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_rel₂,
      Term.realize_var, Fin.snoc_zero]

theorem realizes_graph_extension_sentence {M : Type u} [Language.graph.Structure M]
    [M ⊨ Theory.simpleGraph] (n : ℕ) (flags : Fin n → Bool) :
    M ⊨ graphExtensionSentence n flags ↔
      ∀ a : Fin n → M, (∀ i j, flags i ≠ flags j → a i ≠ a j) →
        ∃ x : M, ∀ i, x ≠ a i ∧ ((simpleGraphOfStructure M).Adj x (a i) ↔ flags i = true) := by
  change (((compatibleFlagsFormula flags).imp (newVertexMatrix flags).ex).iAlls (Fin n)).Realize
      (default : Empty → M) ↔ _
  rw [Formula.realize_iAlls]
  apply forall_congr'
  intro a
  rw [Formula.realize_imp, realizes_compatible_flags]
  simp only [Formula.Realize, BoundedFormula.realize_ex, realizes_new_vertex_matrix, Sum.elim_inr]
  rfl

private theorem extension_witness_for_flags {M : Type u} {G : SimpleGraph M}
    (property : GraphExtensionProperty G) {n : ℕ} (flags : Fin n → Bool) (a : Fin n → M)
    (compatible : ∀ i j, flags i ≠ flags j → a i ≠ a j) :
    ∃ x : M, ∀ i, x ≠ a i ∧ (G.Adj x (a i) ↔ flags i = true) := by
  classical
  let U := (Finset.univ.filter (fun i => flags i = true)).image a
  let W := (Finset.univ.filter (fun i => flags i = false)).image a
  have noOverlap : Disjoint U W := Finset.disjoint_left.mpr (by
    intro y inU inW
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp inU
    obtain ⟨j, hj, same⟩ := Finset.mem_image.mp inW
    have diff : flags i ≠ flags j := by
      rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
      decide
    exact compatible i j diff same.symm)
  obtain ⟨x, connected, avoided⟩ := property U W noOverlap
  refine ⟨x, fun i => ?_⟩
  cases h : flags i
  · have mem : a i ∈ W :=
      Finset.mem_image_of_mem a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact ⟨(avoided _ mem).1, iff_of_false (avoided _ mem).2 (by decide)⟩
  · have mem : a i ∈ U :=
      Finset.mem_image_of_mem a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact ⟨(connected _ mem).1, iff_of_true (connected _ mem).2 rfl⟩

private theorem graph_extension_property_from_flag_witnesses {M : Type u} {G : SimpleGraph M}
    (witnesses : ∀ n (flags : Fin n → Bool) (a : Fin n → M),
      (∀ i j, flags i ≠ flags j → a i ≠ a j) →
        ∃ x : M, ∀ i, x ≠ a i ∧ (G.Adj x (a i) ↔ flags i = true)) : GraphExtensionProperty G := by
  classical
  intro U W noOverlap
  let F := U ∪ W
  let n := Fintype.card (↑F : Type u)
  let enum : Fin n ≃ (↑F : Type u) := (Fintype.equivFin _).symm
  let a : Fin n → M := Subtype.val ∘ enum
  have ainj : Function.Injective a := Subtype.val_injective.comp enum.injective
  let flags (i : Fin n) : Bool := decide (a i ∈ U)
  obtain ⟨x, prop⟩ := witnesses n flags a (fun i j diff eq => diff (congrArg flags (ainj eq)))
  refine ⟨x, ?_, ?_⟩
  · intro y hy
    let i := enum.symm ⟨y, Finset.mem_union_left _ hy⟩
    have yi : a i = y := congrArg Subtype.val (enum.apply_symm_apply _)
    rw [← yi]
    have flag : flags i = true := decide_eq_true (yi.symm ▸ hy)
    exact ⟨(prop i).1, (prop i).2.mpr flag⟩
  · intro y hy
    let i := enum.symm ⟨y, Finset.mem_union_right _ hy⟩
    have yi : a i = y := congrArg Subtype.val (enum.apply_symm_apply _)
    rw [← yi]
    refine ⟨(prop i).1, fun edge => ?_⟩
    have inU : a i ∈ U := of_decide_eq_true ((prop i).2.mp edge)
    exact (Finset.disjoint_left.mp noOverlap (yi ▸ inU) hy)

theorem graph_extension_theory_iff_property {M : Type u} [Language.graph.Structure M]
    [M ⊨ Theory.simpleGraph] : M ⊨ graphExtensionTheory ↔
    GraphExtensionProperty (simpleGraphOfStructure M) := by
  constructor
  · intro model
    apply graph_extension_property_from_flag_witnesses
    intro n flags
    exact (realizes_graph_extension_sentence n flags).mp
      (model.realize_of_mem _ (Or.inr ⟨n, flags, rfl⟩))
  · intro property
    constructor
    intro σ inTheory
    rcases inTheory with simple | ⟨n, flags, rfl⟩
    · exact (inferInstance : M ⊨ Theory.simpleGraph).realize_of_mem _ simple
    · exact (realizes_graph_extension_sentence n flags).mpr (extension_witness_for_flags property flags)

/-- Math Workspace anchor: h-6985ef2c5aec8495 (接上三点路的两个端点).
A finite graph cannot realize the extension request avoiding all vertices. -/
theorem graph_extension_property_not_finite {M : Type u} (G : SimpleGraph M)
    (property : GraphExtensionProperty G) : ¬ Finite M := by
  classical
  intro finite
  letI := Fintype.ofFinite M
  obtain ⟨x, _, avoids⟩ := property ∅ Finset.univ (by simp)
  exact (avoids x (Finset.mem_univ x)).1 rfl

end MathLibrary.ModelTheory
