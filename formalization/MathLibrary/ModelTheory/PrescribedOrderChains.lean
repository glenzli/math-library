import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Ordered chains above the old natural numbers

A finite set of new names is interpreted by its ranks in the requested order,
above the finitely many old lower bounds. Compactness gives the whole chain.
The seed for downward Löwenheim–Skolem contains the old model and the chain.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language CategoryTheory
open scoped Cardinal

namespace MathLibrary.ModelTheory

universe u v w z

private local instance namedIsOrdered (L : Language.{u,v}) [L.IsOrdered] (A : Type w) :
    L[[A]].IsOrdered := ⟨Sum.inl leSymb⟩

private local instance namedOrderedStructure
    (L : Language.{u,v}) [L.IsOrdered] {A : Type w} {N : Type z}
    [LE N] [L.Structure N] [L.OrderedStructure N] [L[[A]].Structure N]
    [(L.lhomWithConstants A).IsExpansionOn N] : L[[A]].OrderedStructure N := by
  constructor
  intro x
  change Structure.RelMap ((L.lhomWithConstants A).onRelation leSymb) x ↔ _
  rw [(L.lhomWithConstants A).map_onRelation]
  exact relMap_leSymb (L := L) x

private local instance naturalOrderStructure : Language.order.Structure ℕ := orderStructure ℕ
private local instance naturalOrderOrderedStructure : Language.order.OrderedStructure ℕ :=
  ⟨fun _ => Iff.rfl⟩

private abbrev NamedNaturals := Language.order[[ℕ]]

private def originalNamed (I : Type w) (n : ℕ) : NamedNaturals[[I]].Constants :=
  (NamedNaturals.lhomWithConstants I).onFunction (Language.order.con n)

private def chainNamed {I : Type w} (i : I) : NamedNaturals[[I]].Constants :=
  NamedNaturals.con i

private def constantLess {L : Language.{u,v}} [L.IsOrdered] (a b : L.Constants) : L.Sentence :=
  a.term.lt b.term

private theorem realize_constantLess {L : Language.{u,v}} [L.IsOrdered] {N : Type z}
    [Preorder N] [L.Structure N] [L.OrderedStructure N] (a b : L.Constants) :
    N ⊨ constantLess a b ↔ constantMap (L := L) (M := N) a < constantMap (L := L) (M := N) b := by
  simp [constantLess, Sentence.Realize, Formula.Realize]

private def chainLayer {I : Type w} [LinearOrder I] (support : ℕ × Finset I) :
    (NamedNaturals[[I]]).Theory :=
  (NamedNaturals.lhomWithConstants I).onTheory (Language.order.elementaryDiagram ℕ) ∪
    {φ | ∃ n ≤ support.1, ∃ i ∈ support.2, φ = constantLess (originalNamed I n) (chainNamed i)} ∪
    {φ | ∃ i ∈ support.2, ∃ j ∈ support.2, i < j ∧ φ = constantLess (chainNamed i) (chainNamed j)}

private def chainTheory (I : Type w) [LinearOrder I] : (NamedNaturals[[I]]).Theory :=
  ⋃ support : ℕ × Finset I, chainLayer support

private theorem chainLayer_mono {I : Type w} [LinearOrder I] {s t : ℕ × Finset I}
    (old : s.1 ≤ t.1) (new : s.2 ⊆ t.2) : chainLayer s ⊆ chainLayer t := by
  intro φ belongs
  rcases belongs with (diagram | ⟨n, hne, i, hi, rfl⟩) | ⟨i, hi, j, hj, ij, rfl⟩
  · exact Or.inl (Or.inl diagram)
  · exact Or.inl (Or.inr ⟨n, hne.trans old, i, new hi, rfl⟩)
  · exact Or.inr ⟨i, new hi, j, new hj, ij, rfl⟩

private theorem rank_lt {I : Type w} [LinearOrder I] (s : Finset I) {i j : I}
    (hi : i ∈ s) (less : i < j) :
    (s.filter (· < i)).card < (s.filter (· < j)).card := by
  have sub : s.filter (· < i) ⊆ s.filter (· < j) := by
    intro x hx
    have h := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨h.1, h.2.trans less⟩
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr
    ⟨i, Finset.mem_filter.mpr ⟨hi, less⟩, fun h => (lt_irrefl i) (Finset.mem_filter.mp h).2⟩)

private theorem layer_satisfiable {I : Type w} [LinearOrder I] (s : ℕ × Finset I) :
    (chainLayer s).IsSatisfiable := by
  let assigned (i : I) := s.1 + 1 + (s.2.filter (· < i)).card
  letI : (constantsOn I).Structure ℕ := constantsOn.structure assigned
  haveI model : ℕ ⊨ chainLayer s := by
    constructor
    intro φ belongs
    rcases belongs with (diagram | ⟨n, hn, i, hi, rfl⟩) | ⟨i, hi, j, hj, ij, rfl⟩
    · have inherited : ℕ ⊨ (NamedNaturals.lhomWithConstants I).onTheory
          (Language.order.elementaryDiagram ℕ) :=
        ((NamedNaturals.lhomWithConstants I).onTheory_model _).mpr inferInstance
      exact inherited.realize_of_mem φ diagram
    · apply (realize_constantLess _ _).mpr
      change n < assigned i
      dsimp [assigned]
      omega
    · apply (realize_constantLess _ _).mpr
      change assigned i < assigned j
      exact Nat.add_lt_add_left (rank_lt s.2 hi ij) _
  exact Theory.Model.isSatisfiable ℕ

private theorem chainTheory_isSatisfiable (I : Type w) [LinearOrder I] :
    (chainTheory I).IsSatisfiable := by
  classical
  apply (Theory.isSatisfiable_directed_union_iff ?_).mpr
  · exact layer_satisfiable
  · intro s t
    refine ⟨⟨max s.1 t.1, s.2 ∪ t.2⟩, ?_, ?_⟩
    · exact chainLayer_mono (le_max_left _ _) (Finset.subset_union_left)
    · exact chainLayer_mono (le_max_right _ _) (Finset.subset_union_right)

/-- For any infinite ordered index set, the natural-number order has an elementary
extension of exactly that cardinality with a copy of the index order above all old points. -/
theorem exists_elementary_extension_with_order_chain
    (I : Type w) [LinearOrder I] (many : ℵ₀ ≤ #I) :
    ∃ (N : Bundled (Language.order.Structure : Type w → Type w))
      (e : ℕ ↪ₑ[Language.order] N) (order : LinearOrder N),
      letI := order
      Language.order.OrderedStructure N ∧ #N = #I ∧
        ∃ chain : I ↪o N, ∀ n i, e n < chain i := by
  classical
  obtain ⟨B⟩ := chainTheory_isSatisfiable I
  let freshLanguage := NamedNaturals.lhomWithConstants I
  let originalLanguage := Language.order.lhomWithConstants ℕ
  letI : NamedNaturals.Structure B := freshLanguage.reduct B
  letI : freshLanguage.IsExpansionOn B := LHom.isExpansionOn_reduct freshLanguage B
  letI : Language.order.Structure B := originalLanguage.reduct B
  letI : originalLanguage.IsExpansionOn B := LHom.isExpansionOn_reduct originalLanguage B
  have layerTruth (s : ℕ × Finset I) (φ : (NamedNaturals[[I]]).Sentence)
      (h : φ ∈ chainLayer s) : B ⊨ φ :=
    B.is_model.realize_of_mem φ (Set.mem_iUnion_of_mem s h)
  haveI : B ⊨ Language.order.elementaryDiagram ℕ :=
    (freshLanguage.onTheory_model _).mp ⟨fun φ h => layerTruth (0,∅) φ (Or.inl (Or.inl h))⟩
  let e := ElementaryEmbedding.ofModelsElementaryDiagram Language.order ℕ B
  haveI : B ⊨ Language.order.linearOrderTheory :=
    (e.theory_model_iff _).mp inferInstance
  letI ordB := Language.order.linearOrderOfModels B
  have agreesB : Language.order.OrderedStructure B := by
    change @Language.OrderedStructure Language.order B _ (Language.order.leOfStructure B) _
    infer_instance
  let chain (i : I) : B := constantMap (L := NamedNaturals[[I]]) (M := B) (chainNamed i)
  have e_old (n : ℕ) :
      e n = constantMap (L := NamedNaturals[[I]]) (M := B) (originalNamed I n) := by
    rw [ElementaryEmbedding.ofModelsElementaryDiagram_toFun]
    exact (freshLanguage.map_onFunction (Language.order.con n) default).symm
  have oldBelow (n : ℕ) (i : I) : e n < chain i := by
    have truth := layerTruth (n,{i}) (constantLess (originalNamed I n) (chainNamed i))
      (Or.inl (Or.inr ⟨n, le_rfl, i, Finset.mem_singleton_self i, rfl⟩))
    rw [e_old]
    exact (realize_constantLess _ _).mp truth
  have steps : StrictMono chain := by
    intro i j ij
    have truth := layerTruth (0,{i,j}) (constantLess (chainNamed i) (chainNamed j))
      (Or.inr ⟨i, by simp, j, by simp, ij, rfl⟩)
    exact (realize_constantLess _ _).mp truth
  let old : Set B := Set.range e
  let fresh : Set B := Set.range chain
  have old_size : #old = ℵ₀ := by
    simpa using Cardinal.mk_range_eq_of_injective e.injective
  have fresh_size : #fresh = #I := by
    simpa using Cardinal.mk_range_eq_of_injective steps.injective
  have seed_bound : #(old ∪ fresh : Set B) ≤ #I := by
    calc
      #(old ∪ fresh : Set B) ≤ #old + #fresh := Cardinal.mk_union_le old fresh
      _ ≤ #I + #I := add_le_add (old_size.le.trans many) fresh_size.le
      _ = #I := Cardinal.add_eq_self many
  have lang_bound : Cardinal.lift.{w} Language.order.card ≤ #I := by
    simpa using Cardinal.one_le_aleph0.trans many
  obtain ⟨S, covers, size⟩ := Language.order.exists_elementarySubstructure_card_eq
    (old ∪ fresh) #I many (by simpa using seed_bound) (by simpa using lang_bound)
    (by simpa using Cardinal.mk_le_of_injective steps.injective)
  let eSmall : ℕ ↪ₑ[Language.order] S :=
    { toFun := fun n => ⟨e n, covers (Or.inl ⟨n,rfl⟩)⟩
      map_formula' := fun _ φ xs =>
        (S.subtype.map_formula φ (fun k => ⟨e (xs k), covers (Or.inl ⟨xs k,rfl⟩)⟩)).symm.trans
          (e.map_formula φ xs) }
  let chainSmall (i : I) : S := ⟨chain i, covers (Or.inr ⟨i,rfl⟩)⟩
  let orderedChain : I ↪o S := OrderEmbedding.ofStrictMono chainSmall fun _ _ h => steps h
  have agreesS : Language.order.OrderedStructure S :=
    inferInstanceAs (Language.order.OrderedStructure S.toSubstructure)
  let smallOrder : LinearOrder S := inferInstance
  exact ⟨Bundled.of S, eSmall, smallOrder, agreesS, by simpa using size, orderedChain, oldBelow⟩

/-- Math Workspace anchor: h-30a93cddc64137a0 (Specified ordinal chain).
The chain can have the initial ordinal of the prescribed infinite cardinal as
its order type, while the elementary extension has exactly that cardinality. -/
theorem exists_elementary_extension_with_ordinal_chain (κ : Cardinal.{w}) (many : ℵ₀ ≤ κ) :
    ∃ (N : Bundled (Language.order.Structure : Type w → Type w))
      (e : ℕ ↪ₑ[Language.order] N) (order : LinearOrder N),
      letI := order
      Language.order.OrderedStructure N ∧ #N = κ ∧
        ∃ chain : κ.ord.ToType ↪o N, ∀ n i, e n < chain i := by
  have cardinal : #κ.ord.ToType = κ := (Cardinal.mk_toType κ.ord).trans (Cardinal.card_ord κ)
  obtain ⟨N, e, order, agrees, size, chain, above⟩ :=
    exists_elementary_extension_with_order_chain κ.ord.ToType (many.trans_eq cardinal.symm)
  exact ⟨N, e, order, agrees, size.trans cardinal, chain, above⟩

end MathLibrary.ModelTheory
