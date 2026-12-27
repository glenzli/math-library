import MathLibrary.ModelTheory.DenseOrderTypes

/-!
# Definable order-type cells

Each formal cell is specified by the truth values of finitely many pairwise
comparisons. Finite unions of these cells are exactly the definable subsets
of a finite power in a pure dense linear order.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe u w

/-- The Boolean table of all comparisons between labels in an assignment. -/
abbrev OrderComparisonTable (ι : Type u) := ι × ι → Bool

/-- Assignments fill the comparison table by comparing their values with the weak order. -/
def orderComparisonTable {ι : Type u} {M : Type w} [LinearOrder M]
    (a : ι → M) : OrderComparisonTable ι :=
  fun v => decide (a v.1 ≤ a v.2)

theorem orderComparisonTable_eq_iff {ι : Type u} {M : Type w} [LinearOrder M] (a b : ι → M) :
    orderComparisonTable a = orderComparisonTable b ↔ SameOrderType a b := by
  constructor
  · intro eq i j
    exact decide_eq_decide.mp (congrFun eq (i,j))
  · intro same
    funext ij
    exact decide_eq_decide.mpr (same ij.1 ij.2)

private local instance {M : Type w} [LE M] : Language.order.Structure M :=
  Language.orderStructure M

private def comparisonFormula {ι : Type u} (i j : ι) : Language.order.Formula ι :=
  Relations.formula₂ (L := Language.order) leSymb (.var i) (.var j)

private theorem realize_comparisonFormula {ι : Type u} {M : Type w} [LE M]
    (i j : ι) (a : ι → M) : (comparisonFormula i j).Realize a ↔ a i ≤ a j :=
  Iff.rfl

/-- Each individual table is represented by a conjunction of signed atomic comparisons. -/
noncomputable def orderTypeCellFormula {ι : Type u} [Finite ι]
    (t : OrderComparisonTable ι) : Language.order.Formula ι :=
  Formula.iInf (fun ij : ι × ι =>
    if t ij then comparisonFormula ij.1 ij.2 else (comparisonFormula ij.1 ij.2).not)

theorem realize_orderTypeCellFormula {ι : Type u} [Finite ι] {M : Type w} [LinearOrder M]
    (t : OrderComparisonTable ι) (a : ι → M) :
    (orderTypeCellFormula t).Realize a ↔ orderComparisonTable a = t := by
  simp only [orderTypeCellFormula, Formula.realize_iInf]
  constructor
  · intro all
    funext ij
    specialize all ij
    cases table : t ij <;>
      simpa [orderComparisonTable, table, Formula.realize_not, realize_comparisonFormula] using all
  · intro eq ij
    have atPair := congrFun eq ij
    cases table : t ij <;>
      simpa [orderComparisonTable, table, Formula.realize_not, realize_comparisonFormula] using atPair

/-- A finite family of tables specifies a definable union of their cells. -/
theorem definable_union_of_order_type_cells {α : Type u} [Finite α] {M : Type w} [LinearOrder M]
    {P : Set M} (finiteP : P.Finite) (tables : Finset (OrderComparisonTable (P ⊕ α))) :
    P.Definable Language.order {x : α → M | orderComparisonTable (Sum.elim Subtype.val x) ∈ tables} := by
  classical
  letI : Finite P := finiteP
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨Formula.iSup (fun t : tables => orderTypeCellFormula t.val), ?_⟩
  ext x
  simp only [Set.mem_setOf_eq, Formula.realize_iSup, realize_orderTypeCellFormula]
  exact ⟨fun mem => ⟨⟨_,mem⟩, rfl⟩, fun ⟨t,eq⟩ => eq.symm ▸ t.property⟩

/-- An invariant condition under finite parameter-relative order types is definable. -/
theorem definable_of_order_type_invariant {α : Type u} [Finite α] {M : Type w} [LinearOrder M]
    {P : Set M} (finiteP : P.Finite) {s : Set (α → M)}
    (invariant : ∀ {a b : α → M},
      SameOrderType (Sum.elim Subtype.val a : P ⊕ α → M) (Sum.elim Subtype.val b) →
        (a ∈ s ↔ b ∈ s)) :
    P.Definable Language.order s := by
  classical
  letI : Finite P := finiteP
  let tables : Set (OrderComparisonTable (P ⊕ α)) :=
    {t | ∃ a ∈ s, orderComparisonTable (Sum.elim Subtype.val a) = t}
  have finiteTables : tables.Finite := Set.toFinite _
  let finTables := finiteTables.toFinset
  have representation :
      s = {x : α → M | orderComparisonTable (Sum.elim Subtype.val x) ∈ finTables} := by
    ext x
    constructor
    · intro hasMem
      exact finiteTables.mem_toFinset.mpr ⟨x,hasMem,rfl⟩
    · intro hasTable
      obtain ⟨a, ha, eq⟩ := finiteTables.mem_toFinset.mp hasTable
      exact (invariant ((orderComparisonTable_eq_iff _ _).mp eq)).mp ha
  rw [representation]
  exact definable_union_of_order_type_cells finiteP finTables

/-- Math Workspace anchor: h-8e29d2d089f106be (Finite unions of order-type cells).
In a dense linear order without endpoints every definable set in a finite power
is a union of a finite family of order-type cells, and conversely. -/
theorem definable_iff_finite_union_of_order_type_cells {α : Type u} [Finite α] {M : Type w}
    [LinearOrder M] [DenselyOrdered M] [NoBotOrder M] [NoTopOrder M] [Nonempty M]
    {P : Set M} (finiteP : P.Finite) {s : Set (α → M)} :
    P.Definable Language.order s ↔ ∃ tables : Finset (OrderComparisonTable (P ⊕ α)),
      s = {x | orderComparisonTable (Sum.elim Subtype.val x) ∈ tables} := by
  classical
  constructor
  · intro defined
    letI : Finite P := finiteP
    let all : Set (OrderComparisonTable (P ⊕ α)) :=
      {t | ∃ x ∈ s, orderComparisonTable (Sum.elim Subtype.val x) = t}
    let finished := (Set.toFinite all).toFinset
    refine ⟨finished, ?_⟩
    ext a
    constructor
    · intro ha
      exact (Set.toFinite all).mem_toFinset.mpr ⟨a,ha,rfl⟩
    · intro ha
      obtain ⟨b,hb,eq⟩ := (Set.toFinite all).mem_toFinset.mp ha
      exact (definable_mem_iff_of_same_order_type finiteP defined
        ((orderComparisonTable_eq_iff _ _).mp eq)).mp hb
  · rintro ⟨tables,rfl⟩
    exact definable_union_of_order_type_cells finiteP tables

end MathLibrary.ModelTheory
