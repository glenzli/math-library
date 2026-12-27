import MathLibrary.ModelTheory.DenseOrderUnaryDefinability
import Mathlib.Tactic.FinCases

/-!
# Partial functions definable in a pure dense order

A value uniquely specified by a graph formula must be an input coordinate or
a parameter. On each comparison cell the same symbolic choice works.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

universe w

private local instance {M : Type w} [LE M] : Language.order.Structure M :=
  Language.orderStructure M

/-- A tuple in a partial graph ends with its output. -/
def partialFunctionGraph {M : Type w} {n : ℕ} (f : (Fin n → M) → Option M) :
    Set (Fin (n+1) → M) :=
  {z | f (z ∘ Fin.castSucc) = some (z (Fin.last n))}

@[simp] theorem snoc_mem_partialFunctionGraph {M : Type w} {n : ℕ}
    (f : (Fin n → M) → Option M) (a : Fin n → M) (x : M) :
    Fin.snoc a x ∈ partialFunctionGraph f ↔ f a = some x := by
  have inputs : Fin.snoc a x ∘ Fin.castSucc = a := by
    funext i
    exact Fin.snoc_castSucc (α := fun _ => M) x a i
  simp only [partialFunctionGraph, Set.mem_setOf_eq, inputs, Fin.snoc_last]

/-- The available symbolic outputs are the parameters and the input coordinates. -/
def parameterAndInputAssignment {M : Type w} (P : Finset M) {n : ℕ} (a : Fin n → M) :
    (↑P : Set M) ⊕ Fin n → M :=
  Sum.elim Subtype.val a

/-- A value of a definable partial function is the value of one of its parameters or input labels. -/
theorem definable_partial_function_value_is_parameter_or_coordinate {M : Type w}
    [LinearOrder M] [DenselyOrdered M] [NoBotOrder M] [NoTopOrder M] [Nonempty M]
    (P : Finset M) {n : ℕ} {f : (Fin n → M) → Option M}
    (defined : (↑P : Set M).Definable Language.order (partialFunctionGraph f))
    {a : Fin n → M} {x : M} (value : f a = some x) :
    ∃ label, parameterAndInputAssignment P a label = x := by
  classical
  by_contra noLabel
  let values := parameterAndInputAssignment P a
  let marks := Finset.univ.image values
  have xNotMarked : x ∉ marks := by
    intro hx
    obtain ⟨l, _, eq⟩ := Finset.mem_image.mp hx
    exact noLabel ⟨l,eq⟩
  obtain ⟨y,xy,notCrossed⟩ := exists_above_without_crossing_finitely_many_marks marks x
  have compareUnary :
      SameOrderType (unaryOrderAssignment (↑marks : Set M) x)
        (unaryOrderAssignment (↑marks : Set M) y) :=
    unary_same_order_type_iff.mpr ⟨fun h => (xNotMarked h).elim,
      fun _ _ ax => ax.trans xy,
      fun u hu xu => (notCrossed u hu).resolve_left xu.not_ge⟩
  let namesInMarks (l : (↑P : Set M) ⊕ Fin n) : (↑marks : Set M) :=
    ⟨values l, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let labels : (((↑P : Set M) ⊕ Fin n) ⊕ Unit) → (↑marks : Set M) ⊕ Fin 1 :=
    Sum.map namesInMarks (fun _ => 0)
  have transform (t : M) :
      unaryOrderAssignment (↑marks : Set M) t ∘ labels =
        Sum.elim (Sum.elim (Subtype.val : (↑P : Set M) → M) a) (fun _ : Unit => t) := by
    funext i
    cases i <;> rfl
  have extended := compareUnary.comp labels
  rw [transform,transform] at extended
  have same := extended.snoc
  have graphA : Fin.snoc a x ∈ partialFunctionGraph f := (snoc_mem_partialFunctionGraph f a x).mpr value
  have graphY :=
    (definable_mem_iff_of_same_order_type P.finite_toSet defined same).mp graphA
  exact xy.ne (Option.some.inj (value.symm.trans ((snoc_mem_partialFunctionGraph f a y).mp graphY)))

private def appendOutputLabel {P : Type w} {n : ℕ} (label : P ⊕ Fin n) :
    P ⊕ Fin (n+1) → P ⊕ Fin n :=
  Sum.elim Sum.inl (Fin.snoc Sum.inr label)

private theorem assignment_comp_appendOutputLabel {M : Type w} (P : Finset M) {n : ℕ}
    (a : Fin n → M) (label : (↑P : Set M) ⊕ Fin n) :
    parameterAndInputAssignment P a ∘ appendOutputLabel label =
      parameterAndInputAssignment P (Fin.snoc a (parameterAndInputAssignment P a label)) := by
  funext i
  cases i with
  | inl _ => rfl
  | inr j =>
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [appendOutputLabel, parameterAndInputAssignment, Fin.snoc_last]
    · simp [appendOutputLabel, parameterAndInputAssignment, Fin.snoc_castSucc]

private theorem partial_function_cell_witness {M : Type w}
    [LinearOrder M] [DenselyOrdered M] [NoBotOrder M] [NoTopOrder M] [Nonempty M]
    (P : Finset M) {n : ℕ} {f : (Fin n → M) → Option M}
    (defined : (↑P : Set M).Definable Language.order (partialFunctionGraph f))
    {a : Fin n → M} {x : M} (value : f a = some x) :
    ∃ symbol, ∀ b, SameOrderType (parameterAndInputAssignment P a) (parameterAndInputAssignment P b) →
      f b = some (parameterAndInputAssignment P b symbol) := by
  obtain ⟨symbol, symbolValue⟩ :=
    definable_partial_function_value_is_parameter_or_coordinate P defined value
  refine ⟨symbol, fun b same => ?_⟩
  have extended := same.comp (appendOutputLabel symbol)
  rw [assignment_comp_appendOutputLabel, assignment_comp_appendOutputLabel] at extended
  have holds : Fin.snoc a (parameterAndInputAssignment P a symbol) ∈ partialFunctionGraph f :=
    (snoc_mem_partialFunctionGraph _ _ _).mpr (symbolValue.symm ▸ value)
  have transported := (definable_mem_iff_of_same_order_type P.finite_toSet defined extended).mp holds
  exact (snoc_mem_partialFunctionGraph _ _ _).mp transported

/-- Math Workspace anchor: h-4fd10e3244aaf545 (Uniform symbolic outputs).
On each order-type cell a definable partial function is either nowhere defined
or selects the value of the same label at every point in the cell. -/
theorem definable_partial_function_constant_choice_on_order_cell {M : Type w}
    [LinearOrder M] [DenselyOrdered M] [NoBotOrder M] [NoTopOrder M] [Nonempty M]
    (P : Finset M) {n : ℕ} {f : (Fin n → M) → Option M}
    (defined : (↑P : Set M).Definable Language.order (partialFunctionGraph f))
    (a : Fin n → M) :
    (∀ b, SameOrderType (parameterAndInputAssignment P a) (parameterAndInputAssignment P b) → f b = none) ∨
      ∃ symbol, ∀ b, SameOrderType (parameterAndInputAssignment P a) (parameterAndInputAssignment P b) →
        f b = some (parameterAndInputAssignment P b symbol) := by
  cases h : f a with
  | some x => exact Or.inr (partial_function_cell_witness P defined h)
  | none =>
    refine Or.inl fun b same => ?_
    cases hb : f b with
    | none => rfl
    | some y =>
      obtain ⟨symbol, transported⟩ := partial_function_cell_witness P defined hb
      have hasA := transported a same.symm
      rw [h] at hasA
      cases hasA

/-- Math Workspace anchor: h-4fd10e3244aaf545 (The domain is definable by cells).
The domain of the partial function is a definable union of comparison cells. -/
theorem definable_partial_function_domain {M : Type w}
    [LinearOrder M] [DenselyOrdered M] [NoBotOrder M] [NoTopOrder M] [Nonempty M]
    (P : Finset M) {n : ℕ} {f : (Fin n → M) → Option M}
    (defined : (↑P : Set M).Definable Language.order (partialFunctionGraph f)) :
    (↑P : Set M).Definable Language.order {a | ∃ x, f a = some x} := by
  apply definable_of_order_type_invariant P.finite_toSet
  intro a b same
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨symbol, transport⟩ := partial_function_cell_witness P defined hx
    exact ⟨parameterAndInputAssignment P b symbol, transport b same⟩
  · rintro ⟨x, hx⟩
    obtain ⟨symbol, transport⟩ := partial_function_cell_witness P defined hx
    exact ⟨parameterAndInputAssignment P a symbol, transport a same.symm⟩

/-- Math Workspace anchor: h-4fd10e3244aaf545 (Definability of the converse construction).
Conversely, specifying an input coordinate, a parameter or no output on
each comparison table defines the graph of a partial function. -/
theorem partial_function_graph_definable_from_order_cell_choices {M : Type w} [LinearOrder M]
    (P : Finset M) {n : ℕ}
    (choice : OrderComparisonTable ((↑P : Set M) ⊕ Fin n) → Option ((↑P : Set M) ⊕ Fin n)) :
    (↑P : Set M).Definable Language.order
      (partialFunctionGraph fun a =>
        (choice (orderComparisonTable (parameterAndInputAssignment P a))).map
          (parameterAndInputAssignment P a)) := by
  apply definable_of_order_type_invariant P.finite_toSet
  intro a b same
  let initialLabel : ((↑P : Set M) ⊕ Fin n) → (↑P : Set M) ⊕ Fin (n+1) :=
    Sum.map id Fin.castSucc
  have restrict (a : Fin (n+1) → M) :
      parameterAndInputAssignment P a ∘ initialLabel =
        parameterAndInputAssignment P (a ∘ Fin.castSucc) := by
    funext l
    cases l <;> rfl
  have old := same.comp initialLabel
  change SameOrderType (parameterAndInputAssignment P a ∘ initialLabel)
    (parameterAndInputAssignment P b ∘ initialLabel) at old
  rw [restrict,restrict] at old
  have tableEq := (orderComparisonTable_eq_iff _ _).mpr old
  simp only [partialFunctionGraph, Set.mem_setOf_eq, tableEq]
  cases h : choice (orderComparisonTable (parameterAndInputAssignment P (b ∘ Fin.castSucc))) with
  | none => simp
  | some label =>
    simp only [Option.map_some, Option.some.injEq]
    have equal := same.eq_iff (initialLabel label) (Sum.inr (Fin.last n))
    change (parameterAndInputAssignment P a ∘ initialLabel) label = a (Fin.last n) ↔
      (parameterAndInputAssignment P b ∘ initialLabel) label = b (Fin.last n) at equal
    rwa [restrict,restrict] at equal

/-- Math Workspace anchor: h-4b4b91e6acef2137 (No definable open interval choice).
A pure-order definable partial function cannot select an interior point of every open interval. -/
theorem no_definable_open_interval_choice {M : Type w}
    [LinearOrder M] [DenselyOrdered M] [NoBotOrder M] [NoTopOrder M] [Nonempty M]
    (P : Finset M) {f : (Fin 2 → M) → Option M}
    (defined : (↑P : Set M).Definable Language.order (partialFunctionGraph f)) :
    ¬ ∀ a b : M, a < b → ∃ y, f ![a,b] = some y ∧ a < y ∧ y < b := by
  intro every
  obtain ⟨a, above, _⟩ := exists_between_finsets P ∅ (by simp)
  obtain ⟨b, greater⟩ := exists_not_le a
  obtain ⟨y,value,ay,yb⟩ := every a b (lt_of_not_ge greater)
  obtain ⟨label,eq⟩ := definable_partial_function_value_is_parameter_or_coordinate P defined value
  cases label with
  | inl p =>
    change p.val = y at eq
    exact ay.asymm (eq ▸ above p.val p.property)
  | inr i =>
    fin_cases i
    · exact ay.ne eq
    · exact yb.ne eq.symm

end MathLibrary.ModelTheory
