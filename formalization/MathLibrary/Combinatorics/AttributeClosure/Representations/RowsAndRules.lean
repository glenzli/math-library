import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Closure

/-!
# Row and rule representations of attribute closure

A table is a finite set of object labels with a row of attributes for each label.
Rule models are subsets of attributes satisfying every implication in the family.
-/

namespace MathLibrary.Combinatorics.AttributeClosure.Representations

universe u v

variable {M : Type u} {G : Type v} [DecidableEq M] [Fintype M]

section Tables

variable (table : Finset G) (row : G → Finset M)

/-- Select the actual rows that contain all the attributes in the premise. -/
def supportingRows (A : Finset M) : Finset G :=
  table.filter (fun g => A ⊆ row g)

/-- Intersect the selected rows. The empty finite infimum is the whole attribute set. -/
def rowClosure (A : Finset M) : Finset M :=
  (supportingRows table row A).inf row

theorem subset_rowClosure_iff (A B : Finset M) :
    B ⊆ rowClosure table row A ↔ ∀ g ∈ table, A ⊆ row g → B ⊆ row g := by
  change B ≤ (supportingRows table row A).inf row ↔ _
  rw [Finset.le_inf_iff]
  refine ⟨fun includes g member supports => includes g (Finset.mem_filter.mpr ⟨member, supports⟩), ?_⟩
  intro includes g selected
  obtain ⟨member, supports⟩ := Finset.mem_filter.mp selected
  exact includes g member supports

theorem mem_rowClosure (A : Finset M) (x : M) :
    x ∈ rowClosure table row A ↔ ∀ g ∈ table, A ⊆ row g → x ∈ row g := by
  simpa only [Finset.singleton_subset_iff] using
    (subset_rowClosure_iff table row A ({x} : Finset M))

theorem rowClosure_eq_univ_of_no_support (A : Finset M)
    (absent : ¬ ∃ g ∈ table, A ⊆ row g) : rowClosure table row A = Finset.univ := by
  apply le_antisymm (Finset.subset_univ _)
  refine (subset_rowClosure_iff table row A Finset.univ).mpr ?_
  intro g member supports
  exact (absent ⟨g, member, supports⟩).elim

theorem premise_subset_rowClosure (A : Finset M) : A ⊆ rowClosure table row A :=
  (subset_rowClosure_iff table row A A).mpr fun _ _ includes => includes

theorem rowClosure_le_row (A : Finset M) {g : G}
    (member : g ∈ table) (supports : A ⊆ row g) : rowClosure table row A ⊆ row g :=
  (subset_rowClosure_iff table row A _).mp (fun _ h => h) g member supports

/-- The row intersection satisfies the Mathlib closure operator axioms. -/
def tableClosureOperator : ClosureOperator (Finset M) :=
  ClosureOperator.mk₂ (rowClosure table row) (premise_subset_rowClosure table row) (by
    intro A B included
    apply (subset_rowClosure_iff table row B _).mpr
    intro g member supports
    exact rowClosure_le_row table row A member (included.trans (rowClosure_le_row table row B member supports)))

@[simp] theorem tableClosureOperator_apply (A : Finset M) :
    tableClosureOperator table row A = rowClosure table row A := rfl

/-- An implication is valid on a table when every row containing its premise contains its conclusion. -/
def ValidOnTable (A B : Finset M) : Prop :=
  ∀ g ∈ table, A ⊆ row g → B ⊆ row g

theorem validOnTable_iff (A B : Finset M) :
    ValidOnTable table row A B ↔ B ⊆ rowClosure table row A :=
  (subset_rowClosure_iff table row A B).symm

end Tables

/-- A row for every fixed point, with the fixed set itself as the row label. -/
noncomputable def fixedRows (c : ClosureOperator (Finset M)) : Finset (Finset M) := by
  classical
  exact Finset.univ.filter c.IsClosed

omit [DecidableEq M] in
@[simp] theorem mem_fixedRows (c : ClosureOperator (Finset M)) (X : Finset M) :
    X ∈ fixedRows c ↔ c.IsClosed X := by
  classical
  simp [fixedRows]

theorem rowClosure_fixedRows (c : ClosureOperator (Finset M)) (A : Finset M) :
    rowClosure (fixedRows c) id A = c A := by
  refine le_antisymm (rowClosure_le_row (fixedRows c) id A ?_ (c.le_closure A)) ?_
  · exact (mem_fixedRows c (c A)).mpr (c.isClosed_closure A)
  · apply (subset_rowClosure_iff (fixedRows c) id A (c A)).mpr
    intro X member includes
    exact c.closure_min includes ((mem_fixedRows c X).mp member)

theorem fixedRows_represent (c : ClosureOperator (Finset M)) :
    tableClosureOperator (fixedRows c) id = c :=
  ClosureOperator.ext _ _ (rowClosure_fixedRows c)

/-- A model satisfies each ordered pair of premise and conclusion. -/
def Models (rules : Finset (Finset M × Finset M)) (X : Finset M) : Prop :=
  ∀ rule ∈ rules, rule.1 ⊆ X → rule.2 ⊆ X

/-- Put all models of the rules into a table with their underlying attribute sets as rows. -/
noncomputable def modelRows (rules : Finset (Finset M × Finset M)) : Finset (Finset M) := by
  classical
  exact Finset.univ.filter (Models rules)

omit [DecidableEq M] in
@[simp] theorem mem_modelRows (rules : Finset (Finset M × Finset M)) (X : Finset M) :
    X ∈ modelRows rules ↔ Models rules X := by
  classical
  simp [modelRows]

/-- The intersection of the models containing a premise is their least model. -/
theorem least_rule_model (rules : Finset (Finset M × Finset M)) (A : Finset M) :
    IsLeast {X : Finset M | A ⊆ X ∧ Models rules X} (rowClosure (modelRows rules) id A) := by
  refine ⟨⟨premise_subset_rowClosure (modelRows rules) id A, ?_⟩, ?_⟩
  · intro rule present premise
    apply (subset_rowClosure_iff (modelRows rules) id A rule.2).mpr
    intro X member contains
    exact (mem_modelRows rules X).mp member rule present
      (premise.trans (rowClosure_le_row (modelRows rules) id A member contains))
  · rintro X ⟨includes, model⟩
    exact rowClosure_le_row (modelRows rules) id A ((mem_modelRows rules X).mpr model) includes

/-- The actual rule family with the implication A ⇒ c(A) for each attribute subset A. -/
def canonicalRules (c : ClosureOperator (Finset M)) : Finset (Finset M × Finset M) :=
  Finset.univ.image (fun A => (A, c A))

@[simp] theorem mem_canonicalRules (c : ClosureOperator (Finset M)) (A B : Finset M) :
    (A, B) ∈ canonicalRules c ↔ B = c A := by
  unfold canonicalRules
  rw [Finset.mem_image]
  constructor
  · rintro ⟨X, _, pair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    rfl
  · rintro rfl
    exact ⟨A, Finset.mem_univ _, rfl⟩

theorem card_canonicalRules (c : ClosureOperator (Finset M)) :
    (canonicalRules c).card = 2 ^ Fintype.card M := by
  unfold canonicalRules
  rw [Finset.card_image_of_injective _ (fun _ _ equal => congrArg Prod.fst equal),
    Finset.card_univ, Fintype.card_finset]

theorem canonical_models_iff_isClosed (c : ClosureOperator (Finset M)) (X : Finset M) :
    Models (canonicalRules c) X ↔ c.IsClosed X := by
  constructor
  · intro model
    exact (c.isClosed_iff_closure_le).mpr
      (model (X, c X) ((mem_canonicalRules c X (c X)).mpr rfl) (fun _ h => h))
  · intro closed
    rintro ⟨A, B⟩ present includes
    have conclusion := (mem_canonicalRules c A B).mp present
    rw [conclusion]
    exact c.closure_min includes closed

theorem canonical_modelRows (c : ClosureOperator (Finset M)) :
    modelRows (canonicalRules c) = fixedRows c := by
  ext X
  rw [mem_modelRows, mem_fixedRows, canonical_models_iff_isClosed]

theorem canonical_rules_represent (c : ClosureOperator (Finset M)) :
    tableClosureOperator (modelRows (canonicalRules c)) id = c := by
  rw [canonical_modelRows, fixedRows_represent]

theorem canonical_rules_least_model (c : ClosureOperator (Finset M)) (A : Finset M) :
    IsLeast {X : Finset M | A ⊆ X ∧ Models (canonicalRules c) X} (c A) := by
  have least := least_rule_model (canonicalRules c) A
  rw [canonical_modelRows, rowClosure_fixedRows] at least
  exact least

end MathLibrary.Combinatorics.AttributeClosure.Representations
