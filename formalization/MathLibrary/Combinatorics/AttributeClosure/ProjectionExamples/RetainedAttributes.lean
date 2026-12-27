import MathLibrary.Combinatorics.AttributeClosure.Forward.Saturation

/-! # Projecting a closure onto a finite set of retained attributes -/

namespace MathLibrary.Combinatorics.AttributeClosure.ProjectionExamples

open Forward

variable {α : Type*} [DecidableEq α]

/-- Regard a set of retained attributes as a set of ambient attributes. -/
def ambient (P : Finset α) (A : Finset P) : Finset α :=
  A.map (Function.Embedding.subtype (· ∈ P))

/-- First close in the ambient set, then restrict to retained attributes. -/
def project (P : Finset α) (φ : ClosureOperator (Finset α)) (A : Finset P) : Finset P :=
  (φ (ambient P A)).subtype (· ∈ P)

theorem ambient_project_eq_inter (P : Finset α) (φ : ClosureOperator (Finset α))
    (A : Finset P) : ambient P (project P φ A) = P ∩ φ (ambient P A) := by
  rw [ambient, project, Finset.subtype_map]
  ext x
  simp [and_comm]

theorem subset_project (P : Finset α) (φ : ClosureOperator (Finset α))
    (A : Finset P) : A ⊆ project P φ A := by
  intro x hx
  have hAmbient : x.val ∈ ambient P A :=
    Finset.mem_map_of_mem (Function.Embedding.subtype (· ∈ P)) hx
  exact Finset.mem_subtype.2 (φ.le_closure (ambient P A) hAmbient)

theorem project_monotone (P : Finset α) (φ : ClosureOperator (Finset α)) :
    Monotone (project P φ) := by
  intro A B h
  have hAmbient : ambient P A ⊆ ambient P B :=
    (Finset.map_subset_map (f := Function.Embedding.subtype (· ∈ P))).2 h
  exact Finset.subtype_mono (φ.monotone hAmbient)

/-- Closing the projected value in the ambient set recovers the same ambient closure. -/
theorem ambient_closure_project (P : Finset α) (φ : ClosureOperator (Finset α))
    (A : Finset P) : φ (ambient P (project P φ A)) = φ (ambient P A) := by
  have hleft : ambient P A ⊆ ambient P (project P φ A) :=
    (Finset.map_subset_map (f := Function.Embedding.subtype (· ∈ P))).2 (subset_project P φ A)
  have hright : ambient P (project P φ A) ⊆ φ (ambient P A) := by
    rw [ambient_project_eq_inter]
    exact Finset.inter_subset_right
  refine le_antisymm ?_ (φ.monotone hleft)
  simpa only [φ.idempotent] using φ.monotone hright

theorem project_idempotent (P : Finset α) (φ : ClosureOperator (Finset α))
    (A : Finset P) : project P φ (project P φ A) = project P φ A := by
  change (φ (ambient P (project P φ A))).subtype (· ∈ P) =
    (φ (ambient P A)).subtype (· ∈ P)
  rw [ambient_closure_project]

/-- The projected closure operator on the actual subtype of retained attributes. -/
def projectedClosureOperator (P : Finset α) (φ : ClosureOperator (Finset α)) :
    ClosureOperator (Finset P) where
  toFun := project P φ
  monotone' := project_monotone P φ
  le_closure' := subset_project P φ
  idempotent' := project_idempotent P φ

/-- Discard every rule mentioning an attribute outside the retained set. -/
def retainedRules (P : Finset α) (rules : Finset (Rule α)) : Finset (Rule P) :=
  (rules.filter fun r => r.premise ⊆ P ∧ r.conclusion ⊆ P).image
    (fun r => ⟨r.premise.subtype (· ∈ P), r.conclusion.subtype (· ∈ P)⟩)

abbrev a : Fin 3 := 0
abbrev b : Fin 3 := 1
abbrev c : Fin 3 := 2

def chain : Finset (Rule (Fin 3)) := {⟨{a}, {b}⟩, ⟨{b}, {c}⟩}

def retained : Finset (Fin 3) := {a, c}

def retainedA : retained := ⟨a, by decide⟩
def retainedC : retained := ⟨c, by decide⟩

theorem hidden_attribute_chain :
    round chain {a} 1 = {a, b} ∧ round chain {a} 2 = {a, b, c} := by decide

theorem projected_chain_closure :
    projectedClosureOperator retained (closureOperator chain) {retainedA} =
      {retainedA, retainedC} := by
  apply Finset.map_injective (Function.Embedding.subtype (· ∈ retained))
  change ambient retained (project retained (closureOperator chain) {retainedA}) =
    ambient retained {retainedA, retainedC}
  rw [ambient_project_eq_inter]
  decide

theorem chain_rules_discarded : retainedRules retained chain = ∅ := by decide

theorem discarded_rule_closure :
    closureOperator (retainedRules retained chain) {retainedA} = {retainedA} := by
  rw [chain_rules_discarded, closureOperator_apply]
  exact (saturate_eq_iff_model _ _).2 (by simp [Model])

theorem discarded_rule_closure_ne_projected :
    closureOperator (retainedRules retained chain) {retainedA} ≠
      projectedClosureOperator retained (closureOperator chain) {retainedA} := by
  rw [discarded_rule_closure, projected_chain_closure]
  decide

end MathLibrary.Combinatorics.AttributeClosure.ProjectionExamples
