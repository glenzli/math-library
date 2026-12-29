import MathLibrary.MathematicalComputerScience.VisibleNestedWords
import MathLibrary.MathematicalComputerScience.VisiblePushdownRuns
import Mathlib.Data.Fintype.Prod

/-! Finite endpoint relations and the matched call/return operation. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.VisiblyPushdown

universe u v w x y
variable {C : Type u} {R : Type v} {I : Type w} {Q : Type x} {G : Type y}

/-- Math Workspace anchor: h-a879117f35f00120 (Summary). -/
abbrev Summary (Q : Type x) := Finset (Q × Q)

namespace Summary

variable [Fintype Q] [DecidableEq Q]

/-- Math Workspace anchor: h-a879117f35f00120 (identity). -/
def identity : Summary Q :=
  Finset.univ.filter (fun pair : Q × Q => pair.1 = pair.2)

/-- Math Workspace anchor: h-a879117f35f00120 (compose). -/
def compose (first second : Summary Q) : Summary Q :=
  Finset.univ.filter (fun pair : Q × Q => ∃ middle, (pair.1,middle) ∈ first ∧ (middle,pair.2) ∈ second)

/-- Math Workspace anchor: h-29cc874f7f313c2f (mem_identity). -/
@[simp] theorem mem_identity {p q : Q} : (p,q) ∈ (identity : Summary Q) ↔ p = q := by
  simp [identity]

/-- Math Workspace anchor: h-29cc874f7f313c2f (mem_compose). -/
@[simp] theorem mem_compose {first second : Summary Q} {p q : Q} :
    (p,q) ∈ first.compose second ↔ ∃ middle, (p,middle) ∈ first ∧ (middle,q) ∈ second := by
  simp [compose]

@[simp] theorem identity_compose (relation : Summary Q) : identity.compose relation = relation := by
  ext pair
  rcases pair with ⟨p,q⟩
  simp

@[simp] theorem compose_identity (relation : Summary Q) : relation.compose identity = relation := by
  ext pair
  rcases pair with ⟨p,q⟩
  simp

theorem compose_assoc (first second third : Summary Q) :
    (first.compose second).compose third = first.compose (second.compose third) := by
  ext pair
  rcases pair with ⟨p,q⟩
  simp only [mem_compose]
  constructor
  · rintro ⟨exit,⟨entry,firstPart,secondPart⟩,thirdPart⟩
    exact ⟨entry,firstPart,exit,secondPart,thirdPart⟩
  · rintro ⟨entry,firstPart,exit,secondPart,thirdPart⟩
    exact ⟨exit,⟨entry,firstPart,secondPart⟩,thirdPart⟩

end Summary

namespace VPA

variable (machine : VPA C R I Q G) [Fintype Q] [DecidableEq Q] [Fintype G] [DecidableEq G]

/-- Math Workspace anchor: h-a879117f35f00120 (internalSummary). -/
def internalSummary (a : I) : Summary Q :=
  Finset.univ.filter (fun pair : Q × Q => pair.2 ∈ machine.onInternal pair.1 a)

/- The existentially chosen stack mark is shared by both border moves. -/
/-- Math Workspace anchor: h-a879117f35f00120 (wrapSummary). -/
def wrapSummary (c : C) (r : R) (inner : Summary Q) : Summary Q :=
  Finset.univ.filter (fun pair : Q × Q =>
    ∃ entry exit mark, (entry,mark) ∈ machine.onCall pair.1 c ∧
      (entry,exit) ∈ inner ∧ pair.2 ∈ machine.onReturn exit r mark)

omit [Fintype G] [DecidableEq G] in
/-- Math Workspace anchor: h-29cc874f7f313c2f (mem_internalSummary). -/
@[simp] theorem mem_internalSummary {a : I} {p q : Q} :
    (p,q) ∈ machine.internalSummary a ↔ q ∈ machine.onInternal p a := by
  simp [internalSummary]

/-- Math Workspace anchor: h-29cc874f7f313c2f (mem_wrapSummary). -/
@[simp] theorem mem_wrapSummary {c : C} {r : R} {inner : Summary Q} {p q : Q} :
    (p,q) ∈ machine.wrapSummary c r inner ↔
      ∃ entry exit mark, (entry,mark) ∈ machine.onCall p c ∧
        (entry,exit) ∈ inner ∧ q ∈ machine.onReturn exit r mark := by
  simp [wrapSummary]

/-- Math Workspace anchor: h-a879117f35f00120 (nestedSummary). -/
def nestedSummary : NestedWord C R I → Summary Q
  | .nil => Summary.identity
  | .internal a rest => (machine.internalSummary a).compose (nestedSummary rest)
  | .wrap c inside r rest => (machine.wrapSummary c r (nestedSummary inside)).compose (nestedSummary rest)

/-- Math Workspace anchor: h-29cc874f7f313c2f (nested_summary_append). -/
theorem nested_summary_append (left right : NestedWord C R I) :
    machine.nestedSummary (left.append right) = (machine.nestedSummary left).compose (machine.nestedSummary right) := by
  induction left with
  | nil => simp [NestedWord.append,nestedSummary]
  | internal a rest ih =>
    simp only [NestedWord.append,nestedSummary,ih,Summary.compose_assoc]
  | wrap c inside r rest _ ih =>
    simp only [NestedWord.append,nestedSummary,ih,Summary.compose_assoc]

end VPA

end MathLibrary.MathematicalComputerScience.VisiblyPushdown
