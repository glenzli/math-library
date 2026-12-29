import MathLibrary.MathematicalComputerScience.VisiblePushdownRuns

/-! Executable deterministic runs on a visibly partitioned alphabet. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.VisiblyPushdown

universe u v w x y
variable {C : Type u} {R : Type v} {I : Type w} {Q : Type x} {G : Type y}

/-- Math Workspace anchor: h-6d916b97cf79509f (DVPA). -/
structure DVPA (C : Type u) (R : Type v) (I : Type w) (Q : Type x) (G : Type y) where
  onCall : Q → C → Q × G
  onReturn : Q → R → G → Q
  onInternal : Q → I → Q
  initial : Q
  accepting : Q → Bool

namespace DVPA

variable (machine : DVPA C R I Q G)

/-- Math Workspace anchor: h-6d916b97cf79509f (step). -/
def step (before : Config Q G) : Letter C R I → Option (Config Q G)
  | .call c =>
    let (state,mark) := machine.onCall before.state c
    some ⟨state,mark :: before.stack⟩
  | .ret r =>
    match before.stack with
    | [] => none
    | mark :: rest => some ⟨machine.onReturn before.state r mark,rest⟩
  | .internal a => some ⟨machine.onInternal before.state a,before.stack⟩

abbrev run (before : Config Q G) (word : List (Letter C R I)) :=
  word.foldlM machine.step before

/-- Math Workspace anchor: h-6d916b97cf79509f (accepts). -/
def accepts (word : List (Letter C R I)) : Prop :=
  ∃ state, machine.run ⟨machine.initial,[]⟩ word = some ⟨state,[]⟩ ∧ machine.accepting state = true

theorem step_height (before : Config Q G) (letter : Letter C R I) :
    (machine.step before letter).map (fun after => after.stack.length) = heightStep before.stack.length letter := by
  rcases before with ⟨state,stack⟩
  cases letter with
  | call c =>
    unfold step
    cases machine.onCall state c
    rfl
  | ret r => cases stack <;> rfl
  | internal a => rfl

/-- Math Workspace anchor: h-6d916b97cf79509f (run_height). -/
theorem run_height (before : Config Q G) (word : List (Letter C R I)) :
    (machine.run before word).map (fun after => after.stack.length) = readHeight before.stack.length word :=
  map_optional_run machine.step heightStep (fun after => after.stack.length) machine.step_height before word

/-- Math Workspace anchor: h-6d916b97cf79509f (accepted_is_well_matched). -/
theorem accepted_is_well_matched {word : List (Letter C R I)} (accepted : machine.accepts word) :
    WellMatched word := by
  obtain ⟨state,reads,_⟩ := accepted
  have height := machine.run_height ⟨machine.initial,[]⟩ word
  rw [reads] at height
  exact well_matched_iff_height.mpr height.symm

end DVPA

end MathLibrary.MathematicalComputerScience.VisiblyPushdown
