import MathLibrary.MathematicalComputerScience.DeterministicVisibleRuns
import MathLibrary.MathematicalComputerScience.VisibleRunSummaries
import Mathlib.Data.Fintype.Powerset

/-! The stack of saved summaries and the invariant of the determinized machine. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.VisiblyPushdown

universe u v w x y
variable {C : Type u} {R : Type v} {I : Type w} {Q : Type x} {G : Type y}

namespace VPA

variable (machine : VPA C R I Q G) [Fintype Q] [DecidableEq Q] [Fintype G] [DecidableEq G]

/-- Math Workspace anchor: h-6d916b97cf79509f (determinize). -/
def determinize : DVPA C R I (Summary Q) (Summary Q × C) where
  onCall current c := (Summary.identity,(current,c))
  onReturn current r saved := saved.1.compose (machine.wrapSummary saved.2 r current)
  onInternal current a := current.compose (machine.internalSummary a)
  initial := Summary.identity
  accepting current := decide (∃ p ∈ machine.initial, ∃ q ∈ machine.final, (p,q) ∈ current)

/-- Math Workspace anchor: h-6d916b97cf79509f (summaryConfig). -/
def summaryConfig (state : WordParser C R I) : Config (Summary Q) (Summary Q × C) :=
  ⟨machine.nestedSummary state.current,state.openCalls.map fun frame => (machine.nestedSummary frame.1,frame.2)⟩

/-- Math Workspace anchor: h-6d916b97cf79509f (determinize_one_step). -/
theorem determinize_one_step (state : WordParser C R I) (letter : Letter C R I) :
    (state.step letter).map machine.summaryConfig = machine.determinize.step (machine.summaryConfig state) letter := by
  cases letter with
  | call c => rfl
  | internal a =>
    let frames := (machine.summaryConfig state).stack
    change some (Config.mk (machine.nestedSummary (state.current.append (.internal a .nil))) frames) =
      some (Config.mk ((machine.nestedSummary state.current).compose (machine.internalSummary a)) frames)
    rw [nested_summary_append]
    simp [nestedSummary]
  | ret r =>
    rcases state with ⟨calls,current⟩
    cases calls with
    | nil => rfl
    | cons frame calls =>
      rcases frame with ⟨outer,c⟩
      let frames := calls.map (fun frame => (machine.nestedSummary frame.1,frame.2))
      change some (Config.mk (machine.nestedSummary (outer.append (.wrap c current r .nil))) frames) =
        some (Config.mk ((machine.nestedSummary outer).compose (machine.wrapSummary c r (machine.nestedSummary current))) frames)
      rw [nested_summary_append]
      simp [nestedSummary]

/-- Math Workspace anchor: h-6d916b97cf79509f (determinize_prefix). -/
theorem determinize_prefix (parser : WordParser C R I) (word : List (Letter C R I)) :
    machine.determinize.run (machine.summaryConfig parser) word =
      (parser.run word).map machine.summaryConfig :=
  (map_optional_run WordParser.step machine.determinize.step machine.summaryConfig
    machine.determinize_one_step parser word).symm

/-- Math Workspace anchor: h-6d916b97cf79509f (determinize_complete_run). -/
theorem determinize_complete_run (nested : NestedWord C R I) :
    machine.determinize.run ⟨machine.determinize.initial,[]⟩ nested.word =
      some ⟨machine.nestedSummary nested,[]⟩ := by
  change machine.determinize.run (machine.summaryConfig WordParser.initial) nested.word = _
  rw [machine.determinize_prefix,WordParser.run_nested]
  rfl

/-- Math Workspace anchor: h-6d916b97cf79509f (determinize_accepting). -/
@[simp] theorem determinize_accepting {current : Summary Q} :
    machine.determinize.accepting current = true ↔
      ∃ p ∈ machine.initial, ∃ q ∈ machine.final, (p,q) ∈ current := by
  simp [determinize]

/-- Math Workspace anchor: h-6d916b97cf79509f (determinize_accepts). -/
theorem determinize_accepts (word : List (Letter C R I)) :
    machine.determinize.accepts word ↔ machine.accepts word := by
  constructor
  · intro accepted
    have wellMatched := machine.determinize.accepted_is_well_matched accepted
    obtain ⟨nested,rfl⟩ := well_matched_has_nesting wellMatched
    obtain ⟨state,reads,accepting⟩ := accepted
    rw [machine.determinize_complete_run] at reads
    have same : state = machine.nestedSummary nested :=
      (congrArg Config.state (Option.some.inj reads)).symm
    rw [same] at accepting
    obtain ⟨p,pInitial,q,qFinal,belongs⟩ := machine.determinize_accepting.mp accepting
    exact ⟨wellMatched,p,pInitial,q,qFinal,
      (machine.nested_run_iff_summary nested p q [] []).mpr ⟨rfl,belongs⟩⟩
  · rintro ⟨wellMatched,p,pInitial,q,qFinal,run⟩
    obtain ⟨nested,rfl⟩ := well_matched_has_nesting wellMatched
    have summary := ((machine.nested_run_iff_summary nested p q [] []).mp run).2
    exact ⟨machine.nestedSummary nested,machine.determinize_complete_run nested,
      machine.determinize_accepting.mpr ⟨p,pInitial,q,qFinal,summary⟩⟩

end VPA

/-- Math Workspace anchor: h-6d916b97cf79509f (summary_control_card). -/
theorem summary_control_card (Q : Type x) [Fintype Q] :
    Fintype.card (Summary Q) = 2 ^ (Fintype.card Q ^ 2) := by
  classical
  rw [Fintype.card_finset,Fintype.card_prod,pow_two]

end MathLibrary.MathematicalComputerScience.VisiblyPushdown
