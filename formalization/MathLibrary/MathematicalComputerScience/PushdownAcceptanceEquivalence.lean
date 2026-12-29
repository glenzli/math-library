import MathLibrary.MathematicalComputerScience.PushdownAcceptanceRuns

/-! Switching between empty-stack and final-state acceptance. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

variable {T Q Γ : Type} [DecidableEq T] [DecidableEq Q] [DecidableEq Γ] [Fintype Q] [Fintype Γ]

def emptyAcceptanceAsFinal (p : PushdownMachine T Q Γ) :
    PushdownMachine T (AcceptanceState Q) (Option Γ) :=
  machineWithBottom p (fun _ top => top.isNone) false

def finalAcceptanceAsEmpty (p : PushdownMachine T Q Γ) (final : Finset Q) :
    PushdownMachine T (AcceptanceState Q) (Option Γ) :=
  machineWithBottom p (fun q _ => decide (q ∈ final)) true

/-- Math Workspace anchor: h-1b5bf9312cf1d1d8 (empty_stack_to_final_state_language). -/
theorem empty_stack_to_final_state_language (p : PushdownMachine T Q Γ) :
    (emptyAcceptanceAsFinal p).finalStateLanguage {acceptanceExit} = p.emptyStackLanguage := by
  ext word
  constructor
  · rintro ⟨state,accepts,stack,run⟩
    have stateEq : state = acceptanceExit := accepts
    subst state
    rcases wrapped_pushdown_initial_run p (fun _ top => top.isNone) false word run with
      initial | ⟨old,_,working⟩ | ⟨old,path,eligible,_,consumed⟩
    · have impossible : acceptanceExit (Q := Q) = acceptanceSetup := congrArg PushdownConfig.state initial
      cases impossible
    · have impossible : acceptanceExit = acceptanceWork old.state := congrArg PushdownConfig.state working
      cases impossible
    · have empty : old.stack = [] := by
        change old.stack.head?.isNone = true at eligible
        cases stackEq : old.stack with
        | nil => rfl
        | cons top tail => simp [stackEq] at eligible
      have unread : old.unread = [] := consumed.symm
      have final : old = ⟨old.state,[],[]⟩ := by rw [← unread,← empty]
      exact ⟨old.state,final ▸ path⟩
  · rintro ⟨state,run⟩
    have first := wrapped_pushdown_start_step p (fun _ top => top.isNone) false word
    have simulate := wrapped_pushdown_lifts_run p (fun _ top => top.isNone) false run
    have exit := wrapped_pushdown_enters_exit p (fun _ top => top.isNone) false
      (⟨state,[],[]⟩ : PushdownConfig T Q Γ) rfl
    exact ⟨acceptanceExit,rfl,[none],(Relation.ReflTransGen.single first).trans (simulate.tail exit)⟩

/-- Math Workspace anchor: h-1b5bf9312cf1d1d8 (final_state_to_empty_stack_language). -/
theorem final_state_to_empty_stack_language (p : PushdownMachine T Q Γ) (final : Finset Q) :
    (finalAcceptanceAsEmpty p final).emptyStackLanguage = p.finalStateLanguage (↑final : Set Q) := by
  ext word
  constructor
  · rintro ⟨state,run⟩
    rcases wrapped_pushdown_initial_run p (fun q _ => decide (q ∈ final)) true word run with
      initial | ⟨old,_,working⟩ | ⟨old,path,eligible,_,consumed⟩
    · have impossible : ([] : List (Option Γ)) = [none] := congrArg PushdownConfig.stack initial
      cases impossible
    · have impossible : markedAcceptanceStack old.stack = [] := (congrArg PushdownConfig.stack working).symm
      exact (marked_acceptance_stack_nonempty old.stack impossible).elim
    · have member : old.state ∈ final := of_decide_eq_true eligible
      have unread : old.unread = [] := consumed.symm
      have ending : old = ⟨old.state,[],old.stack⟩ := by rw [← unread]
      exact ⟨old.state,member,old.stack,ending ▸ path⟩
  · rintro ⟨state,accepts,stack,path⟩
    have member : state ∈ final := accepts
    have first := wrapped_pushdown_start_step p (fun q _ => decide (q ∈ final)) true word
    have simulate := wrapped_pushdown_lifts_run p (fun q _ => decide (q ∈ final)) true path
    have exit := wrapped_pushdown_enters_exit p (fun q _ => decide (q ∈ final)) true
      (⟨state,[],stack⟩ : PushdownConfig T Q Γ) (decide_eq_true member)
    have clean := wrapped_pushdown_sweeps_stack p (fun q _ => decide (q ∈ final)) true rfl
      [] (markedAcceptanceStack stack)
    exact ⟨acceptanceExit,((Relation.ReflTransGen.single first).trans (simulate.tail exit)).trans clean⟩

end MathLibrary.MathematicalComputerScience.ContextFree
