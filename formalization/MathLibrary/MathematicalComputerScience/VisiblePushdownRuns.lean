import MathLibrary.MathematicalComputerScience.VisibleWordHeights
import Mathlib.Data.Finset.Basic

/-! The input-directed moves and complete runs of a visibly pushdown machine. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.VisiblyPushdown

universe u v w x y
variable {C : Type u} {R : Type v} {I : Type w} {Q : Type x} {G : Type y}

/- Transition tables for the three disjoint kinds of input.
The textbook machine uses finite types for the control and stack alphabet. -/
/-- Math Workspace anchor: h-ccf5fa778929ac7c (VPA). -/
structure VPA (C : Type u) (R : Type v) (I : Type w) (Q : Type x) (G : Type y) where
  onCall : Q → C → Finset (Q × G)
  onReturn : Q → R → G → Finset Q
  onInternal : Q → I → Finset Q
  initial : Finset Q
  final : Finset Q

/-- Math Workspace anchor: h-ccf5fa778929ac7c (Config). -/
structure Config (Q : Type x) (G : Type y) where
  state : Q
  stack : List G
  deriving DecidableEq

namespace VPA

variable (machine : VPA C R I Q G)

/-- Math Workspace anchor: h-ccf5fa778929ac7c (Moves). -/
def Moves (letter : Letter C R I) (before after : Config Q G) : Prop :=
  match letter with
  | .call c => ∃ mark, (after.state,mark) ∈ machine.onCall before.state c ∧ after.stack = mark :: before.stack
  | .ret r => ∃ mark, before.stack = mark :: after.stack ∧ after.state ∈ machine.onReturn before.state r mark
  | .internal a => after.stack = before.stack ∧ after.state ∈ machine.onInternal before.state a

/-- Math Workspace anchor: h-ccf5fa778929ac7c (Runs). -/
def Runs : List (Letter C R I) → Config Q G → Config Q G → Prop
  | [], before, after => before = after
  | letter :: rest, before, after =>
      ∃ next, machine.Moves letter before next ∧ Runs rest next after

/-- Math Workspace anchor: h-ccf5fa778929ac7c (runs_append). -/
theorem runs_append (left right : List (Letter C R I)) (before after : Config Q G) :
    machine.Runs (left ++ right) before after ↔
      ∃ middle, machine.Runs left before middle ∧ machine.Runs right middle after := by
  induction left generalizing before with
  | nil => simp [Runs]
  | cons letter rest ih =>
    change (∃ next, machine.Moves letter before next ∧ machine.Runs (rest ++ right) next after) ↔ _
    constructor
    · rintro ⟨next,first,tail⟩
      obtain ⟨middle,leftTail,rightRun⟩ := (ih next).mp tail
      exact ⟨middle,⟨next,first,leftTail⟩,rightRun⟩
    · rintro ⟨middle,⟨next,first,leftTail⟩,rightRun⟩
      exact ⟨next,first,(ih next).mpr ⟨middle,leftTail,rightRun⟩⟩

/-- Math Workspace anchor: h-ccf5fa778929ac7c (moves_height). -/
theorem moves_height {letter : Letter C R I} {before after : Config Q G}
    (move : machine.Moves letter before after) :
    heightStep before.stack.length letter = some after.stack.length := by
  cases letter with
  | call c =>
    obtain ⟨mark,_,newStack⟩ := move
    rw [newStack]
    rfl
  | ret r =>
    obtain ⟨mark,oldStack,_⟩ := move
    rw [oldStack]
    rfl
  | internal a =>
    rw [move.1]
    rfl

/-- Math Workspace anchor: h-ccf5fa778929ac7c (runs_height). -/
theorem runs_height {word : List (Letter C R I)} {before after : Config Q G}
    (run : machine.Runs word before after) : readHeight before.stack.length word = some after.stack.length := by
  induction word generalizing before with
  | nil =>
    change before = after at run
    subst after
    rfl
  | cons letter rest ih =>
    obtain ⟨next,move,continued⟩ := run
    change (heightStep before.stack.length letter >>= fun h => readHeight h rest) = _
    rw [machine.moves_height move]
    exact ih continued

/-- Math Workspace anchor: h-ccf5fa778929ac7c (accepts). -/
def accepts (word : List (Letter C R I)) : Prop :=
  WellMatched word ∧
    ∃ p ∈ machine.initial, ∃ q ∈ machine.final, machine.Runs word ⟨p,[]⟩ ⟨q,[]⟩

/-- Math Workspace anchor: h-ccf5fa778929ac7c (accepts_iff_empty_stack_run). -/
theorem accepts_iff_empty_stack_run (word : List (Letter C R I)) :
    machine.accepts word ↔ ∃ p ∈ machine.initial, ∃ q ∈ machine.final, machine.Runs word ⟨p,[]⟩ ⟨q,[]⟩ := by
  constructor
  · exact And.right
  · rintro ⟨p,pInitial,q,qFinal,run⟩
    exact ⟨well_matched_iff_height.mpr (machine.runs_height run),p,pInitial,q,qFinal,run⟩

end VPA

end MathLibrary.MathematicalComputerScience.VisiblyPushdown
