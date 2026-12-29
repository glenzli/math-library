import MathLibrary.MathematicalComputerScience.VisibleDeterministicOperations
import MathLibrary.MathematicalComputerScience.VisibleDeterminization

/-! Finite visibly pushdown automata for intersection, union, and complement within well-matched words. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.VisiblyPushdown

variable {C R I Q G Q' G' : Type*}

namespace DVPA

variable (machine : DVPA C R I Q G) [Fintype Q]

/-- Math Workspace anchor: h-dab93dfd333dbab3 (asVPA). -/
def asVPA : VPA C R I Q G where
  onCall q c := {machine.onCall q c}
  onReturn q r mark := {machine.onReturn q r mark}
  onInternal q a := {machine.onInternal q a}
  initial := {machine.initial}
  final := Finset.univ.filter (fun q => machine.accepting q = true)

/-- Math Workspace anchor: h-dab93dfd333dbab3 (asVPA_moves_iff). -/
theorem asVPA_moves_iff (letter : Letter C R I) (before after : Config Q G) :
    machine.asVPA.Moves letter before after ↔ machine.step before letter = some after := by
  rcases before with ⟨state, stack⟩
  rcases after with ⟨next, remaining⟩
  cases letter with
  | call c =>
    cases transition : machine.onCall state c with
    | mk q mark =>
      simp [VPA.Moves, asVPA, step, transition]
      exact and_congr eq_comm eq_comm
  | ret r =>
    cases stack with
    | nil => simp [VPA.Moves, step]
    | cons mark rest =>
      simp [VPA.Moves, asVPA, step]
      exact and_comm.trans (and_congr eq_comm Iff.rfl)
  | internal a =>
    simp [VPA.Moves, asVPA, step]
    exact and_comm.trans (and_congr eq_comm eq_comm)

/-- Math Workspace anchor: h-dab93dfd333dbab3 (asVPA_runs_iff). -/
theorem asVPA_runs_iff (word : List (Letter C R I)) (before after : Config Q G) :
    machine.asVPA.Runs word before after ↔ machine.run before word = some after := by
  induction word generalizing before with
  | nil => simp [VPA.Runs]
  | cons letter rest ih =>
    change (∃ next, machine.asVPA.Moves letter before next ∧ machine.asVPA.Runs rest next after) ↔
      (machine.step before letter).bind (fun next => machine.run next rest) = some after
    simp only [Option.bind_eq_some_iff, machine.asVPA_moves_iff, ih]

/-- Math Workspace anchor: h-dab93dfd333dbab3 (asVPA_accepts_iff). -/
theorem asVPA_accepts_iff (word : List (Letter C R I)) :
    machine.asVPA.accepts word ↔ machine.accepts word := by
  rw [VPA.accepts_iff_empty_stack_run]
  constructor
  · rintro ⟨p, initial, q, final, run⟩
    have pInitial : p = machine.initial := Finset.mem_singleton.mp initial
    subst p
    have qFinal : machine.accepting q = true := (Finset.mem_filter.mp final).2
    exact ⟨q, (machine.asVPA_runs_iff word _ _).mp run, qFinal⟩
  · rintro ⟨q, run, final⟩
    exact ⟨machine.initial, Finset.mem_singleton_self _, q,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, final⟩, (machine.asVPA_runs_iff word _ _).mpr run⟩

end DVPA

namespace VPA

variable (left : VPA C R I Q G) [Fintype Q] [DecidableEq Q] [Fintype G] [DecidableEq G]
variable (right : VPA C R I Q' G') [Fintype Q'] [DecidableEq Q'] [Fintype G'] [DecidableEq G']

/-- Math Workspace anchor: h-dab93dfd333dbab3 (intersection). -/
def intersection : VPA C R I (Summary Q × Summary Q') ((Summary Q × C) × (Summary Q' × C)) :=
  (left.determinize.productWith right.determinize (· && ·)).asVPA

/-- Math Workspace anchor: h-dab93dfd333dbab3 (union). -/
def union : VPA C R I (Summary Q × Summary Q') ((Summary Q × C) × (Summary Q' × C)) :=
  (left.determinize.productWith right.determinize (· || ·)).asVPA

/-- Math Workspace anchor: h-dab93dfd333dbab3 (relativeComplement). -/
def relativeComplement : VPA C R I (Summary Q) (Summary Q × C) :=
  left.determinize.complementInW.asVPA

/-- Math Workspace anchor: h-dab93dfd333dbab3 (intersection_accepts_iff). -/
theorem intersection_accepts_iff (word : List (Letter C R I)) :
    (left.intersection right).accepts word ↔ left.accepts word ∧ right.accepts word := by
  rw [intersection, DVPA.asVPA_accepts_iff, DVPA.product_accepts_and,
    left.determinize_accepts, right.determinize_accepts]

/-- Math Workspace anchor: h-dab93dfd333dbab3 (union_accepts_iff). -/
theorem union_accepts_iff (word : List (Letter C R I)) :
    (left.union right).accepts word ↔ left.accepts word ∨ right.accepts word := by
  rw [union, DVPA.asVPA_accepts_iff, DVPA.product_accepts_or,
    left.determinize_accepts, right.determinize_accepts]

/-- Math Workspace anchor: h-dab93dfd333dbab3 (relative_complement_accepts_iff). -/
theorem relative_complement_accepts_iff (word : List (Letter C R I)) :
    left.relativeComplement.accepts word ↔ WellMatched word ∧ ¬ left.accepts word := by
  rw [relativeComplement, DVPA.asVPA_accepts_iff, DVPA.complement_accepts_iff, left.determinize_accepts]

end VPA

end MathLibrary.MathematicalComputerScience.VisiblyPushdown
