import MathLibrary.MathematicalComputerScience.BuchiPhaseGraph
import Mathlib.Tactic.FinCases

/-! Concrete reachable phase graphs for two words with the same stem. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.Buchi

open Quiver

/-- Math Workspace anchor: h-cbfd6ddba1153b60 (alternatingPartialMachine). -/
def alternatingPartialMachine : NFA Bool Bool where
  start := {false}
  accept := {true}
  step state letter :=
    if state then
      if letter then ∅ else {false}
    else
      if letter then {true} else ∅

/-- Math Workspace anchor: h-cbfd6ddba1153b60 (alternatingGoodPhase). -/
def alternatingGoodPhase : NFA Unit (Bool × Fin 2) :=
  phaseMachine alternatingPartialMachine [true] [false, true]

/-- Math Workspace anchor: h-cbfd6ddba1153b60 (alternatingBlockedPhase). -/
def alternatingBlockedPhase : NFA Unit (Bool × Fin 2) :=
  phaseMachine alternatingPartialMachine [true] [true, false]

/-- Math Workspace anchor: h-b1fcfa8a9cf04408 (two_phase_initials). -/
theorem two_phase_initials :
    alternatingGoodPhase.start = {(true, 0)} ∧ alternatingBlockedPhase.start = {(true, 0)} := by
  constructor <;> ext ⟨q, j⟩ <;> cases q <;> fin_cases j <;>
    simp [alternatingGoodPhase, alternatingBlockedPhase, phaseMachine, alternatingPartialMachine,
      NFA.stepSet_singleton]

/-- Math Workspace anchor: h-b1fcfa8a9cf04408 (good_phase_edges). -/
theorem good_phase_edges :
    alternatingGoodPhase.step (true, 0) () = {(false, 1)} ∧
    alternatingGoodPhase.step (false, 1) () = {(true, 0)} := by
  constructor <;> ext ⟨q, j⟩ <;> cases q <;> fin_cases j <;>
    simp [alternatingGoodPhase, phaseMachine, alternatingPartialMachine]

/-- Math Workspace anchor: h-b1fcfa8a9cf04408 (blocked_phase_has_no_initial_edge). -/
theorem blocked_phase_has_no_initial_edge : alternatingBlockedPhase.step (true, 0) () = ∅ := by
  ext ⟨q, j⟩
  simp [alternatingBlockedPhase, phaseMachine, alternatingPartialMachine]

private def goodPhaseFirstEdge : LabelledPath alternatingGoodPhase (true, 0) (false, 1) :=
  (Path.nil : LabelledPath alternatingGoodPhase (true, 0) (true, 0)).cons
    ⟨(), by rw [good_phase_edges.1]; rfl⟩

private def goodPhaseLoop : LabelledPath alternatingGoodPhase (true, 0) (true, 0) :=
  goodPhaseFirstEdge.cons ⟨(), by rw [good_phase_edges.2]; rfl⟩

/-- Math Workspace anchor: h-b1fcfa8a9cf04408 (good_phase_reachable). -/
theorem good_phase_reachable (v : Bool × Fin 2) :
    (∃ initial ∈ alternatingGoodPhase.start, Nonempty (LabelledPath alternatingGoodPhase initial v)) ↔
      v = (true, 0) ∨ v = (false, 1) := by
  constructor
  · rintro ⟨initial, starts, ⟨path⟩⟩
    have first : initial = (true, 0) := Set.mem_singleton_iff.mp (two_phase_initials.1 ▸ starts)
    subst initial
    induction path with
    | nil => exact Or.inl rfl
    | @cons previous last _ edge ih =>
      have moves : (last : Bool × Fin 2) ∈ alternatingGoodPhase.step previous () := by
        simpa only [show edge.val = () from Subsingleton.elim _ _] using edge.property
      rcases ih with same | same
      · rw [same, good_phase_edges.1] at moves
        exact Or.inr (Set.mem_singleton_iff.mp moves)
      · rw [same, good_phase_edges.2] at moves
        exact Or.inl (Set.mem_singleton_iff.mp moves)
  · have starts : (true, 0) ∈ alternatingGoodPhase.start := by rw [two_phase_initials.1]; rfl
    rintro (rfl | rfl)
    · exact ⟨(true, 0), starts, ⟨Path.nil⟩⟩
    · exact ⟨(true, 0), starts, ⟨goodPhaseFirstEdge⟩⟩

/-- Math Workspace anchor: h-b1fcfa8a9cf04408 (blocked_phase_reachable). -/
theorem blocked_phase_reachable (v : Bool × Fin 2) :
    (∃ initial ∈ alternatingBlockedPhase.start, Nonempty (LabelledPath alternatingBlockedPhase initial v)) ↔
      v = (true, 0) := by
  constructor
  · rintro ⟨initial, starts, ⟨path⟩⟩
    have first : initial = (true, 0) := Set.mem_singleton_iff.mp (two_phase_initials.2 ▸ starts)
    subst initial
    induction path with
    | nil => rfl
    | @cons previous last _ edge ih =>
      have moves : (last : Bool × Fin 2) ∈ alternatingBlockedPhase.step previous () := by
        simpa only [show edge.val = () from Subsingleton.elim _ _] using edge.property
      rw [ih, blocked_phase_has_no_initial_edge] at moves
      exact moves.elim
  · rintro rfl
    exact ⟨(true, 0), by rw [two_phase_initials.2]; rfl, ⟨Path.nil⟩⟩

/-- Math Workspace anchor: h-b1fcfa8a9cf04408 (good_ultimately_periodic_accepted). -/
theorem good_ultimately_periodic_accepted :
    Accepts alternatingPartialMachine (ultimatelyPeriodic [true] [false, true] (by decide)) := by
  apply (phase_cycle_criterion _ _ _ _).mpr
  have initial : (true, 0) ∈ alternatingGoodPhase.start := by rw [two_phase_initials.1]; rfl
  exact ⟨(true, 0), initial, (true, 0), rfl,
    ⟨Path.nil⟩, goodPhaseLoop, by decide⟩

/-- Math Workspace anchor: h-b1fcfa8a9cf04408 (blocked_ultimately_periodic_rejected). -/
theorem blocked_ultimately_periodic_rejected :
    ¬ Accepts alternatingPartialMachine (ultimatelyPeriodic [true] [true, false] (by decide)) := by
  intro accepted
  obtain ⟨states, run, _⟩ := (phase_accepts_iff _ _ _ _).mp accepted
  have first : states 0 = (true, 0) := Set.mem_singleton_iff.mp (two_phase_initials.2 ▸ run.1)
  have missing : alternatingBlockedPhase.step (states 0) () = ∅ := by
    rw [first]
    exact blocked_phase_has_no_initial_edge
  exact not_run_of_missing_step 0 missing run

/-- Math Workspace anchor: h-242fa4eb26135e5f (unaryExchange). -/
def unaryExchange : NFA Unit Bool where
  start := {false}
  accept := {false}
  step state _ := {!state}

/-- Math Workspace anchor: h-242fa4eb26135e5f (unaryExchangePhase). -/
def unaryExchangePhase : NFA Unit (Bool × Fin 1) :=
  phaseMachine unaryExchange [] [()]

private def unaryExchangeLoop : LabelledPath unaryExchangePhase (false, 0) (false, 0) :=
  let first : LabelledPath unaryExchangePhase (false, 0) (true, 0) :=
    (Path.nil : LabelledPath unaryExchangePhase (false, 0) (false, 0)).cons ⟨(), ⟨rfl, rfl⟩⟩
  first.cons ⟨(), ⟨rfl, rfl⟩⟩

/-- Math Workspace anchor: h-242fa4eb26135e5f (one_letter_period_two_step_return). -/
theorem one_letter_period_two_step_return :
    (∃ loop : LabelledPath unaryExchangePhase (false, 0) (false, 0), loop.length = 2) ∧
    ∀ loop : LabelledPath unaryExchangePhase (false, 0) (false, 0), 0 < loop.length → 2 ≤ loop.length := by
  refine ⟨⟨unaryExchangeLoop, rfl⟩, ?_⟩
  intro loop positive
  by_contra! short
  cases loop with
  | nil => exact (Nat.lt_irrefl 0) positive
  | @cons middle last prefixPath edge =>
    let pre : LabelledPath unaryExchangePhase (false, 0) middle := prefixPath
    have oneStep : pre.length + 1 < 2 := short
    have atStart := Path.eq_of_length_zero pre (show pre.length = 0 by omega)
    have moves : ((false, 0) : Bool × Fin 1) ∈ unaryExchangePhase.step middle () := by
      simpa only [show edge.val = () from Subsingleton.elim _ _] using edge.property
    rw [← atStart] at moves
    exact Bool.noConfusion moves.1

end MathLibrary.MathematicalComputerScience.Buchi
