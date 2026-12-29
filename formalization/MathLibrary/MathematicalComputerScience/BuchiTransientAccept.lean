import MathLibrary.MathematicalComputerScience.BuchiLasso

/-! The reachable accepting state of the unary chain has no positive return walk. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.Buchi

open Quiver

/-- Math Workspace anchor: h-9544c36e574508c9 (transientMachine). -/
def transientMachine : NFA Unit (Fin 3) where
  start := {0}
  accept := {1}
  step q _ := if q = 0 then {1} else {2}

/-- Math Workspace anchor: h-9544c36e574508c9 (transientRun). -/
def transientRun : ℕ → Fin 3
  | 0 => 0
  | 1 => 1
  | _ + 2 => 2

/-- Math Workspace anchor: h-92fb5957124b31a7 (transient_run_legal). -/
theorem transient_run_legal (word : InfiniteWord Unit) :
    IsRun transientMachine word transientRun := by
  refine ⟨rfl, ?_⟩
  intro t
  cases t with
  | zero => simp [transientRun, transientMachine]
  | succ t =>
    cases t <;> simp [transientRun, transientMachine]

/-- Math Workspace anchor: h-92fb5957124b31a7 (transient_run_unique). -/
theorem transient_run_unique {word : InfiniteWord Unit} {states : ℕ → Fin 3}
    (runs : IsRun transientMachine word states) : states = transientRun := by
  funext t
  induction t with
  | zero => exact runs.1
  | succ t ih =>
    have follows := runs.2 t
    have actual := (transient_run_legal word).2 t
    rw [ih] at follows
    by_cases atStart : transientRun t = 0
    · have left : states (t + 1) = 1 := by simpa [transientMachine, atStart] using follows
      have right : transientRun (t + 1) = 1 := by simpa [transientMachine, atStart] using actual
      exact left.trans right.symm
    · have left : states (t + 1) = 2 := by simpa [transientMachine, atStart] using follows
      have right : transientRun (t + 1) = 2 := by simpa [transientMachine, atStart] using actual
      exact left.trans right.symm

/-- Math Workspace anchor: h-92fb5957124b31a7 (transient_visits_f_once). -/
theorem transient_visits_f_once (t : ℕ) : transientRun t ∈ transientMachine.accept ↔ t = 1 := by
  cases t with
  | zero => simp [transientRun, transientMachine]
  | succ t => cases t <;> simp [transientRun, transientMachine]

/-- Math Workspace anchor: h-92fb5957124b31a7 (transient_language_empty). -/
theorem transient_language_empty (word : InfiniteWord Unit) : ¬ Accepts transientMachine word := by
  rw [accepts_iff_unbounded_visits]
  rintro ⟨states, initial, moves, often⟩
  rw [transient_run_unique ⟨initial, moves⟩] at often
  obtain ⟨t, later, accepts⟩ := often 2
  have once := (transient_visits_f_once t).mp accepts
  omega

/-- Math Workspace anchor: h-92fb5957124b31a7 (transient_accept_reachable). -/
theorem transient_accept_reachable : Nonempty (LabelledPath transientMachine 0 1) :=
  ⟨(Path.nil : LabelledPath transientMachine 0 0).cons ⟨(), by
    change (1 : Fin 3) ∈ transientMachine.step 0 ()
    simp only [transientMachine]
    rfl⟩⟩

private theorem sink_path_end {q : Fin 3} (path : LabelledPath transientMachine 2 q) : q = 2 := by
  induction path with
  | nil => rfl
  | @cons middle last _ edge ih =>
    have moves : (last : Fin 3) ∈ transientMachine.step middle edge.val := edge.property
    simpa [transientMachine, ih] using moves

private theorem path_from_f {q : Fin 3} (path : LabelledPath transientMachine 1 q) :
    (path.length = 0 ∧ q = 1) ∨ (0 < path.length ∧ q = 2) := by
  induction path with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons middle last prefixPath edge ih =>
    have notStart : (middle : Fin 3) ≠ 0 := by
      rcases ih with ⟨_, same⟩ | ⟨_, same⟩ <;> rw [same] <;> decide
    have moves : (last : Fin 3) ∈ transientMachine.step middle edge.val := edge.property
    exact Or.inr ⟨Nat.succ_pos _, by simpa [transientMachine, notStart] using moves⟩

/-- Math Workspace anchor: h-92fb5957124b31a7 (transient_accept_scc). -/
theorem transient_accept_scc (q : Fin 3) :
    (Nonempty (LabelledPath transientMachine 1 q) ∧ Nonempty (LabelledPath transientMachine q 1)) ↔ q = 1 := by
  constructor
  · rintro ⟨⟨go⟩, ⟨back⟩⟩
    rcases path_from_f go with ⟨_, same⟩ | ⟨_, atSink⟩
    · exact same
    · subst q
      exact (by decide : (1 : Fin 3) ≠ 2) (sink_path_end back) |>.elim
  · rintro rfl
    exact ⟨⟨Path.nil⟩, ⟨Path.nil⟩⟩

/-- Math Workspace anchor: h-92fb5957124b31a7 (transient_accept_only_zero_return). -/
theorem transient_accept_only_zero_return (loop : LabelledPath transientMachine 1 1) : loop.length = 0 := by
  rcases path_from_f loop with ⟨zero, _⟩ | ⟨_, impossible⟩
  · exact zero
  · exact ((by decide : (1 : Fin 3) ≠ 2) impossible).elim

end MathLibrary.MathematicalComputerScience.Buchi
