import Mathlib.Computability.NFA
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Infinite words and Büchi acceptance on Mathlib's nondeterministic automaton data. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.Buchi

open Filter

variable {α Q : Type*}

/-- Math Workspace anchor: h-6feebcd00e94d7df (InfiniteWord). -/
abbrev InfiniteWord (α : Type*) := ℕ → α

/-- Math Workspace anchor: h-6feebcd00e94d7df (IsRun). -/
def IsRun (machine : NFA α Q) (word : InfiniteWord α) (states : ℕ → Q) : Prop :=
  states 0 ∈ machine.start ∧ ∀ t, states (t + 1) ∈ machine.step (states t) (word t)

/-- Math Workspace anchor: h-6feebcd00e94d7df (Accepts). -/
def Accepts (machine : NFA α Q) (word : InfiniteWord α) : Prop :=
  ∃ states, IsRun machine word states ∧ ∃ᶠ t in atTop, states t ∈ machine.accept

/-- Math Workspace anchor: h-6feebcd00e94d7df (accepts_iff_unbounded_visits). -/
theorem accepts_iff_unbounded_visits (machine : NFA α Q) (word : InfiniteWord α) :
    Accepts machine word ↔
      ∃ states : ℕ → Q, states 0 ∈ machine.start ∧
        (∀ t, states (t + 1) ∈ machine.step (states t) (word t)) ∧
        ∀ N, ∃ t ≥ N, states t ∈ machine.accept := by
  simp only [Accepts, IsRun, Filter.frequently_atTop, and_assoc]

/-- Math Workspace anchor: h-6feebcd00e94d7df (not_run_of_missing_step). -/
theorem not_run_of_missing_step {machine : NFA α Q} {word : InfiniteWord α} {states : ℕ → Q}
    (t : ℕ) (missing : machine.step (states t) (word t) = ∅) : ¬ IsRun machine word states := by
  intro runs
  have moves := runs.2 t
  rw [missing] at moves
  exact moves

/-- Math Workspace anchor: h-099bcecd5848f035 (prepend). -/
def prepend (stem : List α) (tail : InfiniteWord α) : InfiniteWord α := fun t =>
  if before : t < stem.length then stem[t] else tail (t - stem.length)

/-- Math Workspace anchor: h-099bcecd5848f035 (prepend_before). -/
theorem prepend_before (stem : List α) (tail : InfiniteWord α) {t : ℕ} (before : t < stem.length) :
    prepend stem tail t = stem[t] := by
  simp [prepend, before]

/-- Math Workspace anchor: h-099bcecd5848f035 (prepend_after). -/
theorem prepend_after (stem : List α) (tail : InfiniteWord α) (offset : ℕ) :
    prepend stem tail (stem.length + offset) = tail offset := by
  simp [prepend, Nat.not_lt_of_ge (Nat.le_add_right _ _)]

/-- Math Workspace anchor: h-099bcecd5848f035 (repeatWord). -/
def repeatWord (period : List α) (positive : 0 < period.length) : InfiniteWord α := fun t =>
  period[t % period.length]'(Nat.mod_lt t positive)

/-- Math Workspace anchor: h-099bcecd5848f035 (ultimatelyPeriodic). -/
def ultimatelyPeriodic (stem period : List α) (positive : 0 < period.length) : InfiniteWord α :=
  prepend stem (repeatWord period positive)

end MathLibrary.MathematicalComputerScience.Buchi
