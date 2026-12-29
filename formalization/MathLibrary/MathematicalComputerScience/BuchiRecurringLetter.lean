import MathLibrary.MathematicalComputerScience.BuchiInfiniteRuns

/-! The two-state Büchi machine for infinitely many occurrences of one letter. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.Buchi

/-- Math Workspace anchor: h-9d5bdc905a7e90f4 (recurringAMachine). -/
def recurringAMachine : NFA Bool Bool where
  start := {false}
  accept := {true}
  step _ letter := {letter}

/-- Math Workspace anchor: h-9d5bdc905a7e90f4 (letterRun). -/
def letterRun (word : InfiniteWord Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => word n

/-- Math Workspace anchor: h-9d5bdc905a7e90f4 (letter_run_legal). -/
theorem letter_run_legal (word : InfiniteWord Bool) : IsRun recurringAMachine word (letterRun word) :=
  ⟨rfl, fun _ => rfl⟩

/-- Math Workspace anchor: h-9d5bdc905a7e90f4 (letter_run_unique). -/
theorem letter_run_unique {word : InfiniteWord Bool} {states : ℕ → Bool}
    (run : IsRun recurringAMachine word states) : states = letterRun word := by
  funext n
  cases n with
  | zero => exact run.1
  | succ n => exact run.2 n

/-- Math Workspace anchor: h-9d5bdc905a7e90f4 (recurring_a_accepts_iff). -/
theorem recurring_a_accepts_iff (word : InfiniteWord Bool) :
    Accepts recurringAMachine word ↔ ∀ N, ∃ n ≥ N, word n = true := by
  rw [accepts_iff_unbounded_visits]
  constructor
  · rintro ⟨states, starts, moves, visits⟩ N
    obtain ⟨t, late, atF⟩ := visits (N + 1)
    cases t with
    | zero => omega
    | succ n =>
      have readA : states (n + 1) = word n := moves n
      exact ⟨n, by omega, readA.symm.trans atF⟩
  · intro many
    obtain ⟨starts, moves⟩ := letter_run_legal word
    refine ⟨letterRun word, starts, moves, ?_⟩
    intro N
    obtain ⟨n, late, readA⟩ := many N
    exact ⟨n + 1, by omega, readA⟩

/-- Math Workspace anchor: h-9d5bdc905a7e90f4 (constant_a_continuation_accepted). -/
theorem constant_a_continuation_accepted (stem : List Bool) :
    Accepts recurringAMachine (prepend stem (fun _ => true)) := by
  rw [recurring_a_accepts_iff]
  intro N
  exact ⟨stem.length + N, by omega, prepend_after stem (fun _ => true) N⟩

/-- Math Workspace anchor: h-9d5bdc905a7e90f4 (recurring_a_rejects_iff_eventually_b). -/
theorem recurring_a_rejects_iff_eventually_b (word : InfiniteWord Bool) :
    (¬ Accepts recurringAMachine word) ↔ ∃ N, ∀ n ≥ N, word n = false := by
  simp only [recurring_a_accepts_iff, Classical.not_forall, not_exists, not_and, Bool.not_eq_true]

/-- Math Workspace anchor: h-9d5bdc905a7e90f4 (constant_b_continuation_rejected). -/
theorem constant_b_continuation_rejected (stem : List Bool) :
    ¬ Accepts recurringAMachine (prepend stem (fun _ => false)) := by
  rw [recurring_a_rejects_iff_eventually_b]
  refine ⟨stem.length, fun n late => ?_⟩
  have offset : stem.length + (n - stem.length) = n := by omega
  rw [← offset, prepend_after]

/-- Math Workspace anchor: h-9d5bdc905a7e90f4 (arbitrary_b_block). -/
theorem arbitrary_b_block (length : ℕ) :
    ∃ word : InfiniteWord Bool, (∀ t < length, word t = false) ∧ Accepts recurringAMachine word := by
  refine ⟨prepend (List.replicate length false) (fun _ => true), ?_,
    constant_a_continuation_accepted (List.replicate length false)⟩
  intro t before
  have inside : t < (List.replicate length false).length := by simpa using before
  rw [prepend_before _ _ inside]
  simp

/-- Math Workspace anchor: h-9d5bdc905a7e90f4 (common_finite_observation). -/
theorem common_finite_observation (stem : List Bool) :
    ∃ accepted rejected : InfiniteWord Bool,
      (∀ t : Fin stem.length, accepted t.val = stem[t] ∧ rejected t.val = stem[t]) ∧
      Accepts recurringAMachine accepted ∧ ¬ Accepts recurringAMachine rejected ∧
      ∀ t ≥ stem.length, rejected t = false := by
  refine ⟨prepend stem (fun _ => true), prepend stem (fun _ => false), ?_,
    constant_a_continuation_accepted stem, constant_b_continuation_rejected stem, ?_⟩
  · intro t
    exact ⟨prepend_before stem _ t.isLt, prepend_before stem _ t.isLt⟩
  · intro t late
    have offset : stem.length + (t - stem.length) = t := by omega
    rw [← offset, prepend_after]

end MathLibrary.MathematicalComputerScience.Buchi
