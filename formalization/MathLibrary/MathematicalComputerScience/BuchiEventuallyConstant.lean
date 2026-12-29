import MathLibrary.MathematicalComputerScience.BuchiInfiniteRuns

/-! Nondeterministically choose where to start checking an all-a tail. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.Buchi

/-- Math Workspace anchor: h-e705776a00b51ee3 (eventuallyOnlyAMachine). -/
def eventuallyOnlyAMachine : NFA Bool Bool where
  start := {false}
  accept := {true}
  step state letter :=
    if state then
      if letter then {true} else ∅
    else
      if letter then {false, true} else {false}

/-- Math Workspace anchor: h-e705776a00b51ee3 (enterAt). -/
def enterAt (cut : ℕ) (t : ℕ) : Bool := decide (cut < t)

/-- Math Workspace anchor: h-4e8f5785971fb7a1 (enter_at_run). -/
theorem enter_at_run {word : InfiniteWord Bool} {cut : ℕ}
    (tail : ∀ n ≥ cut, word n = true) : IsRun eventuallyOnlyAMachine word (enterAt cut) := by
  refine ⟨?_, ?_⟩
  · simp [eventuallyOnlyAMachine, enterAt]
  · intro n
    by_cases entered : cut < n
    · have still : cut < n + 1 := by omega
      simp [eventuallyOnlyAMachine, enterAt, entered, still, tail n (Nat.le_of_lt entered)]
    · by_cases enters : cut < n + 1
      · have atCut : n = cut := by omega
        simp [eventuallyOnlyAMachine, enterAt, entered, enters, tail n (Nat.le_of_eq atCut.symm)]
      · cases word n <;> simp [eventuallyOnlyAMachine, enterAt, entered, enters]

private theorem step_from_accepting {word : InfiniteWord Bool} {states : ℕ → Bool}
    (run : IsRun eventuallyOnlyAMachine word states) (t : ℕ) (atF : states t = true) :
    word t = true ∧ states (t + 1) = true := by
  have moves := run.2 t
  cases input : word t <;> simp [eventuallyOnlyAMachine, atF, input] at moves ⊢
  exact moves

/-- Math Workspace anchor: h-4e8f5785971fb7a1 (accepting_state_forces_tail). -/
theorem accepting_state_forces_tail {word : InfiniteWord Bool} {states : ℕ → Bool} {t : ℕ}
    (run : IsRun eventuallyOnlyAMachine word states) (reached : states t = true) :
    ∀ n ≥ t, states n = true ∧ word n = true := by
  have stays (n : ℕ) (after : t ≤ n) : states n = true := by
    induction after with
    | refl => exact reached
    | step _ ih => exact (step_from_accepting run _ ih).2
  intro n after
  exact ⟨stays n after, (step_from_accepting run n (stays n after)).1⟩

/-- Math Workspace anchor: h-4e8f5785971fb7a1 (accepts_iff_eventually_only_a). -/
theorem accepts_iff_eventually_only_a (word : InfiniteWord Bool) :
    Accepts eventuallyOnlyAMachine word ↔ ∃ cut, ∀ n ≥ cut, word n = true := by
  rw [accepts_iff_unbounded_visits]
  constructor
  · rintro ⟨states, starts, moves, visits⟩
    obtain ⟨t, _, reached⟩ := visits 0
    exact ⟨t, fun n late => (accepting_state_forces_tail ⟨starts, moves⟩ reached n late).2⟩
  · rintro ⟨cut, tail⟩
    obtain ⟨starts, moves⟩ := enter_at_run tail
    refine ⟨enterAt cut, starts, moves, ?_⟩
    intro N
    refine ⟨cut + N + 1, by omega, ?_⟩
    simp [eventuallyOnlyAMachine, enterAt, show cut < cut + N + 1 by omega]

/-- Math Workspace anchor: h-4e8f5785971fb7a1 (forever_waiting_is_rejecting). -/
theorem forever_waiting_is_rejecting (word : InfiniteWord Bool) :
    IsRun eventuallyOnlyAMachine word (fun _ => false) ∧
      ¬ (∀ N : ℕ, ∃ t ≥ N, (false : Bool) ∈ eventuallyOnlyAMachine.accept) := by
  constructor
  · refine ⟨by simp [eventuallyOnlyAMachine], fun t => ?_⟩
    cases word t <;> simp [eventuallyOnlyAMachine]
  · intro often
    obtain ⟨_, _, member⟩ := often 0
    simp [eventuallyOnlyAMachine] at member

end MathLibrary.MathematicalComputerScience.Buchi
