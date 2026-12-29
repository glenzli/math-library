import MathLibrary.MathematicalComputerScience.BuchiRecurringLetter

/-! The actual words and unique runs in the first Büchi exercise. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.Buchi

/-- Math Workspace anchor: h-099bcecd5848f035 (sixBsThenAlternating). -/
def sixBsThenAlternating : InfiniteWord Bool :=
  ultimatelyPeriodic (List.replicate 6 false) [true, false] (by decide)

/-- Math Workspace anchor: h-099bcecd5848f035 (twoAsThenBs). -/
def twoAsThenBs : InfiniteWord Bool :=
  ultimatelyPeriodic (List.replicate 2 true) [false] (by decide)

/-- Math Workspace anchor: h-36f6ae82c9626de5 (six_bs_initial_states). -/
theorem six_bs_initial_states (t : ℕ) (duringPrefix : t ≤ 6) :
    letterRun sixBsThenAlternating t = false := by
  cases t with
  | zero => rfl
  | succ n =>
    have before : n < (List.replicate 6 false).length := by
      simp only [List.length_replicate]
      omega
    change sixBsThenAlternating n = false
    unfold sixBsThenAlternating ultimatelyPeriodic
    rw [prepend_before _ _ before]
    exact List.getElem_replicate before

/-- Math Workspace anchor: h-36f6ae82c9626de5 (alternating_tail_letters). -/
theorem alternating_tail_letters (k : ℕ) :
    sixBsThenAlternating (6 + 2 * k) = true ∧ sixBsThenAlternating (6 + (2 * k + 1)) = false := by
  unfold sixBsThenAlternating ultimatelyPeriodic
  change
    prepend (List.replicate 6 false) _ ((List.replicate 6 false).length + 2 * k) = true ∧
    prepend (List.replicate 6 false) _ ((List.replicate 6 false).length + (2 * k + 1)) = false
  rw [prepend_after, prepend_after]
  simp [repeatWord]

/-- Math Workspace anchor: h-36f6ae82c9626de5 (alternating_tail_states). -/
theorem alternating_tail_states (k : ℕ) :
    letterRun sixBsThenAlternating (6 + 2 * k + 1) = true ∧
      letterRun sixBsThenAlternating (6 + (2 * k + 1) + 1) = false :=
  alternating_tail_letters k

/-- Math Workspace anchor: h-36f6ae82c9626de5 (six_bs_then_alternating_accepted). -/
theorem six_bs_then_alternating_accepted :
    Accepts recurringAMachine sixBsThenAlternating := by
  rw [recurring_a_accepts_iff]
  intro N
  exact ⟨6 + 2 * N, by omega, (alternating_tail_letters N).1⟩

/-- Math Workspace anchor: h-36f6ae82c9626de5 (two_as_then_bs_letters). -/
theorem two_as_then_bs_letters (n : ℕ) : twoAsThenBs n = true ↔ n < 2 := by
  by_cases before : n < 2
  · have inside : n < (List.replicate 2 true).length := by simpa using before
    unfold twoAsThenBs ultimatelyPeriodic
    rw [prepend_before _ _ inside, List.getElem_replicate inside]
    exact iff_of_true rfl before
  · simp [twoAsThenBs, ultimatelyPeriodic, prepend, repeatWord, before]

/-- Math Workspace anchor: h-36f6ae82c9626de5 (two_as_then_bs_state_visits). -/
theorem two_as_then_bs_state_visits (t : ℕ) :
    letterRun twoAsThenBs t = true ↔ t = 1 ∨ t = 2 := by
  cases t with
  | zero => simp [letterRun]
  | succ n =>
    change twoAsThenBs n = true ↔ n + 1 = 1 ∨ n + 1 = 2
    rw [two_as_then_bs_letters]
    omega

/-- Math Workspace anchor: h-36f6ae82c9626de5 (two_as_then_bs_rejected). -/
theorem two_as_then_bs_rejected : ¬ Accepts recurringAMachine twoAsThenBs := by
  rw [recurring_a_accepts_iff]
  intro many
  obtain ⟨n, late, readA⟩ := many 2
  exact (Nat.not_lt_of_ge late) ((two_as_then_bs_letters n).mp readA)

end MathLibrary.MathematicalComputerScience.Buchi
