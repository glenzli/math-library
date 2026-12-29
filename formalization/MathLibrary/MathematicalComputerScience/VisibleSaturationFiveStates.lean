import MathLibrary.MathematicalComputerScience.VisibleSaturationEmptiness

/-! Two witnesses reach the same pair in the same round, with different word lengths. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.VisiblyPushdown

/-- Math Workspace anchor: h-c5ada39988d0de6d (fiveStateMachine). -/
def fiveStateMachine : VPA Unit Unit Bool (Fin 5) Unit where
  onCall p _ := if p = 0 then {(2, ())} else ∅
  onReturn p _ _ := if p = 3 then {4} else ∅
  onInternal p b :=
    if b then
      if p = 1 then {4} else ∅
    else
      if p = 0 then {1} else if p = 2 then {3} else ∅
  initial := {0}
  final := {4}

/-- Math Workspace anchor: h-c5ada39988d0de6d (fiveStateSearch). -/
def fiveStateSearch (wrapFirst : Bool) : SaturationSearch Unit Unit Bool (Fin 5) Unit where
  calls := ⟨[()], by rintro ⟨⟩; simp⟩
  returns := ⟨[()], by rintro ⟨⟩; simp⟩
  internals := ⟨[false, true], by intro a; cases a <;> simp⟩
  states := ⟨List.finRange 5, List.mem_finRange⟩
  marks := ⟨[()], by rintro ⟨⟩; simp⟩
  wrapFirst := wrapFirst

/-- Math Workspace anchor: h-aa0ad284e2e5d92a (five_state_zero_internal_pairs). -/
theorem five_state_zero_internal_pairs :
    ((0, 1) : Fin 5 × Fin 5) ∈ fiveStateMachine.roundPairs (fiveStateSearch false) 0 ∧
    ((1, 4) : Fin 5 × Fin 5) ∈ fiveStateMachine.roundPairs (fiveStateSearch false) 0 ∧
    ((2, 3) : Fin 5 × Fin 5) ∈ fiveStateMachine.roundPairs (fiveStateSearch false) 0 ∧
    ((0, 4) : Fin 5 × Fin 5) ∉ fiveStateMachine.roundPairs (fiveStateSearch false) 0 ∧
    ((0, 4) : Fin 5 × Fin 5) ∉ fiveStateMachine.roundPairs (fiveStateSearch true) 0 := by
  decide

/-- Math Workspace anchor: h-aa0ad284e2e5d92a (five_state_concat_first). -/
theorem five_state_concat_first :
    fiveStateMachine.saturationRound (fiveStateSearch false) 1 0 4 =
      some (.concat 1 (.internal false) (.internal true)) := by
  rfl

/-- Math Workspace anchor: h-aa0ad284e2e5d92a (five_state_wrap_first). -/
theorem five_state_wrap_first :
    fiveStateMachine.saturationRound (fiveStateSearch true) 1 0 4 =
      some (.wrap () () 2 3 () (.internal false)) := by
  rfl

/-- Math Workspace anchor: h-aa0ad284e2e5d92a (five_state_same_first_round). -/
theorem five_state_same_first_round :
    fiveStateMachine.roundPairs (fiveStateSearch false) 1 =
      fiveStateMachine.roundPairs (fiveStateSearch true) 1 := by
  decide

/-- Math Workspace anchor: h-aa0ad284e2e5d92a (five_state_returned_words). -/
theorem five_state_returned_words :
    fiveStateMachine.acceptanceWitness (fiveStateSearch false) = some [.internal false, .internal true] ∧
    fiveStateMachine.acceptanceWitness (fiveStateSearch true) = some [.call (), .internal false, .ret ()] := by
  decide

/-- Math Workspace anchor: h-aa0ad284e2e5d92a (five_state_shorter_rejected). -/
theorem five_state_shorter_rejected {word : List (Letter Unit Unit Bool)} (short : word.length < 2) :
    ¬ fiveStateMachine.accepts word := by
  intro accepted
  obtain ⟨p, initial, q, final, reads⟩ := (fiveStateMachine.accepts_iff_empty_stack_run word).mp accepted
  have hp : p = 0 := Finset.mem_singleton.mp initial
  have hq : q = 4 := Finset.mem_singleton.mp final
  subst p
  subst q
  cases word with
  | nil =>
    exact (by decide : (0 : Fin 5) ≠ 4) ((fiveStateMachine.word_summary_nil 0 4).mp reads)
  | cons letter tail =>
    have noTail : tail.length = 0 := by
      simp only [List.length_cons] at short
      omega
    have tailEmpty : tail = [] := List.length_eq_zero_iff.mp noTail
    subst tail
    cases letter with
    | call c =>
      cases c
      exact (by decide : readHeight 0 ([.call ()] : List (Letter Unit Unit Bool)) ≠ some 0)
        (well_matched_iff_height.mp accepted.1)
    | ret r =>
      cases r
      exact (by decide : readHeight 0 ([.ret ()] : List (Letter Unit Unit Bool)) ≠ some 0)
        (well_matched_iff_height.mp accepted.1)
    | internal a =>
      have direct := (fiveStateMachine.word_summary_internal a 0 4).mp reads
      cases a <;> simp [fiveStateMachine] at direct

/-- Math Workspace anchor: h-aa0ad284e2e5d92a (five_state_shortest_word). -/
theorem five_state_shortest_word :
    fiveStateMachine.accepts [.internal false, .internal true] ∧
      ∀ word : List (Letter Unit Unit Bool), fiveStateMachine.accepts word → 2 ≤ word.length := by
  refine ⟨(fiveStateMachine.acceptance_witness_sound (fiveStateSearch false) five_state_returned_words.1).1, ?_⟩
  intro word accepted
  exact Nat.le_of_not_gt (fun short => five_state_shorter_rejected short accepted)

end MathLibrary.MathematicalComputerScience.VisiblyPushdown
