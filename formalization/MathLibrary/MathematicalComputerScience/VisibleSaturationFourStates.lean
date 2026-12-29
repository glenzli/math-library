import MathLibrary.MathematicalComputerScience.VisibleSaturationEmptiness

/-! The four-state example and the effect of a mismatched return mark. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.VisiblyPushdown

/-- Math Workspace anchor: h-437bd74d1add614e (fourStateMachine). -/
def fourStateMachine (returnMark : Bool) : VPA Unit Unit Unit (Fin 4) Bool where
  onCall state _ := if state = 0 then {(1, false)} else ∅
  onInternal state _ := if state = 1 then {2} else ∅
  onReturn state _ marked := if state = 2 ∧ marked = returnMark then {3} else ∅
  initial := {0}
  final := {3}

/-- Math Workspace anchor: h-437bd74d1add614e (fourStateSearch). -/
def fourStateSearch : SaturationSearch Unit Unit Unit (Fin 4) Bool where
  calls := ⟨[()], by rintro ⟨⟩; simp⟩
  returns := ⟨[()], by rintro ⟨⟩; simp⟩
  internals := ⟨[()], by rintro ⟨⟩; simp⟩
  states := ⟨List.finRange 4, List.mem_finRange⟩
  marks := ⟨[false, true], by intro marked; cases marked <;> simp⟩

/-- Math Workspace anchor: h-41c86187e2fae346 (four_state_zero_pairs). -/
theorem four_state_zero_pairs (returnMark : Bool) :
    (fourStateMachine returnMark).roundPairs fourStateSearch 0 =
      ({(0, 0), (1, 1), (2, 2), (3, 3), (1, 2)} : Summary (Fin 4)) := by
  cases returnMark <;> decide

/-- Math Workspace anchor: h-41c86187e2fae346 (four_state_zero_identity_witness). -/
theorem four_state_zero_identity_witness (p : Fin 4) :
    ((fourStateMachine false).saturationRound fourStateSearch 0 p p).map SaturationRecipe.word =
      some [] := by
  simp [VPA.saturationRound, VPA.seedWitnesses, SaturationSearch.seedRules, SaturationRule.construct,
    SaturationRecipe.word]

/-- Math Workspace anchor: h-41c86187e2fae346 (four_state_zero_internal_witness). -/
theorem four_state_zero_internal_witness :
    ((fourStateMachine false).saturationRound fourStateSearch 0 1 2).map SaturationRecipe.word =
      some [.internal ()] := by
  decide

/-- Math Workspace anchor: h-41c86187e2fae346 (four_state_first_new_pair). -/
theorem four_state_first_new_pair :
    (fourStateMachine false).roundPairs fourStateSearch 1 \ (fourStateMachine false).roundPairs fourStateSearch 0 =
      ({(0, 3)} : Summary (Fin 4)) := by
  decide

/-- Math Workspace anchor: h-41c86187e2fae346 (four_state_first_recipe_word). -/
theorem four_state_first_recipe_word :
    ((fourStateMachine false).saturationRound fourStateSearch 1 0 3).map SaturationRecipe.word =
      some [.call (), .internal (), .ret ()] := by
  decide

/-- Math Workspace anchor: h-41c86187e2fae346 (four_state_returned_witness). -/
theorem four_state_returned_witness :
    (fourStateMachine false).acceptanceWitness fourStateSearch = some [.call (), .internal (), .ret ()] := by
  decide

/-- Math Workspace anchor: h-41c86187e2fae346 (four_state_accepts_car). -/
theorem four_state_accepts_car :
    (fourStateMachine false).accepts [.call (), .internal (), .ret ()] :=
  ((fourStateMachine false).acceptance_witness_sound fourStateSearch four_state_returned_witness).1

/-- Math Workspace anchor: h-41c86187e2fae346 (mismatched_four_state_fixed). -/
theorem mismatched_four_state_fixed :
    (fourStateMachine true).roundPairs fourStateSearch 1 = (fourStateMachine true).roundPairs fourStateSearch 0 := by
  decide

/-- Math Workspace anchor: h-41c86187e2fae346 (mismatched_four_state_round_pairs). -/
theorem mismatched_four_state_round_pairs (n : ℕ) :
    (fourStateMachine true).roundPairs fourStateSearch n = (fourStateMachine true).roundPairs fourStateSearch 0 := by
  have first := (fourStateMachine true).table_fixed_of_pairs_fixed fourStateSearch mismatched_four_state_fixed.symm
  have neverChanges (j : ℕ) :
      (fourStateMachine true).saturationRound fourStateSearch j =
        (fourStateMachine true).saturationRound fourStateSearch 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change (fourStateMachine true).growWitnesses fourStateSearch
        ((fourStateMachine true).saturationRound fourStateSearch j) = _
      rw [ih]
      exact first
  simp only [VPA.roundPairs, neverChanges n]

/-- Math Workspace anchor: h-41c86187e2fae346 (mismatched_four_state_unreachable). -/
theorem mismatched_four_state_unreachable (n : ℕ) :
    ((0, 3) : Fin 4 × Fin 4) ∉ (fourStateMachine true).roundPairs fourStateSearch n := by
  rw [mismatched_four_state_round_pairs]
  decide

/-- Math Workspace anchor: h-41c86187e2fae346 (mismatched_four_state_no_word). -/
theorem mismatched_four_state_no_word :
    ∀ word : List (Letter Unit Unit Unit), ¬ (fourStateMachine true).accepts word := by
  intro word accepted
  obtain ⟨p, initial, q, final, member⟩ :=
    ((fourStateMachine true).language_nonempty_iff_saturated fourStateSearch).mp ⟨word, accepted⟩
  have first : p = 0 := Finset.mem_singleton.mp initial
  have last : q = 3 := Finset.mem_singleton.mp final
  subst p
  subst q
  exact mismatched_four_state_unreachable _ member

end MathLibrary.MathematicalComputerScience.VisiblyPushdown
