import MathLibrary.MathematicalComputerScience.VisibleRelativeComplementExamples

/-! The no-internal-letter and even-internal-letter languages. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.VisiblyPushdown

/-- Math Workspace anchor: h-61e2dd43ce8b84f5 (noInternalMachine). -/
def noInternalMachine : DVPA Unit Unit Unit Bool Unit :=
  uniformStackControl false (fun seen letter => seen || isInternal letter) (fun seen => !seen)

private theorem fold_seen_internal (word : List ExampleLetter) (seen : Bool) :
    word.foldl (fun found letter => found || isInternal letter) seen = (seen || word.any isInternal) := by
  induction word generalizing seen with
  | nil => simp
  | cons letter rest ih => simp only [List.foldl_cons, ih, List.any_cons, Bool.or_assoc]

/-- Math Workspace anchor: h-61e2dd43ce8b84f5 (no_internal_accepts_iff). -/
theorem no_internal_accepts_iff (word : List ExampleLetter) :
    noInternalMachine.accepts word ↔ WellMatched word ∧ word.countP isInternal = 0 := by
  rw [noInternalMachine, uniform_stack_accepts, fold_seen_internal]
  simp

/-- Math Workspace anchor: h-979abf553976d592 (no_internal_in_even). -/
theorem no_internal_in_even (word : List ExampleLetter) (accepted : noInternalMachine.accepts word) :
    evenInternalMachine.accepts word := by
  obtain ⟨matched, zero⟩ := (no_internal_accepts_iff word).mp accepted
  exact (even_internal_accepts_iff word).mpr ⟨matched, by simp [zero]⟩

/-- Math Workspace anchor: h-979abf553976d592 (two_internals_in_reverse_difference). -/
theorem two_internals_in_reverse_difference :
    evenInternalMachine.accepts [.internal (), .internal ()] ∧
      ¬ noInternalMachine.accepts [.internal (), .internal ()] := by
  simp only [even_internal_accepts_iff, no_internal_accepts_iff, well_matched_iff_height]
  decide

/-- Math Workspace anchor: h-979abf553976d592 (nonzero_even_count_min_length). -/
theorem nonzero_even_count_min_length {α : Type*} (selected : α → Bool) (word : List α)
    (nonzero : word.countP selected ≠ 0) (even : word.countP selected % 2 = 0) : 2 ≤ word.length := by
  have countBound := List.countP_le_length (p := selected) (l := word)
  by_contra tooShort
  have belowTwo : word.countP selected < 2 := by omega
  exact nonzero ((Nat.mod_eq_of_lt belowTwo).symm.trans even)

/-- Math Workspace anchor: h-979abf553976d592 (reverse_difference_min_length). -/
theorem reverse_difference_min_length (word : List ExampleLetter) (even : evenInternalMachine.accepts word)
    (outside : ¬ noInternalMachine.accepts word) : 2 ≤ word.length := by
  obtain ⟨matched, parity⟩ := (even_internal_accepts_iff word).mp even
  have positive : word.countP isInternal ≠ 0 :=
    fun zero => outside ((no_internal_accepts_iff word).mpr ⟨matched, zero⟩)
  exact nonzero_even_count_min_length isInternal word positive parity

end MathLibrary.MathematicalComputerScience.VisiblyPushdown
