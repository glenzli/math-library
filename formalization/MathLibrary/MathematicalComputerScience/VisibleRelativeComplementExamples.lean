import MathLibrary.MathematicalComputerScience.VisibleDeterministicOperations
import MathLibrary.MathematicalComputerScience.ParityProducts

/-! The parity and call flags, and the one-state machine for all well-matched words. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.VisiblyPushdown

variable {C R I Q : Type*}

/-- Math Workspace anchor: h-01989e1d19e596dd (uniformStackControl). -/
def uniformStackControl (initial : Q) (advance : Q → Letter C R I → Q)
    (final : Q → Bool) : DVPA C R I Q Unit where
  onCall q c := (advance q (.call c), ())
  onReturn q r _ := advance q (.ret r)
  onInternal q a := advance q (.internal a)
  initial := initial
  accepting := final

/-- Math Workspace anchor: h-01989e1d19e596dd (uniform_step_state). -/
theorem uniform_step_state (initial : Q) (advance : Q → Letter C R I → Q) (final : Q → Bool)
    {before after : Config Q Unit} {letter : Letter C R I}
    (reads : (uniformStackControl initial advance final).step before letter = some after) :
    after.state = advance before.state letter := by
  rcases before with ⟨state, stack⟩
  cases letter with
  | call c => exact (congrArg Config.state (Option.some.inj reads)).symm
  | ret r =>
    cases stack with
    | nil => simp [DVPA.step] at reads
    | cons mark rest => exact (congrArg Config.state (Option.some.inj reads)).symm
  | internal a => exact (congrArg Config.state (Option.some.inj reads)).symm

/-- Math Workspace anchor: h-01989e1d19e596dd (uniform_run_state). -/
theorem uniform_run_state (initial : Q) (advance : Q → Letter C R I → Q) (final : Q → Bool)
    {before after : Config Q Unit} {word : List (Letter C R I)}
    (reads : (uniformStackControl initial advance final).run before word = some after) :
    after.state = word.foldl advance before.state := by
  induction word generalizing before with
  | nil =>
    exact (congrArg Config.state (Option.some.inj reads)).symm
  | cons letter rest ih =>
    change ((uniformStackControl initial advance final).step before letter).bind
      (fun next => (uniformStackControl initial advance final).run next rest) = some after at reads
    obtain ⟨next, first, tail⟩ := Option.bind_eq_some_iff.mp reads
    rw [List.foldl_cons, ← uniform_step_state initial advance final first]
    exact ih tail

/-- Math Workspace anchor: h-01989e1d19e596dd (uniform_stack_accepts). -/
theorem uniform_stack_accepts (initial : Q) (advance : Q → Letter C R I → Q) (final : Q → Bool)
    (word : List (Letter C R I)) :
    (uniformStackControl initial advance final).accepts word ↔
      WellMatched word ∧ final (word.foldl advance initial) = true := by
  let machine := uniformStackControl initial advance final
  constructor
  · intro accepted
    have matched := machine.accepted_is_well_matched accepted
    obtain ⟨q, run, accepts⟩ := accepted
    have state : q = word.foldl advance initial := uniform_run_state initial advance final run
    exact ⟨matched, state ▸ accepts⟩
  · rintro ⟨matched, accepts⟩
    obtain ⟨q, run⟩ := machine.run_well_matched matched
    have state : q = word.foldl advance initial := uniform_run_state initial advance final run
    exact ⟨q, run, state.symm ▸ accepts⟩

/-- Math Workspace anchor: h-01989e1d19e596dd (isInternal). -/
def isInternal : Letter C R I → Bool
  | .internal _ => true
  | _ => false

abbrev ExampleLetter := Letter Unit Unit Unit

/-- Math Workspace anchor: h-01989e1d19e596dd (evenInternalMachine). -/
def evenInternalMachine : DVPA Unit Unit Unit (Fin 2) Unit :=
  uniformStackControl 0 (count_dfa 2 isInternal 0).step (fun q => decide (q = 0))

/-- Math Workspace anchor: h-01989e1d19e596dd (seenCallMachine). -/
def seenCallMachine : DVPA Unit Unit Unit Bool Unit :=
  uniformStackControl false (fun seen letter => seen || isCall letter) id

/-- Math Workspace anchor: h-01989e1d19e596dd (even_internal_accepts_iff). -/
theorem even_internal_accepts_iff (word : List ExampleLetter) :
    evenInternalMachine.accepts word ↔ WellMatched word ∧ word.countP isInternal % 2 = 0 := by
  rw [evenInternalMachine, uniform_stack_accepts]
  let control := count_dfa 2 (isInternal : ExampleLetter → Bool) 0
  change (WellMatched word ∧ decide (control.eval word = 0) = true) ↔ _
  simp only [decide_eq_true_eq]
  have count : (control.eval word).val = word.countP isInternal % 2 :=
    count_dfa_eval_val 2 isInternal 0 word
  constructor
  · rintro ⟨matched, even⟩
    exact ⟨matched, count.symm.trans (congrArg Fin.val even)⟩
  · rintro ⟨matched, even⟩
    exact ⟨matched, Fin.ext (count.trans even)⟩

private theorem fold_seen_call (word : List ExampleLetter) (seen : Bool) :
    word.foldl (fun found letter => found || isCall letter) seen = (seen || word.any isCall) := by
  induction word generalizing seen with
  | nil => simp
  | cons letter rest ih => simp only [List.foldl_cons, ih, List.any_cons, Bool.or_assoc]

/-- Math Workspace anchor: h-01989e1d19e596dd (seen_call_accepts_iff). -/
theorem seen_call_accepts_iff (word : List ExampleLetter) :
    seenCallMachine.accepts word ↔ WellMatched word ∧ word.any isCall = true := by
  rw [seenCallMachine, uniform_stack_accepts, fold_seen_call]
  rfl

/-- Math Workspace anchor: h-01989e1d19e596dd (parityAndCallMachine). -/
def parityAndCallMachine : DVPA Unit Unit Unit (Fin 2 × Bool) (Unit × Unit) :=
  evenInternalMachine.productWith seenCallMachine (· && ·)

/-- Math Workspace anchor: h-aa74de0028197fd8 (parity_and_call_accepts_iff). -/
theorem parity_and_call_accepts_iff (word : List ExampleLetter) :
    parityAndCallMachine.accepts word ↔
      WellMatched word ∧ word.countP isInternal % 2 = 0 ∧ word.any isCall = true := by
  rw [parityAndCallMachine, DVPA.product_accepts_and, even_internal_accepts_iff, seen_call_accepts_iff]
  exact ⟨fun ⟨⟨matched, even⟩, _, seen⟩ => ⟨matched, even, seen⟩,
    fun ⟨matched, even, seen⟩ => ⟨⟨matched, even⟩, matched, seen⟩⟩

/-- Math Workspace anchor: h-aa74de0028197fd8 (parity_and_call_examples). -/
theorem parity_and_call_examples :
    (¬ parityAndCallMachine.accepts []) ∧
    parityAndCallMachine.accepts [.call (), .ret ()] ∧
    (¬ parityAndCallMachine.accepts [.call (), .internal (), .ret ()]) ∧
    parityAndCallMachine.accepts [.call (), .internal (), .ret (), .internal ()] := by
  simp only [parity_and_call_accepts_iff, well_matched_iff_height]
  decide

/-- Math Workspace anchor: h-7331a15d81423714 (allWellMatchedMachine). -/
def allWellMatchedMachine : DVPA C R I Unit Unit :=
  uniformStackControl () (fun _ _ => ()) (fun _ => true)

/-- Math Workspace anchor: h-7331a15d81423714 (all_well_matched_accepts_iff). -/
theorem all_well_matched_accepts_iff (word : List (Letter C R I)) :
    allWellMatchedMachine.accepts word ↔ WellMatched word := by
  simp [allWellMatchedMachine, uniform_stack_accepts]

/-- Math Workspace anchor: h-426e07e9f3fe07c1 (flip_all_well_matched_rejects). -/
theorem flip_all_well_matched_rejects (word : List (Letter C R I)) :
    ¬ (allWellMatchedMachine (C := C) (R := R) (I := I)).complementInW.accepts word := by
  rw [DVPA.complement_accepts_iff, all_well_matched_accepts_iff]
  exact fun ⟨matched, unmatched⟩ => unmatched matched

/-- Math Workspace anchor: h-426e07e9f3fe07c1 (relative_and_absolute_complement_examples). -/
theorem relative_and_absolute_complement_examples :
    (¬ (allWellMatchedMachine (C := Unit) (R := Unit) (I := Unit)).accepts [.call ()]) ∧
    (¬ (allWellMatchedMachine (C := Unit) (R := Unit) (I := Unit)).complementInW.accepts [.call ()]) ∧
    (allWellMatchedMachine (C := Unit) (R := Unit) (I := Unit)).accepts [.call (), .ret ()] ∧
    (¬ (allWellMatchedMachine (C := Unit) (R := Unit) (I := Unit)).complementInW.accepts [.call (), .ret ()]) := by
  refine ⟨?_, flip_all_well_matched_rejects _, ?_, flip_all_well_matched_rejects _⟩
  · rw [all_well_matched_accepts_iff, well_matched_iff_height]
    decide
  · rw [all_well_matched_accepts_iff, well_matched_iff_height]
    decide

end MathLibrary.MathematicalComputerScience.VisiblyPushdown
