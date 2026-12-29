import MathLibrary.MathematicalComputerScience.DeterministicVisibleRuns

/-! Synchronous products and relative complement for deterministic visible runs. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.VisiblyPushdown
namespace DVPA

variable {C R I Q G Q' G' : Type*}

/-- Math Workspace anchor: h-dab93dfd333dbab3 (run_exists_at_height). -/
theorem run_exists_at_height (machine : DVPA C R I Q G) (before : Config Q G)
    (word : List (Letter C R I)) {height : ℕ}
    (reads : readHeight before.stack.length word = some height) :
    ∃ after, machine.run before word = some after ∧ after.stack.length = height := by
  have ends := (machine.run_height before word).trans reads
  cases run : machine.run before word with
  | none => simp [run] at ends
  | some after =>
    rw [run, Option.map_some] at ends
    exact ⟨after, rfl, Option.some.inj ends⟩

/-- Math Workspace anchor: h-dab93dfd333dbab3 (run_well_matched). -/
theorem run_well_matched (machine : DVPA C R I Q G) {word : List (Letter C R I)}
    (matched : WellMatched word) :
    ∃ q, machine.run ⟨machine.initial, []⟩ word = some ⟨q, []⟩ := by
  obtain ⟨⟨state, stack⟩, reads, height⟩ :=
    machine.run_exists_at_height ⟨machine.initial, []⟩ word (well_matched_iff_height.mp matched)
  cases stack with
  | nil => exact ⟨state, reads⟩
  | cons mark rest => simp at height

/-- Math Workspace anchor: h-dab93dfd333dbab3 (run_on_matched_prefix). -/
theorem run_on_matched_prefix (machine : DVPA C R I Q G) (prefixWord suffix : List (Letter C R I))
    (matched : WellMatched (prefixWord ++ suffix)) :
    ∃ after, machine.run ⟨machine.initial, []⟩ prefixWord = some after := by
  have full := well_matched_iff_height.mp matched
  rw [read_height_append] at full
  cases reads : readHeight 0 prefixWord with
  | none => simp [reads] at full
  | some height =>
    obtain ⟨after, run, _⟩ := machine.run_exists_at_height ⟨machine.initial, []⟩ prefixWord reads
    exact ⟨after, run⟩

/-- Math Workspace anchor: h-dab93dfd333dbab3 (productWith). -/
def productWith (left : DVPA C R I Q G) (right : DVPA C R I Q' G')
    (combine : Bool → Bool → Bool) : DVPA C R I (Q × Q') (G × G') where
  onCall q c :=
    let l := left.onCall q.1 c
    let r := right.onCall q.2 c
    ((l.1, r.1), (l.2, r.2))
  onReturn q r mark := (left.onReturn q.1 r mark.1, right.onReturn q.2 r mark.2)
  onInternal q a := (left.onInternal q.1 a, right.onInternal q.2 a)
  initial := (left.initial, right.initial)
  accepting q := combine (left.accepting q.1) (right.accepting q.2)

/-- Math Workspace anchor: h-dab93dfd333dbab3 (projectLeft). -/
def projectLeft (config : Config (Q × Q') (G × G')) : Config Q G :=
  ⟨config.state.1, config.stack.map Prod.fst⟩

/-- Math Workspace anchor: h-dab93dfd333dbab3 (projectRight). -/
def projectRight (config : Config (Q × Q') (G × G')) : Config Q' G' :=
  ⟨config.state.2, config.stack.map Prod.snd⟩

variable (left : DVPA C R I Q G) (right : DVPA C R I Q' G')
variable (combine : Bool → Bool → Bool)

/-- Math Workspace anchor: h-dab93dfd333dbab3 (product_step_left). -/
theorem product_step_left (before : Config (Q × Q') (G × G')) (letter : Letter C R I) :
    ((left.productWith right combine).step before letter).map projectLeft =
      left.step (projectLeft before) letter := by
  rcases before with ⟨state, stack⟩
  cases letter with
  | call c =>
    unfold step
    cases left.onCall state.1 c
    rfl
  | ret r => cases stack <;> rfl
  | internal a => rfl

/-- Math Workspace anchor: h-dab93dfd333dbab3 (product_step_right). -/
theorem product_step_right (before : Config (Q × Q') (G × G')) (letter : Letter C R I) :
    ((left.productWith right combine).step before letter).map projectRight =
      right.step (projectRight before) letter := by
  rcases before with ⟨state, stack⟩
  cases letter with
  | call c =>
    unfold step
    cases right.onCall state.2 c
    rfl
  | ret r => cases stack <;> rfl
  | internal a => rfl

/-- Math Workspace anchor: h-dab93dfd333dbab3 (product_run_left). -/
theorem product_run_left (before : Config (Q × Q') (G × G')) (word : List (Letter C R I)) :
    ((left.productWith right combine).run before word).map projectLeft =
      left.run (projectLeft before) word :=
  map_optional_run (left.productWith right combine).step left.step projectLeft
    (left.product_step_left right combine) before word

/-- Math Workspace anchor: h-dab93dfd333dbab3 (product_run_right). -/
theorem product_run_right (before : Config (Q × Q') (G × G')) (word : List (Letter C R I)) :
    ((left.productWith right combine).run before word).map projectRight =
      right.run (projectRight before) word :=
  map_optional_run (left.productWith right combine).step right.step projectRight
    (left.product_step_right right combine) before word

/-- Math Workspace anchor: h-dab93dfd333dbab3 (product_run_empty_iff). -/
theorem product_run_empty_iff (word : List (Letter C R I)) (q : Q) (q' : Q') :
    (left.productWith right combine).run ⟨(left.initial, right.initial), []⟩ word =
        some ⟨(q, q'), []⟩ ↔
      left.run ⟨left.initial, []⟩ word = some ⟨q, []⟩ ∧
        right.run ⟨right.initial, []⟩ word = some ⟨q', []⟩ := by
  have runsLeft := left.product_run_left right combine ⟨(left.initial, right.initial), []⟩ word
  have runsRight := left.product_run_right right combine ⟨(left.initial, right.initial), []⟩ word
  constructor
  · intro run
    rw [run] at runsLeft runsRight
    exact ⟨runsLeft.symm, runsRight.symm⟩
  · rintro ⟨readsLeft, readsRight⟩
    change _ = left.run ⟨left.initial, []⟩ word at runsLeft
    change _ = right.run ⟨right.initial, []⟩ word at runsRight
    rw [readsLeft] at runsLeft
    rw [readsRight] at runsRight
    cases run : (left.productWith right combine).run ⟨(left.initial, right.initial), []⟩ word with
    | none => simp [run] at runsLeft
    | some actual =>
      rw [run, Option.map_some] at runsLeft runsRight
      have leftEq := Option.some.inj runsLeft
      have rightEq := Option.some.inj runsRight
      rcases actual with ⟨⟨stateLeft, stateRight⟩, stack⟩
      have hl : stateLeft = q := congrArg Config.state leftEq
      have hr : stateRight = q' := congrArg Config.state rightEq
      have hs : stack.map Prod.fst = [] := congrArg Config.stack leftEq
      cases stack with
      | nil =>
        cases hl
        cases hr
        rfl
      | cons top rest => simp at hs

/-- Math Workspace anchor: h-dab93dfd333dbab3 (product_accepts_and). -/
theorem product_accepts_and (word : List (Letter C R I)) :
    (left.productWith right (· && ·)).accepts word ↔ left.accepts word ∧ right.accepts word := by
  constructor
  · rintro ⟨⟨q, q'⟩, run, final⟩
    obtain ⟨readsLeft, readsRight⟩ := (left.product_run_empty_iff right (· && ·) word q q').mp run
    obtain ⟨acceptLeft, acceptRight⟩ := Bool.and_eq_true_iff.mp final
    exact ⟨⟨q, readsLeft, acceptLeft⟩, ⟨q', readsRight, acceptRight⟩⟩
  · rintro ⟨⟨q, readsLeft, acceptLeft⟩, ⟨q', readsRight, acceptRight⟩⟩
    exact ⟨(q, q'), (left.product_run_empty_iff right (· && ·) word q q').mpr ⟨readsLeft, readsRight⟩,
      Bool.and_eq_true_iff.mpr ⟨acceptLeft, acceptRight⟩⟩

/-- Math Workspace anchor: h-dab93dfd333dbab3 (product_accepts_or). -/
theorem product_accepts_or (word : List (Letter C R I)) :
    (left.productWith right (· || ·)).accepts word ↔ left.accepts word ∨ right.accepts word := by
  constructor
  · rintro ⟨⟨q, q'⟩, run, final⟩
    obtain ⟨readsLeft, readsRight⟩ := (left.product_run_empty_iff right (· || ·) word q q').mp run
    rcases Bool.or_eq_true_iff.mp final with acceptLeft | acceptRight
    · exact Or.inl ⟨q, readsLeft, acceptLeft⟩
    · exact Or.inr ⟨q', readsRight, acceptRight⟩
  · rintro (acceptLeft | acceptRight)
    · obtain ⟨q', readsRight⟩ := right.run_well_matched (left.accepted_is_well_matched acceptLeft)
      obtain ⟨q, readsLeft, final⟩ := acceptLeft
      exact ⟨(q, q'), (left.product_run_empty_iff right (· || ·) word q q').mpr ⟨readsLeft, readsRight⟩,
        Bool.or_eq_true_iff.mpr (Or.inl final)⟩
    · obtain ⟨q, readsLeft⟩ := left.run_well_matched (right.accepted_is_well_matched acceptRight)
      obtain ⟨q', readsRight, final⟩ := acceptRight
      exact ⟨(q, q'), (left.product_run_empty_iff right (· || ·) word q q').mpr ⟨readsLeft, readsRight⟩,
        Bool.or_eq_true_iff.mpr (Or.inr final)⟩

/-- Math Workspace anchor: h-dab93dfd333dbab3 (complementInW). -/
def complementInW (machine : DVPA C R I Q G) : DVPA C R I Q G :=
  { machine with accepting := fun q => !(machine.accepting q) }

/-- Math Workspace anchor: h-dab93dfd333dbab3 (complement_accepts_iff). -/
theorem complement_accepts_iff (machine : DVPA C R I Q G) (word : List (Letter C R I)) :
    machine.complementInW.accepts word ↔ WellMatched word ∧ ¬ machine.accepts word := by
  constructor
  · intro acceptsFlipped
    refine ⟨machine.complementInW.accepted_is_well_matched acceptsFlipped, ?_⟩
    rintro ⟨q, run, accepted⟩
    obtain ⟨p, flippedRun, flippedFinal⟩ := acceptsFlipped
    change machine.run ⟨machine.initial, []⟩ word = some ⟨p, []⟩ at flippedRun
    have same := congrArg Config.state (Option.some.inj (flippedRun.symm.trans run))
    change p = q at same
    change (!machine.accepting p) = true at flippedFinal
    simp [same, accepted] at flippedFinal
  · rintro ⟨matched, rejects⟩
    obtain ⟨q, run⟩ := machine.run_well_matched matched
    refine ⟨q, run, ?_⟩
    change (!machine.accepting q) = true
    cases final : machine.accepting q with
    | false => rfl
    | true => exact (rejects ⟨q, run, final⟩).elim

end DVPA
end MathLibrary.MathematicalComputerScience.VisiblyPushdown
