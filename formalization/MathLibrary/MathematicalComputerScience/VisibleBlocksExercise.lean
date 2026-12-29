import MathLibrary.MathematicalComputerScience.DeterministicVisibleRuns
import MathLibrary.MathematicalComputerScience.VisibleNestedWords
import MathLibrary.MathematicalComputerScience.ResidualLanguageExamples
import Mathlib.Computability.NFA

/-! Equal blocks with visible calls and returns, and with all letters internal. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.VisiblyPushdown

/-- Math Workspace anchor: h-fb2643864f015411 (BlockPhase). -/
inductive BlockPhase where
  | calls
  | returns
  | rejected
  deriving DecidableEq

abbrev BlockLetter := Letter Unit Unit Empty
private abbrev callLetter : BlockLetter := .call ()
private abbrev returnLetter : BlockLetter := .ret ()

/-- Math Workspace anchor: h-fb2643864f015411 (advanceBlockPhase). -/
def advanceBlockPhase : BlockPhase → BlockLetter → BlockPhase
  | .calls, .call _ => .calls
  | .calls, .ret _ => .returns
  | .returns, .ret _ => .returns
  | .returns, .call _ => .rejected
  | .rejected, .call _ => .rejected
  | .rejected, .ret _ => .rejected
  | _, .internal a => a.elim

/-- Math Workspace anchor: h-fb2643864f015411 (equalBlocksDVPA). -/
def equalBlocksDVPA : DVPA Unit Unit Empty BlockPhase Unit where
  onCall state c := (advanceBlockPhase state (.call c),())
  onReturn state r _ := advanceBlockPhase state (.ret r)
  onInternal _ a := a.elim
  initial := .calls
  accepting state := decide (state ≠ .rejected)

private theorem fold_rejected (word : List BlockLetter) :
    word.foldl advanceBlockPhase .rejected = .rejected := by
  induction word with
  | nil => rfl
  | cons letter rest ih =>
    cases letter with
    | call c => exact ih
    | ret r => exact ih
    | internal a => exact a.elim

private theorem fold_returns_iff (word : List BlockLetter) :
    word.foldl advanceBlockPhase .returns ≠ .rejected ↔ ∃ n, word = List.replicate n returnLetter := by
  induction word with
  | nil =>
    exact ⟨fun _ => ⟨0,rfl⟩,fun _ => by decide⟩
  | cons letter rest ih =>
    cases letter with
    | internal a => exact a.elim
    | call c =>
      change rest.foldl advanceBlockPhase .rejected ≠ .rejected ↔ _
      rw [fold_rejected]
      constructor
      · intro impossible
        exact (impossible rfl).elim
      · rintro ⟨n,equal⟩
        cases n with
        | zero => cases equal
        | succ n =>
          have wrong : Letter.call c = returnLetter := (List.cons.inj equal).1
          cases wrong
    | ret r =>
      cases r
      change rest.foldl advanceBlockPhase .returns ≠ .rejected ↔ _
      rw [ih]
      constructor
      · rintro ⟨n,rfl⟩
        exact ⟨n+1,rfl⟩
      · rintro ⟨n,equal⟩
        cases n with
        | zero => cases equal
        | succ n => exact ⟨n,(List.cons.inj equal).2⟩

/-- Math Workspace anchor: h-c66fe68c31eb5aeb (block_phase_iff_ordered). -/
theorem block_phase_iff_ordered (word : List BlockLetter) :
    word.foldl advanceBlockPhase .calls ≠ .rejected ↔
      ∃ calls returns, word = List.replicate calls callLetter ++ List.replicate returns returnLetter := by
  induction word with
  | nil =>
    exact ⟨fun _ => ⟨0,0,rfl⟩,fun _ => by decide⟩
  | cons letter rest ih =>
    cases letter with
    | internal a => exact a.elim
    | call c =>
      cases c
      change rest.foldl advanceBlockPhase .calls ≠ .rejected ↔ _
      rw [ih]
      constructor
      · rintro ⟨i,j,rfl⟩
        exact ⟨i+1,j,rfl⟩
      · rintro ⟨i,j,equal⟩
        cases i with
        | zero =>
          cases j with
          | zero => cases equal
          | succ j =>
            have wrong : callLetter = returnLetter := (List.cons.inj equal).1
            cases wrong
        | succ i => exact ⟨i,j,(List.cons.inj equal).2⟩
    | ret r =>
      cases r
      change rest.foldl advanceBlockPhase .returns ≠ .rejected ↔ _
      rw [fold_returns_iff]
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨0,j+1,rfl⟩
      · rintro ⟨i,j,equal⟩
        cases i with
        | succ i =>
          have wrong : returnLetter = callLetter := (List.cons.inj equal).1
          cases wrong
        | zero =>
          cases j with
          | zero => cases equal
          | succ j => exact ⟨j,(List.cons.inj equal).2⟩

private theorem blocks_step_phase {before after : Config BlockPhase Unit} {letter : BlockLetter}
    (step : equalBlocksDVPA.step before letter = some after) :
    after.state = advanceBlockPhase before.state letter := by
  rcases before with ⟨state,stack⟩
  cases letter with
  | internal a => exact a.elim
  | call c =>
    exact (congrArg Config.state (Option.some.inj step)).symm
  | ret r =>
    cases stack
    · cases step
    · exact (congrArg Config.state (Option.some.inj step)).symm

/-- Math Workspace anchor: h-c66fe68c31eb5aeb (equal_blocks_run_phase). -/
theorem equal_blocks_run_phase {word : List BlockLetter} {before after : Config BlockPhase Unit}
    (read : equalBlocksDVPA.run before word = some after) :
    after.state = word.foldl advanceBlockPhase before.state := by
  induction word generalizing before with
  | nil =>
    change some before = some after at read
    exact (congrArg Config.state (Option.some.inj read)).symm
  | cons letter rest ih =>
    change (equalBlocksDVPA.step before letter >>= fun next => equalBlocksDVPA.run next rest) = some after at read
    cases first : equalBlocksDVPA.step before letter with
    | none => simp [first] at read
    | some next =>
      have remaining : equalBlocksDVPA.run next rest = some after := by simpa [first] using read
      rw [List.foldl_cons,ih remaining,blocks_step_phase first]

private def blockPairNesting : ℕ → NestedWord Unit Unit Empty
  | 0 => .nil
  | n+1 => .wrap () (blockPairNesting n) () .nil

private theorem block_pair_word (n : ℕ) :
    (blockPairNesting n).word = List.replicate n callLetter ++ List.replicate n returnLetter := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [blockPairNesting,NestedWord.word,ih,List.replicate_succ (a := callLetter) (n := n),
      List.replicate_succ' (a := returnLetter) (n := n),List.cons_append,List.append_assoc]

/-- Math Workspace anchor: h-c66fe68c31eb5aeb (equal_blocks_visible_language). -/
theorem equal_blocks_visible_language (word : List BlockLetter) :
    equalBlocksDVPA.accepts word ↔
      ∃ n, word = List.replicate n callLetter ++ List.replicate n returnLetter := by
  constructor
  · intro accepted
    have matched := equalBlocksDVPA.accepted_is_well_matched accepted
    obtain ⟨state,read,final⟩ := accepted
    have survives : state ≠ .rejected := of_decide_eq_true final
    have phase := equal_blocks_run_phase read
    change state = word.foldl advanceBlockPhase .calls at phase
    rw [phase] at survives
    obtain ⟨i,j,rfl⟩ := (block_phase_iff_ordered word).mp survives
    have counts := matched.1
    simp [balance,List.countP_replicate,isCall,isReturn] at counts
    have same : i = j := by omega
    exact ⟨i,by rw [same]⟩
  · rintro ⟨n,rfl⟩
    let word := List.replicate n callLetter ++ List.replicate n returnLetter
    have matched : WellMatched word := by
      change WellMatched (List.replicate n callLetter ++ List.replicate n returnLetter)
      rw [← block_pair_word n]
      exact nested_word_well_matched _
    have height := equalBlocksDVPA.run_height ⟨.calls,[]⟩ word
    change (equalBlocksDVPA.run ⟨.calls,[]⟩ word).map (fun next => next.stack.length) = readHeight 0 word at height
    rw [well_matched_iff_height.mp matched] at height
    cases read : equalBlocksDVPA.run ⟨.calls,[]⟩ word with
    | none => simp [read] at height
    | some outcome =>
      rcases outcome with ⟨state,stack⟩
      have empty : stack = [] := List.length_eq_zero_iff.mp
        (Option.some.inj (by simpa only [read,Option.map_some] using height))
      subst stack
      have survives := (block_phase_iff_ordered word).mpr ⟨n,n,rfl⟩
      rw [← equal_blocks_run_phase read] at survives
      exact ⟨state,read,decide_eq_true survives⟩

/-- Math Workspace anchor: h-c66fe68c31eb5aeb (blockLetterOfBit). -/
def blockLetterOfBit : Bool → BlockLetter
  | false => callLetter
  | true => returnLetter

/-- Math Workspace anchor: h-c66fe68c31eb5aeb (visible_equal_binary_blocks). -/
theorem visible_equal_binary_blocks (word : List Bool) :
    equalBlocksDVPA.accepts (word.map blockLetterOfBit) ↔ word ∈ equal_binary_blocks := by
  have injective : Function.Injective blockLetterOfBit := by
    intro left right equal
    cases left <;> cases right <;> first | rfl | cases equal
  have translates (n : ℕ) :
      (List.replicate n false ++ List.replicate n true).map blockLetterOfBit =
        List.replicate n callLetter ++ List.replicate n returnLetter := by
    simp [List.map_replicate,blockLetterOfBit]
  rw [equal_blocks_visible_language]
  constructor
  · rintro ⟨n,equal⟩
    exact ⟨n,List.map_injective_iff.mpr injective (equal.trans (translates n).symm)⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n,translates n⟩

section Internal

universe u v w
variable {I : Type u} {Q : Type v} {G : Type w}

/-- Math Workspace anchor: h-c66fe68c31eb5aeb (internal_word_is_well_matched). -/
theorem internal_word_is_well_matched (word : List I) :
    WellMatched (word.map (Letter.internal (C := Empty) (R := Empty))) := by
  apply well_matched_iff_height.mpr
  induction word with
  | nil => rfl
  | cons letter rest ih => exact ih

/-- Math Workspace anchor: h-c66fe68c31eb5aeb (internalOnlyNFA). -/
def internalOnlyNFA (machine : VPA Empty Empty I Q G) : NFA I Q where
  step p a := machine.onInternal p a
  start := machine.initial
  accept := machine.final

private theorem internal_run_iff_nfa_path (machine : VPA Empty Empty I Q G) (word : List I)
    (p q : Q) (stack : List G) :
    machine.Runs (word.map Letter.internal) ⟨p,stack⟩ ⟨q,stack⟩ ↔
      Nonempty ((internalOnlyNFA machine).Path p q word) := by
  induction word generalizing p with
  | nil =>
    constructor
    · intro run
      have same : p = q := congrArg Config.state run
      subst q
      exact ⟨.nil p⟩
    · rintro ⟨path⟩
      cases path
      rfl
  | cons a rest ih =>
    constructor
    · rintro ⟨⟨middle,nextStack⟩,⟨stackEq,first⟩,tail⟩
      change nextStack = stack at stackEq
      subst nextStack
      obtain ⟨path⟩ := (ih middle).mp tail
      exact ⟨.cons middle p q a rest first path⟩
    · rintro ⟨path⟩
      cases path with
      | cons middle _ _ _ _ first tail =>
        exact ⟨⟨middle,stack⟩,⟨rfl,first⟩,(ih middle).mpr ⟨tail⟩⟩

/-- Math Workspace anchor: h-c66fe68c31eb5aeb (internal_only_recognizes_nfa). -/
theorem internal_only_recognizes_nfa (machine : VPA Empty Empty I Q G) :
    (internalOnlyNFA machine).accepts = {word | machine.accepts (word.map Letter.internal)} := by
  ext word
  change word ∈ (internalOnlyNFA machine).accepts ↔ machine.accepts (word.map Letter.internal)
  rw [NFA.accepts_iff_exists_path,machine.accepts_iff_empty_stack_run]
  constructor
  · rintro ⟨p,pStart,q,qAccept,path⟩
    exact ⟨p,pStart,q,qAccept,(internal_run_iff_nfa_path machine word p q []).mpr path⟩
  · rintro ⟨p,pStart,q,qAccept,run⟩
    exact ⟨p,pStart,q,qAccept,(internal_run_iff_nfa_path machine word p q []).mp run⟩

/-- Math Workspace anchor: h-c66fe68c31eb5aeb (both_internal_cannot_recognize_equal_blocks). -/
theorem both_internal_cannot_recognize_equal_blocks [Fintype Q] (machine : VPA Empty Empty Bool Q G) :
    ({word | machine.accepts (word.map Letter.internal)} : Language Bool) ≠ equal_binary_blocks := by
  classical
  intro recognizes
  let relabel := Fintype.equivFin (Set Q)
  have regular : equal_binary_blocks.IsRegular :=
    ⟨Fin (Fintype.card (Set Q)),inferInstance,((internalOnlyNFA machine).toDFA).reindex relabel,by
      rw [DFA.accepts_reindex,NFA.toDFA_correct,internal_only_recognizes_nfa,recognizes]⟩
  exact balanced_blocks_not_regular_by_residuals regular

/-- Math Workspace anchor: h-c66fe68c31eb5aeb (internalOnlyDFA). -/
def internalOnlyDFA (machine : DVPA Empty Empty I Q G) : DFA I Q where
  step := machine.onInternal
  start := machine.initial
  accept := {q | machine.accepting q = true}

private theorem internal_only_dvpa_run (machine : DVPA Empty Empty I Q G) (word : List I)
    (start : Q) (stack : List G) :
    machine.run ⟨start,stack⟩ (word.map Letter.internal) =
      some ⟨(internalOnlyDFA machine).evalFrom start word,stack⟩ := by
  induction word generalizing start with
  | nil => rfl
  | cons letter rest ih =>
    change machine.run ⟨machine.onInternal start letter,stack⟩ (rest.map Letter.internal) = _
    exact ih (machine.onInternal start letter)

/-- Math Workspace anchor: h-c66fe68c31eb5aeb (deterministic_internal_only_recognizes_dfa). -/
theorem deterministic_internal_only_recognizes_dfa (machine : DVPA Empty Empty I Q G) :
    (internalOnlyDFA machine).accepts = {word | machine.accepts (word.map Letter.internal)} := by
  ext word
  change machine.accepting ((internalOnlyDFA machine).evalFrom machine.initial word) = true ↔
    machine.accepts (word.map Letter.internal)
  constructor
  · intro accepted
    exact ⟨_,internal_only_dvpa_run machine word machine.initial [],accepted⟩
  · rintro ⟨state,reads,accepted⟩
    rw [internal_only_dvpa_run] at reads
    have same := congrArg Config.state (Option.some.inj reads)
    change (internalOnlyDFA machine).evalFrom machine.initial word = state at same
    rw [same]
    exact accepted

/-- Math Workspace anchor: h-c66fe68c31eb5aeb (deterministic_both_internal_cannot_recognize_equal_blocks). -/
theorem deterministic_both_internal_cannot_recognize_equal_blocks [Fintype Q]
    (machine : DVPA Empty Empty Bool Q G) :
    ({word | machine.accepts (word.map Letter.internal)} : Language Bool) ≠ equal_binary_blocks := by
  classical
  intro recognizes
  let relabel := Fintype.equivFin Q
  have regular : equal_binary_blocks.IsRegular :=
    ⟨Fin (Fintype.card Q),inferInstance,(internalOnlyDFA machine).reindex relabel,by
      rw [DFA.accepts_reindex,deterministic_internal_only_recognizes_dfa,recognizes]⟩
  exact balanced_blocks_not_regular_by_residuals regular

end Internal

end MathLibrary.MathematicalComputerScience.VisiblyPushdown
