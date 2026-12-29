import MathLibrary.MathematicalComputerScience.ColoredPushdownBlockControl

/-! A real stack run corresponds to its correctly matched recorded block code. -/

set_option autoImplicit false
set_option synthInstance.maxSize 256

namespace MathLibrary.MathematicalComputerScience.ContextFree

variable {T Q Γ : Type} (p : PushdownMachine T Q Γ)

def stackColors (stack : List Γ) : List (BlockColors p) := stack.map Sum.inl

def blockInput : BlockLetter p → List T
  | .opening (.inr e) => e.val.input.toList
  | _ => []

theorem block_real_opens_input (stack : List Γ) :
    (stack.map (fun a => ColoredBracket.opening (Sum.inl a))).flatMap (blockInput p) = [] := by
  induction stack with
  | nil => rfl
  | cons top tail ih => exact ih

theorem transition_block_input (record : RecordedRule p) :
    (transitionBlock p record).flatMap (blockInput p) = record.val.input.toList := by
  simp [transitionBlock,blockTail,blockInput]

theorem recorded_stack_code_input (records : List (RecordedRule p)) :
    (recordedStackCode p records).flatMap (blockInput p) = (recordedBlocks p records).flatMap (blockInput p) :=
  rfl

theorem stackColors_injective : Function.Injective (stackColors p) := by
  intro left right equality
  let erase : BlockColors p → Γ := fun color => color.elim id (fun _ => p.initialSymbol)
  have decode (stack : List Γ) : (stackColors p stack).map erase = stack := by
    induction stack with
    | nil => rfl
    | cons top tail ih => exact congrArg (List.cons top) ih
  exact (decode left).symm.trans ((congrArg (List.map erase) equality).trans (decode right))

variable [DecidableEq T] [DecidableEq Q] [DecidableEq Γ]

theorem read_reversed_stack_push (pushed : List Γ) (stack : List (BlockColors p)) :
    readColored (pushed.reverse.map (fun a => ColoredBracket.opening (.inl a))) stack =
      some (stackColors p pushed ++ stack) := by
  induction pushed generalizing stack with
  | nil => rfl
  | cons top tail ih =>
    rw [List.reverse_cons,List.map_append,readColored_append,ih]
    simp only [List.map_cons,List.map_nil,Option.bind_some,readColored,stackColors,List.cons_append]

theorem read_transition_block (record : RecordedRule p) (stack : List Γ) :
    readColored (transitionBlock p record) (stackColors p stack) =
      match stack with
      | [] => none
      | top :: tail =>
        if top = record.val.top then some (stackColors p (record.val.push ++ tail)) else none := by
  cases stack with
  | nil => simp [transitionBlock,blockTail,stackColors,readColored]
  | cons top tail =>
    by_cases topMatches : top = record.val.top
    · subst top
      simp [transitionBlock,blockTail,stackColors,readColored]
      simpa [stackColors] using
        read_reversed_stack_push p record.val.push (stackColors p tail)
    · simp [transitionBlock,blockTail,stackColors,readColored,topMatches,Ne.symm topMatches]

theorem recorded_blocks_restore_run {start finish : Q} {records : List (RecordedRule p)}
    (path : LinkedBlocks p start records finish) {initial final : List Γ}
    (scan : readColored (recordedBlocks p records) (stackColors p initial) = some (stackColors p final)) :
    p.StackRun start initial ((recordedBlocks p records).flatMap (blockInput p)) records.length finish final := by
  induction path generalizing initial final with
  | nil q =>
    have same : stackColors p initial = stackColors p final := Option.some.inj scan
    obtain rfl := stackColors_injective p same
    exact .nil q _
  | @cons start finish e records linked path ih =>
    subst start
    change readColored (transitionBlock p e ++ recordedBlocks p records) (stackColors p initial) =
      some (stackColors p final) at scan
    rw [readColored_append,read_transition_block] at scan
    cases initial with
    | nil => contradiction
    | cons top stack =>
      by_cases topMatches : top = e.val.top
      · subst top
        have further : readColored (recordedBlocks p records) (stackColors p (e.val.push ++ stack)) =
            some (stackColors p final) := by
          simpa only [if_pos rfl,Option.bind_some] using scan
        change p.StackRun _ _ ((transitionBlock p e ++ recordedBlocks p records).flatMap (blockInput p))
          (records.length+1) _ _
        rw [List.flatMap_append,transition_block_input]
        exact .step e.val e.property (ih further)
      · simp [topMatches] at scan

theorem recorded_blocks_of_run {start finish : Q} {source final : List Γ} {word : List T} {count : ℕ}
    (run : p.StackRun start source word count finish final) :
    ∃ records, LinkedBlocks p start records finish ∧
      readColored (recordedBlocks p records) (stackColors p source) = some (stackColors p final) ∧
      (recordedBlocks p records).flatMap (blockInput p) = word := by
  induction run with
  | nil state stack => exact ⟨[],.nil _,rfl,rfl⟩
  | @step rule member tail word count finish final rest ih =>
    obtain ⟨records,path,scan,reads⟩ := ih
    let record : RecordedRule p := ⟨rule,member⟩
    refine ⟨record :: records,.cons record rfl path,?_,?_⟩
    · change readColored (transitionBlock p record ++ recordedBlocks p records)
        (stackColors p (rule.top :: tail)) = _
      rw [readColored_append,read_transition_block]
      simpa only [record,if_pos rfl,Option.bind_some] using scan
    · change (transitionBlock p record ++ recordedBlocks p records).flatMap (blockInput p) = _
      rw [List.flatMap_append,transition_block_input,reads]

theorem recorded_stack_code_scan (records : List (RecordedRule p)) :
    readColored (recordedStackCode p records) [] =
      readColored (recordedBlocks p records) (stackColors p [p.initialSymbol]) := rfl

/-- Math Workspace anchor: h-dff6850bb73e9be2 (empty_stack_language_via_blocks). -/
theorem empty_stack_language_via_blocks (word : List T) :
    word ∈ p.emptyStackLanguage ↔
      ∃ code : List (BlockLetter p), code ∈ (blockControlDFA p).accepts ∧ readColored code [] = some [] ∧
        code.flatMap (blockInput p) = word := by
  constructor
  · rintro ⟨finish,run⟩
    obtain ⟨consumed,count,equal,stackRun⟩ := PushdownMachine.StackRun.fromRun run
    change word = consumed ++ [] at equal
    rw [List.append_nil] at equal
    subst consumed
    obtain ⟨records,linked,scan,input⟩ := recorded_blocks_of_run p stackRun
    exact ⟨recordedStackCode p records,(accepted_stack_codes_iff p _).mpr ⟨records,finish,linked,rfl⟩,
      scan,(recorded_stack_code_input p records).trans input⟩
  · rintro ⟨code,regular,scan,reads⟩
    obtain ⟨records,finish,linked,rfl⟩ := (accepted_stack_codes_iff p code).mp regular
    have run := recorded_blocks_restore_run p linked (initial := [p.initialSymbol]) (final := []) scan
    have input : (recordedBlocks p records).flatMap (blockInput p) = word := reads
    exact ⟨finish,by simpa only [input,List.append_nil] using run.toRun []⟩

end MathLibrary.MathematicalComputerScience.ContextFree
