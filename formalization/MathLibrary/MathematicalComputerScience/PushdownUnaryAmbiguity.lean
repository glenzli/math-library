import MathLibrary.MathematicalComputerScience.ColoredPushdownBlockScans

/-! Distinct leftmost expansions and actual runs for the positive unary language. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

abbrev unaryBranchRule : ContextFreeRule Unit Unit := ⟨(),[.nonterminal (),.nonterminal ()]⟩
abbrev unaryLeafRule : ContextFreeRule Unit Unit := ⟨(),[.terminal ()]⟩

abbrev unaryBranchingGrammar : ContextFreeGrammar Unit where
  NT := Unit
  initial := ()
  rules := {unaryBranchRule,unaryLeafRule}

local notation "variableSymbol" => (Symbol.nonterminal () : Symbol Unit Unit)

private theorem branching_cursor {tail : List (Symbol Unit Unit)} {steps : List (ContextFreeRule Unit Unit)}
    {word : List Unit} (rest : LeftmostCursor unaryBranchingGrammar (variableSymbol :: variableSymbol :: tail) steps word) :
    LeftmostCursor unaryBranchingGrammar (variableSymbol :: tail) (unaryBranchRule :: steps) word :=
  .expand (g := unaryBranchingGrammar) () [variableSymbol,variableSymbol] (by decide) rest

private theorem emitting_cursor {tail : List (Symbol Unit Unit)} {steps : List (ContextFreeRule Unit Unit)}
    {word : List Unit} (rest : LeftmostCursor unaryBranchingGrammar tail steps word) :
    LeftmostCursor unaryBranchingGrammar (variableSymbol :: tail) (unaryLeafRule :: steps) (() :: word) :=
  .expand (g := unaryBranchingGrammar) () [.terminal ()] (by decide) (.emit () rest)

/-- Math Workspace anchor: h-adf366587f6cb034 (unary_two_leftmost_paths). -/
theorem unary_two_leftmost_paths :
    LeftmostPath unaryBranchingGrammar [variableSymbol] [unaryBranchRule,unaryBranchRule,unaryLeafRule,
      unaryLeafRule,unaryLeafRule] [.terminal (),.terminal (),.terminal ()] ∧
    LeftmostPath unaryBranchingGrammar [variableSymbol] [unaryBranchRule,unaryLeafRule,unaryBranchRule,
      unaryLeafRule,unaryLeafRule] [.terminal (),.terminal (),.terminal ()] :=
  ⟨(branching_cursor (branching_cursor (emitting_cursor (emitting_cursor (emitting_cursor .stop))))).toPath,
    (branching_cursor (emitting_cursor (branching_cursor (emitting_cursor (emitting_cursor .stop))))).toPath⟩

abbrev unaryBranchingMachine : PushdownMachine Unit Unit (Symbol Unit Unit) := grammarPushdown unaryBranchingGrammar
abbrev unaryBranchRecord : RecordedRule unaryBranchingMachine := ⟨expandGrammarRule unaryBranchRule,by decide⟩
abbrev unaryLeafRecord : RecordedRule unaryBranchingMachine := ⟨expandGrammarRule unaryLeafRule,by decide⟩
abbrev unaryReadRecord : RecordedRule unaryBranchingMachine := ⟨readGrammarTerminal unaryBranchingGrammar (),by decide⟩

def leftBranchRecords : List (RecordedRule unaryBranchingMachine) :=
  [unaryBranchRecord,unaryBranchRecord,unaryLeafRecord,unaryReadRecord,
    unaryLeafRecord,unaryReadRecord,unaryLeafRecord,unaryReadRecord]

def rightBranchRecords : List (RecordedRule unaryBranchingMachine) :=
  [unaryBranchRecord,unaryLeafRecord,unaryReadRecord,unaryBranchRecord,
    unaryLeafRecord,unaryReadRecord,unaryLeafRecord,unaryReadRecord]

private theorem unary_branch_records_linked (records : List (RecordedRule unaryBranchingMachine)) :
    LinkedBlocks unaryBranchingMachine () records () := by
  induction records with
  | nil => exact .nil ()
  | cons r rest ih =>
    have source : () = r.val.sourceState := Subsingleton.elim _ _
    have target : r.val.nextState = () := Subsingleton.elim _ _
    apply LinkedBlocks.cons r source
    rwa [target]

/-- Math Workspace anchor: h-adf366587f6cb034 (unary_distinct_recorded_accepting_runs). -/
theorem unary_distinct_recorded_accepting_runs :
    recordedStackCode unaryBranchingMachine leftBranchRecords ≠
      recordedStackCode unaryBranchingMachine rightBranchRecords ∧
    ∀ records : List (RecordedRule unaryBranchingMachine), records = leftBranchRecords ∨ records = rightBranchRecords →
      readColored (recordedStackCode unaryBranchingMachine records) [] = some [] ∧
      (recordedStackCode unaryBranchingMachine records).flatMap (blockInput unaryBranchingMachine) = [(),(),()] ∧
      unaryBranchingMachine.StackRun () [variableSymbol] [(),(),()] records.length () [] := by
  refine ⟨by decide,?_⟩
  intro records source
  have scan : readColored (recordedStackCode unaryBranchingMachine records) [] = some [] := by
    rcases source with rfl | rfl <;> decide
  have input : (recordedStackCode unaryBranchingMachine records).flatMap (blockInput unaryBranchingMachine) =
      [(),(),()] := by
    rcases source with rfl | rfl <;> rfl
  have linked := unary_branch_records_linked records
  have run := recorded_blocks_restore_run unaryBranchingMachine linked (initial := [variableSymbol]) (final := []) scan
  rw [recorded_stack_code_input] at input
  exact ⟨scan,(recorded_stack_code_input _ _).trans input,by rwa [input] at run⟩

private theorem unary_step_does_not_shrink {first last : List (Symbol Unit Unit)}
    (step : unaryBranchingGrammar.Produces first last) : first.length ≤ last.length := by
  obtain ⟨rule,member,rewrite⟩ := step
  have nonempty : 0 < rule.output.length := by
    have all : ∀ rule ∈ unaryBranchingGrammar.rules, 0 < rule.output.length := by decide
    exact all rule member
  obtain ⟨left,right,rfl,rfl⟩ := rewrite.exists_parts
  simp only [List.length_append,List.length_singleton]
  omega

private def unaryUnitLeaf : ParseTree unaryBranchingGrammar (.nonterminal ()) :=
  ParseTree.production (g := unaryBranchingGrammar) () [.terminal ()] (by decide) (.cons (.terminal ()) .nil)

private def positiveUnaryTree : ℕ → ParseTree unaryBranchingGrammar (.nonterminal ())
  | 0 => unaryUnitLeaf
  | n+1 => ParseTree.production (g := unaryBranchingGrammar) () [variableSymbol,variableSymbol] (by decide)
      (.cons unaryUnitLeaf (.cons (positiveUnaryTree n) .nil))

private theorem positiveUnaryTree_yield (n : ℕ) : (positiveUnaryTree n).yield = List.replicate (n+1) () := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change () :: ((positiveUnaryTree n).yield ++ []) = List.replicate (n+1+1) ()
    rw [List.append_nil,ih]
    rfl

theorem unary_branching_language (word : List Unit) : word ∈ unaryBranchingGrammar.language ↔ word ≠ [] := by
  constructor
  · intro accepts empty
    change unaryBranchingGrammar.Derives [variableSymbol] (word.map Symbol.terminal) at accepts
    have monotone {first last : List (Symbol Unit Unit)} (path : unaryBranchingGrammar.Derives first last) :
        first.length ≤ last.length := by
      induction path with
      | refl => exact le_rfl
      | tail _ step ih => exact ih.trans (unary_step_does_not_shrink step)
    have length := monotone accepts
    simp [empty] at length
  · intro nonempty
    have constant (word : List Unit) : word = List.replicate word.length () := by
      induction word with
      | nil => rfl
      | cons a rest ih => cases a; exact congrArg (List.cons ()) ih
    have positive := List.length_pos_of_ne_nil nonempty
    refine (language_iff_parse_tree word).mpr ⟨positiveUnaryTree (word.length-1),?_⟩
    rw [positiveUnaryTree_yield,Nat.sub_add_cancel positive,← constant]

def positiveUnaryDFA : DFA Unit Bool := ⟨fun _ _ => true,false,{true}⟩

/-- Math Workspace anchor: h-adf366587f6cb034 (unary_branching_language_regular). -/
theorem unary_branching_language_regular : positiveUnaryDFA.accepts = unaryBranchingGrammar.language := by
  have stay (word : List Unit) : positiveUnaryDFA.evalFrom true word = true := by
    induction word with
    | nil => rfl
    | cons _ _ ih => exact ih
  ext word
  rw [unary_branching_language,DFA.mem_accepts]
  cases word with
  | nil => change false = true ↔ ([] : List Unit) ≠ []; simp
  | cons letter tail =>
    change positiveUnaryDFA.evalFrom true tail = true ↔ letter :: tail ≠ []
    simp [stay]

end MathLibrary.MathematicalComputerScience.ContextFree
