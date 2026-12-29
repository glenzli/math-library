import MathLibrary.MathematicalComputerScience.ContextFreeRewriteTrace

/-! Rule counts of arbitrary rewrite orders in a Chomsky-normal-form grammar. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {g : ContextFreeGrammar T}

def isTerminalSymbol : SententialSymbol g → Bool
  | .terminal _ => true
  | .nonterminal _ => false

def sententialTerminalCount (form : List (SententialSymbol g)) : ℕ := form.countP isTerminalSymbol

def lexicalRuleWeight (r : ContextFreeRule T g.NT) : ℕ :=
  match r.output with | [.terminal _] => 1 | _ => 0

def binaryRuleWeight (r : ContextFreeRule T g.NT) : ℕ :=
  match r.output with | [.nonterminal _,.nonterminal _] => 1 | _ => 0

def lexicalRuleUses (rules : List (ContextFreeRule T g.NT)) : ℕ :=
  (rules.map lexicalRuleWeight).sum

def binaryRuleUses (rules : List (ContextFreeRule T g.NT)) : ℕ :=
  (rules.map binaryRuleWeight).sum

theorem count_terminals_of_word (word : List T) :
    sententialTerminalCount (word.map (Symbol.terminal : T → SententialSymbol g)) = word.length := by
  induction word with
  | nil => rfl
  | cons head rest ih =>
    simp only [List.map_cons,sententialTerminalCount,List.countP_cons,isTerminalSymbol,
      if_true,List.length_cons]
    exact congrArg (· + 1) ih

theorem cnf_nonempty_rule_counts (normal : InChomskyNormalForm g) {r : ContextFreeRule T g.NT}
    (member : r ∈ g.rules) (nonempty : r.output ≠ [])
    {source target : List (SententialSymbol g)} (rewrites : r.Rewrites source target) :
    sententialTerminalCount target = sententialTerminalCount source + lexicalRuleWeight r ∧
      target.length = source.length + binaryRuleWeight r ∧ lexicalRuleWeight r + binaryRuleWeight r = 1 := by
  obtain ⟨left,right,rfl,rfl⟩ := rewrites.exists_parts
  rcases normal.shapes r member with ⟨_,empty⟩ | ⟨letter,output⟩ | ⟨b,c,output⟩
  · exact (nonempty empty).elim
  · simp [sententialTerminalCount, lexicalRuleWeight, binaryRuleWeight, output, isTerminalSymbol,
      List.countP_append]
    omega
  · simp [sententialTerminalCount, lexicalRuleWeight, binaryRuleWeight, output, isTerminalSymbol,
      List.countP_append]
    omega

theorem noninitial_cnf_trace_counts (normal : InChomskyNormalForm g)
    {source target : List (SententialSymbol g)} {rules : List (ContextFreeRule T g.NT)}
    (path : RewriteTrace g source rules target) (absent : .nonterminal g.initial ∉ source) :
    sententialTerminalCount target = sententialTerminalCount source + lexicalRuleUses rules ∧
      target.length = source.length + binaryRuleUses rules ∧
      rules.length = lexicalRuleUses rules + binaryRuleUses rules := by
  induction path with
  | stop form => simp [lexicalRuleUses,binaryRuleUses]
  | @step source next finish r tail member rewrites rest ih =>
    have nextAbsence := (noninitial_step_preserves_absence_and_length
      normal.fresh normal.onlyInitialEmpty absent ⟨r,member,rewrites⟩).1
    have nonempty : r.output ≠ [] := by
      intro empty
      exact absent ((normal.onlyInitialEmpty r member empty) ▸ rewrites.nonterminal_input_mem)
    obtain ⟨oneTerm,oneSize,oneRule⟩ := cnf_nonempty_rule_counts normal member nonempty rewrites
    obtain ⟨tailTerm,tailSize,tailRule⟩ := ih nextAbsence
    simp only [lexicalRuleUses,binaryRuleUses,List.map_cons,List.sum_cons,List.length_cons] at tailTerm tailSize tailRule ⊢
    omega

/-- Math Workspace anchor: h-f187f9b717cb197d (cnf_trace_counts_to_nonempty_word). -/
theorem cnf_trace_counts_to_nonempty_word (normal : InChomskyNormalForm g) {word : List T}
    (nonempty : word ≠ []) {finish : List (SententialSymbol g)} {rules : List (ContextFreeRule T g.NT)}
    (path : RewriteTrace g [.nonterminal g.initial] rules finish)
    (completed : finish = word.map Symbol.terminal) :
    lexicalRuleUses rules = word.length ∧ binaryRuleUses rules = word.length - 1 ∧
      rules.length = 2*word.length - 1 := by
  cases path with
  | stop =>
    have impossible : Symbol.nonterminal g.initial ∈ word.map Symbol.terminal :=
      completed ▸ List.mem_singleton_self _
    obtain ⟨a,_,contradiction⟩ := List.mem_map.mp impossible
    cases contradiction
  | step member rewrites tail =>
    have first := singleton_rewrite rewrites
    obtain ⟨oneTerm,oneSize,oneRule⟩ := cnf_nonempty_rule_counts normal member (by
      intro empty
      have nextEmpty := first.2.trans empty
      have endEmpty := (RewriteTrace.empty_source (nextEmpty ▸ tail)).2
      exact nonempty (List.map_eq_nil_iff.mp (completed.symm.trans endEmpty))) rewrites
    obtain ⟨lastTerm,lastSize,lastRules⟩ := noninitial_cnf_trace_counts normal tail (by
      rw [first.2]
      exact normal.fresh _ member)
    rw [completed,count_terminals_of_word] at lastTerm
    rw [completed,List.length_map] at lastSize
    have positive := List.length_pos_iff.mpr nonempty
    have noTerminals : sententialTerminalCount ([.nonterminal g.initial] : List (SententialSymbol g)) = 0 := by
      simp [sententialTerminalCount,isTerminalSymbol]
    rw [noTerminals,Nat.zero_add] at oneTerm
    simp only [List.length_singleton] at oneSize
    simp only [lexicalRuleUses,binaryRuleUses,List.map_cons,List.sum_cons,List.length_cons] at lastTerm lastSize lastRules ⊢
    omega

/-- Math Workspace anchor: h-f187f9b717cb197d (cnf_trace_counts_empty). -/
theorem cnf_trace_counts_empty (normal : InChomskyNormalForm g) {rules : List (ContextFreeRule T g.NT)}
    (path : RewriteTrace g [.nonterminal g.initial] rules []) : rules.length = 1 := by
  rw [((fresh_empty_trace_iff normal.fresh normal.onlyInitialEmpty rules).mp path).1]
  rfl

abbrev equalStepsGrammar : ContextFreeGrammar Unit where
  NT := Fin 3
  initial := 0
  rules := {⟨0,[.nonterminal 1,.nonterminal 2]⟩,⟨0,[.nonterminal 2,.nonterminal 1]⟩,
    ⟨1,[.terminal ()]⟩,⟨2,[.terminal ()]⟩}

theorem equalStepsGrammar_normal : InChomskyNormalForm equalStepsGrammar := by
  constructor
  · unfold FreshStart
    decide
  · rintro ⟨a,rhs⟩ member
    change (⟨a,rhs⟩ : ContextFreeRule Unit (Fin 3)) ∈ equalStepsGrammar.rules at member
    change (⟨a,rhs⟩ : ContextFreeRule Unit (Fin 3)) ∈
      ({⟨0,[.nonterminal 1,.nonterminal 2]⟩,⟨0,[.nonterminal 2,.nonterminal 1]⟩,
        ⟨1,[.terminal ()]⟩,⟨2,[.terminal ()]⟩} : Finset _) at member
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with eq | eq | eq | eq
    · exact Or.inr (Or.inr ⟨1,2,congrArg ContextFreeRule.output eq⟩)
    · exact Or.inr (Or.inr ⟨2,1,congrArg ContextFreeRule.output eq⟩)
    · exact Or.inr (Or.inl ⟨(),congrArg ContextFreeRule.output eq⟩)
    · exact Or.inr (Or.inl ⟨(),congrArg ContextFreeRule.output eq⟩)

def equalStepsAB : ParseTree equalStepsGrammar (.nonterminal 0) :=
  binaryTree (b := 1) (c := 2) (by decide) (lexicalTree (letter := ()) (by decide))
    (lexicalTree (letter := ()) (by decide))

def equalStepsBA : ParseTree equalStepsGrammar (.nonterminal 0) :=
  binaryTree (b := 2) (c := 1) (by decide) (lexicalTree (letter := ()) (by decide))
    (lexicalTree (letter := ()) (by decide))

/-- Math Workspace anchor: h-f187f9b717cb197d (equal_steps_unequal_trees). -/
theorem equal_steps_unequal_trees :
    equalStepsAB.yield = [(),()] ∧ equalStepsBA.yield = [(),()] ∧ equalStepsAB ≠ equalStepsBA ∧
      equalStepsAB.rules.length = 3 ∧ equalStepsBA.rules.length = 3 := by
  refine ⟨rfl,rfl,?_,rfl,rfl⟩
  intro equal
  have sameRules := congrArg ParseTree.rules equal
  exact (by decide : equalStepsAB.rules ≠ equalStepsBA.rules) sameRules

end MathLibrary.MathematicalComputerScience.ContextFree
