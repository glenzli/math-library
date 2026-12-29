import MathLibrary.MathematicalComputerScience.ExpressionPrecedenceUniqueness

/-! Connecting the scanner with the printed endpoint, prefix, and neighbor conditions. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

open ExpressionToken

def expressionBracketDelta : ExpressionToken → ℤ
  | openParen => 1
  | closeParen => -1
  | _ => 0

def expressionBracketHeight (word : List ExpressionToken) : ℤ := (word.map expressionBracketDelta).sum

@[simp] theorem expression_height_nil : expressionBracketHeight [] = 0 := rfl

@[simp] theorem expression_height_cons (token : ExpressionToken) (rest : List ExpressionToken) :
    expressionBracketHeight (token :: rest) = expressionBracketDelta token + expressionBracketHeight rest := rfl

/-- Math Workspace anchor: h-d8ce2816c23399d1 (expression_height_as_counts). -/
theorem expression_height_as_counts (word : List ExpressionToken) :
    expressionBracketHeight word = (word.count openParen : ℤ) - (word.count closeParen : ℤ) := by
  induction word with
  | nil => rfl
  | cons head tail ih =>
    rw [expression_height_cons,ih]
    cases head <;> simp [expressionBracketDelta] <;> omega

def expressionTokenStartsOperand : ExpressionToken → Bool
  | atom | openParen => true
  | _ => false

def expressionTokenExpectsOperandAfter : ExpressionToken → Bool
  | atom | closeParen => false
  | _ => true

def ExpressionTokenChain : List ExpressionToken → Bool → Bool → Prop
  | [], start, finish => start = finish
  | head :: rest, start, finish =>
    start = expressionTokenStartsOperand head ∧ ExpressionTokenChain rest (expressionTokenExpectsOperandAfter head) finish

def ExpressionPrefixDepthOK (depth : ℕ) (word : List ExpressionToken) : Prop :=
  ∀ k : ℕ, k ≤ word.length → 0 ≤ (depth : ℤ) + expressionBracketHeight (word.take k)

private theorem expression_step_conditions (token : ExpressionToken) (depth depth' : ℕ) (waiting nextWaiting : Bool) :
    expressionScanStep (depth,waiting) token = some (depth',nextWaiting) ↔
      waiting = expressionTokenStartsOperand token ∧ nextWaiting = expressionTokenExpectsOperandAfter token ∧
        (depth' : ℤ) = (depth : ℤ) + expressionBracketDelta token := by
  cases token <;> cases waiting <;> cases nextWaiting <;> cases depth <;>
    simp [expressionScanStep,expressionTokenStartsOperand,expressionTokenExpectsOperandAfter,expressionBracketDelta] <;>
      omega

theorem expression_scan_textual_conditions (word : List ExpressionToken) (depth depth' : ℕ) (waiting nextWaiting : Bool) :
    expressionScan word (depth,waiting) = some (depth',nextWaiting) ↔
      ExpressionTokenChain word waiting nextWaiting ∧ ExpressionPrefixDepthOK depth word ∧
        (depth' : ℤ) = (depth : ℤ) + expressionBracketHeight word := by
  induction word generalizing depth depth' waiting nextWaiting with
  | nil =>
    simp [expressionScan,ExpressionTokenChain,ExpressionPrefixDepthOK,eq_comm,and_comm]
    omega
  | cons token tail ih =>
    constructor
    · intro accepted
      cases step : expressionScanStep (depth,waiting) token with
      | none => simp [expressionScan,step] at accepted
      | some state =>
        obtain ⟨intermediate,midWaiting⟩ := state
        have rest : expressionScan tail (intermediate,midWaiting) = some (depth',nextWaiting) := by
          simpa only [expressionScan,step,Option.bind_some] using accepted
        obtain ⟨starts,mid,depthEq⟩ := (expression_step_conditions _ _ _ _ _).mp step
        obtain ⟨chain,small,latest⟩ := (ih _ _ _ _).mp rest
        refine ⟨⟨starts,mid ▸ chain⟩,?_,?_⟩
        · intro k within
          cases k with
          | zero => simp
          | succ k =>
            have short : k ≤ tail.length := by simpa only [List.length_cons,Nat.succ_le_succ_iff] using within
            have bounded := small k short
            simp only [List.take_succ_cons,expression_height_cons]
            omega
        · rw [expression_height_cons]
          omega
    · rintro ⟨⟨starts,chain⟩,bounded,latest⟩
      let height := (depth : ℤ) + expressionBracketDelta token
      have nonnegative : 0 ≤ height := by
        have first := bounded 1 (by simp)
        simpa [height] using first
      let intermediate := height.toNat
      have depthEq : (intermediate : ℤ) = height := Int.toNat_of_nonneg nonnegative
      have step := (expression_step_conditions token depth intermediate waiting
        (expressionTokenExpectsOperandAfter token)).mpr ⟨starts,rfl,depthEq⟩
      have tailOk : ExpressionPrefixDepthOK intermediate tail := by
        intro k within
        have bound := bounded (k+1) (by simpa only [List.length_cons,Nat.succ_le_succ_iff] using within)
        simp only [List.take_succ_cons,expression_height_cons] at bound
        rw [depthEq]
        dsimp only [height]
        omega
      have finalDepth : (depth' : ℤ) = (intermediate : ℤ) + expressionBracketHeight tail := by
        rw [depthEq]
        dsimp only [height]
        rw [expression_height_cons] at latest
        omega
      have rest := (ih _ _ _ _).mpr ⟨chain,tailOk,finalDepth⟩
      simpa only [expressionScan,step,Option.bind_some] using rest

def ExpressionAdjacentTokens (first second : ExpressionToken) : Prop :=
  expressionTokenExpectsOperandAfter first = expressionTokenStartsOperand second

def ExpressionAdjacentPairs : List ExpressionToken → Prop
  | first :: second :: rest => ExpressionAdjacentTokens first second ∧ ExpressionAdjacentPairs (second :: rest)
  | _ => True

def expressionTrailingNeed (first : ExpressionToken) : List ExpressionToken → Bool
  | [] => expressionTokenExpectsOperandAfter first
  | next :: rest => expressionTrailingNeed next rest

theorem expression_chain_endpoints (first : ExpressionToken) (tail : List ExpressionToken) (waiting endNeed : Bool) :
    ExpressionTokenChain (first :: tail) waiting endNeed ↔
      waiting = expressionTokenStartsOperand first ∧ ExpressionAdjacentPairs (first :: tail) ∧
        expressionTrailingNeed first tail = endNeed := by
  induction tail generalizing first waiting with
  | nil => simp [ExpressionTokenChain,ExpressionAdjacentPairs,expressionTrailingNeed]
  | cons next rest ih =>
    change (waiting = expressionTokenStartsOperand first ∧
      ExpressionTokenChain (next :: rest) (expressionTokenExpectsOperandAfter first) endNeed) ↔ _
    rw [ih]
    simp only [ExpressionAdjacentPairs,ExpressionAdjacentTokens,expressionTrailingNeed,and_assoc]

def TextbookWellFormedExpression (word : List ExpressionToken) : Prop :=
  match word with
  | [] => False
  | first :: tail =>
    expressionTokenStartsOperand first = true ∧ expressionTrailingNeed first tail = false ∧
      ExpressionPrefixDepthOK 0 word ∧ expressionBracketHeight word = 0 ∧ ExpressionAdjacentPairs word

/-- Math Workspace anchor: h-d8ce2816c23399d1 (textbook_well_formed_iff_scan). -/
theorem textbook_well_formed_iff_scan (word : List ExpressionToken) :
    TextbookWellFormedExpression word ↔ WellFormedExpression word := by
  cases word with
  | nil =>
    change False ↔ some ((0,true) : ExpressionScanState) = some (0,false)
    simp
  | cons first tail =>
    unfold WellFormedExpression
    rw [expression_scan_textual_conditions,expression_chain_endpoints]
    change (expressionTokenStartsOperand first = true ∧ expressionTrailingNeed first tail = false ∧
      ExpressionPrefixDepthOK 0 (first :: tail) ∧ expressionBracketHeight (first :: tail) = 0 ∧
      ExpressionAdjacentPairs (first :: tail)) ↔ _
    constructor
    · rintro ⟨firstOk,lastOk,depth,height,adjacent⟩
      exact ⟨⟨firstOk.symm,adjacent,lastOk⟩,depth,by simpa using height.symm⟩
    · rintro ⟨⟨firstOk,adjacent,lastOk⟩,depth,height⟩
      exact ⟨firstOk.symm,lastOk,depth,by simpa using height.symm,adjacent⟩

theorem expression_lexical_starts (token : ExpressionToken) :
    expressionTokenStartsOperand token = true ↔ token = atom ∨ token = openParen := by cases token <;> decide

theorem expression_lexical_ends (token : ExpressionToken) :
    expressionTokenExpectsOperandAfter token = false ↔ token = atom ∨ token = closeParen := by cases token <;> decide

theorem expression_lexical_neighbor_conditions (first second : ExpressionToken) :
    ExpressionAdjacentTokens first second ↔
      ((first = atom ∨ first = closeParen) → second = plus ∨ second = times ∨ second = closeParen) ∧
      ((first = openParen ∨ first = plus ∨ first = times) → second = atom ∨ second = openParen) := by
  unfold ExpressionAdjacentTokens
  cases first <;> cases second <;> decide

/-- Math Workspace anchor: h-d8ce2816c23399d1 (expression_outer_by_height). -/
theorem expression_outer_by_height {token : ExpressionToken} {word : List ExpressionToken}
    (valid : WellFormedExpression word) :
    HasOuterExpressionOperator token word ↔
      ExpressionOperator token ∧ ∃ before after, word = before ++ token :: after ∧ expressionBracketHeight before = 0 := by
  constructor
  · rintro ⟨op,before,after,wordEq,lex⟩
    have height := (expression_scan_textual_conditions before 0 0 true false).mp lex
    exact ⟨op,before,after,wordEq,by simpa using height.2.2.symm⟩
  · rintro ⟨op,before,after,rfl,height⟩
    unfold WellFormedExpression at valid
    rw [expression_scan_append] at valid
    cases first : expressionScan before (0,true) with
    | none => simp [first] at valid
    | some state =>
      obtain ⟨depth,waiting⟩ := state
      have conditions := (expression_scan_textual_conditions before 0 depth true waiting).mp first
      have depthZero : depth = 0 := by simpa [height] using conditions.2.2
      subst depth
      have ready : waiting = false := by
        cases waiting
        · rfl
        · rcases op with rfl | rfl <;> simp [first,expressionScan,expressionScanStep] at valid
      subst waiting
      exact ⟨op,before,after,rfl,first⟩

theorem expression_trailing_need_last (first : ExpressionToken) (tail : List ExpressionToken) :
    expressionTrailingNeed first tail = expressionTokenExpectsOperandAfter ((first :: tail).getLast (by simp)) := by
  induction tail generalizing first with
  | nil => rfl
  | cons next rest ih => exact ih next

def HasTextbookOuterExpressionOperator (token : ExpressionToken) (word : List ExpressionToken) : Prop :=
  ExpressionOperator token ∧
    ∃ before after, word = before ++ token :: after ∧ expressionBracketHeight before = 0

/-- Math Workspace anchor: h-8a7b42018cbe44ff (textbook_precedence_tree_profile). -/
theorem textbook_precedence_tree_profile (level : ExpressionLevel) (word : List ExpressionToken) :
    (∃! tree : PrecedenceTree level, tree.yield = word) ↔ TextbookWellFormedExpression word ∧
      match level with
      | .expr => True
      | .term => ¬ HasTextbookOuterExpressionOperator plus word
      | .factor => ¬ HasTextbookOuterExpressionOperator plus word ∧ ¬ HasTextbookOuterExpressionOperator times word := by
  rw [precedence_unique_tree_iff,textbook_well_formed_iff_scan]
  constructor
  · rintro ⟨valid,restriction⟩
    refine ⟨valid,?_⟩
    cases level with
    | expr => exact trivial
    | term => exact fun exposed => restriction ((expression_outer_by_height valid).mpr exposed)
    | factor => exact ⟨fun exposed => restriction.1 ((expression_outer_by_height valid).mpr exposed),
        fun exposed => restriction.2 ((expression_outer_by_height valid).mpr exposed)⟩
  · rintro ⟨valid,restriction⟩
    refine ⟨valid,?_⟩
    cases level with
    | expr => exact trivial
    | term => exact fun exposed => restriction ((expression_outer_by_height valid).mp exposed)
    | factor => exact ⟨fun exposed => restriction.1 ((expression_outer_by_height valid).mp exposed),
        fun exposed => restriction.2 ((expression_outer_by_height valid).mp exposed)⟩

theorem textbook_precedence_expression_language (word : List ExpressionToken) :
    word ∈ precedenceExpressionGrammar.language ↔ TextbookWellFormedExpression word :=
  (precedence_expression_language word).trans (textbook_well_formed_iff_scan word).symm

end MathLibrary.MathematicalComputerScience.ContextFree
