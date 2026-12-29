import MathLibrary.MathematicalComputerScience.ExpressionPrecedenceUniqueness
import MathLibrary.MathematicalComputerScience.ExpressionTextualConditions

/-! The four specified words and the full leftmost trace from the fifth chapter. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

open ExpressionToken

def expressionExerciseWord : List ExpressionToken :=
  [atom,times,openParen,atom,plus,atom,closeParen,plus,atom]

def missingOperatorWord : List ExpressionToken :=
  [atom,openParen,atom,plus,atom,closeParen]

def missingOperandWord : List ExpressionToken :=
  [atom,plus,openParen,atom,times,closeParen]

def missingBracketWord : List ExpressionToken :=
  [atom,times,openParen,atom,plus,atom]

private abbrev termAtom : PrecedenceTree .term := precedenceTermFactorTree precedenceAtomTree
private abbrev exprAtom : PrecedenceTree .expr := precedenceExprTermTree termAtom

def expressionExerciseTree : PrecedenceTree .expr :=
  precedenceAddTree
    (precedenceExprTermTree (precedenceMultiplyTree termAtom (precedenceParenTree (precedenceAddTree exprAtom termAtom))))
    termAtom

theorem expression_exercise_yield : expressionExerciseTree.yield = expressionExerciseWord := rfl

def expressionExerciseTrace : List (ContextFreeRule ExpressionToken ExpressionLevel) :=
  [precedenceAddRule,precedenceExprTermRule,precedenceMultiplyRule,precedenceTermFactorRule,
    precedenceAtomRule,precedenceParenRule,precedenceAddRule,precedenceExprTermRule,precedenceTermFactorRule,
    precedenceAtomRule,precedenceTermFactorRule,precedenceAtomRule,precedenceTermFactorRule,precedenceAtomRule]

theorem expression_exercise_trace_exact : expressionExerciseTree.rules = expressionExerciseTrace := rfl

/-- Math Workspace anchor: h-3cfd9a9e1b5bbe72 (expression_exercise_leftmost). -/
theorem expression_exercise_leftmost :
    LeftmostPath precedenceExpressionGrammar [.nonterminal .expr] expressionExerciseTrace
      (expressionExerciseWord.map Symbol.terminal) :=
  expressionExerciseTree.cursor.toPath

/-- Math Workspace anchor: h-3cfd9a9e1b5bbe72 (expression_exercise_leftmost_unique). -/
theorem expression_exercise_leftmost_unique (trace : List (ContextFreeRule ExpressionToken ExpressionLevel))
    (path : LeftmostPath precedenceExpressionGrammar [.nonterminal .expr] trace
      (expressionExerciseWord.map Symbol.terminal)) : trace = expressionExerciseTrace := by
  let pairing := parseTreeEquivLeftmostPath (g := precedenceExpressionGrammar) .expr expressionExerciseWord
  obtain ⟨⟨tree,reads⟩,exactTrace⟩ := pairing.surjective ⟨trace,path⟩
  have logs := congrArg Subtype.val exactTrace
  change tree.rules = trace at logs
  have sameTree := precedence_parse_unique tree expressionExerciseTree (reads.trans expression_exercise_yield.symm)
  rw [← logs,sameTree,expression_exercise_trace_exact]

/-- Math Workspace anchor: h-3cfd9a9e1b5bbe72 (expression_exercise_classification). -/
theorem expression_exercise_classification :
    expressionExerciseWord ∈ precedenceExpressionGrammar.language ∧
      missingOperatorWord ∉ precedenceExpressionGrammar.language ∧
      missingOperandWord ∉ precedenceExpressionGrammar.language ∧
      missingBracketWord ∉ precedenceExpressionGrammar.language := by
  refine ⟨(language_iff_parse_tree _).mpr ⟨expressionExerciseTree,expression_exercise_yield⟩,?_,?_,?_⟩
  · intro member
    have scanned := (precedence_expression_language _).mp member
    exact (by decide : expressionScan missingOperatorWord (0,true) ≠ some (0,false)) scanned
  · intro member
    have scanned := (precedence_expression_language _).mp member
    exact (by decide : expressionScan missingOperandWord (0,true) ≠ some (0,false)) scanned
  · intro member
    have scanned := (precedence_expression_language _).mp member
    exact (by decide : expressionScan missingBracketWord (0,true) ≠ some (0,false)) scanned

theorem expression_exercise_textual_conditions :
    TextbookWellFormedExpression expressionExerciseWord ∧
      ¬ TextbookWellFormedExpression missingOperatorWord ∧
      ¬ TextbookWellFormedExpression missingOperandWord ∧
      ¬ TextbookWellFormedExpression missingBracketWord := by
  simp only [textbook_well_formed_iff_scan,← precedence_expression_language]
  exact expression_exercise_classification

end MathLibrary.MathematicalComputerScience.ContextFree
