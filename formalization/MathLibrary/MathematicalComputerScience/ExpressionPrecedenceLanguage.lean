import MathLibrary.MathematicalComputerScience.ContextFreeExpressionPrecedence
import MathLibrary.MathematicalComputerScience.ExpressionFactors

/-! Which well-formed words each of the three nonterminal levels generates. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

open ExpressionToken

def PrecedenceAdmissible (level : ExpressionLevel) (word : List ExpressionToken) : Prop :=
  WellFormedExpression word ∧
    match level with
    | .expr => True
    | .term => ¬ HasOuterExpressionOperator plus word
    | .factor => ¬ HasOuterExpressionOperator plus word ∧ ¬ HasOuterExpressionOperator times word

theorem precedence_tree_yield_admissible {level : ExpressionLevel} (tree : PrecedenceTree level) :
    PrecedenceAdmissible level tree.yield := by
  have bySize (n : ℕ) : ∀ (level : ExpressionLevel) (t : PrecedenceTree level),
      t.rules.length ≤ n → PrecedenceAdmissible level t.yield := by
    induction n using Nat.strong_induction_on with
    | h n smaller =>
      intro level t size
      cases level with
      | expr =>
        rcases precedence_expr_cases t with ⟨left,right,rfl⟩ | ⟨term,rfl⟩
        · have bounds : left.rules.length < n ∧ right.rules.length < n := by
            simp only [precedenceAddTree,ParseTree.rules,ParseForest.rules,List.nil_append,List.append_nil,
              List.length_append,List.length_cons] at size
            omega
          have leftOk := (smaller _ bounds.1 .expr left le_rfl).1
          have rightOk := (smaller _ bounds.2 .term right le_rfl).1
          rw [precedence_add_yield]
          exact ⟨expression_wellformed_join leftOk rightOk (Or.inl rfl),trivial⟩
        · have bound : term.rules.length < n := by
            simp only [precedenceExprTermTree,ParseTree.rules,ParseForest.rules,List.append_nil,List.length_cons] at size
            omega
          rw [precedence_expr_term_yield]
          exact ⟨(smaller _ bound .term term le_rfl).1,trivial⟩
      | term =>
        rcases precedence_term_cases t with ⟨left,right,rfl⟩ | ⟨factor,rfl⟩
        · have bounds : left.rules.length < n ∧ right.rules.length < n := by
            simp only [precedenceMultiplyTree,ParseTree.rules,ParseForest.rules,List.nil_append,List.append_nil,
              List.length_append,List.length_cons] at size
            omega
          obtain ⟨leftOk,leftFree⟩ := smaller _ bounds.1 .term left le_rfl
          obtain ⟨rightOk,rightFree,_⟩ := smaller _ bounds.2 .factor right le_rfl
          rw [precedence_multiply_yield]
          refine ⟨expression_wellformed_join leftOk rightOk (Or.inr rfl),?_⟩
          intro exposed
          rcases outer_operator_join_cases leftOk (Or.inr rfl) exposed with earlier | same | later
          · exact leftFree earlier
          · cases same
          · exact rightFree later
        · have bound : factor.rules.length < n := by
            simp only [precedenceTermFactorTree,ParseTree.rules,ParseForest.rules,List.append_nil,List.length_cons] at size
            omega
          rw [precedence_term_factor_yield]
          obtain ⟨word,noPlus,_⟩ := smaller _ bound .factor factor le_rfl
          exact ⟨word,noPlus⟩
      | factor =>
        rcases precedence_factor_cases t with ⟨inside,rfl⟩ | rfl
        · have bound : inside.rules.length < n := by
            simp only [precedenceParenTree,ParseTree.rules,ParseForest.rules,List.nil_append,List.append_nil,
              List.length_cons] at size
            omega
          have insideOk := (smaller _ bound .expr inside le_rfl).1
          rw [precedence_paren_yield]
          exact ⟨expression_wellformed_wrap insideOk,wrapped_expression_has_no_outer_operator insideOk,
            wrapped_expression_has_no_outer_operator insideOk⟩
        · rw [precedence_atom_yield]
          exact ⟨expression_wellformed_atom,atom_has_no_outer_operator,atom_has_no_outer_operator⟩
  exact bySize tree.rules.length level tree le_rfl

theorem precedence_tree_exists {level : ExpressionLevel} {word : List ExpressionToken}
    (valid : PrecedenceAdmissible level word) : ∃ tree : PrecedenceTree level, tree.yield = word := by
  classical
  have byLength (n : ℕ) : ∀ w : List ExpressionToken, w.length ≤ n →
      (PrecedenceAdmissible .factor w → ∃ tree : PrecedenceTree .factor, tree.yield = w) ∧
      (PrecedenceAdmissible .term w → ∃ tree : PrecedenceTree .term, tree.yield = w) ∧
      (PrecedenceAdmissible .expr w → ∃ tree : PrecedenceTree .expr, tree.yield = w) := by
    induction n using Nat.strong_induction_on with
    | h n smaller =>
      intro w size
      have asFactor : PrecedenceAdmissible .factor w → ∃ tree : PrecedenceTree .factor, tree.yield = w := by
        rintro ⟨well,noPlus,noTimes⟩
        rcases expression_factor_alternatives well noPlus noTimes with rfl | ⟨inside,rfl,insideOk⟩
        · exact ⟨precedenceAtomTree,rfl⟩
        · have bound : inside.length < n := by
            simp only [List.length_cons,List.length_append] at size
            omega
          obtain ⟨tree,reads⟩ := (smaller _ bound inside le_rfl).2.2 ⟨insideOk,trivial⟩
          exact ⟨precedenceParenTree tree,by rw [precedence_paren_yield,reads]⟩
      have asTerm : PrecedenceAdmissible .term w → ∃ tree : PrecedenceTree .term, tree.yield = w := by
        rintro ⟨well,noPlus⟩
        by_cases hasTimes : HasOuterExpressionOperator times w
        · obtain ⟨left,right,rfl,leftOk,rightOk,lastTimes⟩ := last_outer_expression_operator well hasTimes
          have noPlusLeft : ¬ HasOuterExpressionOperator plus left := fun exposed =>
            noPlus (outer_operator_in_prefix exposed (times :: right))
          have noPlusRight : ¬ HasOuterExpressionOperator plus right := fun exposed =>
            noPlus (outer_operator_in_right leftOk (Or.inr rfl) exposed)
          simp only [List.length_append,List.length_cons] at size
          obtain ⟨l,leftWord⟩ := (smaller left.length (by omega) left le_rfl).2.1 ⟨leftOk,noPlusLeft⟩
          obtain ⟨r,rightWord⟩ := (smaller right.length (by omega) right le_rfl).1 ⟨rightOk,noPlusRight,lastTimes⟩
          exact ⟨precedenceMultiplyTree l r,by rw [precedence_multiply_yield,leftWord,rightWord]⟩
        · obtain ⟨tree,reads⟩ := asFactor ⟨well,noPlus,hasTimes⟩
          exact ⟨precedenceTermFactorTree tree,(precedence_term_factor_yield tree).trans reads⟩
      have asExpr : PrecedenceAdmissible .expr w → ∃ tree : PrecedenceTree .expr, tree.yield = w := by
        rintro ⟨well,_⟩
        by_cases hasPlus : HasOuterExpressionOperator plus w
        · obtain ⟨left,right,rfl,leftOk,rightOk,lastPlus⟩ := last_outer_expression_operator well hasPlus
          simp only [List.length_append,List.length_cons] at size
          obtain ⟨l,leftWord⟩ := (smaller left.length (by omega) left le_rfl).2.2 ⟨leftOk,trivial⟩
          obtain ⟨r,rightWord⟩ := (smaller right.length (by omega) right le_rfl).2.1 ⟨rightOk,lastPlus⟩
          exact ⟨precedenceAddTree l r,by rw [precedence_add_yield,leftWord,rightWord]⟩
        · obtain ⟨tree,reads⟩ := asTerm ⟨well,hasPlus⟩
          exact ⟨precedenceExprTermTree tree,(precedence_expr_term_yield tree).trans reads⟩
      exact ⟨asFactor,asTerm,asExpr⟩
  have three := byLength word.length word le_rfl
  cases level with
  | expr => exact three.2.2 valid
  | term => exact three.2.1 valid
  | factor => exact three.1 valid

/-- Math Workspace anchor: h-8a7b42018cbe44ff (precedence_tree_yields_iff). -/
theorem precedence_tree_yields_iff (level : ExpressionLevel) (word : List ExpressionToken) :
    (∃ tree : PrecedenceTree level, tree.yield = word) ↔ PrecedenceAdmissible level word := by
  constructor
  · rintro ⟨tree,rfl⟩
    exact precedence_tree_yield_admissible tree
  · exact precedence_tree_exists

theorem precedence_expression_language (word : List ExpressionToken) :
    word ∈ precedenceExpressionGrammar.language ↔ WellFormedExpression word := by
  rw [language_iff_parse_tree,precedence_tree_yields_iff .expr word]
  exact ⟨And.left,fun h => ⟨h,trivial⟩⟩

end MathLibrary.MathematicalComputerScience.ContextFree
