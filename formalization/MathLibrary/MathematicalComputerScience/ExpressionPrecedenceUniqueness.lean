import MathLibrary.MathematicalComputerScience.ExpressionPrecedenceLanguage

/-! At each nonterminal level the last exposed operator fixes the whole ordered tree. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

open ExpressionToken

private def UniquePrecedenceParse (level : ExpressionLevel) (w : List ExpressionToken) : Prop :=
  ∀ first second : PrecedenceTree level, first.yield = w → second.yield = w → first = second

private theorem expression_binary_parts_shorter {left right w : List ExpressionToken} {token : ExpressionToken}
    (reads : left ++ token :: right = w) : left.length < w.length ∧ right.length < w.length := by
  have lengths := congrArg List.length reads
  simp only [List.length_append,List.length_cons] at lengths
  omega

/-- Math Workspace anchor: h-8a7b42018cbe44ff (precedence_parse_unique). -/
theorem precedence_parse_unique {level : ExpressionLevel} (first second : PrecedenceTree level)
    (same : first.yield = second.yield) : first = second := by
  have byLength (n : ℕ) : ∀ w : List ExpressionToken, w.length ≤ n →
      UniquePrecedenceParse .factor w ∧ UniquePrecedenceParse .term w ∧ UniquePrecedenceParse .expr w := by
    induction n using Nat.strong_induction_on with
    | h n smaller =>
      intro w size
      have factorUnique : UniquePrecedenceParse .factor w := by
        intro first second firstWord secondWord
        rcases precedence_factor_cases first with ⟨a,rfl⟩ | rfl
        · rcases precedence_factor_cases second with ⟨b,rfl⟩ | rfl
          · have same := firstWord.trans secondWord.symm
            rw [precedence_paren_yield,precedence_paren_yield] at same
            have sameInside := List.append_cancel_right (List.cons.inj same).2
            have short : a.yield.length < n := by
              rw [precedence_paren_yield] at firstWord
              have length := congrArg List.length firstWord
              simp only [List.length_cons,List.length_append] at length
              omega
            have sameTree := (smaller _ short _ le_rfl).2.2 a b rfl sameInside.symm
            exact congrArg precedenceParenTree sameTree
          · have conflict := firstWord.trans secondWord.symm
            simp at conflict
        · rcases precedence_factor_cases second with ⟨b,rfl⟩ | rfl
          · have conflict := firstWord.trans secondWord.symm
            simp at conflict
          · rfl
      have termUnique : UniquePrecedenceParse .term w := by
        intro first second firstWord secondWord
        rcases precedence_term_cases first with ⟨l,r,rfl⟩ | ⟨a,rfl⟩
        · rcases precedence_term_cases second with ⟨s,t,rfl⟩ | ⟨b,rfl⟩
          · rw [precedence_multiply_yield] at firstWord secondWord
            have leftOk := (precedence_tree_yield_admissible l).1
            have otherOk := (precedence_tree_yield_admissible s).1
            have rightFree := (precedence_tree_yield_admissible r).2.2
            have otherFree := (precedence_tree_yield_admissible t).2.2
            obtain ⟨leftEqual,rightEqual⟩ := last_outer_expression_split_unique (Or.inr rfl)
              leftOk otherOk rightFree otherFree (firstWord.trans secondWord.symm)
            have bounds := expression_binary_parts_shorter firstWord
            have sameLeft := (smaller _ (bounds.1.trans_le size) _ le_rfl).2.1 l s rfl leftEqual.symm
            have sameRight := (smaller _ (bounds.2.trans_le size) _ le_rfl).1 r t rfl rightEqual.symm
            rw [sameLeft,sameRight]
          · have exposed : HasOuterExpressionOperator times w := ⟨Or.inr rfl,l.yield,r.yield,
              firstWord.symm.trans (precedence_multiply_yield l r),(precedence_tree_yield_admissible l).1⟩
            rw [← secondWord,precedence_term_factor_yield] at exposed
            exact ((precedence_tree_yield_admissible b).2.2 exposed).elim
        · rcases precedence_term_cases second with ⟨s,t,rfl⟩ | ⟨b,rfl⟩
          · have exposed : HasOuterExpressionOperator times w := ⟨Or.inr rfl,s.yield,t.yield,
              secondWord.symm.trans (precedence_multiply_yield s t),(precedence_tree_yield_admissible s).1⟩
            rw [← firstWord,precedence_term_factor_yield] at exposed
            exact ((precedence_tree_yield_admissible a).2.2 exposed).elim
          · rw [precedence_term_factor_yield] at firstWord secondWord
            exact congrArg precedenceTermFactorTree (factorUnique a b firstWord secondWord)
      have exprUnique : UniquePrecedenceParse .expr w := by
        intro first second firstWord secondWord
        rcases precedence_expr_cases first with ⟨l,r,rfl⟩ | ⟨a,rfl⟩
        · rcases precedence_expr_cases second with ⟨s,t,rfl⟩ | ⟨b,rfl⟩
          · rw [precedence_add_yield] at firstWord secondWord
            have leftOk := (precedence_tree_yield_admissible l).1
            have otherOk := (precedence_tree_yield_admissible s).1
            have rightFree := (precedence_tree_yield_admissible r).2
            have otherFree := (precedence_tree_yield_admissible t).2
            obtain ⟨leftEqual,rightEqual⟩ := last_outer_expression_split_unique (Or.inl rfl)
              leftOk otherOk rightFree otherFree (firstWord.trans secondWord.symm)
            have bounds := expression_binary_parts_shorter firstWord
            have sameLeft := (smaller _ (bounds.1.trans_le size) _ le_rfl).2.2 l s rfl leftEqual.symm
            have sameRight := (smaller _ (bounds.2.trans_le size) _ le_rfl).2.1 r t rfl rightEqual.symm
            rw [sameLeft,sameRight]
          · have exposed : HasOuterExpressionOperator plus w := ⟨Or.inl rfl,l.yield,r.yield,
              firstWord.symm.trans (precedence_add_yield l r),(precedence_tree_yield_admissible l).1⟩
            rw [← secondWord,precedence_expr_term_yield] at exposed
            exact ((precedence_tree_yield_admissible b).2 exposed).elim
        · rcases precedence_expr_cases second with ⟨s,t,rfl⟩ | ⟨b,rfl⟩
          · have exposed : HasOuterExpressionOperator plus w := ⟨Or.inl rfl,s.yield,t.yield,
              secondWord.symm.trans (precedence_add_yield s t),(precedence_tree_yield_admissible s).1⟩
            rw [← firstWord,precedence_expr_term_yield] at exposed
            exact ((precedence_tree_yield_admissible a).2 exposed).elim
          · rw [precedence_expr_term_yield] at firstWord secondWord
            exact congrArg precedenceExprTermTree (termUnique a b firstWord secondWord)
      exact ⟨factorUnique,termUnique,exprUnique⟩
  have all := byLength first.yield.length first.yield le_rfl
  cases level with
  | expr => exact all.2.2 first second rfl same.symm
  | term => exact all.2.1 first second rfl same.symm
  | factor => exact all.1 first second rfl same.symm

theorem precedence_unique_tree_iff (level : ExpressionLevel) (w : List ExpressionToken) :
    (∃! t : PrecedenceTree level, t.yield = w) ↔ PrecedenceAdmissible level w := by
  constructor
  · rintro ⟨tree,rfl,_⟩
    exact precedence_tree_yield_admissible tree
  · intro valid
    obtain ⟨tree,reads⟩ := precedence_tree_exists valid
    exact ⟨tree,reads,fun other otherReads => precedence_parse_unique other tree (otherReads.trans reads.symm)⟩

theorem precedence_expression_unambiguous : Unambiguous precedenceExpressionGrammar :=
  precedence_parse_unique

end MathLibrary.MathematicalComputerScience.ContextFree
