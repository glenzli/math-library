import MathLibrary.MathematicalComputerScience.ExpressionPrecedenceUniqueness

/-! Expressive equivalence of the flat and precedence grammars, with different ambiguity. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

open ExpressionToken

private theorem flat_expression_tree_cases (tree : FlatExpressionTree) :
    tree = flatAtomTree ∨ (∃ left right, tree = flatPlusTree left right) ∨
      (∃ left right, tree = flatTimesTree left right) ∨ (∃ inside, tree = flatParenTree inside) := by
  cases tree with
  | production _ rhs present children =>
    have shape : ∀ r ∈ flatExpressionGrammar.rules,
        r.output = flatAtomRule.output ∨ r.output = flatPlusRule.output ∨
          r.output = flatTimesRule.output ∨ r.output = flatParenRule.output := by decide
    rcases shape ⟨(),rhs⟩ present with atomRhs | plusRhs | timesRhs | parenRhs
    · change rhs = [.terminal .atom] at atomRhs
      subst rhs
      cases children with
      | cons leaf rest =>
        cases leaf
        cases rest
        exact Or.inl rfl
    · change rhs = [.nonterminal (),.terminal .plus,.nonterminal ()] at plusRhs
      subst rhs
      cases children with
      | cons left rest =>
        cases rest with
        | cons middle rest =>
          cases middle
          cases rest with
          | cons right empty =>
            cases empty
            exact Or.inr (Or.inl ⟨left,right,rfl⟩)
    · change rhs = [.nonterminal (),.terminal .times,.nonterminal ()] at timesRhs
      subst rhs
      cases children with
      | cons left rest =>
        cases rest with
        | cons middle rest =>
          cases middle
          cases rest with
          | cons right empty =>
            cases empty
            exact Or.inr (Or.inr (Or.inl ⟨left,right,rfl⟩))
    · change rhs = [.terminal .openParen,.nonterminal (),.terminal .closeParen] at parenRhs
      subst rhs
      cases children with
      | cons first rest =>
        cases first
        cases rest with
        | cons middle rest =>
          cases rest with
          | cons last empty =>
            cases last
            cases empty
            exact Or.inr (Or.inr (Or.inr ⟨middle,rfl⟩))

theorem flat_expression_yield_well_formed (tree : FlatExpressionTree) : WellFormedExpression tree.yield := by
  have bySize (n : ℕ) : ∀ tree : FlatExpressionTree, tree.rules.length ≤ n → WellFormedExpression tree.yield := by
    induction n using Nat.strong_induction_on with
    | h n smaller =>
      intro tree bound
      rcases flat_expression_tree_cases tree with rfl | ⟨left,right,rfl⟩ | ⟨left,right,rfl⟩ | ⟨inside,rfl⟩
      · exact expression_wellformed_atom
      · have smallerTrees : left.rules.length < n ∧ right.rules.length < n := by
          simp only [flatPlusTree,ParseTree.rules,ParseForest.rules,List.nil_append,List.append_nil,
            List.length_append,List.length_cons] at bound
          omega
        rw [flat_plus_yield]
        exact expression_wellformed_join (smaller _ smallerTrees.1 left le_rfl)
          (smaller _ smallerTrees.2 right le_rfl) (Or.inl rfl)
      · have smallerTrees : left.rules.length < n ∧ right.rules.length < n := by
          simp only [flatTimesTree,ParseTree.rules,ParseForest.rules,List.nil_append,List.append_nil,
            List.length_append,List.length_cons] at bound
          omega
        rw [flat_times_yield]
        exact expression_wellformed_join (smaller _ smallerTrees.1 left le_rfl)
          (smaller _ smallerTrees.2 right le_rfl) (Or.inr rfl)
      · have smallerTree : inside.rules.length < n := by
          simp only [flatParenTree,ParseTree.rules,ParseForest.rules,List.nil_append,List.append_nil,
            List.length_cons] at bound
          omega
        rw [flat_paren_yield]
        exact expression_wellformed_wrap (smaller _ smallerTree inside le_rfl)
  exact bySize tree.rules.length tree le_rfl

/-- Math Workspace anchor: h-b0d4e0208f52bbe6 (precedence_tree_to_flat). -/
theorem precedence_tree_to_flat {level : ExpressionLevel} (tree : PrecedenceTree level) :
    ∃ flat : FlatExpressionTree, flat.yield = tree.yield := by
  have bySize (n : ℕ) : ∀ (level : ExpressionLevel) (tree : PrecedenceTree level), tree.rules.length ≤ n →
      ∃ flat : FlatExpressionTree, flat.yield = tree.yield := by
    induction n using Nat.strong_induction_on with
    | h n smaller =>
      intro level tree bound
      cases level with
      | expr =>
        rcases precedence_expr_cases tree with ⟨left,right,rfl⟩ | ⟨term,rfl⟩
        · have small : left.rules.length < n ∧ right.rules.length < n := by
            simp only [precedenceAddTree,ParseTree.rules,ParseForest.rules,List.nil_append,List.append_nil,
              List.length_append,List.length_cons] at bound
            omega
          obtain ⟨l,readsLeft⟩ := smaller _ small.1 .expr left le_rfl
          obtain ⟨r,readsRight⟩ := smaller _ small.2 .term right le_rfl
          exact ⟨flatPlusTree l r,by rw [flat_plus_yield,precedence_add_yield,readsLeft,readsRight]⟩
        · have small : term.rules.length < n := by
            simp only [precedenceExprTermTree,ParseTree.rules,ParseForest.rules,List.append_nil,List.length_cons] at bound
            omega
          rw [precedence_expr_term_yield]
          exact smaller _ small .term term le_rfl
      | term =>
        rcases precedence_term_cases tree with ⟨left,right,rfl⟩ | ⟨factor,rfl⟩
        · have small : left.rules.length < n ∧ right.rules.length < n := by
            simp only [precedenceMultiplyTree,ParseTree.rules,ParseForest.rules,List.nil_append,List.append_nil,
              List.length_append,List.length_cons] at bound
            omega
          obtain ⟨l,readsLeft⟩ := smaller _ small.1 .term left le_rfl
          obtain ⟨r,readsRight⟩ := smaller _ small.2 .factor right le_rfl
          exact ⟨flatTimesTree l r,by rw [flat_times_yield,precedence_multiply_yield,readsLeft,readsRight]⟩
        · have small : factor.rules.length < n := by
            simp only [precedenceTermFactorTree,ParseTree.rules,ParseForest.rules,List.append_nil,List.length_cons] at bound
            omega
          rw [precedence_term_factor_yield]
          exact smaller _ small .factor factor le_rfl
      | factor =>
        rcases precedence_factor_cases tree with ⟨inside,rfl⟩ | rfl
        · have small : inside.rules.length < n := by
            simp only [precedenceParenTree,ParseTree.rules,ParseForest.rules,List.nil_append,List.append_nil,
              List.length_cons] at bound
            omega
          obtain ⟨flat,reads⟩ := smaller _ small .expr inside le_rfl
          exact ⟨flatParenTree flat,by rw [flat_paren_yield,precedence_paren_yield,reads]⟩
        · exact ⟨flatAtomTree,rfl⟩
  exact bySize tree.rules.length level tree le_rfl

/-- Math Workspace anchor: h-b0d4e0208f52bbe6 (flat_and_precedence_generate_same). -/
theorem flat_and_precedence_generate_same : flatExpressionGrammar.language = precedenceExpressionGrammar.language := by
  ext word
  constructor
  · intro member
    obtain ⟨tree,rfl⟩ := (language_iff_parse_tree _).mp member
    exact (precedence_expression_language tree.yield).mpr (flat_expression_yield_well_formed tree)
  · intro member
    obtain ⟨tree,rfl⟩ := (language_iff_parse_tree _).mp member
    exact (language_iff_parse_tree _).mpr (precedence_tree_to_flat tree)

theorem mixed_operator_word_precedence_unique : ∃! t : PrecedenceTree .expr, t.yield = mixedOperatorWord :=
  (precedence_unique_tree_iff _ _).mpr ⟨by unfold WellFormedExpression; decide,trivial⟩

/-- Math Workspace anchor: h-b0d4e0208f52bbe6 (same_language_different_ambiguity). -/
theorem same_language_different_ambiguity :
    flatExpressionGrammar.language = precedenceExpressionGrammar.language ∧
      ¬ Unambiguous flatExpressionGrammar ∧ Unambiguous precedenceExpressionGrammar :=
  ⟨flat_and_precedence_generate_same,flat_expression_ambiguous,precedence_expression_unambiguous⟩

end MathLibrary.MathematicalComputerScience.ContextFree
