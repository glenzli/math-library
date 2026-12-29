import MathLibrary.MathematicalComputerScience.ContextFreeExpressionAmbiguity

/-! The six real productions of the layered expression grammar and their tree inverses. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

inductive ExpressionLevel
  | expr | term | factor
  deriving DecidableEq

abbrev precedenceAddRule : ContextFreeRule ExpressionToken ExpressionLevel :=
  ⟨.expr,[.nonterminal .expr,.terminal .plus,.nonterminal .term]⟩
abbrev precedenceExprTermRule : ContextFreeRule ExpressionToken ExpressionLevel :=
  ⟨.expr,[.nonterminal .term]⟩
abbrev precedenceMultiplyRule : ContextFreeRule ExpressionToken ExpressionLevel :=
  ⟨.term,[.nonterminal .term,.terminal .times,.nonterminal .factor]⟩
abbrev precedenceTermFactorRule : ContextFreeRule ExpressionToken ExpressionLevel :=
  ⟨.term,[.nonterminal .factor]⟩
abbrev precedenceParenRule : ContextFreeRule ExpressionToken ExpressionLevel :=
  ⟨.factor,[.terminal .openParen,.nonterminal .expr,.terminal .closeParen]⟩
abbrev precedenceAtomRule : ContextFreeRule ExpressionToken ExpressionLevel :=
  ⟨.factor,[.terminal .atom]⟩

abbrev precedenceExpressionGrammar : ContextFreeGrammar ExpressionToken where
  NT := ExpressionLevel
  initial := .expr
  rules := {precedenceAddRule,precedenceExprTermRule,precedenceMultiplyRule,precedenceTermFactorRule,
    precedenceParenRule,precedenceAtomRule}

abbrev PrecedenceTree (level : ExpressionLevel) := ParseTree precedenceExpressionGrammar (.nonterminal level)

def precedenceAddTree (left : PrecedenceTree .expr) (right : PrecedenceTree .term) : PrecedenceTree .expr :=
  ParseTree.production (g := precedenceExpressionGrammar) .expr precedenceAddRule.output (by decide)
    (.cons left (.cons (ParseTree.terminal (g := precedenceExpressionGrammar) ExpressionToken.plus) (.cons right .nil)))

def precedenceExprTermTree (tree : PrecedenceTree .term) : PrecedenceTree .expr :=
  ParseTree.production (g := precedenceExpressionGrammar) .expr precedenceExprTermRule.output (by decide) (.cons tree .nil)

def precedenceMultiplyTree (left : PrecedenceTree .term) (right : PrecedenceTree .factor) : PrecedenceTree .term :=
  ParseTree.production (g := precedenceExpressionGrammar) .term precedenceMultiplyRule.output (by decide)
    (.cons left (.cons (ParseTree.terminal (g := precedenceExpressionGrammar) ExpressionToken.times) (.cons right .nil)))

def precedenceTermFactorTree (tree : PrecedenceTree .factor) : PrecedenceTree .term :=
  ParseTree.production (g := precedenceExpressionGrammar) .term precedenceTermFactorRule.output (by decide) (.cons tree .nil)

def precedenceParenTree (tree : PrecedenceTree .expr) : PrecedenceTree .factor :=
  ParseTree.production (g := precedenceExpressionGrammar) .factor precedenceParenRule.output (by decide)
    (.cons (ParseTree.terminal (g := precedenceExpressionGrammar) ExpressionToken.openParen)
      (.cons tree (.cons (ParseTree.terminal (g := precedenceExpressionGrammar) ExpressionToken.closeParen) .nil)))

def precedenceAtomTree : PrecedenceTree .factor :=
  ParseTree.production (g := precedenceExpressionGrammar) .factor precedenceAtomRule.output (by decide)
    (.cons (ParseTree.terminal (g := precedenceExpressionGrammar) ExpressionToken.atom) .nil)

@[simp] theorem precedence_add_yield (left : PrecedenceTree .expr) (right : PrecedenceTree .term) :
    (precedenceAddTree left right).yield = left.yield ++ .plus :: right.yield := by
  change left.yield ++ .plus :: (right.yield ++ []) = _
  rw [List.append_nil]

@[simp] theorem precedence_expr_term_yield (tree : PrecedenceTree .term) :
    (precedenceExprTermTree tree).yield = tree.yield := by
  change tree.yield ++ [] = _
  rw [List.append_nil]

@[simp] theorem precedence_multiply_yield (left : PrecedenceTree .term) (right : PrecedenceTree .factor) :
    (precedenceMultiplyTree left right).yield = left.yield ++ .times :: right.yield := by
  change left.yield ++ .times :: (right.yield ++ []) = _
  rw [List.append_nil]

@[simp] theorem precedence_term_factor_yield (tree : PrecedenceTree .factor) :
    (precedenceTermFactorTree tree).yield = tree.yield := by
  change tree.yield ++ [] = _
  rw [List.append_nil]

@[simp] theorem precedence_paren_yield (tree : PrecedenceTree .expr) :
    (precedenceParenTree tree).yield = .openParen :: (tree.yield ++ [.closeParen]) := rfl

@[simp] theorem precedence_atom_yield : precedenceAtomTree.yield = [.atom] := rfl

theorem precedence_expr_cases (tree : PrecedenceTree .expr) :
    (∃ left right, tree = precedenceAddTree left right) ∨
      (∃ term, tree = precedenceExprTermTree term) := by
  cases tree with
  | production _ rhs present children =>
    have shapes : ∀ r ∈ precedenceExpressionGrammar.rules, r.input = .expr →
        r.output = precedenceAddRule.output ∨ r.output = precedenceExprTermRule.output := by decide
    rcases shapes ⟨.expr,rhs⟩ present rfl with plus | promotes
    · change rhs = [.nonterminal .expr,.terminal .plus,.nonterminal .term] at plus
      subst rhs
      cases children with
      | cons left children =>
        cases children with
        | cons op children =>
          cases op
          cases children with
          | cons right last =>
            cases last
            exact Or.inl ⟨left,right,rfl⟩
    · change rhs = [.nonterminal .term] at promotes
      subst rhs
      cases children with
      | cons term last =>
        cases last
        exact Or.inr ⟨term,rfl⟩

theorem precedence_term_cases (tree : PrecedenceTree .term) :
    (∃ left right, tree = precedenceMultiplyTree left right) ∨
      (∃ factor, tree = precedenceTermFactorTree factor) := by
  cases tree with
  | production _ rhs present children =>
    have shapes : ∀ r ∈ precedenceExpressionGrammar.rules, r.input = .term →
        r.output = precedenceMultiplyRule.output ∨ r.output = precedenceTermFactorRule.output := by decide
    rcases shapes ⟨.term,rhs⟩ present rfl with mul | promotes
    · change rhs = [.nonterminal .term,.terminal .times,.nonterminal .factor] at mul
      subst rhs
      cases children with
      | cons left children =>
        cases children with
        | cons op children =>
          cases op
          cases children with
          | cons right last =>
            cases last
            exact Or.inl ⟨left,right,rfl⟩
    · change rhs = [.nonterminal .factor] at promotes
      subst rhs
      cases children with
      | cons factor last =>
        cases last
        exact Or.inr ⟨factor,rfl⟩

theorem precedence_factor_cases (tree : PrecedenceTree .factor) :
    (∃ inside, tree = precedenceParenTree inside) ∨ tree = precedenceAtomTree := by
  cases tree with
  | production _ rhs present children =>
    have shapes : ∀ r ∈ precedenceExpressionGrammar.rules, r.input = .factor →
        r.output = precedenceParenRule.output ∨ r.output = precedenceAtomRule.output := by decide
    rcases shapes ⟨.factor,rhs⟩ present rfl with paren | atom
    · change rhs = [.terminal .openParen,.nonterminal .expr,.terminal .closeParen] at paren
      subst rhs
      cases children with
      | cons opening children =>
        cases opening
        cases children with
        | cons inside children =>
          cases children with
          | cons closing last =>
            cases closing
            cases last
            exact Or.inl ⟨inside,rfl⟩
    · change rhs = [.terminal .atom] at atom
      subst rhs
      cases children with
      | cons token last =>
        cases token
        cases last
        exact Or.inr rfl

end MathLibrary.MathematicalComputerScience.ContextFree
