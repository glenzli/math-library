import MathLibrary.MathematicalComputerScience.ContextFreeLeftmostDerivations

/-! The two different root rules and leftmost paths of the flat expression grammar. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

inductive ExpressionToken
  | atom | plus | times | openParen | closeParen
  deriving DecidableEq

abbrev flatAtomRule : ContextFreeRule ExpressionToken Unit := ⟨(),[.terminal .atom]⟩
abbrev flatPlusRule : ContextFreeRule ExpressionToken Unit :=
  ⟨(),[.nonterminal (),.terminal .plus,.nonterminal ()]⟩
abbrev flatTimesRule : ContextFreeRule ExpressionToken Unit :=
  ⟨(),[.nonterminal (),.terminal .times,.nonterminal ()]⟩
abbrev flatParenRule : ContextFreeRule ExpressionToken Unit :=
  ⟨(),[.terminal .openParen,.nonterminal (),.terminal .closeParen]⟩

abbrev flatExpressionGrammar : ContextFreeGrammar ExpressionToken where
  NT := Unit
  initial := ()
  rules := {flatAtomRule,flatPlusRule,flatTimesRule,flatParenRule}

abbrev FlatExpressionTree := ParseTree flatExpressionGrammar (.nonterminal ())

def flatAtomTree : FlatExpressionTree :=
  ParseTree.production (g := flatExpressionGrammar) () flatAtomRule.output (by decide) (.cons (ParseTree.terminal (g := flatExpressionGrammar) ExpressionToken.atom) .nil)

def flatPlusTree (left right : FlatExpressionTree) : FlatExpressionTree :=
  ParseTree.production (g := flatExpressionGrammar) () flatPlusRule.output (by decide)
    (.cons left (.cons (ParseTree.terminal (g := flatExpressionGrammar) ExpressionToken.plus) (.cons right .nil)))

def flatTimesTree (left right : FlatExpressionTree) : FlatExpressionTree :=
  ParseTree.production (g := flatExpressionGrammar) () flatTimesRule.output (by decide)
    (.cons left (.cons (ParseTree.terminal (g := flatExpressionGrammar) ExpressionToken.times) (.cons right .nil)))

def flatParenTree (inside : FlatExpressionTree) : FlatExpressionTree :=
  ParseTree.production (g := flatExpressionGrammar) () flatParenRule.output (by decide)
    (.cons (ParseTree.terminal (g := flatExpressionGrammar) ExpressionToken.openParen) (.cons inside (.cons (ParseTree.terminal (g := flatExpressionGrammar) ExpressionToken.closeParen) .nil)))

@[simp] theorem flat_atom_yield : flatAtomTree.yield = [.atom] := rfl

@[simp] theorem flat_plus_yield (left right : FlatExpressionTree) :
    (flatPlusTree left right).yield = left.yield ++ .plus :: right.yield := by
  change left.yield ++ .plus :: (right.yield ++ []) = _
  rw [List.append_nil]

@[simp] theorem flat_times_yield (left right : FlatExpressionTree) :
    (flatTimesTree left right).yield = left.yield ++ .times :: right.yield := by
  change left.yield ++ .times :: (right.yield ++ []) = _
  rw [List.append_nil]

@[simp] theorem flat_paren_yield (inside : FlatExpressionTree) :
    (flatParenTree inside).yield = .openParen :: (inside.yield ++ [.closeParen]) := rfl

def additionAtRoot : FlatExpressionTree := flatPlusTree flatAtomTree (flatTimesTree flatAtomTree flatAtomTree)

def multiplicationAtRoot : FlatExpressionTree := flatTimesTree (flatPlusTree flatAtomTree flatAtomTree) flatAtomTree

def mixedOperatorWord : List ExpressionToken := [.atom,.plus,.atom,.times,.atom]

/-- Math Workspace anchor: h-c66a12d75e34043d (flat_two_expression_trees). -/
theorem flat_two_expression_trees :
    additionAtRoot.yield = mixedOperatorWord ∧ multiplicationAtRoot.yield = mixedOperatorWord ∧
      additionAtRoot.rules.head? = some flatPlusRule ∧ multiplicationAtRoot.rules.head? = some flatTimesRule ∧
      additionAtRoot ≠ multiplicationAtRoot := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro equal
  have root := congrArg (fun tree : FlatExpressionTree => tree.rules.head?) equal
  exact (by decide : some flatPlusRule ≠ some flatTimesRule) root

/-- Math Workspace anchor: h-c66a12d75e34043d (flat_two_expression_leftmost_paths). -/
theorem flat_two_expression_leftmost_paths :
    LeftmostPath flatExpressionGrammar [.nonterminal ()]
      [flatPlusRule,flatAtomRule,flatTimesRule,flatAtomRule,flatAtomRule] (mixedOperatorWord.map Symbol.terminal) ∧
    LeftmostPath flatExpressionGrammar [.nonterminal ()]
      [flatTimesRule,flatPlusRule,flatAtomRule,flatAtomRule,flatAtomRule] (mixedOperatorWord.map Symbol.terminal) :=
  ⟨additionAtRoot.cursor.toPath,multiplicationAtRoot.cursor.toPath⟩

/-- Math Workspace anchor: h-c66a12d75e34043d (flat_expression_ambiguous). -/
theorem flat_expression_ambiguous : ¬ Unambiguous flatExpressionGrammar := by
  intro unique
  have trees := flat_two_expression_trees
  exact trees.2.2.2.2 (unique additionAtRoot multiplicationAtRoot (trees.1.trans trees.2.1.symm))

end MathLibrary.MathematicalComputerScience.ContextFree
