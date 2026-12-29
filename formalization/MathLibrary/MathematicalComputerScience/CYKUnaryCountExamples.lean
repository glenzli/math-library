import MathLibrary.MathematicalComputerScience.ContextFreeCatalanTrees

/-! The unary parse-count chart examples in Chapter 7. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

def catalanSplitTree (left right : ℕ) : ParseTree catalanGrammar (.nonterminal false) :=
  binaryTree (catalanBinaryRule false) (unaryCatalanTree true (unaryRightComb left))
    (unaryCatalanTree true (unaryRightComb right))

def CatalanRootSplit (tree : ParseTree catalanGrammar (.nonterminal false)) (left right : ℕ) : Prop :=
  ∃ a b : ParseTree catalanGrammar (.nonterminal true),
    tree = binaryTree (catalanBinaryRule false) a b ∧ a.yield.length = left ∧ b.yield.length = right

theorem catalanSplitTree_split (left right : ℕ) :
    CatalanRootSplit (catalanSplitTree left right) (left+1) (right+1) := by
  refine ⟨_,_,rfl,?_,?_⟩ <;>
    rw [unaryCatalanTree_yield,List.length_replicate,unaryRightComb_nodes]

/-- Math Workspace anchor: h-b032443c1accd326 (unary_cyk_aaa_count). -/
theorem unary_cyk_aaa_count :
    Nat.card {tree : ParseTree catalanGrammar (.nonterminal true) // tree.yield = [()]} = 1 ∧
    Nat.card {tree : ParseTree catalanGrammar (.nonterminal true) // tree.yield = [(),()]} = 1 ∧
    Nat.card {tree : ParseTree catalanGrammar (.nonterminal false) // tree.yield = [(),(),()]} = 1*1+1*1 :=
  ⟨(unary_catalan_parse_count true 0).trans catalan_zero,
    (unary_catalan_parse_count true 1).trans catalan_one,
    (unary_catalan_parse_count false 2).trans catalan_two⟩

/-- Math Workspace anchor: h-b032443c1accd326 (unary_cyk_aaa_two_root_splits). -/
theorem unary_cyk_aaa_two_root_splits :
    CatalanRootSplit (catalanSplitTree 0 1) 1 2 ∧ CatalanRootSplit (catalanSplitTree 1 0) 2 1 ∧
    (catalanSplitTree 0 1).yield = [(),(),()] ∧ (catalanSplitTree 1 0).yield = [(),(),()] ∧
    (catalanSplitTree 0 1).rules.length = 5 ∧ (catalanSplitTree 1 0).rules.length = 5 ∧
    catalanSplitTree 0 1 ≠ catalanSplitTree 1 0 := by
  refine ⟨catalanSplitTree_split 0 1,catalanSplitTree_split 1 0,rfl,rfl,rfl,rfl,?_⟩
  intro equal
  have same := congrArg ParseTree.binaryShape equal
  exact (by decide : (catalanSplitTree 0 1).binaryShape ≠ (catalanSplitTree 1 0).binaryShape) same

/-- Math Workspace anchor: h-0e9467024645ba32 (unary_cyk_five_count). -/
theorem unary_cyk_five_count :
    Nat.card {tree : ParseTree catalanGrammar (.nonterminal false) //
      tree.yield = [(),(),(),(),()]} = 14 := by
  rw [show ([(),(),(),(),()] : List Unit) = List.replicate (4+1) () from rfl,unary_catalan_parse_count]
  rw [show (4 : ℕ) = 3+1 from rfl,catalan_succ]
  norm_num [Fin.sum_univ_succ,catalan_zero,catalan_one,catalan_two,catalan_three]

/-- Math Workspace anchor: h-0e9467024645ba32 (unary_cyk_five_root_splits). -/
theorem unary_cyk_five_root_splits :
    CatalanRootSplit (catalanSplitTree 0 3) 1 4 ∧ CatalanRootSplit (catalanSplitTree 2 1) 3 2 ∧
    (catalanSplitTree 0 3).yield = [(),(),(),(),()] ∧
    (catalanSplitTree 2 1).yield = [(),(),(),(),()] := by
  exact ⟨catalanSplitTree_split 0 3,catalanSplitTree_split 2 1,rfl,rfl⟩

end MathLibrary.MathematicalComputerScience.ContextFree
