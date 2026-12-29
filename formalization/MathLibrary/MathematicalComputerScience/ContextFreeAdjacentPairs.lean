import MathLibrary.MathematicalComputerScience.ContextFreeTwoChainGrammars

/-! The two adjacent (a^i b^i) and (b^k c^k) blocks have uniquely determined trees. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

private def initialLetter (rightSide : Bool) : Fin 3 := if rightSide then 1 else 0
private def finalLetter (rightSide : Bool) : Fin 3 := if rightSide then 2 else 1

abbrev adjacentPairGrammar : ContextFreeGrammar (Fin 3) :=
  pairChainGrammar (fun rightSide => [initialLetter rightSide]) (fun rightSide => [finalLetter rightSide])

def adjacentPairLanguage : Language (Fin 3) := {word | ∃ i k : ℕ, word = threeBlockWord i (i+k) k}

private def adjacentPairLeaf (rightSide : Bool) :
    ParseTree adjacentPairGrammar (.nonterminal (some rightSide)) :=
  ParseTree.production (g := adjacentPairGrammar) (some rightSide) [] (by cases rightSide <;> decide) .nil

private def adjacentPairWrap (rightSide : Bool)
    (child : ParseTree adjacentPairGrammar (.nonterminal (some rightSide))) :
    ParseTree adjacentPairGrammar (.nonterminal (some rightSide)) :=
  ParseTree.production (g := adjacentPairGrammar) (some rightSide)
    [.terminal (initialLetter rightSide),.nonterminal (some rightSide),.terminal (finalLetter rightSide)]
    (by cases rightSide <;> decide)
    (.cons (.terminal (initialLetter rightSide)) (.cons child (.cons (.terminal (finalLetter rightSide)) .nil)))

private def adjacentPairJoin (left : ParseTree adjacentPairGrammar (.nonterminal (some false)))
    (right : ParseTree adjacentPairGrammar (.nonterminal (some true))) :
    ParseTree adjacentPairGrammar (.nonterminal none) :=
  ParseTree.production (g := adjacentPairGrammar) none [.nonterminal (some false),.nonterminal (some true)] (by decide)
    (.cons left (.cons right .nil))

private theorem block_tree_cases (side : Bool) (tree : ParseTree adjacentPairGrammar (.nonterminal (some side))) :
    tree = adjacentPairLeaf side ∨ ∃ child, tree = adjacentPairWrap side child := by
  cases tree with
  | production _ rhs present forest =>
    have shapes : ∀ side : Bool, ∀ r ∈ adjacentPairGrammar.rules, r.input = some side →
        r.output = [] ∨ r.output = [.terminal (initialLetter side),.nonterminal (some side),
          .terminal (finalLetter side)] := by decide
    rcases shapes side ⟨some side,rhs⟩ present rfl with empty | wraps
    · change rhs = [] at empty
      subst rhs
      cases forest
      exact Or.inl rfl
    · change rhs = [.terminal (initialLetter side),.nonterminal (some side),.terminal (finalLetter side)] at wraps
      subst rhs
      cases forest with
      | cons first remainder =>
        cases first
        cases remainder with
        | cons child remainder =>
          cases remainder with
          | cons last empty =>
            cases last
            cases empty
            exact Or.inr ⟨child,rfl⟩

private theorem adjacent_root_cases (tree : ParseTree adjacentPairGrammar (.nonterminal none)) :
    ∃ left right, tree = adjacentPairJoin left right := by
  cases tree with
  | production _ rhs present forest =>
    have onlyJoin : ∀ r ∈ adjacentPairGrammar.rules,
        r.input = none → r.output = [.nonterminal (some false),.nonterminal (some true)] := by decide
    have matching := onlyJoin ⟨none,rhs⟩ present rfl
    change rhs = [.nonterminal (some false),.nonterminal (some true)] at matching
    subst rhs
    cases forest with
    | cons first rest =>
      cases rest with
      | cons second empty =>
        cases empty
        exact ⟨first,second,rfl⟩

private def adjacentBalancedBlock (side : Bool) :
    ℕ → ParseTree adjacentPairGrammar (.nonterminal (some side))
  | 0 => adjacentPairLeaf side
  | n+1 => adjacentPairWrap side (adjacentBalancedBlock side n)

def adjacentPairTree (i k : ℕ) : ParseTree adjacentPairGrammar (.nonterminal none) :=
  adjacentPairJoin (adjacentBalancedBlock false i) (adjacentBalancedBlock true k)

private theorem balanced_block_is_iteration (side : Bool) (tree : ParseTree adjacentPairGrammar (.nonterminal (some side))) :
    ∃ n, tree = adjacentBalancedBlock side n := by
  have bySize (n : ℕ) : ∀ (t : ParseTree adjacentPairGrammar (.nonterminal (some side))),
      t.rules.length ≤ n → ∃ m, t = adjacentBalancedBlock side m := by
    induction n using Nat.strong_induction_on with
    | h n smaller =>
      intro t size
      rcases block_tree_cases side t with rfl | ⟨child,rfl⟩
      · exact ⟨0,rfl⟩
      · simp only [adjacentPairWrap,ParseTree.rules,ParseForest.rules,List.nil_append,List.append_nil,
          List.length_cons] at size
        obtain ⟨m,rfl⟩ := smaller child.rules.length (by omega) child le_rfl
        exact ⟨m+1,rfl⟩
  exact bySize tree.rules.length tree le_rfl

/-- Math Workspace anchor: h-4656491cd6fd8214 (adjacent_pair_tree_description). -/
theorem adjacent_pair_tree_description (tree : ParseTree adjacentPairGrammar (.nonterminal none)) :
    ∃ i k, tree = adjacentPairTree i k := by
  obtain ⟨left,right,rfl⟩ := adjacent_root_cases tree
  obtain ⟨i,rfl⟩ := balanced_block_is_iteration false left
  obtain ⟨k,rfl⟩ := balanced_block_is_iteration true right
  exact ⟨i,k,rfl⟩

private theorem balanced_block_yield (side : Bool) (n : ℕ) :
    (adjacentBalancedBlock side n).yield = List.replicate n (initialLetter side) ++ List.replicate n (finalLetter side) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change initialLetter side :: ((adjacentBalancedBlock side n).yield ++ [finalLetter side]) = _
    rw [ih,List.replicate_succ,List.replicate_succ',List.cons_append,List.append_assoc]

theorem adjacent_pair_tree_yield (i k : ℕ) : (adjacentPairTree i k).yield = threeBlockWord i (i+k) k := by
  change (adjacentBalancedBlock false i).yield ++ ((adjacentBalancedBlock true k).yield ++ []) = _
  rw [List.append_nil,balanced_block_yield,balanced_block_yield]
  simp only [threeBlockWord,initialLetter,finalLetter,Bool.false_eq_true,if_false,if_true,List.replicate_add,List.append_assoc]

/-- Math Workspace anchor: h-4656491cd6fd8214 (adjacent_pair_grammar_exact). -/
theorem adjacent_pair_grammar_exact : adjacentPairGrammar.language = adjacentPairLanguage := by
  ext word
  rw [language_iff_parse_tree]
  constructor
  · rintro ⟨tree,rfl⟩
    obtain ⟨i,k,rfl⟩ := adjacent_pair_tree_description tree
    exact ⟨i,k,adjacent_pair_tree_yield i k⟩
  · rintro ⟨i,k,rfl⟩
    exact ⟨adjacentPairTree i k,adjacent_pair_tree_yield i k⟩

/-- Math Workspace anchor: h-4656491cd6fd8214 (adjacent_pair_grammar_unambiguous). -/
theorem adjacent_pair_grammar_unambiguous : Unambiguous adjacentPairGrammar := by
  intro first second equal
  obtain ⟨i,k,rfl⟩ := adjacent_pair_tree_description first
  obtain ⟨j,l,rfl⟩ := adjacent_pair_tree_description second
  rw [adjacent_pair_tree_yield,adjacent_pair_tree_yield] at equal
  have firstBlocks := congrArg (List.count (0 : Fin 3)) equal
  have lastBlocks := congrArg (List.count (2 : Fin 3)) equal
  rw [three_block_count_first,three_block_count_first] at firstBlocks
  rw [three_block_count_last,three_block_count_last] at lastBlocks
  subst j
  subst l
  rfl

/-- Math Workspace anchor: h-4656491cd6fd8214 (adjacent_pair_empty_tree). -/
theorem adjacent_pair_empty_tree :
    (adjacentPairTree 0 0).yield = [] ∧
    (adjacentPairTree 0 0).rules = [⟨none,[.nonterminal (some false),.nonterminal (some true)]⟩,
      ⟨some false,[]⟩,⟨some true,[]⟩] ∧
    ∀ tree : ParseTree adjacentPairGrammar (.nonterminal none), tree.yield = [] → tree = adjacentPairTree 0 0 := by
  refine ⟨rfl,rfl,?_⟩
  intro tree empty
  exact adjacent_pair_grammar_unambiguous tree (adjacentPairTree 0 0) empty

end MathLibrary.MathematicalComputerScience.ContextFree
