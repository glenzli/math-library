import MathLibrary.MathematicalComputerScience.ContextFreeCrossedBlocks

/-! The matched outer and inner blocks come from an actual two-variable grammar. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

abbrev nestedBlockGrammar : ContextFreeGrammar (Fin 4) where
  NT := Bool
  initial := false
  rules := {⟨false,[.terminal 0,.nonterminal false,.terminal 3]⟩,⟨false,[.nonterminal true]⟩,
    ⟨true,[.terminal 1,.nonterminal true,.terminal 2]⟩,⟨true,[]⟩}

def nestedInnerEmpty : ParseTree nestedBlockGrammar (.nonterminal true) :=
  ParseTree.production (g := nestedBlockGrammar) true [] (by decide) .nil

def nestedInnerWrap (tree : ParseTree nestedBlockGrammar (.nonterminal true)) :
    ParseTree nestedBlockGrammar (.nonterminal true) :=
  ParseTree.production (g := nestedBlockGrammar) true [.terminal 1,.nonterminal true,.terminal 2] (by decide)
    (.cons (.terminal 1) (.cons tree (.cons (.terminal 2) .nil)))

def nestedOuterBase (tree : ParseTree nestedBlockGrammar (.nonterminal true)) :
    ParseTree nestedBlockGrammar (.nonterminal false) :=
  ParseTree.production (g := nestedBlockGrammar) false [.nonterminal true] (by decide) (.cons tree .nil)

def nestedOuterWrap (tree : ParseTree nestedBlockGrammar (.nonterminal false)) :
    ParseTree nestedBlockGrammar (.nonterminal false) :=
  ParseTree.production (g := nestedBlockGrammar) false [.terminal 0,.nonterminal false,.terminal 3] (by decide)
    (.cons (.terminal 0) (.cons tree (.cons (.terminal 3) .nil)))

private theorem nested_inner_cases (tree : ParseTree nestedBlockGrammar (.nonterminal true)) :
    tree = nestedInnerEmpty ∨ ∃ inner, tree = nestedInnerWrap inner := by
  cases tree with
  | production _ rhs present children =>
    have forms : ∀ r ∈ nestedBlockGrammar.rules, r.input = true →
        r.output = [] ∨ r.output = [.terminal 1,.nonterminal true,.terminal 2] := by decide
    rcases forms ⟨true,rhs⟩ present rfl with rhsEq | rhsEq
    · change rhs = [] at rhsEq
      subst rhs
      cases children
      exact Or.inl rfl
    · change rhs = [.terminal 1,.nonterminal true,.terminal 2] at rhsEq
      subst rhs
      cases children with
      | cons first rest =>
        cases first
        cases rest with
        | cons inner rest =>
          cases rest with
          | cons last rest =>
            cases last
            cases rest
            exact Or.inr ⟨inner,rfl⟩

private theorem nested_outer_cases (tree : ParseTree nestedBlockGrammar (.nonterminal false)) :
    (∃ inner, tree = nestedOuterBase inner) ∨ ∃ outer, tree = nestedOuterWrap outer := by
  cases tree with
  | production _ rhs present children =>
    have forms : ∀ r ∈ nestedBlockGrammar.rules, r.input = false →
        r.output = [.nonterminal true] ∨ r.output = [.terminal 0,.nonterminal false,.terminal 3] := by decide
    rcases forms ⟨false,rhs⟩ present rfl with rhsEq | rhsEq
    · change rhs = [.nonterminal true] at rhsEq
      subst rhs
      cases children with
      | cons inner empty =>
        cases empty
        exact Or.inl ⟨inner,rfl⟩
    · change rhs = [.terminal 0,.nonterminal false,.terminal 3] at rhsEq
      subst rhs
      cases children with
      | cons first rest =>
        cases first
        cases rest with
        | cons outer rest =>
          cases rest with
          | cons last rest =>
            cases last
            cases rest
            exact Or.inr ⟨outer,rfl⟩

def nestedInnerTree : ℕ → ParseTree nestedBlockGrammar (.nonterminal true)
  | 0 => nestedInnerEmpty
  | j+1 => nestedInnerWrap (nestedInnerTree j)

def nestedOuterTree (j : ℕ) : ℕ → ParseTree nestedBlockGrammar (.nonterminal false)
  | 0 => nestedOuterBase (nestedInnerTree j)
  | i+1 => nestedOuterWrap (nestedOuterTree j i)

theorem nested_inner_is_iterated (tree : ParseTree nestedBlockGrammar (.nonterminal true)) :
    ∃ j, tree = nestedInnerTree j := by
  have bySize (n : ℕ) : ∀ (t : ParseTree nestedBlockGrammar (.nonterminal true)),
      t.rules.length ≤ n → ∃ j, t = nestedInnerTree j := by
    induction n using Nat.strong_induction_on with
    | h n smaller =>
      intro t size
      rcases nested_inner_cases t with rfl | ⟨inner,rfl⟩
      · exact ⟨0,rfl⟩
      · simp only [nestedInnerWrap,ParseTree.rules,ParseForest.rules,List.nil_append,List.append_nil,
          List.length_cons] at size
        obtain ⟨j,rfl⟩ := smaller inner.rules.length (by omega) inner le_rfl
        exact ⟨j+1,rfl⟩
  exact bySize tree.rules.length tree le_rfl

theorem nested_outer_is_iterated (tree : ParseTree nestedBlockGrammar (.nonterminal false)) :
    ∃ i j, tree = nestedOuterTree j i := by
  have bySize (n : ℕ) : ∀ (t : ParseTree nestedBlockGrammar (.nonterminal false)),
      t.rules.length ≤ n → ∃ i j, t = nestedOuterTree j i := by
    induction n using Nat.strong_induction_on with
    | h n smaller =>
      intro t size
      rcases nested_outer_cases t with ⟨inner,rfl⟩ | ⟨outer,rfl⟩
      · obtain ⟨j,rfl⟩ := nested_inner_is_iterated inner
        exact ⟨0,j,rfl⟩
      · simp only [nestedOuterWrap,ParseTree.rules,ParseForest.rules,List.nil_append,List.append_nil,
          List.length_cons] at size
        obtain ⟨i,j,rfl⟩ := smaller outer.rules.length (by omega) outer le_rfl
        exact ⟨i+1,j,rfl⟩
  exact bySize tree.rules.length tree le_rfl

theorem nested_inner_tree_yield (j : ℕ) :
    (nestedInnerTree j).yield = List.replicate j 1 ++ List.replicate j 2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change 1 :: ((nestedInnerTree j).yield ++ [2]) = List.replicate (j+1) 1 ++ List.replicate (j+1) 2
    rw [ih,List.replicate_succ,List.replicate_succ',List.cons_append,List.append_assoc]

theorem nested_outer_tree_yield (i j : ℕ) : (nestedOuterTree j i).yield = fourBlockWord i j j i := by
  induction i with
  | zero => simpa only [nestedOuterTree,nestedOuterBase,ParseTree.yield,ParseForest.yield,List.append_nil,
      fourBlockWord,List.replicate_zero,List.nil_append] using nested_inner_tree_yield j
  | succ i ih =>
    change 0 :: ((nestedOuterTree j i).yield ++ [3]) = fourBlockWord (i+1) j j (i+1)
    rw [ih]
    unfold fourBlockWord
    rw [List.replicate_succ,List.replicate_succ',List.cons_append]
    simp only [List.cons_append,List.append_assoc]

def nestedBlockLanguage : Language (Fin 4) := {word | ∃ i j : ℕ, word = fourBlockWord i j j i}

/-- Math Workspace anchor: h-21036f629866e2a7 (nested_block_grammar_exact). -/
theorem nested_block_grammar_exact : nestedBlockGrammar.language = nestedBlockLanguage := by
  ext word
  rw [language_iff_parse_tree]
  constructor
  · rintro ⟨tree,rfl⟩
    obtain ⟨i,j,rfl⟩ := nested_outer_is_iterated tree
    exact ⟨i,j,nested_outer_tree_yield i j⟩
  · rintro ⟨i,j,rfl⟩
    exact ⟨nestedOuterTree j i,nested_outer_tree_yield i j⟩

end MathLibrary.MathematicalComputerScience.ContextFree
