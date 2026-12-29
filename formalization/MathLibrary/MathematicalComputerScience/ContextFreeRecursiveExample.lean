import MathLibrary.MathematicalComputerScience.ContextFreeDerivationTrees

/-! The recursive grammar with an optional central b in Example 6.12. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

private abbrev R := ContextFreeRule (Fin 3) (Fin 3)

/-- Math Workspace anchor: h-adb892ea48bce3ad (recursiveExampleRules). -/
def recursiveExampleRules : Finset R :=
  {⟨0,[.terminal 0,.nonterminal 0,.nonterminal 2]⟩,⟨0,[.nonterminal 1]⟩,
   ⟨1,[.terminal 1]⟩,⟨1,[]⟩,⟨2,[.terminal 2]⟩}

abbrev recursiveExampleGrammar : ContextFreeGrammar (Fin 3) where
  NT := Fin 3
  initial := 0
  rules := recursiveExampleRules

/-- Math Workspace anchor: h-adb892ea48bce3ad (recursiveExampleWord). -/
def recursiveExampleWord (layers : ℕ) (withB : Bool) : List (Fin 3) :=
  List.replicate layers 0 ++ (if withB then [1] else []) ++ List.replicate layers 2

private theorem recursive_example_wrap (n : ℕ) (withB : Bool) :
    recursiveExampleWord (n+1) withB = 0 :: (recursiveExampleWord n withB ++ [2]) := by
  simp only [recursiveExampleWord,List.replicate_succ (n := n) (a := (0 : Fin 3)),
    List.replicate_succ' (n := n) (a := (2 : Fin 3)),List.cons_append,List.append_assoc]

private abbrev OldTree (label : Fin 3) := ParseTree recursiveExampleGrammar (.nonterminal label)

private def recursiveExampleB : OldTree 2 :=
  ParseTree.production (g := recursiveExampleGrammar) 2 [.terminal 2] (by decide) (.cons (.terminal 2) .nil)

private def recursiveExampleA (withB : Bool) : OldTree 1 :=
  if withB then ParseTree.production (g := recursiveExampleGrammar) 1 [.terminal 1] (by decide) (.cons (.terminal 1) .nil)
  else ParseTree.production (g := recursiveExampleGrammar) 1 [] (by decide) .nil

private def recursiveExampleWrap (inside : OldTree 0) : OldTree 0 :=
  ParseTree.production (g := recursiveExampleGrammar) 0 [.terminal 0,.nonterminal 0,.nonterminal 2] (by decide)
    (.cons (.terminal 0) (.cons inside (.cons recursiveExampleB .nil)))

def recursiveExampleTree : ℕ → Bool → OldTree 0
  | 0, withB => ParseTree.production (g := recursiveExampleGrammar) 0 [.nonterminal 1] (by decide) (.cons (recursiveExampleA withB) .nil)
  | n+1, withB => recursiveExampleWrap (recursiveExampleTree n withB)

/-- Math Workspace anchor: h-adb892ea48bce3ad (recursive_example_tree_yield). -/
theorem recursive_example_tree_yield (layers : ℕ) (withB : Bool) :
    (recursiveExampleTree layers withB).yield = recursiveExampleWord layers withB := by
  induction layers with
  | zero => cases withB <;> rfl
  | succ n ih =>
    rw [recursive_example_wrap,recursiveExampleTree]
    change 0 :: ((recursiveExampleTree n withB).yield ++ [2]) = _
    rw [ih]

private theorem recursive_example_a_only (tree : OldTree 1) : ∃ withB, tree = recursiveExampleA withB := by
  cases tree with
  | production _ rhs present forest =>
    have shape : rhs = [.terminal 1] ∨ rhs = [] := by
      change (⟨1,rhs⟩ : R) ∈ recursiveExampleRules at present
      simp only [recursiveExampleRules,Finset.mem_insert,Finset.mem_singleton,ContextFreeRule.mk.injEq] at present
      rcases present with ⟨wrong,_⟩ | ⟨wrong,_⟩ | ⟨_,eq⟩ | ⟨_,eq⟩ | ⟨wrong,_⟩
      · exact (by decide : (1 : Fin 3) ≠ 0) wrong |>.elim
      · exact (by decide : (1 : Fin 3) ≠ 0) wrong |>.elim
      · exact Or.inl eq
      · exact Or.inr eq
      · exact (by decide : (1 : Fin 3) ≠ 2) wrong |>.elim
    rcases shape with rfl | rfl
    · cases forest with
      | cons leaf tail =>
        cases leaf
        cases tail
        exact ⟨true,rfl⟩
    · cases forest
      exact ⟨false,rfl⟩

private theorem recursive_example_b_only (tree : OldTree 2) : tree = recursiveExampleB := by
  cases tree with
  | production _ rhs present forest =>
    have shape : rhs = [.terminal 2] := by
      change (⟨2,rhs⟩ : R) ∈ recursiveExampleRules at present
      simp only [recursiveExampleRules,Finset.mem_insert,Finset.mem_singleton,ContextFreeRule.mk.injEq] at present
      rcases present with ⟨wrong,_⟩ | ⟨wrong,_⟩ | ⟨wrong,_⟩ | ⟨wrong,_⟩ | ⟨_,eq⟩
      · exact (by decide : (2 : Fin 3) ≠ 0) wrong |>.elim
      · exact (by decide : (2 : Fin 3) ≠ 0) wrong |>.elim
      · exact (by decide : (2 : Fin 3) ≠ 1) wrong |>.elim
      · exact (by decide : (2 : Fin 3) ≠ 1) wrong |>.elim
      · exact eq
    subst rhs
    cases forest with
    | cons leaf tail =>
      cases leaf
      cases tail
      rfl

private theorem recursive_example_root_cases (tree : OldTree 0) :
    (∃ withB, tree = recursiveExampleTree 0 withB) ∨
      ∃ inside, tree = recursiveExampleWrap inside := by
  cases tree with
  | production _ rhs present forest =>
    have shape : rhs = [.terminal 0,.nonterminal 0,.nonterminal 2] ∨ rhs = [.nonterminal 1] := by
      change (⟨0,rhs⟩ : R) ∈ recursiveExampleRules at present
      simp only [recursiveExampleRules,Finset.mem_insert,Finset.mem_singleton,ContextFreeRule.mk.injEq] at present
      rcases present with ⟨_,eq⟩ | ⟨_,eq⟩ | ⟨wrong,_⟩ | ⟨wrong,_⟩ | ⟨wrong,_⟩
      · exact Or.inl eq
      · exact Or.inr eq
      · exact (by decide : (0 : Fin 3) ≠ 1) wrong |>.elim
      · exact (by decide : (0 : Fin 3) ≠ 1) wrong |>.elim
      · exact (by decide : (0 : Fin 3) ≠ 2) wrong |>.elim
    rcases shape with rfl | rfl
    · cases forest with
      | cons opening rest =>
        cases opening
        cases rest with
        | cons inside tail =>
          cases tail with
          | cons closing finish =>
            cases finish
            rw [recursive_example_b_only closing]
            exact Or.inr ⟨inside,rfl⟩
    · cases forest with
      | cons center tail =>
        cases tail
        obtain ⟨withB,rfl⟩ := recursive_example_a_only center
        exact Or.inl ⟨withB,rfl⟩

/-- Math Workspace anchor: h-adb892ea48bce3ad (recursive_example_tree_form). -/
theorem recursive_example_tree_form (tree : OldTree 0) :
    ∃ layers withB, tree = recursiveExampleTree layers withB := by
  have bounded (size : ℕ) (tree : OldTree 0) (limit : tree.rules.length ≤ size) :
      ∃ layers withB, tree = recursiveExampleTree layers withB := by
    induction size using Nat.strong_induction_on generalizing tree with
    | h size smaller =>
      obtain ⟨withB,shape⟩ | ⟨inside,rfl⟩ := recursive_example_root_cases tree
      · exact ⟨0,withB,shape⟩
      · have small : inside.rules.length < size := by
          simp only [recursiveExampleWrap,ParseTree.rules,ParseForest.rules,List.length_cons,List.length_append] at limit
          omega
        obtain ⟨layers,withB,rfl⟩ := smaller _ small inside le_rfl
        exact ⟨layers+1,withB,rfl⟩
  exact bounded tree.rules.length tree le_rfl

/-- Math Workspace anchor: h-adb892ea48bce3ad (recursive_example_language). -/
theorem recursive_example_language :
    recursiveExampleGrammar.language = {word | ∃ layers withB, word = recursiveExampleWord layers withB} := by
  ext word
  rw [language_iff_parse_tree]
  constructor
  · rintro ⟨tree,rfl⟩
    obtain ⟨layers,withB,rfl⟩ := recursive_example_tree_form tree
    exact ⟨layers,withB,recursive_example_tree_yield layers withB⟩
  · rintro ⟨layers,withB,rfl⟩
    exact ⟨recursiveExampleTree layers withB,recursive_example_tree_yield layers withB⟩

end MathLibrary.MathematicalComputerScience.ContextFree
