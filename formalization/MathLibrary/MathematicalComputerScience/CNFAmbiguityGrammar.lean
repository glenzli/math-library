import MathLibrary.MathematicalComputerScience.CNFParseGeneratingSeries
import MathLibrary.MathematicalComputerScience.ContextFreeProductiveExamples

/-!
The exercise grammar before and after removing the second rule of A.
Labels 0–7 are S₀, A, B, C, D, E, F, U; letters 0–4 are a, b, c, d, u.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace MathLibrary.MathematicalComputerScience.ContextFree

private def ambiguityBaseRules : Finset (ContextFreeRule (Fin 5) (Fin 8)) :=
  {⟨0,[.nonterminal 1,.nonterminal 2]⟩,⟨0,[.terminal 2]⟩,
   ⟨1,[.nonterminal 3,.nonterminal 4]⟩,⟨2,[.terminal 3]⟩,
   ⟨3,[.terminal 0]⟩,⟨4,[.terminal 1]⟩,⟨5,[.terminal 0]⟩,⟨6,[.terminal 1]⟩,
   ⟨7,[.nonterminal 7,.nonterminal 7]⟩,⟨7,[.terminal 4]⟩}

/-- Math Workspace anchor: h-9ca62b21fbf91af2 (ambiguityRules). -/
def ambiguityRules (extra : Bool) : Finset (ContextFreeRule (Fin 5) (Fin 8)) :=
  if extra then insert ⟨1,[.nonterminal 5,.nonterminal 6]⟩ ambiguityBaseRules
  else ambiguityBaseRules

abbrev ambiguityGrammar (extra : Bool) : ContextFreeGrammar (Fin 5) where
  NT := Fin 8
  initial := 0
  rules := ambiguityRules extra

/-- Math Workspace anchor: h-9ca62b21fbf91af2 (ambiguity_remove_second_branch). -/
theorem ambiguity_remove_second_branch :
    (ambiguityGrammar true).rules.erase ⟨1,[.nonterminal 5,.nonterminal 6]⟩ = (ambiguityGrammar false).rules := by
  decide

private theorem ambiguity_rule_cases (extra : Bool) {rule : ContextFreeRule (Fin 5) (Fin 8)}
    (present : rule ∈ ambiguityRules extra) :
    rule ∈ ambiguityBaseRules ∨
      (extra = true ∧ rule = ⟨1,[.nonterminal 5,.nonterminal 6]⟩) := by
  cases extra <;> simp_all [ambiguityRules,Finset.mem_insert,or_comm]

/-- Math Workspace anchor: h-9ca62b21fbf91af2 (ambiguity_grammar_normal). -/
theorem ambiguity_grammar_normal (extra : Bool) : InChomskyNormalForm (ambiguityGrammar extra) := by
  have fresh : ∀ r ∈ ambiguityRules extra, Symbol.nonterminal (0 : Fin 8) ∉ r.output := by
    intro rule present
    rcases ambiguity_rule_cases extra present with common | ⟨_,rfl⟩
    · simp only [ambiguityBaseRules,Finset.mem_insert,Finset.mem_singleton] at common
      rcases common with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · decide
  refine ⟨fresh,?_⟩
  intro rule present
  rcases ambiguity_rule_cases extra present with common | ⟨_,rfl⟩
  · simp only [ambiguityBaseRules,Finset.mem_insert,Finset.mem_singleton] at common
    rcases common with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr ⟨1,2,rfl⟩)
    · exact Or.inr (Or.inl ⟨2,rfl⟩)
    · exact Or.inr (Or.inr ⟨3,4,rfl⟩)
    · exact Or.inr (Or.inl ⟨3,rfl⟩)
    · exact Or.inr (Or.inl ⟨0,rfl⟩)
    · exact Or.inr (Or.inl ⟨1,rfl⟩)
    · exact Or.inr (Or.inl ⟨0,rfl⟩)
    · exact Or.inr (Or.inl ⟨1,rfl⟩)
    · exact Or.inr (Or.inr ⟨7,7,rfl⟩)
    · exact Or.inr (Or.inl ⟨4,rfl⟩)
  · exact Or.inr (Or.inr ⟨5,6,rfl⟩)

private abbrev AmbiguityTree (extra : Bool) (label : Fin 8) :=
  ParseTree (ambiguityGrammar extra) (.nonterminal label)

private theorem ambiguity_no_empty (extra : Bool) :
    ∀ a, emptyProduction (ambiguityGrammar extra) a ∉ (ambiguityGrammar extra).rules := by
  cases extra <;> decide

private theorem ambiguity_leaf_only (extra : Bool) (a : Fin 8) (letter : Fin 5)
    (onlyLetter : ∀ x, lexicalProduction (ambiguityGrammar extra) a x ∈ (ambiguityGrammar extra).rules → x = letter)
    (noBinary : ∀ b c, binaryProduction (ambiguityGrammar extra) a b c ∉ (ambiguityGrammar extra).rules)
    (tree : AmbiguityTree extra a) : tree.yield = [letter] := by
  rcases cnf_tree_cases (ambiguity_grammar_normal extra) tree with ⟨_,present,_⟩ | ⟨x,present,rfl⟩ |
    ⟨b,c,present,_,_,_⟩
  · exact (ambiguity_no_empty extra _ present).elim
  · rw [lexicalTree_yield,onlyLetter x present]
  · exact (noBinary b c present).elim

private theorem ambiguity_branch_yield (extra : Bool) (tree : AmbiguityTree extra 1) :
    tree.yield = [0,1] := by
  rcases cnf_tree_cases (ambiguity_grammar_normal extra) tree with ⟨_,present,_⟩ | ⟨x,present,_⟩ |
    ⟨b,c,present,left,right,rfl⟩
  · exact (ambiguity_no_empty extra _ present).elim
  · have noLex : ∀ x, lexicalProduction (ambiguityGrammar extra) 1 x ∉ (ambiguityGrammar extra).rules :=
      by cases extra <;> decide
    exact (noLex x present).elim
  · have pairs : ∀ b c, binaryProduction (ambiguityGrammar extra) 1 b c ∈ (ambiguityGrammar extra).rules →
        (b = 3 ∧ c = 4) ∨ (b = 5 ∧ c = 6) := by cases extra <;> decide
    rw [binaryTree_yield]
    rcases pairs b c present with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [ambiguity_leaf_only extra 3 0 (by cases extra <;> decide) (by cases extra <;> decide) left,
          ambiguity_leaf_only extra 4 1 (by cases extra <;> decide) (by cases extra <;> decide) right]
      rfl
    · rw [ambiguity_leaf_only extra 5 0 (by cases extra <;> decide) (by cases extra <;> decide) left,
          ambiguity_leaf_only extra 6 1 (by cases extra <;> decide) (by cases extra <;> decide) right]
      rfl

def ambiguityShort (extra : Bool) : AmbiguityTree extra 0 :=
  lexicalTree (letter := 2) (by cases extra <;> decide)

def ambiguityFirst (extra : Bool) : AmbiguityTree extra 0 :=
  binaryTree (b := 1) (c := 2) (by cases extra <;> decide)
    (binaryTree (b := 3) (c := 4) (by cases extra <;> decide)
      (lexicalTree (letter := 0) (by cases extra <;> decide))
      (lexicalTree (letter := 1) (by cases extra <;> decide)))
    (lexicalTree (letter := 3) (by cases extra <;> decide))

def ambiguitySecond : AmbiguityTree true 0 :=
  binaryTree (b := 1) (c := 2) (by decide)
    (binaryTree (b := 5) (c := 6) (by decide)
      (lexicalTree (letter := 0) (by decide))
      (lexicalTree (letter := 1) (by decide)))
    (lexicalTree (letter := 3) (by decide))

/-- Math Workspace anchor: h-9ca62b21fbf91af2 (ambiguity_at_start). -/
theorem ambiguity_at_start :
    (ambiguityFirst true).yield = [0,1,3] ∧ ambiguitySecond.yield = [0,1,3] ∧
      ambiguityFirst true ≠ ambiguitySecond := by
  refine ⟨rfl,rfl,?_⟩
  intro same
  exact (by decide : (ambiguityFirst true).rules ≠ ambiguitySecond.rules)
    (congrArg ParseTree.rules same)

/-- Math Workspace anchor: h-9ca62b21fbf91af2 (ambiguity_start_language). -/
theorem ambiguity_start_language (extra : Bool) :
    (ambiguityGrammar extra).language = ({[2],[0,1,3]} : Set (List (Fin 5))) := by
  ext word
  change word ∈ (ambiguityGrammar extra).language ↔ word = [2] ∨ word = [0,1,3]
  rw [language_iff_parse_tree]
  constructor
  · rintro ⟨tree,rfl⟩
    rcases cnf_tree_cases (ambiguity_grammar_normal extra) tree with ⟨_,present,_⟩ | ⟨x,present,rfl⟩ |
      ⟨b,c,present,left,right,rfl⟩
    · exact (ambiguity_no_empty extra _ present).elim
    · have onlyC : ∀ x, lexicalProduction (ambiguityGrammar extra) 0 x ∈ (ambiguityGrammar extra).rules →
          x = 2 := by cases extra <;> decide
      exact Or.inl (by rw [lexicalTree_yield,onlyC x present])
    · have onlyAB : ∀ b c, binaryProduction (ambiguityGrammar extra) 0 b c ∈ (ambiguityGrammar extra).rules →
          b = 1 ∧ c = 2 := by cases extra <;> decide
      obtain ⟨rfl,rfl⟩ := onlyAB b c present
      right
      rw [binaryTree_yield,ambiguity_branch_yield extra left,
          ambiguity_leaf_only extra 2 3 (by cases extra <;> decide) (by cases extra <;> decide) right]
      rfl
  · rintro (rfl | rfl)
    · exact ⟨ambiguityShort extra,rfl⟩
    · exact ⟨ambiguityFirst extra,rfl⟩

private def ambiguityULeaf (extra : Bool) : AmbiguityTree extra 7 :=
  lexicalTree (letter := 4) (by cases extra <;> decide)

private def ambiguityUPair (extra : Bool) (left right : AmbiguityTree extra 7) : AmbiguityTree extra 7 :=
  binaryTree (by cases extra <;> decide) left right

/-- Math Workspace anchor: h-9ca62b21fbf91af2 (ambiguity_at_unused_label). -/
theorem ambiguity_at_unused_label (extra : Bool) :
    ∃ first second : AmbiguityTree extra 7, first.yield = [4,4,4] ∧ second.yield = [4,4,4] ∧ first ≠ second := by
  let leaf := ambiguityULeaf extra
  refine ⟨ambiguityUPair extra (ambiguityUPair extra leaf leaf) leaf,
    ambiguityUPair extra leaf (ambiguityUPair extra leaf leaf),rfl,rfl,?_⟩
  intro same
  have different : (ambiguityUPair extra (ambiguityUPair extra leaf leaf) leaf).rules ≠
      (ambiguityUPair extra leaf (ambiguityUPair extra leaf leaf)).rules := by
    cases extra <;> decide
  exact different (congrArg ParseTree.rules same)

private theorem ambiguity_step_preserves_unused (extra : Bool) (rule : ContextFreeRule (Fin 5) (Fin 8))
    (present : rule ∈ (ambiguityGrammar extra).rules) (different : rule.input ≠ 7) :
    Symbol.nonterminal (7 : Fin 8) ∉ rule.output := by
  rcases ambiguity_rule_cases extra present with common | ⟨_,rfl⟩
  · simp only [ambiguityBaseRules,Finset.mem_insert,Finset.mem_singleton] at common
    rcases common with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (different rfl).elim | decide
  · decide

/-- Math Workspace anchor: h-9ca62b21fbf91af2 (ambiguity_label_unreachable). -/
theorem ambiguity_label_unreachable (extra : Bool) :
    ¬ Relation.ReflTransGen (RuleDependency (ambiguityGrammar extra).rules) (0 : Fin 8) 7 := by
  have closed : ∀ a b : Fin 8, RuleDependency (ambiguityGrammar extra).rules a b → a ≠ 7 → b ≠ 7 := by
    intro a b edge different same
    obtain ⟨rule,present,rfl,inOutput⟩ := edge
    subst b
    exact ambiguity_step_preserves_unused extra rule present different inOutput
  have excludes {b : Fin 8} (path : Relation.ReflTransGen (RuleDependency (ambiguityGrammar extra).rules) 0 b) :
      b ≠ 7 := by
    induction path with
    | refl => exact (by decide : (0 : Fin 8) ≠ 7)
    | tail _ step ih => exact closed _ _ step ih
  exact fun path => excludes path rfl

/-- Math Workspace anchor: h-9ca62b21fbf91af2 (ambiguity_label_never_in_derivation). -/
theorem ambiguity_label_never_in_derivation (extra : Bool) {word : List (Symbol (Fin 5) (Fin 8))}
    (path : (ambiguityGrammar extra).Derives [.nonterminal 0] word) :
    Symbol.nonterminal (7 : Fin 8) ∉ word := by
  induction path with
  | refl => exact (by decide : (Symbol.nonterminal 7 : Symbol (Fin 5) (Fin 8)) ∉ [Symbol.nonterminal 0])
  | tail _ step ih =>
    obtain ⟨rule,present,rewrites⟩ := step
    obtain ⟨left,right,rfl,rfl⟩ := rewrites.exists_parts
    have leftClean : Symbol.nonterminal (7 : Fin 8) ∉ left := fun h => ih (by simp [h])
    have rightClean : Symbol.nonterminal (7 : Fin 8) ∉ right := fun h => ih (by simp [h])
    have inputClean : rule.input ≠ 7 := fun h => ih (by simp [h])
    simp [leftClean,rightClean,ambiguity_step_preserves_unused extra rule present inputClean]

end MathLibrary.MathematicalComputerScience.ContextFree
