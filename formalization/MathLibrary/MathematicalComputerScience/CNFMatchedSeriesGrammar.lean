import MathLibrary.MathematicalComputerScience.CNFParseGeneratingSeries

/-! The exact five-variable grammar for nonempty equal unary blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace MathLibrary.MathematicalComputerScience.ContextFree

/-- Math Workspace anchor: h-e4c31d58d7872a06 (matchedSeriesRules). -/
def matchedSeriesRules : Finset (ContextFreeRule Bool (Fin 5)) :=
  {⟨0,[.nonterminal 3,.nonterminal 4]⟩,⟨0,[.nonterminal 3,.nonterminal 2]⟩,
    ⟨1,[.nonterminal 3,.nonterminal 4]⟩,⟨1,[.nonterminal 3,.nonterminal 2]⟩,
    ⟨2,[.nonterminal 1,.nonterminal 4]⟩,⟨3,[.terminal false]⟩,⟨4,[.terminal true]⟩}

abbrev matchedSeriesGrammar : ContextFreeGrammar Bool where
  NT := Fin 5
  initial := 0
  rules := matchedSeriesRules

/-- Math Workspace anchor: h-e4c31d58d7872a06 (matched_series_grammar_normal). -/
theorem matched_series_grammar_normal : InChomskyNormalForm matchedSeriesGrammar := by
  have fresh : ∀ r ∈ matchedSeriesRules, Symbol.nonterminal (0 : Fin 5) ∉ r.output := by
    intro rule present
    simp only [matchedSeriesRules,Finset.mem_insert,Finset.mem_singleton] at present
    rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨fresh,?_⟩
  intro rule present
  change rule ∈ matchedSeriesRules at present
  simp only [matchedSeriesRules,Finset.mem_insert,Finset.mem_singleton] at present
  rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr ⟨3,4,rfl⟩)
  · exact Or.inr (Or.inr ⟨3,2,rfl⟩)
  · exact Or.inr (Or.inr ⟨3,4,rfl⟩)
  · exact Or.inr (Or.inr ⟨3,2,rfl⟩)
  · exact Or.inr (Or.inr ⟨1,4,rfl⟩)
  · exact Or.inr (Or.inl ⟨false,rfl⟩)
  · exact Or.inr (Or.inl ⟨true,rfl⟩)

private abbrev MatchedSeriesTree (a : Fin 5) := ParseTree matchedSeriesGrammar (.nonterminal a)
abbrev matchedRoot (start : Bool) : Fin 5 := if start then 0 else 1

private def matchedLeafA : MatchedSeriesTree 3 := lexicalTree (letter := false) (by decide)
private def matchedLeafB : MatchedSeriesTree 4 := lexicalTree (letter := true) (by decide)

private theorem matched_leaf_a_only (tree : MatchedSeriesTree 3) : tree = matchedLeafA := by
  rcases cnf_tree_cases matched_series_grammar_normal tree with ⟨_,present,_⟩ | ⟨letter,present,rfl⟩ |
    ⟨b,c,present,_,_,_⟩
  · exact (by decide : emptyProduction matchedSeriesGrammar 3 ∉ matchedSeriesGrammar.rules) present |>.elim
  · have onlyA : ∀ letter, lexicalProduction matchedSeriesGrammar 3 letter ∈ matchedSeriesGrammar.rules →
        letter = false := by decide
    cases onlyA letter present
    rfl
  · have noBinary : ∀ b c, binaryProduction matchedSeriesGrammar 3 b c ∉ matchedSeriesGrammar.rules := by decide
    exact (noBinary b c present).elim

private theorem matched_leaf_b_only (tree : MatchedSeriesTree 4) : tree = matchedLeafB := by
  rcases cnf_tree_cases matched_series_grammar_normal tree with ⟨_,present,_⟩ | ⟨letter,present,rfl⟩ |
    ⟨b,c,present,_,_,_⟩
  · exact (by decide : emptyProduction matchedSeriesGrammar 4 ∉ matchedSeriesGrammar.rules) present |>.elim
  · have onlyB : ∀ letter, lexicalProduction matchedSeriesGrammar 4 letter ∈ matchedSeriesGrammar.rules →
        letter = true := by decide
    cases onlyB letter present
    rfl
  · have noBinary : ∀ b c, binaryProduction matchedSeriesGrammar 4 b c ∉ matchedSeriesGrammar.rules := by decide
    exact (noBinary b c present).elim

private def matchedTailTree (inside : MatchedSeriesTree 1) : MatchedSeriesTree 2 :=
  binaryTree (by decide) inside matchedLeafB

private theorem matched_tail_only (tree : MatchedSeriesTree 2) : ∃ inside, tree = matchedTailTree inside := by
  rcases cnf_tree_cases matched_series_grammar_normal tree with ⟨_,present,_⟩ | ⟨letter,present,rfl⟩ |
    ⟨b,c,present,left,right,rfl⟩
  · exact (by decide : emptyProduction matchedSeriesGrammar 2 ∉ matchedSeriesGrammar.rules) present |>.elim
  · have noLexical : ∀ letter, lexicalProduction matchedSeriesGrammar 2 letter ∉ matchedSeriesGrammar.rules := by decide
    exact (noLexical letter present).elim
  · have onlyCB : ∀ b c, binaryProduction matchedSeriesGrammar 2 b c ∈ matchedSeriesGrammar.rules →
        b = 1 ∧ c = 4 := by decide
    obtain ⟨rfl,rfl⟩ := onlyCB b c present
    cases matched_leaf_b_only right
    exact ⟨left,rfl⟩

private def matchedSeriesBase (start : Bool) : MatchedSeriesTree (matchedRoot start) :=
  binaryTree (by cases start <;> decide) matchedLeafA matchedLeafB

private def matchedSeriesLayer (start : Bool) (inside : MatchedSeriesTree 1) : MatchedSeriesTree (matchedRoot start) :=
  binaryTree (by cases start <;> decide) matchedLeafA (matchedTailTree inside)

private theorem matched_series_root_cases (start : Bool) (tree : MatchedSeriesTree (matchedRoot start)) :
    tree = matchedSeriesBase start ∨ ∃ inside, tree = matchedSeriesLayer start inside := by
  rcases cnf_tree_cases matched_series_grammar_normal tree with ⟨_,present,_⟩ | ⟨letter,present,rfl⟩ |
    ⟨b,c,present,left,right,rfl⟩
  · have noEmpty : ∀ start, emptyProduction matchedSeriesGrammar (matchedRoot start) ∉ matchedSeriesGrammar.rules :=
      by decide
    exact (noEmpty start present).elim
  · have noLexical : ∀ start letter, lexicalProduction matchedSeriesGrammar (matchedRoot start) letter ∉
        matchedSeriesGrammar.rules := by decide
    exact (noLexical start letter present).elim
  · have onlyPairs : ∀ start b c, binaryProduction matchedSeriesGrammar (matchedRoot start) b c ∈
        matchedSeriesGrammar.rules → b = 3 ∧ (c = 4 ∨ c = 2) := by decide
    obtain ⟨rfl,rfl | rfl⟩ := onlyPairs start b c present
    · cases matched_leaf_a_only left
      cases matched_leaf_b_only right
      exact Or.inl rfl
    · cases matched_leaf_a_only left
      obtain ⟨inside,rfl⟩ := matched_tail_only right
      exact Or.inr ⟨inside,rfl⟩

def matchedSeriesTree : ℕ → (start : Bool) → MatchedSeriesTree (matchedRoot start)
  | 0, start => matchedSeriesBase start
  | n+1, start => matchedSeriesLayer start (matchedSeriesTree n false)

/-- Math Workspace anchor: h-e4c31d58d7872a06 (matched_series_tree_description). -/
theorem matched_series_tree_description (start : Bool) (tree : MatchedSeriesTree (matchedRoot start)) :
    ∃ n, tree = matchedSeriesTree n start := by
  have bySize (n : ℕ) : ∀ start (tree : MatchedSeriesTree (matchedRoot start)), tree.rules.length ≤ n →
      ∃ k, tree = matchedSeriesTree k start := by
    induction n using Nat.strong_induction_on with
    | h n smaller =>
      intro start tree bound
      rcases matched_series_root_cases start tree with rfl | ⟨inside,rfl⟩
      · exact ⟨0,rfl⟩
      · have small : inside.rules.length < n := by
          simp only [matchedSeriesLayer,matchedTailTree,binaryTree_rules,List.length_cons,List.length_append] at bound
          omega
        obtain ⟨k,rfl⟩ := smaller _ small false inside le_rfl
        exact ⟨k+1,rfl⟩
  exact bySize tree.rules.length start tree le_rfl

/-- Math Workspace anchor: h-e4c31d58d7872a06 (matched_series_tree_yield). -/
theorem matched_series_tree_yield (n : ℕ) (start : Bool) :
    (matchedSeriesTree n start).yield = List.replicate (n+1) false ++ List.replicate (n+1) true := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    calc
      (matchedSeriesTree (n+1) start).yield = false :: ((matchedSeriesTree n false).yield ++ [true]) := by
        rw [matchedSeriesTree,matchedSeriesLayer,binaryTree_yield,matchedTailTree,binaryTree_yield]
        rfl
      _ = false :: ((List.replicate (n+1) false ++ List.replicate (n+1) true) ++ [true]) :=
        congrArg (fun w => false :: (w ++ [true])) (ih false)
      _ = _ := by
        rw [List.replicate_succ (n := n+1),List.replicate_succ' (n := n+1),List.cons_append,List.append_assoc]

def positiveMatchedBlocks : Language Bool :=
  {w | ∃ n : ℕ, w = List.replicate (n+1) false ++ List.replicate (n+1) true}

/-- Math Workspace anchor: h-e4c31d58d7872a06 (matched_series_grammar_exact). -/
theorem matched_series_grammar_exact : matchedSeriesGrammar.language = positiveMatchedBlocks := by
  ext word
  rw [language_iff_parse_tree]
  constructor
  · rintro ⟨tree,rfl⟩
    obtain ⟨n,rfl⟩ := matched_series_tree_description true tree
    exact ⟨n,matched_series_tree_yield n true⟩
  · rintro ⟨n,rfl⟩
    exact ⟨matchedSeriesTree n true,matched_series_tree_yield n true⟩

/-- Math Workspace anchor: h-e4c31d58d7872a06 (matched_series_grammar_unambiguous). -/
theorem matched_series_grammar_unambiguous : Unambiguous matchedSeriesGrammar := by
  intro first second equal
  obtain ⟨n,rfl⟩ := matched_series_tree_description true first
  obtain ⟨m,rfl⟩ := matched_series_tree_description true second
  have sameWord := (matched_series_tree_yield n true).symm.trans
    (equal.trans (matched_series_tree_yield m true))
  have lengths := congrArg List.length sameWord
  simp only [List.length_append,List.length_replicate] at lengths
  have same : n = m := by omega
  rw [same]

private theorem positive_even_as_pairs (degree : ℕ) :
    (0 < degree ∧ degree % 2 = 0) ↔ ∃ n : ℕ, degree = (n+1)+(n+1) := by
  constructor
  · rintro ⟨positive,even⟩
    exact ⟨degree / 2 - 1,by omega⟩
  · rintro ⟨n,rfl⟩
    omega

/-- Math Workspace anchor: h-e4c31d58d7872a06 (matchedRoot_degree_count). -/
theorem matchedRoot_degree_count (start : Bool) (degree : ℕ) :
    degreeParseCount matchedSeriesGrammar (matchedRoot start) degree =
      if 0 < degree ∧ degree % 2 = 0 then 1 else 0 := by
  by_cases hits : 0 < degree ∧ degree % 2 = 0
  · rw [if_pos hits]
    obtain ⟨n,rfl⟩ := (positive_even_as_pairs degree).mp hits
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨matchedSeriesTree n start,by simp [matched_series_tree_yield]⟩,?_⟩
    rintro ⟨tree,length⟩
    obtain ⟨m,rfl⟩ := matched_series_tree_description start tree
    change (matchedSeriesTree m start).yield.length = _ at length
    rw [matched_series_tree_yield,List.length_append,List.length_replicate,List.length_replicate] at length
    have same : m = n := by omega
    subst m
    rfl
  · rw [if_neg hits,degreeParseCount]
    letI : IsEmpty (DegreeParses matchedSeriesGrammar (matchedRoot start) degree) := ⟨fun tree => by
      obtain ⟨n,shape⟩ := matched_series_tree_description start tree.val
      have length := tree.property
      change tree.val.yield.length = degree at length
      rw [shape,matched_series_tree_yield,List.length_append,List.length_replicate,List.length_replicate] at length
      exact hits ((positive_even_as_pairs degree).mpr ⟨n,length.symm⟩)⟩
    simp

end MathLibrary.MathematicalComputerScience.ContextFree
