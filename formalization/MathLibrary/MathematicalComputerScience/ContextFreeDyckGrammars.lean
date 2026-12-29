import MathLibrary.MathematicalComputerScience.ContextFreeLeftmostDerivations
import MathLibrary.MathematicalComputerScience.PumpingLemma
import Mathlib.Combinatorics.Enumerative.DyckWord

/-!
# The two parenthesis grammars

The first grammar has a unique ordered parse for each balanced word.
The standard Mathlib equivalence with binary trees computes the first
return decomposition. Adding explicit concatenation and an empty
production gives arbitrarily many parses for every word of the language.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

open DyckStep

def BalancedParentheses : Language DyckStep :=
  { word | (∀ i ≤ word.length, (word.take i).count D ≤ (word.take i).count U) ∧
      word.count U = word.count D }

/-- Math Workspace anchor: h-36aa7e855fecf3a0 (balanced iff dyck word). -/
theorem balanced_iff_dyck_word (word : List DyckStep) :
    word ∈ BalancedParentheses ↔ ∃ d : DyckWord, d.toList = word := by
  constructor
  · rintro ⟨prefixes, balance⟩
    refine ⟨⟨word, balance, fun i => ?_⟩, rfl⟩
    by_cases within : i ≤ word.length
    · exact prefixes i within
    · rw [List.take_of_length_le (Nat.le_of_not_ge within), balance]
  · rintro ⟨d, rfl⟩
    exact ⟨fun i _ => d.count_D_le_count_U i, d.count_U_eq_count_D⟩

abbrev balancedEmpty : ContextFreeRule DyckStep Unit := ⟨(), []⟩

abbrev balancedFirstReturn : ContextFreeRule DyckStep Unit :=
  ⟨(), [.terminal U, .nonterminal (), .terminal D, .nonterminal ()]⟩

abbrev bracketGrammar : ContextFreeGrammar DyckStep where
  NT := Unit
  initial := ()
  rules := {balancedEmpty, balancedFirstReturn}

def encodeBracketTree : Tree Unit → ParseTree bracketGrammar (.nonterminal ())
  | .nil => ParseTree.production (g := bracketGrammar) () [] (by decide) .nil
  | .node _ inside outside =>
    ParseTree.production (g := bracketGrammar) () balancedFirstReturn.output (by decide)
      (.cons (.terminal U) (.cons (encodeBracketTree inside)
        (.cons (.terminal D) (.cons (encodeBracketTree outside) .nil))))

theorem encodeBracketTree_yield (tree : Tree Unit) :
    (encodeBracketTree tree).yield = (DyckWord.ofTree tree).toList := by
  induction tree with
  | nil => rfl
  | node a l r ihl ihr =>
    change U :: ((encodeBracketTree l).yield ++ D :: ((encodeBracketTree r).yield ++ [])) =
      (U :: ((DyckWord.ofTree l).toList ++ [D])) ++ (DyckWord.ofTree r).toList
    rw [ihl, ihr, List.append_nil, List.cons_append, List.append_assoc, List.singleton_append]

theorem encodeBracketTree_surjective : Function.Surjective encodeBracketTree := by
  have withBound (budget : ℕ) : ∀ tree : ParseTree bracketGrammar (.nonterminal ()),
      tree.rules.length ≤ budget → ∃ binary, encodeBracketTree binary = tree := by
    induction budget using Nat.strong_induction_on with
    | h budget smaller =>
      intro tree bounded
      cases tree with
      | production input rhs present children =>
        have shapes : rhs = [] ∨ rhs = [.terminal U, .nonterminal (), .terminal D, .nonterminal ()] := by
          simpa [bracketGrammar, Finset.mem_insert, Finset.mem_singleton, ContextFreeRule.mk.injEq]
            using present
        rcases shapes with rfl | rfl
        · cases children
          exact ⟨.nil, rfl⟩
        · cases children with
          | cons openLeaf children =>
            cases openLeaf
            cases children with
            | cons inside children =>
              cases children with
              | cons closeLeaf children =>
                cases closeLeaf
                cases children with
                | cons outside children =>
                  cases children
                  simp [ParseTree.rules, ParseForest.rules] at bounded
                  obtain ⟨l, rfl⟩ := smaller inside.rules.length (by omega) inside le_rfl
                  obtain ⟨r, rfl⟩ := smaller outside.rules.length (by omega) outside le_rfl
                  exact ⟨.node () l r, rfl⟩
  exact fun tree => withBound tree.rules.length tree le_rfl

/-- Math Workspace anchor: h-feab0d30100acb7d (bracket grammar exact unique). -/
theorem bracket_grammar_exact_unique (word : List DyckStep) :
    word ∈ BalancedParentheses ↔ ∃! tree : ParseTree bracketGrammar (.nonterminal ()), tree.yield = word := by
  constructor
  · intro balanced
    obtain ⟨d, rfl⟩ := (balanced_iff_dyck_word _).mp balanced
    refine ⟨encodeBracketTree d.toTree, ?_, ?_⟩
    · change (encodeBracketTree d.toTree).yield = d.toList
      rw [encodeBracketTree_yield, DyckWord.ofTree_toTree]
    · rintro tree same
      obtain ⟨binary, rfl⟩ := encodeBracketTree_surjective tree
      have code : DyckWord.ofTree binary = d :=
        DyckWord.ext ((encodeBracketTree_yield binary).symm.trans same)
      rw [← code, DyckWord.toTree_ofTree]
  · rintro ⟨tree, rfl, _⟩
    obtain ⟨binary, rfl⟩ := encodeBracketTree_surjective tree
    rw [encodeBracketTree_yield, balanced_iff_dyck_word]
    exact ⟨_, rfl⟩

/-- Math Workspace anchor: h-feab0d30100acb7d (bracket grammar language). -/
theorem bracket_grammar_language : bracketGrammar.language = BalancedParentheses := by
  ext word
  rw [language_iff_parse_tree]
  constructor
  · rintro ⟨tree, rfl⟩
    obtain ⟨binary, rfl⟩ := encodeBracketTree_surjective tree
    rw [encodeBracketTree_yield, balanced_iff_dyck_word]
    exact ⟨_, rfl⟩
  · exact fun member => ((bracket_grammar_exact_unique word).mp member).exists

theorem bracket_grammar_unambiguous : Unambiguous bracketGrammar := by
  intro left right same
  have balanced : left.yield ∈ BalancedParentheses := by
    rw [← bracket_grammar_language, language_iff_parse_tree]
    exact ⟨left, rfl⟩
  obtain ⟨tree, _, unique⟩ := (bracket_grammar_exact_unique left.yield).mp balanced
  exact (unique left rfl).trans (unique right same.symm).symm

def prefixHeight (word : List DyckStep) (index : ℕ) : ℤ :=
  ((word.take index).count U : ℤ) - (word.take index).count D

/-- Math Workspace anchor: h-6138a3eb36b0e1ef (bracket canonical example). -/
theorem bracket_canonical_example :
    LeftmostPath bracketGrammar [.nonterminal ()]
      [balancedFirstReturn, balancedEmpty, balancedFirstReturn, balancedFirstReturn, balancedEmpty,
        balancedEmpty, balancedEmpty] ([U,D,U,U,D,D].map Symbol.terminal) :=
  (encodeBracketTree (.node () .nil (.node () (.node () .nil .nil) .nil))).cursor.toPath

/-- Math Workspace anchor: h-6138a3eb36b0e1ef (bracket example heights). -/
theorem bracket_example_heights :
    (List.range 7).map (prefixHeight [U,D,U,U,D,D]) = [0,1,0,1,2,1,0] := by decide

theorem bracket_negative_prefix_example : [U,D,D,U] ∉ BalancedParentheses := by
  intro h
  exact (by decide : ¬ (([U,D,D,U].take 3).count D ≤ ([U,D,D,U].take 3).count U))
    (h.1 3 (by decide))

theorem bracket_nonzero_final_example : [U,U,D] ∉ BalancedParentheses := by
  intro h
  exact (by decide : ([U,U,D].count U) ≠ ([U,U,D].count D)) h.2

def nestedParentheses : ℕ → DyckWord
  | 0 => 0
  | n + 1 => (nestedParentheses n).nest

theorem nestedParentheses_word (n : ℕ) :
    (nestedParentheses n).toList = List.replicate n U ++ List.replicate n D := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change U :: ((nestedParentheses n).toList ++ [D]) = _
    rw [ih, List.replicate_succ, List.replicate_succ', List.cons_append, List.append_assoc]

private theorem total_parentheses (word : List DyckStep) :
    word.count U + word.count D = word.length := by
  induction word with
  | nil => rfl
  | cons a tail ih =>
    cases a <;> simp <;> omega

/-- Math Workspace anchor: h-f77465fcbfc11bfe (balanced parentheses not regular). -/
theorem balanced_parentheses_not_regular : ¬ BalancedParentheses.IsRegular := by
  intro regular
  obtain ⟨p, _, pumps⟩ := regular_language_has_pumping_bound regular
  let word := List.replicate p U ++ List.replicate p D
  have member : word ∈ BalancedParentheses :=
    (balanced_iff_dyck_word word).mpr ⟨nestedParentheses p, nestedParentheses_word p⟩
  have long : p ≤ word.length := by simp [word]
  obtain ⟨x,y,z,cut,all⟩ := pumps word member long
  have xylength : (x ++ y).length ≤ p := by
    simpa only [List.length_append] using cut.2.1
  have prefixEq : word.take (x ++ y).length = x ++ y := by
    rw [cut.1, List.take_left]
  have ups : word.take (x ++ y).length = List.replicate (x ++ y).length U := by
    dsimp only [word]
    rw [List.take_append, List.length_replicate, Nat.sub_eq_zero_of_le xylength,
      List.take_zero, List.append_nil, List.take_replicate, Nat.min_eq_left xylength]
  have noD : (x ++ y).count D = 0 := by
    rw [← prefixEq, ups]
    simp [List.count_replicate]
  rw [List.count_append] at noD
  have inputU : word.count U = p := by simp [word,List.count_replicate]
  have inputD : word.count D = p := by simp [word,List.count_replicate]
  have countsU := congrArg (List.count U) cut.1
  have countsD := congrArg (List.count D) cut.1
  rw [inputU, List.count_append, List.count_append] at countsU
  rw [inputD, List.count_append, List.count_append] at countsD
  have after : x ++ z ∈ BalancedParentheses := by simpa only [word_power_zero, List.append_nil] using all 0
  have afterCounts := after.2
  rw [List.count_append,List.count_append] at afterCounts
  have yPositive := cut.middle_length_pos
  have yTotal := total_parentheses y
  omega

abbrev looseWrap : ContextFreeRule DyckStep Unit := ⟨(), [.terminal U, .nonterminal (), .terminal D]⟩

abbrev looseConcat : ContextFreeRule DyckStep Unit := ⟨(), [.nonterminal (), .nonterminal ()]⟩

abbrev looseBracketGrammar : ContextFreeGrammar DyckStep where
  NT := Unit
  initial := ()
  rules := {balancedEmpty, looseWrap, looseConcat}

def looseEmpty : ParseTree looseBracketGrammar (.nonterminal ()) :=
  ParseTree.production (g := looseBracketGrammar) () [] (by decide) .nil

def wrapLoose (inside : ParseTree looseBracketGrammar (.nonterminal ())) :
    ParseTree looseBracketGrammar (.nonterminal ()) :=
  ParseTree.production (g := looseBracketGrammar) () looseWrap.output (by decide)
    (.cons (.terminal U) (.cons inside (.cons (.terminal D) .nil)))

def concatLoose (left right : ParseTree looseBracketGrammar (.nonterminal ())) :
    ParseTree looseBracketGrammar (.nonterminal ()) :=
  ParseTree.production (g := looseBracketGrammar) () looseConcat.output (by decide)
    (.cons left (.cons right .nil))

def encodeLooseTree : Tree Unit → ParseTree looseBracketGrammar (.nonterminal ())
  | .nil => looseEmpty
  | .node _ left right => concatLoose (wrapLoose (encodeLooseTree left)) (encodeLooseTree right)

theorem encodeLooseTree_yield (tree : Tree Unit) :
    (encodeLooseTree tree).yield = (DyckWord.ofTree tree).toList := by
  induction tree with
  | nil => rfl
  | node x l r ihl ihr =>
    change (U :: ((encodeLooseTree l).yield ++ [D])) ++ ((encodeLooseTree r).yield ++ []) =
      (U :: ((DyckWord.ofTree l).toList ++ [D])) ++ (DyckWord.ofTree r).toList
    rw [ihl, ihr, List.append_nil]

theorem loose_tree_yields_dyck (tree : ParseTree looseBracketGrammar (.nonterminal ())) :
    ∃ d : DyckWord, d.toList = tree.yield := by
  have withBound (bound : ℕ) : ∀ tree : ParseTree looseBracketGrammar (.nonterminal ()),
      tree.rules.length ≤ bound → ∃ d : DyckWord, d.toList = tree.yield := by
    induction bound using Nat.strong_induction_on with
    | h bound smaller =>
      intro tree fits
      cases tree with
      | production _ rhs present children =>
        have shapes : rhs = [] ∨ rhs = [.terminal U, .nonterminal (), .terminal D] ∨
            rhs = [.nonterminal (), .nonterminal ()] := by
          simpa [looseBracketGrammar, Finset.mem_insert, Finset.mem_singleton, ContextFreeRule.mk.injEq]
            using present
        rcases shapes with rfl | rfl | rfl
        · cases children
          exact ⟨0,rfl⟩
        · cases children with
          | cons opening tail =>
            cases opening
            cases tail with
            | cons inside tail =>
              cases tail with
              | cons closing tail =>
                cases closing
                cases tail
                simp [ParseTree.rules, ParseForest.rules] at fits
                obtain ⟨d,reads⟩ := smaller inside.rules.length (by omega) inside le_rfl
                refine ⟨d.nest,?_⟩
                change U :: (d.toList ++ [D]) = U :: (inside.yield ++ [D])
                rw [reads]
        · cases children with
          | cons left tail =>
            cases tail with
            | cons right tail =>
              cases tail
              simp [ParseTree.rules, ParseForest.rules] at fits
              obtain ⟨d,first⟩ := smaller left.rules.length (by omega) left le_rfl
              obtain ⟨e,second⟩ := smaller right.rules.length (by omega) right le_rfl
              refine ⟨d+e,?_⟩
              change d.toList ++ e.toList = left.yield ++ (right.yield ++ [])
              rw [first,second,List.append_nil]
  exact withBound tree.rules.length tree le_rfl

/-- Math Workspace anchor: h-2f0cd577bd2c6532 (loose bracket language). -/
theorem loose_bracket_language : looseBracketGrammar.language = BalancedParentheses := by
  ext word
  rw [language_iff_parse_tree, balanced_iff_dyck_word]
  constructor
  · rintro ⟨tree,rfl⟩
    exact loose_tree_yields_dyck tree
  · rintro ⟨d,rfl⟩
    exact ⟨encodeLooseTree d.toTree, (encodeLooseTree_yield d.toTree).trans
      (congrArg DyckWord.toList (DyckWord.ofTree_toTree d))⟩

def padLoose (tree : ParseTree looseBracketGrammar (.nonterminal ())) :
    ℕ → ParseTree looseBracketGrammar (.nonterminal ())
  | 0 => tree
  | n+1 => concatLoose (padLoose tree n) looseEmpty

theorem padLoose_yield (tree : ParseTree looseBracketGrammar (.nonterminal ())) (n : ℕ) :
    (padLoose tree n).yield = tree.yield := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (padLoose tree n).yield ++ [] = tree.yield
    rw [List.append_nil,ih]

theorem padLoose_rules_length (tree : ParseTree looseBracketGrammar (.nonterminal ())) (n : ℕ) :
    (padLoose tree n).rules.length = tree.rules.length + 2*n := by
  induction n with
  | zero => rw [padLoose,Nat.mul_zero,Nat.add_zero]
  | succ n ih =>
    change (looseConcat :: ((padLoose tree n).rules ++ [balancedEmpty])).length =
      tree.rules.length + 2*(n+1)
    simp only [List.length_cons,List.length_append,List.length_nil,ih]
    omega

/-- Math Workspace anchor: h-2f0cd577bd2c6532 (loose bracket infinitely many parses). -/
theorem loose_bracket_infinitely_many_parses {word : List DyckStep} (balanced : word ∈ BalancedParentheses) :
    Infinite {tree : ParseTree looseBracketGrammar (.nonterminal ()) // tree.yield = word} := by
  have language : word ∈ looseBracketGrammar.language := loose_bracket_language.symm ▸ balanced
  obtain ⟨tree,reads⟩ := (language_iff_parse_tree word).mp language
  let all (n : ℕ) :
      {tree : ParseTree looseBracketGrammar (.nonterminal ()) // tree.yield = word} :=
    ⟨padLoose tree n,(padLoose_yield tree n).trans reads⟩
  apply Infinite.of_injective all
  intro m n same
  have count := congrArg (fun t => t.val.rules.length) same
  change (padLoose tree m).rules.length = (padLoose tree n).rules.length at count
  rw [padLoose_rules_length,padLoose_rules_length] at count
  omega

end MathLibrary.MathematicalComputerScience.ContextFree
