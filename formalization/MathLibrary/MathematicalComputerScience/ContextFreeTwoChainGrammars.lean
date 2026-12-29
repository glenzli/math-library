import MathLibrary.MathematicalComputerScience.ContextFreeTripleBlocks

/-! Two independent recursive blocks with a single concatenating root. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} [DecidableEq T]

private abbrev chainExpansion (before suffix : Bool → List T) (side : Bool) : ContextFreeRule T (Option Bool) :=
  ⟨some side,(before side).map Symbol.terminal ++ .nonterminal (some side) :: (suffix side).map Symbol.terminal⟩

private abbrev chainStop (side : Bool) : ContextFreeRule T (Option Bool) := ⟨some side,[]⟩

private abbrev chainJoin (T : Type u) : ContextFreeRule T (Option Bool) :=
  ⟨none,[.nonterminal (some false),.nonterminal (some true)]⟩

abbrev pairChainGrammar (before suffix : Bool → List T) : ContextFreeGrammar T where
  NT := Option Bool
  initial := none
  rules := {chainJoin T,chainExpansion before suffix false,chainStop false,
    chainExpansion before suffix true,chainStop true}

private theorem chain_rule_cases {before suffix : Bool → List T} {r : ContextFreeRule T (Option Bool)}
    (present : r ∈ (pairChainGrammar before suffix).rules) :
    r = chainJoin T ∨ r = chainExpansion before suffix false ∨ r = chainStop false ∨
      r = chainExpansion before suffix true ∨ r = chainStop true := by
  change r ∈ ({chainJoin T,chainExpansion before suffix false,chainStop false,
    chainExpansion before suffix true,chainStop true} : Finset (ContextFreeRule T (Option Bool))) at present
  simpa only [Finset.mem_insert,Finset.mem_singleton] using present

private theorem chain_stop_member (before suffix : Bool → List T) (side : Bool) :
    chainStop side ∈ (pairChainGrammar before suffix).rules := by
  cases side <;> simp [pairChainGrammar]

private theorem chain_expansion_member (before suffix : Bool → List T) (side : Bool) :
    chainExpansion before suffix side ∈ (pairChainGrammar before suffix).rules := by
  cases side <;> simp [pairChainGrammar]

private def chainLeaf (before suffix : Bool → List T) (side : Bool) :
    ParseTree (pairChainGrammar before suffix) (.nonterminal (some side)) :=
  ParseTree.production (g := pairChainGrammar before suffix) (some side) []
    (chain_stop_member before suffix side) .nil

private def chainWrap (before suffix : Bool → List T) (side : Bool)
    (child : ParseTree (pairChainGrammar before suffix) (.nonterminal (some side))) :
    ParseTree (pairChainGrammar before suffix) (.nonterminal (some side)) :=
  ParseTree.production (g := pairChainGrammar before suffix) (some side) _
    (chain_expansion_member before suffix side)
    ((ParseForest.terminals _ (before side)).append (.cons child (ParseForest.terminals _ (suffix side))))

omit [DecidableEq T] in
private theorem terminal_forest_fixed {g : ContextFreeGrammar T} {word : List T}
    (trees : ParseForest g (word.map Symbol.terminal)) : trees = ParseForest.terminals g word := by
  induction word with
  | nil =>
    cases trees
    rfl
  | cons letter rest ih =>
    cases trees with
    | cons head tail =>
      cases head
      exact congrArg (ParseForest.cons (.terminal letter)) (ih tail)

omit [DecidableEq T] in
private theorem terminal_forest_after_head {g : ContextFreeGrammar T} {a : g.NT} {word : List T}
    (forest : ParseForest g (.nonterminal a :: word.map Symbol.terminal)) :
    ∃ child, forest = .cons child (ParseForest.terminals g word) := by
  cases forest with
  | cons child terminals =>
    exact ⟨child,congrArg (ParseForest.cons child) (terminal_forest_fixed terminals)⟩

private theorem chain_inner_cases {before suffix : Bool → List T} (side : Bool)
    (tree : ParseTree (pairChainGrammar before suffix) (.nonterminal (some side))) :
    tree = chainLeaf before suffix side ∨ ∃ child, tree = chainWrap before suffix side child := by
  cases tree with
  | production _ rhs present forest =>
    have shapes : rhs = [] ∨ rhs = (chainExpansion before suffix side).output := by
      rcases chain_rule_cases (before := before) (suffix := suffix) present with eq | eq | eq | eq | eq
      · have impossible := congrArg ContextFreeRule.input eq
        contradiction
      · have same : side = false := Option.some.inj (congrArg ContextFreeRule.input eq)
        exact Or.inr (same.symm ▸ congrArg ContextFreeRule.output eq)
      · exact Or.inl (congrArg ContextFreeRule.output eq)
      · have same : side = true := Option.some.inj (congrArg ContextFreeRule.input eq)
        exact Or.inr (same.symm ▸ congrArg ContextFreeRule.output eq)
      · exact Or.inl (congrArg ContextFreeRule.output eq)
    rcases shapes with rfl | rfl
    · cases forest
      exact Or.inl rfl
    · change ParseForest (pairChainGrammar before suffix)
        ((before side).map Symbol.terminal ++ .nonterminal (some side) :: (suffix side).map Symbol.terminal) at forest
      have rebuilt := ParseForest.append_split forest
      generalize pairEq : forest.split = pair at rebuilt
      obtain ⟨pre,tail⟩ := pair
      obtain ⟨child,tailEq⟩ := terminal_forest_after_head tail
      have treeForest : forest = (ParseForest.terminals _ (before side)).append
          (.cons child (ParseForest.terminals _ (suffix side))) := by
        rw [← rebuilt,terminal_forest_fixed pre,tailEq]
      exact Or.inr ⟨child,congrArg
        (ParseTree.production (g := pairChainGrammar before suffix) (some side) _ present) treeForest⟩

private def chainParse (before suffix : Bool → List T) (side : Bool) :
    ℕ → ParseTree (pairChainGrammar before suffix) (.nonterminal (some side))
  | 0 => chainLeaf before suffix side
  | n+1 => chainWrap before suffix side (chainParse before suffix side n)

private theorem chain_tree_is_iterate {before suffix : Bool → List T} (side : Bool)
    (tree : ParseTree (pairChainGrammar before suffix) (.nonterminal (some side))) :
    ∃ n, tree = chainParse before suffix side n := by
  have bySize (n : ℕ) : ∀ (t : ParseTree (pairChainGrammar before suffix) (.nonterminal (some side))),
      t.rules.length ≤ n → ∃ m, t = chainParse before suffix side m := by
    induction n using Nat.strong_induction_on with
    | h n smaller =>
      intro t size
      rcases chain_inner_cases side t with rfl | ⟨child,rfl⟩
      · exact ⟨0,rfl⟩
      · have smallerTree : child.rules.length < n := by
          simp only [chainWrap,ParseTree.rules,ParseForest.append_rules,ParseForest.rules,
            List.length_cons,List.length_append] at size
          omega
        obtain ⟨i,rfl⟩ := smaller child.rules.length smallerTree child le_rfl
        exact ⟨i+1,rfl⟩
  exact bySize tree.rules.length tree le_rfl

private theorem chain_parse_yield (before suffix : Bool → List T) (side : Bool) (n : ℕ) :
    (chainParse before suffix side n).yield = word_power (before side) n ++ word_power (suffix side) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [chainParse,chainWrap,ParseTree.yield,ParseForest.append_yield,
      ParseForest.yield,ParseForest.terminals_yield]
    rw [ih,word_power_succ_left (before side),word_power_succ (suffix side)]
    simp only [List.append_assoc]

theorem pair_chain_language (before suffix : Bool → List T) (word : List T) :
    word ∈ (pairChainGrammar before suffix).language ↔
      ∃ i j : ℕ, word = word_power (before false) i ++ word_power (suffix false) i ++
        word_power (before true) j ++ word_power (suffix true) j := by
  rw [language_iff_parse_tree]
  constructor
  · rintro ⟨tree,rfl⟩
    cases tree with
    | production _ rhs present children =>
      have onlyJoin : rhs = (chainJoin T).output := by
        rcases chain_rule_cases (before := before) (suffix := suffix) present with eq | eq | eq | eq | eq
        · exact congrArg ContextFreeRule.output eq
        all_goals
          have impossible := congrArg ContextFreeRule.input eq
          contradiction
      change rhs = [.nonterminal (some false),.nonterminal (some true)] at onlyJoin
      subst rhs
      cases children with
      | cons left children =>
        cases children with
        | cons right empty =>
          cases empty
          obtain ⟨i,rfl⟩ := chain_tree_is_iterate false left
          obtain ⟨j,rfl⟩ := chain_tree_is_iterate true right
          exact ⟨i,j,by simp [ParseTree.yield,ParseForest.yield,chain_parse_yield,List.append_assoc]⟩
  · rintro ⟨i,j,rfl⟩
    have present : chainJoin T ∈ (pairChainGrammar before suffix).rules := Finset.mem_insert_self _ _
    let tree : ParseTree (pairChainGrammar before suffix) (.nonterminal none) :=
      ParseTree.production (g := pairChainGrammar before suffix) none (chainJoin T).output present
        (.cons (chainParse before suffix false i) (.cons (chainParse before suffix true j) .nil))
    exact ⟨tree,by simp [tree,ParseTree.yield,ParseForest.yield,chain_parse_yield,List.append_assoc]⟩

private theorem singleton_power {U : Type*} (letter : U) (n : ℕ) :
    word_power [letter] n = List.replicate n letter := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word_power_succ_left,ih,List.replicate_succ]; rfl

private theorem empty_word_power {U : Type*} (n : ℕ) : word_power ([] : List U) n = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word_power_succ,ih,List.nil_append]

abbrev matchedFirstTwoGrammar : ContextFreeGrammar (Fin 3) :=
  pairChainGrammar (fun side => if side then [2] else [0]) (fun side => if side then [] else [1])

abbrev matchedLastTwoGrammar : ContextFreeGrammar (Fin 3) :=
  pairChainGrammar (fun side => if side then [1] else [0]) (fun side => if side then [2] else [])

def matchedFirstTwoLanguage : Language (Fin 3) := {word | ∃ n j : ℕ, word = threeBlockWord n n j}
def matchedLastTwoLanguage : Language (Fin 3) := {word | ∃ j n : ℕ, word = threeBlockWord j n n}

theorem matched_first_two_exact : matchedFirstTwoGrammar.language = matchedFirstTwoLanguage := by
  ext word
  change word ∈ (pairChainGrammar _ _).language ↔ ∃ n j : ℕ, word = threeBlockWord n n j
  simpa [threeBlockWord,singleton_power,empty_word_power] using
    pair_chain_language (T := Fin 3) (fun side => if side then [2] else [0])
      (fun side => if side then [] else [1]) word

theorem matched_last_two_exact : matchedLastTwoGrammar.language = matchedLastTwoLanguage := by
  ext word
  change word ∈ (pairChainGrammar _ _).language ↔ ∃ j n : ℕ, word = threeBlockWord j n n
  simpa [threeBlockWord,singleton_power,empty_word_power] using
    pair_chain_language (T := Fin 3) (fun side => if side then [1] else [0])
      (fun side => if side then [2] else []) word

/-- Math Workspace anchor: h-371bf69e4d3227ed (matched_two_intersection_exact). -/
theorem matched_two_intersection_exact : matchedFirstTwoLanguage ⊓ matchedLastTwoLanguage = equalTripleBlocks := by
  ext word
  change (word ∈ matchedFirstTwoLanguage ∧ word ∈ matchedLastTwoLanguage) ↔ word ∈ equalTripleBlocks
  constructor
  · rintro ⟨⟨n,j,fst⟩,⟨i,k,snd⟩⟩
    have lastCounts : word.count 1 = word.count 2 := by
      rw [snd,three_block_count_middle,three_block_count_last]
    rw [fst,three_block_count_middle,three_block_count_last] at lastCounts
    subst j
    exact ⟨n,fst⟩
  · rintro ⟨n,rfl⟩
    exact ⟨⟨n,n,rfl⟩,⟨n,n,rfl⟩⟩

end MathLibrary.MathematicalComputerScience.ContextFree
