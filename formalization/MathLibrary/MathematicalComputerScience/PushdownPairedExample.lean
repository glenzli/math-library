import MathLibrary.MathematicalComputerScience.PushdownFromContextFree

/-!
# The a-before-b stack example

The exact grammar S to a S b or empty gives a nested sequence of
equal-length blocks. Its one-state pushdown machine consumes the a
symbols on expansion, then consumes the b symbols on return.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

abbrev pairedWrapRule : ContextFreeRule Bool Unit :=
  ⟨(),[.terminal false,.nonterminal (),.terminal true]⟩

abbrev pairedEmptyRule : ContextFreeRule Bool Unit := ⟨(),[]⟩

abbrev pairedStackGrammar : ContextFreeGrammar Bool where
  NT := Unit
  initial := ()
  rules := {pairedWrapRule,pairedEmptyRule}

def pairedTree : ℕ → ParseTree pairedStackGrammar (.nonterminal ())
  | 0 => ParseTree.production (g := pairedStackGrammar) () [] (by decide) .nil
  | n+1 => ParseTree.production (g := pairedStackGrammar) () pairedWrapRule.output (by decide)
    (.cons (.terminal false) (.cons (pairedTree n) (.cons (.terminal true) .nil)))

theorem pairedTree_yield (n : ℕ) :
    (pairedTree n).yield = List.replicate n false ++ List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change false :: ((pairedTree n).yield ++ [true]) = _
    rw [ih, List.replicate_succ, List.replicate_succ', List.append_assoc]
    rfl

theorem pairedTrees_exhausted : Function.Surjective pairedTree := by
  have byRules (size : ℕ) : ∀ tree : ParseTree pairedStackGrammar (.nonterminal ()),
      tree.rules.length ≤ size → ∃ n, pairedTree n = tree := by
    induction size using Nat.strong_induction_on with
    | h size smaller =>
      intro tree bound
      cases tree with
      | production _ rhs present children =>
        have shapes : rhs = [.terminal false,.nonterminal (),.terminal true] ∨ rhs = [] := by
          simpa [pairedStackGrammar,Finset.mem_insert,Finset.mem_singleton,ContextFreeRule.mk.injEq]
            using present
        rcases shapes with rfl | rfl
        · cases children with
          | cons opening tail =>
            cases opening
            cases tail with
            | cons inside tail =>
              cases tail with
              | cons closing tail =>
                cases closing
                cases tail
                simp [ParseTree.rules,ParseForest.rules] at bound
                obtain ⟨n,rfl⟩ := smaller inside.rules.length (by omega) inside le_rfl
                exact ⟨n+1,rfl⟩
        · cases children
          exact ⟨0,rfl⟩
  exact fun tree => byRules tree.rules.length tree le_rfl

theorem paired_stack_language (word : List Bool) :
    word ∈ (grammarPushdown pairedStackGrammar).emptyStackLanguage ↔
      ∃ n : ℕ, word = List.replicate n false ++ List.replicate n true := by
  rw [grammar_pushdown_language (g := pairedStackGrammar),language_iff_parse_tree (g := pairedStackGrammar)]
  constructor
  · rintro ⟨tree,rfl⟩
    obtain ⟨n,rfl⟩ := pairedTrees_exhausted tree
    exact ⟨n,pairedTree_yield n⟩
  · rintro ⟨n,rfl⟩
    exact ⟨pairedTree n,pairedTree_yield n⟩

/-- Math Workspace anchor: h-6741b017e8efdafc (aabb actual stack run). -/
theorem aabb_actual_stack_run :
    (grammarPushdown pairedStackGrammar).Run
      ⟨(),[false,false,true,true],[.nonterminal ()]⟩ ⟨(),[],[]⟩ := by
  refine Relation.ReflTransGen.head (grammar_pushdown_expand_step (g := pairedStackGrammar)
    pairedWrapRule (by decide) [false,false,true,true] []) ?_
  refine Relation.ReflTransGen.head (grammar_pushdown_read_step (g := pairedStackGrammar)
    false [false,true,true] [.nonterminal (),.terminal true]) ?_
  refine Relation.ReflTransGen.head (grammar_pushdown_expand_step (g := pairedStackGrammar)
    pairedWrapRule (by decide) [false,true,true] [.terminal true]) ?_
  refine Relation.ReflTransGen.head (grammar_pushdown_read_step (g := pairedStackGrammar)
    false [true,true] [.nonterminal (),.terminal true,.terminal true]) ?_
  refine Relation.ReflTransGen.head (grammar_pushdown_expand_step (g := pairedStackGrammar)
    pairedEmptyRule (by decide) [true,true] [.terminal true,.terminal true]) ?_
  refine Relation.ReflTransGen.head (grammar_pushdown_read_step (g := pairedStackGrammar) true [true] [.terminal true]) ?_
  exact Relation.ReflTransGen.single (grammar_pushdown_read_step (g := pairedStackGrammar) true [] [])

/-- Math Workspace anchor: h-6741b017e8efdafc (aab stack rejects). -/
theorem aab_stack_rejects : [false,false,true] ∉ (grammarPushdown pairedStackGrammar).emptyStackLanguage := by
  rw [paired_stack_language]
  rintro ⟨n,equal⟩
  have length := congrArg List.length equal
  simp only [List.length_append,List.length_replicate] at length
  change 3 = n+n at length
  omega

end MathLibrary.MathematicalComputerScience.ContextFree
