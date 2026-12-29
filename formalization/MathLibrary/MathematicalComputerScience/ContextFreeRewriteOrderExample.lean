import MathLibrary.MathematicalComputerScience.ContextFreeRewriteTrace
import MathLibrary.MathematicalComputerScience.ContextFreeLeftmostDerivations
import MathLibrary.MathematicalComputerScience.ContextFreeNormalForm

/-! The three-production example in which rewrite order varies while the tree is fixed. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

private abbrev R := ContextFreeRule Bool (Fin 3)
private abbrev S := Symbol Bool (Fin 3)

private def toPair : R := ⟨0,[.nonterminal 1,.nonterminal 2]⟩
private def toA : R := ⟨1,[.terminal false]⟩
private def toB : R := ⟨2,[.terminal true]⟩

/-- Math Workspace anchor: h-1dd97e676ef0a7bb (rewriteOrderGrammar). -/
abbrev rewriteOrderGrammar : ContextFreeGrammar Bool where
  NT := Fin 3
  initial := 0
  rules := {toPair,toA,toB}

/-- Math Workspace anchor: h-1dd97e676ef0a7bb (leftFirstRules). -/
def leftFirstRules : List R := [toPair,toA,toB]
/-- Math Workspace anchor: h-1dd97e676ef0a7bb (rightFirstRules). -/
def rightFirstRules : List R := [toPair,toB,toA]

private abbrev Trace := RewriteTrace rewriteOrderGrammar
private abbrev ab : List S := [.terminal false,.terminal true]

private theorem two_symbol_rewrite {r : R} {first second : S} {target : List S}
    (step : r.Rewrites [first,second] target) :
    (first = .nonterminal r.input ∧ target = r.output ++ [second]) ∨
      (second = .nonterminal r.input ∧ target = first :: r.output) := by
  obtain ⟨before,suffix,source,finish⟩ := step.exists_parts
  have lengths := congrArg List.length source
  simp only [List.length_append,List.length_cons,List.length_nil] at lengths
  by_cases firstPosition : before = []
  · simp only [firstPosition,List.nil_append,List.singleton_append,List.cons.injEq] at source
    obtain ⟨head,rfl⟩ := source
    exact Or.inl ⟨head,by simpa only [firstPosition,List.nil_append] using finish⟩
  · have positive := List.length_pos_of_ne_nil firstPosition
    have last : suffix = [] := List.length_eq_zero_iff.mp (by omega)
    obtain ⟨label,rfl⟩ := List.length_eq_one_iff.mp (show before.length = 1 by omega)
    simp only [last,List.append_nil,List.singleton_append,List.cons.injEq] at source
    obtain ⟨rfl,head⟩ := source
    exact Or.inr ⟨head.1,by simpa only [last,List.append_nil,List.singleton_append] using finish⟩

private theorem only_rule_at (label : Fin 3) (r : R) (present : r ∈ rewriteOrderGrammar.rules)
    (input : r.input = label) :
    r = if label = 0 then toPair else if label = 1 then toA else toB := by
  simp only [rewriteOrderGrammar,Finset.mem_insert,Finset.mem_singleton] at present
  rcases present with rfl | rfl | rfl <;> subst label <;> decide

private theorem trace_finished {list : List R} {target : List S}
    (path : Trace [.terminal false,.terminal true] list target) : list = [] := by
  cases path with
  | stop => rfl
  | step _ rewrite _ =>
    have symbol := rewrite.nonterminal_input_mem
    simp at symbol

private theorem trace_after_a {list : List R}
    (path : Trace [.terminal false,.nonterminal 2] list ab) : list = [toB] := by
  cases path with
  | step present rewrite tail =>
    rcases two_symbol_rewrite rewrite with ⟨impossible,_⟩ | ⟨input,rfl⟩
    · cases impossible
    · have rule := only_rule_at 2 _ present (Symbol.nonterminal.inj input).symm
      change _ = toB at rule
      subst_vars
      rw [trace_finished tail]

private theorem trace_after_b {list : List R}
    (path : Trace [.nonterminal 1,.terminal true] list ab) : list = [toA] := by
  cases path with
  | step present rewrite tail =>
    rcases two_symbol_rewrite rewrite with ⟨input,rfl⟩ | ⟨impossible,_⟩
    · have rule := only_rule_at 1 _ present (Symbol.nonterminal.inj input).symm
      change _ = toA at rule
      subst_vars
      rw [trace_finished tail]
    · cases impossible

/-- Math Workspace anchor: h-1dd97e676ef0a7bb (rewrite_order_both_traces). -/
theorem rewrite_order_both_traces :
    Trace [.nonterminal 0] leftFirstRules ab ∧ Trace [.nonterminal 0] rightFirstRules ab := by
  constructor
  · exact RewriteTrace.step (g := rewriteOrderGrammar) (r := toPair) (by decide) (.head [])
      (RewriteTrace.step (g := rewriteOrderGrammar) (r := toA) (by decide) (.head [.nonterminal 2])
        (RewriteTrace.step (g := rewriteOrderGrammar) (r := toB) (by decide) (.cons (.terminal false) (.head [])) (.stop _)))
  · exact RewriteTrace.step (g := rewriteOrderGrammar) (r := toPair) (by decide) (.head [])
      (RewriteTrace.step (g := rewriteOrderGrammar) (r := toB) (by decide) (.cons (.nonterminal 1) (.head []))
        (RewriteTrace.step (g := rewriteOrderGrammar) (r := toA) (by decide) (.head [.terminal true]) (.stop _)))

/-- Math Workspace anchor: h-1dd97e676ef0a7bb (rewrite_order_exact_traces). -/
theorem rewrite_order_exact_traces (list : List R) :
    Trace [.nonterminal 0] list ab ↔ list = leftFirstRules ∨ list = rightFirstRules := by
  constructor
  · intro path
    cases path with
    | step present rewrite tail =>
      obtain ⟨input,rfl⟩ := singleton_rewrite rewrite
      have rule := only_rule_at 0 _ present input
      change _ = toPair at rule
      subst_vars
      cases tail with
      | step present second rest =>
        rcases two_symbol_rewrite second with ⟨input,rfl⟩ | ⟨input,rfl⟩
        · have rule := only_rule_at 1 _ present (Symbol.nonterminal.inj input).symm
          change _ = toA at rule
          subst_vars
          exact Or.inl (by rw [trace_after_a rest]; rfl)
        · have rule := only_rule_at 2 _ present (Symbol.nonterminal.inj input).symm
          change _ = toB at rule
          subst_vars
          exact Or.inr (by rw [trace_after_b rest]; rfl)
  · rintro (rfl | rfl)
    · exact rewrite_order_both_traces.1
    · exact rewrite_order_both_traces.2

theorem rewrite_order_grammar_normal : InChomskyNormalForm rewriteOrderGrammar := by
  constructor
  · unfold FreshStart
    decide
  · intro r present
    simp only [rewriteOrderGrammar,Finset.mem_insert,Finset.mem_singleton] at present
    rcases present with rfl | rfl | rfl
    · exact Or.inr (Or.inr ⟨1,2,rfl⟩)
    · exact Or.inr (Or.inl ⟨false,rfl⟩)
    · exact Or.inr (Or.inl ⟨true,rfl⟩)

private abbrev OrderTree (a : Fin 3) := ParseTree rewriteOrderGrammar (.nonterminal a)

/-- Math Workspace anchor: h-1dd97e676ef0a7bb (rewriteOrderTree). -/
def rewriteOrderTree : OrderTree 0 :=
  binaryTree (b := 1) (c := 2) (by decide) (lexicalTree (letter := false) (by decide))
    (lexicalTree (letter := true) (by decide))

private theorem order_leaf_only (a : Fin 3) (letter : Bool)
    (leafRule : lexicalProduction rewriteOrderGrammar a letter ∈ rewriteOrderGrammar.rules)
    (aNonStart : a ≠ 0) (tree : OrderTree a) :
    tree = lexicalTree leafRule := by
  rcases cnf_tree_cases rewrite_order_grammar_normal tree with ⟨_,present,_⟩ | ⟨x,present,rfl⟩ |
    ⟨b,c,present,_,_,_⟩
  · exact (rewrite_order_grammar_normal.onlyInitialEmpty _ present rfl |> aNonStart).elim
  · have rules := (only_rule_at a _ present rfl).trans (only_rule_at a _ leafRule rfl).symm
    have output := congrArg (fun r : R => r.output) rules
    have letters := Symbol.terminal.inj (List.cons.inj output).1
    subst x
    rfl
  · have onlyStart : ∀ a b c, binaryProduction rewriteOrderGrammar a b c ∈ rewriteOrderGrammar.rules → a = 0 :=
      by decide
    exact (aNonStart (onlyStart a b c present)).elim

/-- Math Workspace anchor: h-1dd97e676ef0a7bb (rewrite_order_only_tree). -/
theorem rewrite_order_only_tree (tree : OrderTree 0) : tree = rewriteOrderTree := by
  rcases cnf_tree_cases rewrite_order_grammar_normal tree with ⟨_,present,_⟩ | ⟨x,present,_⟩ |
    ⟨b,c,present,left,right,rfl⟩
  · exact (by decide : emptyProduction rewriteOrderGrammar 0 ∉ rewriteOrderGrammar.rules) present |>.elim
  · have noLex : ∀ x, lexicalProduction rewriteOrderGrammar 0 x ∉ rewriteOrderGrammar.rules := by decide
    exact (noLex x present).elim
  · have only : ∀ b c, binaryProduction rewriteOrderGrammar 0 b c ∈ rewriteOrderGrammar.rules →
        b = 1 ∧ c = 2 := by decide
    obtain ⟨rfl,rfl⟩ := only b c present
    rw [order_leaf_only 1 false (by decide) (by decide) left,
      order_leaf_only 2 true (by decide) (by decide) right]
    rfl

/-- Math Workspace anchor: h-1dd97e676ef0a7bb (rewrite_order_tree_yield). -/
theorem rewrite_order_tree_yield : rewriteOrderTree.yield = [false,true] := rfl

/-- Math Workspace anchor: h-1dd97e676ef0a7bb (rewrite_order_exact_leftmost). -/
theorem rewrite_order_exact_leftmost (list : List R) :
    LeftmostPath rewriteOrderGrammar [.nonterminal 0] list ab ↔ list = leftFirstRules := by
  constructor
  · intro path
    let candidate : {trace : List R // LeftmostPath rewriteOrderGrammar [.nonterminal 0] trace ab} := ⟨list,path⟩
    obtain ⟨tree,equal⟩ := (parseTreeEquivLeftmostPath (g := rewriteOrderGrammar) 0 [false,true]).surjective candidate
    have rules := congrArg Subtype.val equal
    change tree.val.rules = list at rules
    rw [rewrite_order_only_tree tree.val] at rules
    exact rules.symm
  · rintro rfl
    exact rewriteOrderTree.cursor.toPath

end MathLibrary.MathematicalComputerScience.ContextFree
