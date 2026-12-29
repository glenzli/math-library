import MathLibrary.MathematicalComputerScience.CYKCountingTable
import MathLibrary.MathematicalComputerScience.ContextFreeTraceCounts

/-! The different ways that a tree and a chronological rewrite can be counted. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

private theorem two_symbol_rewrite {T N : Type} {a b : Symbol T N} {out : List (Symbol T N)}
    {rule : ContextFreeRule T N} (rewrite : rule.Rewrites [a,b] out) :
    (a = .nonterminal rule.input ∧ out = rule.output ++ [b]) ∨
    (b = .nonterminal rule.input ∧ out = a :: rule.output) := by
  cases rewrite with
  | head => exact Or.inl ⟨rfl,rfl⟩
  | cons _ later =>
    cases later with
    | head => exact Or.inr ⟨rfl,by rw [List.append_nil]⟩
    | cons _ impossible => exact (List.not_mem_nil impossible.nonterminal_input_mem).elim

local notation "startSymbol" => (Symbol.nonterminal (0 : Fin 3) : Symbol Bool (Fin 3))
local notation "leftSymbol" => (Symbol.nonterminal (1 : Fin 3) : Symbol Bool (Fin 3))
local notation "rightSymbol" => (Symbol.nonterminal (2 : Fin 3) : Symbol Bool (Fin 3))
local notation "letterA" => (Symbol.terminal false : Symbol Bool (Fin 3))
local notation "letterB" => (Symbol.terminal true : Symbol Bool (Fin 3))

abbrev abParseBranch : ContextFreeRule Bool (Fin 3) := ⟨0,[leftSymbol,rightSymbol]⟩
abbrev abWriteA : ContextFreeRule Bool (Fin 3) := ⟨1,[letterA]⟩
abbrev abWriteB : ContextFreeRule Bool (Fin 3) := ⟨2,[letterB]⟩

abbrev abOrderGrammar : ContextFreeGrammar Bool where
  NT := Fin 3
  initial := 0
  rules := {abParseBranch,abWriteA,abWriteB}

theorem abOrderGrammar_normal : InChomskyNormalForm abOrderGrammar := by
  constructor
  · unfold FreshStart
    decide
  · intro rule member
    change rule ∈ ({abParseBranch,abWriteA,abWriteB} : Finset (ContextFreeRule Bool (Fin 3))) at member
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl
    · exact Or.inr (Or.inr ⟨1,2,rfl⟩)
    · exact Or.inr (Or.inl ⟨false,rfl⟩)
    · exact Or.inr (Or.inl ⟨true,rfl⟩)

private theorem unique_ab_rule :
    ∀ r ∈ abOrderGrammar.rules, ∀ s ∈ abOrderGrammar.rules, r.input = s.input → r = s := by decide

private theorem trace_first_rule {g : ContextFreeGrammar Bool}
    {source finish : List (SententialSymbol g)} {rule : ContextFreeRule Bool g.NT}
    {rules : List (ContextFreeRule Bool g.NT)} (path : RewriteTrace g source (rule :: rules) finish) :
    ∃ next, rule ∈ g.rules ∧ rule.Rewrites source next ∧ RewriteTrace g next rules finish := by
  cases path with
  | step present rewrite rest => exact ⟨_,present,rewrite,rest⟩

private theorem list_of_length_three {X : Type} (list : List X) (size : list.length = 3) :
    ∃ first second third, list = [first,second,third] := by
  cases list with
  | nil => simp at size
  | cons first rest =>
    cases rest with
    | nil => simp at size
    | cons second rest =>
      cases rest with
      | nil => simp at size
      | cons third rest =>
        have remaining : rest = [] := List.length_eq_zero_iff.mp (by simpa using size)
        exact ⟨first,second,third,by rw [remaining]⟩

/-- Math Workspace anchor: h-44f19075d203d767 (ab_rewrite_orders). -/
theorem ab_rewrite_orders (rules : List (ContextFreeRule Bool (Fin 3))) :
    RewriteTrace abOrderGrammar [startSymbol] rules [letterA,letterB] ↔
      rules = [abParseBranch,abWriteA,abWriteB] ∨ rules = [abParseBranch,abWriteB,abWriteA] := by
  constructor
  · intro path
    have length := (cnf_trace_counts_to_nonempty_word abOrderGrammar_normal
      (word := [false,true]) (by decide) path rfl).2.2
    obtain ⟨first,second,third,rfl⟩ := list_of_length_three rules length
    obtain ⟨afterFirst,firstPresent,firstStep,rest⟩ := trace_first_rule path
    obtain ⟨afterSecond,secondPresent,secondStep,rest⟩ := trace_first_rule rest
    obtain ⟨_,thirdPresent,thirdStep,_⟩ := trace_first_rule rest
    obtain ⟨input,output⟩ := singleton_rewrite (g := abOrderGrammar) firstStep
    have firstIsBranch : first = abParseBranch := unique_ab_rule first firstPresent _ (by decide) input
    subst first
    change afterFirst = [leftSymbol,rightSymbol] at output
    subst afterFirst
    rcases two_symbol_rewrite secondStep with ⟨left,output⟩ | ⟨right,output⟩
    · have secondIsA : second = abWriteA :=
        unique_ab_rule second secondPresent _ (by decide) (Symbol.nonterminal.inj left.symm)
      subst second
      change afterSecond = [letterA,rightSymbol] at output
      subst afterSecond
      have thirdInput : third.input = 2 := by simpa using thirdStep.nonterminal_input_mem
      have thirdIsB : third = abWriteB := unique_ab_rule third thirdPresent _ (by decide) thirdInput
      exact Or.inl (by rw [thirdIsB])
    · have secondIsB : second = abWriteB :=
        unique_ab_rule second secondPresent _ (by decide) (Symbol.nonterminal.inj right.symm)
      subst second
      change afterSecond = [leftSymbol,letterB] at output
      subst afterSecond
      have thirdInput : third.input = 1 := by simpa using thirdStep.nonterminal_input_mem
      have thirdIsA : third = abWriteA := unique_ab_rule third thirdPresent _ (by decide) thirdInput
      exact Or.inr (by rw [thirdIsA])
  · rintro (rfl | rfl)
    · exact .step (g := abOrderGrammar) (r := abParseBranch) (by decide) ContextFreeRule.Rewrites.input_output
        (.step (g := abOrderGrammar) (r := abWriteA) (by decide) (.head [rightSymbol])
          (.step (g := abOrderGrammar) (r := abWriteB) (by decide) (.cons letterA (.head [])) (.stop (g := abOrderGrammar) [letterA,letterB])))
    · exact .step (g := abOrderGrammar) (r := abParseBranch) (by decide) ContextFreeRule.Rewrites.input_output
        (.step (g := abOrderGrammar) (r := abWriteB) (by decide) (.cons leftSymbol (.head []))
          (.step (g := abOrderGrammar) (r := abWriteA) (by decide) (.head [letterB]) (.stop (g := abOrderGrammar) [letterA,letterB])))

/-- Math Workspace anchor: h-44f19075d203d767 (one_tree_two_rewrite_orders). -/
theorem one_tree_two_rewrite_orders :
    parseCount abOrderGrammar 0 [false,true] = 1 ∧
      Nat.card {rules : List (ContextFreeRule Bool (Fin 3)) //
        RewriteTrace abOrderGrammar [startSymbol] rules [letterA,letterB]} = 2 := by
  refine ⟨(cykCount_spec abOrderGrammar_normal [false,true]).symm.trans (by decide),?_⟩
  let lists : Finset (List (ContextFreeRule Bool (Fin 3))) :=
    {[abParseBranch,abWriteA,abWriteB],[abParseBranch,abWriteB,abWriteA]}
  have valid (rules : List (ContextFreeRule Bool (Fin 3))) :
      RewriteTrace abOrderGrammar [startSymbol] rules [letterA,letterB] ↔ rules ∈ lists := by
    rw [ab_rewrite_orders]
    simp [lists]
  let equiv : {rules : List (ContextFreeRule Bool (Fin 3)) //
        RewriteTrace abOrderGrammar [startSymbol] rules [letterA,letterB]} ≃ ↥lists :=
    ⟨fun rules => ⟨rules.val,(valid _).mp rules.property⟩,
      fun rules => ⟨rules.val,(valid _).mpr rules.property⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr equiv,Nat.card_eq_fintype_card,Fintype.card_coe]
  decide

/-- Math Workspace anchor: h-44f19075d203d767 (two_trees_one_membership_entry). -/
theorem two_trees_one_membership_entry :
    parseCount equalStepsGrammar 0 [(),()] = 2 ∧
      equalStepsAB.yield = [(),()] ∧ equalStepsBA.yield = [(),()] ∧ equalStepsAB ≠ equalStepsBA ∧
      (Finset.univ.filter (fun a : equalStepsGrammar.NT =>
        cykFill [(),()] 2 0 2 a = true)) = {0} := by
  exact ⟨(cykCount_spec equalStepsGrammar_normal [(),()]).symm.trans (by decide),
    equal_steps_unequal_trees.1,equal_steps_unequal_trees.2.1,equal_steps_unequal_trees.2.2.1,by decide⟩

end MathLibrary.MathematicalComputerScience.ContextFree
