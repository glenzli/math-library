import MathLibrary.MathematicalComputerScience.ContextFreeUsefulLengths

/-! A productive recursive rule with a nonempty right sibling, Exercise 11.2. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

abbrev usefulLoopExample : ContextFreeGrammar (Fin 3) where
  NT := Fin 4
  initial := 0
  rules := {⟨0,[.nonterminal 1,.nonterminal 3]⟩,⟨1,[.nonterminal 1,.nonterminal 2]⟩,
    ⟨1,[.terminal 0]⟩,⟨2,[.terminal 1]⟩,⟨3,[.terminal 2]⟩}

set_option maxHeartbeats 800000 in
theorem usefulLoopExample_cnf : InChomskyNormalForm usefulLoopExample := by
  refine ⟨by unfold FreshStart; decide,?_⟩
  rintro ⟨a,rhs⟩ member
  change (⟨a,rhs⟩ : ContextFreeRule (Fin 3) (Fin 4)) ∈
    ({⟨0,[.nonterminal 1,.nonterminal 3]⟩,⟨1,[.nonterminal 1,.nonterminal 2]⟩,
      ⟨1,[.terminal 0]⟩,⟨2,[.terminal 1]⟩,⟨3,[.terminal 2]⟩} : Finset _) at member
  simp only [Finset.mem_insert,Finset.mem_singleton] at member
  rcases member with h | h | h | h | h
  · exact Or.inr (Or.inr ⟨1,3,congrArg ContextFreeRule.output h⟩)
  · exact Or.inr (Or.inr ⟨1,2,congrArg ContextFreeRule.output h⟩)
  · exact Or.inr (Or.inl ⟨0,congrArg ContextFreeRule.output h⟩)
  · exact Or.inr (Or.inl ⟨1,congrArg ContextFreeRule.output h⟩)
  · exact Or.inr (Or.inl ⟨2,congrArg ContextFreeRule.output h⟩)

private theorem loop_example_rule_view {a : Fin 4} {rhs : List (SententialSymbol usefulLoopExample)}
    (r : (⟨a,rhs⟩ : ContextFreeRule (Fin 3) (Fin 4)) ∈ usefulLoopExample.rules) :
    (a = 0 ∧ rhs = [.nonterminal 1,.nonterminal 3]) ∨
    (a = 1 ∧ rhs = [.nonterminal 1,.nonterminal 2]) ∨
    (a = 1 ∧ rhs = [.terminal 0]) ∨
    (a = 2 ∧ rhs = [.terminal 1]) ∨
    (a = 3 ∧ rhs = [.terminal 2]) := by
  simpa only [usefulLoopExample,Finset.mem_insert,Finset.mem_singleton,ContextFreeRule.mk.injEq] using r

def usefulLoop_b : ParseTree usefulLoopExample (.nonterminal 2) :=
  lexicalTree (letter := 1) (by decide)

def usefulLoop_c : ParseTree usefulLoopExample (.nonterminal 3) :=
  lexicalTree (letter := 2) (by decide)

def usefulLoop_A : ℕ → ParseTree usefulLoopExample (.nonterminal 1)
  | 0 => lexicalTree (letter := 0) (by decide)
  | n+1 => binaryTree (by decide) (usefulLoop_A n) usefulLoop_b

theorem usefulLoop_nonempty_sibling : usefulLoop_b.yield = [1] := rfl

theorem usefulLoop_A_yield (n : ℕ) : (usefulLoop_A n).yield = [0] ++ List.replicate n 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [usefulLoop_A,binaryTree_yield,ih,usefulLoop_nonempty_sibling]
    simp only [List.append_assoc]
    exact congrArg (fun tail => [0] ++ tail) (List.replicate_add n 1 1).symm

private theorem terminal_yield_of_single_rule {T : Type*} {g : ContextFreeGrammar T} {a : g.NT}
    {letter : T} (only : ∀ rhs, (⟨a,rhs⟩ : ContextFreeRule T g.NT) ∈ g.rules → rhs = [.terminal letter])
    (t : ParseTree g (.nonterminal a)) : t.yield = [letter] := by
  cases t with
  | production _ rhs present children =>
    obtain rfl := only rhs present
    cases children with
    | cons head tail =>
      cases head
      cases tail
      rfl

private theorem usefulLoop_b_exact (t : ParseTree usefulLoopExample (.nonterminal 2)) :
    t.yield = [1] := by
  apply terminal_yield_of_single_rule ?_ t
  intro rhs present
  rcases loop_example_rule_view present with h | h | h | h | h
  · exact ((by decide : (2 : Fin 4) ≠ 0) h.1).elim
  · exact ((by decide : (2 : Fin 4) ≠ 1) h.1).elim
  · exact ((by decide : (2 : Fin 4) ≠ 1) h.1).elim
  · exact h.2
  · exact ((by decide : (2 : Fin 4) ≠ 3) h.1).elim

private theorem usefulLoop_c_exact (t : ParseTree usefulLoopExample (.nonterminal 3)) :
    t.yield = [2] := by
  apply terminal_yield_of_single_rule ?_ t
  intro rhs present
  rcases loop_example_rule_view present with h | h | h | h | h
  · exact ((by decide : (3 : Fin 4) ≠ 0) h.1).elim
  · exact ((by decide : (3 : Fin 4) ≠ 1) h.1).elim
  · exact ((by decide : (3 : Fin 4) ≠ 1) h.1).elim
  · exact ((by decide : (3 : Fin 4) ≠ 2) h.1).elim
  · exact h.2

theorem usefulLoop_A_exact (tree : ParseTree usefulLoopExample (.nonterminal 1)) :
    ∃ n : ℕ, tree.yield = [0] ++ List.replicate n 1 := by
  have lengths (budget : ℕ) : ∀ t : ParseTree usefulLoopExample (.nonterminal 1),
      t.rules.length ≤ budget → ∃ n : ℕ, t.yield = [0] ++ List.replicate n 1 := by
    induction budget using Nat.strong_induction_on with
    | h budget smaller =>
      intro t bounded
      cases t with
      | production _ rhs present children =>
        rcases loop_example_rule_view present with h | h | h | h | h
        · exact ((by decide : (1 : Fin 4) ≠ 0) h.1).elim
        · obtain ⟨_,rfl⟩ := h
          cases children with
          | cons left other =>
            cases other with
            | cons right tail =>
              cases tail
              simp only [ParseTree.rules,ParseForest.rules,List.append_nil,List.length_cons,List.length_append] at bounded
              obtain ⟨n,reads⟩ := smaller left.rules.length (by omega) left le_rfl
              refine ⟨n+1,?_⟩
              simp only [ParseTree.yield,ParseForest.yield,List.append_nil,reads,usefulLoop_b_exact right,List.append_assoc]
              exact congrArg (fun tail => [0] ++ tail) (List.replicate_add n 1 1).symm
        · obtain ⟨_,rfl⟩ := h
          cases children with
          | cons leaf tail =>
            cases leaf
            cases tail
            exact ⟨0,rfl⟩
        · exact ((by decide : (1 : Fin 4) ≠ 2) h.1).elim
        · exact ((by decide : (1 : Fin 4) ≠ 3) h.1).elim
  exact lengths tree.rules.length tree le_rfl

/-- Math Workspace anchor: h-9b95473a850c2730 (usefulLoop_language_exact). -/
theorem usefulLoop_language_exact (word : List (Fin 3)) :
    word ∈ usefulLoopExample.language ↔ ∃ n : ℕ, word = [0] ++ List.replicate n 1 ++ [2] := by
  rw [language_iff_parse_tree]
  constructor
  · rintro ⟨tree,rfl⟩
    cases tree with
    | production _ rhs present children =>
      rcases loop_example_rule_view present with h | h | h | h | h
      · obtain ⟨_,rfl⟩ := h
        cases children with
        | cons left other =>
          cases other with
          | cons right tail =>
            cases tail
            obtain ⟨n,reads⟩ := usefulLoop_A_exact left
            exact ⟨n,by simp only [ParseTree.yield,ParseForest.yield,List.append_nil,reads,usefulLoop_c_exact right]⟩
      · exact ((by decide : (0 : Fin 4) ≠ 1) h.1).elim
      · exact ((by decide : (0 : Fin 4) ≠ 1) h.1).elim
      · exact ((by decide : (0 : Fin 4) ≠ 2) h.1).elim
      · exact ((by decide : (0 : Fin 4) ≠ 3) h.1).elim
  · rintro ⟨n,rfl⟩
    exact ⟨binaryTree (by decide) (usefulLoop_A n) usefulLoop_c,
      by rw [binaryTree_yield,usefulLoop_A_yield]; rfl⟩

theorem usefulLoop_useful_cycle : UsefulCNFCycle usefulLoopExample := by
  have atA : UsefulCNFVariable usefulLoopExample 1 :=
    ⟨⟨usefulLoop_A 0⟩,.single (.left (by decide) (usefulLoop_A 0) usefulLoop_c)⟩
  exact ⟨1,.single ⟨atA,.left (by decide) (usefulLoop_A 0) usefulLoop_b⟩⟩

/-- Math Workspace anchor: h-9b95473a850c2730 (usefulLoop_infinite). -/
theorem usefulLoop_infinite : Set.Infinite (usefulLoopExample.language : Set (List (Fin 3))) :=
  useful_cycle_infinite usefulLoopExample_cnf usefulLoop_useful_cycle

end MathLibrary.MathematicalComputerScience.ContextFree
