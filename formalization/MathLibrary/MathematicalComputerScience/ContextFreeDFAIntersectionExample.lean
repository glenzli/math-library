import MathLibrary.MathematicalComputerScience.ContextFreeDFAIntersection

/-! The parity automaton and the labelled aabb parse of Exercise 8.4. -/

set_option autoImplicit false
set_option synthInstance.maxSize 256

namespace MathLibrary.MathematicalComputerScience.ContextFree

abbrev parityBlocksGrammar : ContextFreeGrammar Bool where
  NT := Fin 5
  initial := 0
  rules := {⟨0,[.nonterminal 3,.nonterminal 2]⟩,⟨0,[.nonterminal 3,.nonterminal 4]⟩,⟨0,[]⟩,
    ⟨1,[.nonterminal 3,.nonterminal 2]⟩,⟨1,[.nonterminal 3,.nonterminal 4]⟩,
    ⟨2,[.nonterminal 1,.nonterminal 4]⟩,⟨3,[.terminal false]⟩,⟨4,[.terminal true]⟩}

abbrev aParityAutomaton : DFA Bool Bool :=
  ⟨fun q a => if a then q else !q,false,{false}⟩

instance aParity_accept_decidable : DecidablePred (fun q => q ∈ aParityAutomaton.accept) :=
  fun q => inferInstanceAs (Decidable (q = false))

set_option maxHeartbeats 1500000 in
theorem parityBlocks_normal : InChomskyNormalForm parityBlocksGrammar := by
  constructor
  · intro rule member
    simp only [parityBlocksGrammar,Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rintro ⟨a,rhs⟩ member
    simp only [parityBlocksGrammar,Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with h | h | h | h | h | h | h | h
    · exact Or.inr (Or.inr ⟨3,2,congrArg ContextFreeRule.output h⟩)
    · exact Or.inr (Or.inr ⟨3,4,congrArg ContextFreeRule.output h⟩)
    · exact Or.inl ⟨congrArg ContextFreeRule.input h,congrArg ContextFreeRule.output h⟩
    · exact Or.inr (Or.inr ⟨3,2,congrArg ContextFreeRule.output h⟩)
    · exact Or.inr (Or.inr ⟨3,4,congrArg ContextFreeRule.output h⟩)
    · exact Or.inr (Or.inr ⟨1,4,congrArg ContextFreeRule.output h⟩)
    · exact Or.inr (Or.inl ⟨false,congrArg ContextFreeRule.output h⟩)
    · exact Or.inr (Or.inl ⟨true,congrArg ContextFreeRule.output h⟩)

abbrev parityBlocksProduct := dfaProductGrammar parityBlocksGrammar aParityAutomaton

theorem parity_S0_AT_labelled_rules :
    labelledProductions aParityAutomaton (binaryProduction parityBlocksGrammar 0 3 2) =
      (Finset.univ : Finset (Bool × Bool × Bool)).image
        (fun (r,t,s) => dfaBinary parityBlocksGrammar 0 3 2 r t s) := rfl

theorem parity_S0_AT_labelled_count :
    (labelledProductions aParityAutomaton (binaryProduction parityBlocksGrammar 0 3 2)).card = 8 := by decide

abbrev parity_a_leaf (start : Bool) :
    ParseTree parityBlocksProduct (dfaTag parityBlocksGrammar start 3 (!start)) :=
  .production _ _ (dfaProduct_rule_mem (.lexical start (show lexicalProduction parityBlocksGrammar 3 false ∈ parityBlocksGrammar.rules from by decide)))
    (.cons (.terminal false) .nil)

abbrev parity_b_leaf (start : Bool) :
    ParseTree parityBlocksProduct (dfaTag parityBlocksGrammar start 4 start) :=
  .production _ _ (dfaProduct_rule_mem (.lexical start (show lexicalProduction parityBlocksGrammar 4 true ∈ parityBlocksGrammar.rules from by decide)))
    (.cons (.terminal true) .nil)

def parity_ab_subtree : ParseTree parityBlocksProduct (dfaTag parityBlocksGrammar true 1 false) :=
  .production _ _ (dfaProduct_rule_mem (.binary true false false (by decide)))
    (.cons (parity_a_leaf true) (.cons (parity_b_leaf false) .nil))

def parity_abb_subtree : ParseTree parityBlocksProduct (dfaTag parityBlocksGrammar true 2 false) :=
  .production _ _ (dfaProduct_rule_mem (.binary true false false (by decide)))
    (.cons parity_ab_subtree (.cons (parity_b_leaf false) .nil))

def parity_aabb_subtree : ParseTree parityBlocksProduct (dfaTag parityBlocksGrammar false 0 false) :=
  .production _ _ (dfaProduct_rule_mem (.binary false true false (by decide)))
    (.cons (parity_a_leaf false) (.cons parity_abb_subtree .nil))

/-- Math Workspace anchor: h-dd55545a6fdbf235 (parity_aabb_labelled_yields). -/
theorem parity_aabb_labelled_yields :
    parity_ab_subtree.yield = [false,true] ∧ parity_abb_subtree.yield = [false,true,true] ∧
      parity_aabb_subtree.yield = [false,false,true,true] := ⟨rfl,rfl,rfl⟩

theorem parity_aabb_accepts : [false,false,true,true] ∈ parityBlocksProduct.language :=
  (language_iff_parse_tree _).mpr
    ⟨.production _ _ (dfaProduct_rule_mem (.entry false (by decide))) (.cons parity_aabb_subtree .nil),rfl⟩

/-- Math Workspace anchor: h-dd55545a6fdbf235 (parity_ab_rejects). -/
theorem parity_ab_rejects : [false,true] ∉ parityBlocksProduct.language := by
  rw [dfaProduct_language (g := parityBlocksGrammar) (d := aParityAutomaton) parityBlocks_normal]
  intro both
  exact (by decide : aParityAutomaton.eval [false,true] ≠ false) both.2

theorem parity_empty_accepts : [] ∈ parityBlocksProduct.language :=
  (language_iff_parse_tree _).mpr
    ⟨.production _ _ (dfaProduct_rule_mem (.entry false (by decide)))
      (.cons (.production _ _ (dfaProduct_rule_mem (.empty false (by decide))) .nil) .nil),rfl⟩

end MathLibrary.MathematicalComputerScience.ContextFree
