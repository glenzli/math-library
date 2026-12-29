import MathLibrary.MathematicalComputerScience.ContextFreeDFAIntersection
import MathLibrary.MathematicalComputerScience.ContextFreeUsefulFiniteExample

/-! Decide inclusion into a complete DFA by checking the rejecting product for a witness. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {Q : Type} {g : ContextFreeGrammar T}
variable [Fintype Q] [DecidableEq Q] [DecidableEq T] [DecidableEq g.NT]

abbrev rejectingProduct (g : ContextFreeGrammar T) [DecidableEq g.NT] (d : DFA T Q)
    [DecidablePred (fun q => q ∈ d.accept)] : ContextFreeGrammar T :=
  @dfaProductGrammar T Q _ _ _ g _ dᶜ
    (fun q => inferInstanceAs (Decidable (q ∉ d.accept)))

variable {d : DFA T Q} [DecidablePred (fun q => q ∈ d.accept)]

theorem rejecting_product_language (normal : InChomskyNormalForm g) :
    (rejectingProduct g d).language = g.language ⊓ (d.accepts)ᶜ := by
  letI : DecidablePred (fun q => q ∈ dᶜ.accept) := fun q => inferInstanceAs (Decidable (q ∉ d.accept))
  rw [rejectingProduct,dfaProduct_language (g := g) (d := dᶜ) normal,DFA.accepts_compl]

def rejectingProductHasWord (g : ContextFreeGrammar T) [DecidableEq g.NT] [Fintype g.NT] (d : DFA T Q)
    [DecidablePred (fun q => q ∈ d.accept)] : Bool :=
  letI : Fintype (rejectingProduct g d).NT := inferInstanceAs (Fintype (DFAProductName g Q))
  letI : DecidableEq (rejectingProduct g d).NT := inferInstanceAs (DecidableEq (DFAProductName g Q))
  decide ((rejectingProduct g d).initial ∈ marks (rejectingProduct g d) true (Fintype.card (rejectingProduct g d).NT))

variable [Fintype g.NT]

/-- Math Workspace anchor: h-85bf16fef3992327 (rejecting_product_flag_iff_witness). -/
theorem rejecting_product_flag_iff_witness (normal : InChomskyNormalForm g) :
    rejectingProductHasWord g d = true ↔ ∃ word ∈ g.language, word ∉ d.accepts := by
  letI : Fintype (rejectingProduct g d).NT := inferInstanceAs (Fintype (DFAProductName g Q))
  letI : DecidableEq (rejectingProduct g d).NT := inferInstanceAs (DecidableEq (DFAProductName g Q))
  change decide ((rejectingProduct g d).initial ∈ marks (rejectingProduct g d) true
    (Fintype.card (rejectingProduct g d).NT)) = true ↔ _
  rw [decide_eq_true_eq,productive_marks_exact]
  constructor
  · rintro ⟨w,derives⟩
    have present := ((rejectingProduct g d).mem_language_iff w).mpr derives
    rw [rejecting_product_language (d := d) normal] at present
    exact ⟨w,present.1,present.2⟩
  · rintro ⟨w,original,rejected⟩
    refine ⟨w,((rejectingProduct g d).mem_language_iff w).mp ?_⟩
    rw [rejecting_product_language (d := d) normal]
    exact ⟨original,rejected⟩

theorem rejecting_product_flag_iff_inclusion (normal : InChomskyNormalForm g) :
    rejectingProductHasWord g d = false ↔ ∀ word ∈ g.language, word ∈ d.accepts := by
  classical
  constructor
  · intro no word original
    by_contra rejected
    have yes := (rejecting_product_flag_iff_witness (d := d) normal).2 ⟨word,original,rejected⟩
    rw [no] at yes
    cases yes
  · intro all
    cases result : rejectingProductHasWord g d with
    | false => rfl
    | true =>
      obtain ⟨word,original,rejected⟩ := (rejecting_product_flag_iff_witness (d := d) normal).1 result
      exact (rejected (all word original)).elim

def normalizedRejectingProductHasWord {A : Type} [Fintype A] [DecidableEq A]
    (grammar : ContextFreeGrammar A) [DecidableEq grammar.NT] [Fintype grammar.NT] (automaton : DFA A Q)
    [DecidablePred (fun q => q ∈ automaton.accept)] : Bool :=
  letI : DecidableEq (normalizeToCNF grammar).NT :=
    inferInstanceAs (DecidableEq (BinaryName (cnfTerminalStage grammar)))
  letI : Fintype (normalizeToCNF grammar).NT :=
    inferInstanceAs (Fintype (BinaryName (cnfTerminalStage grammar)))
  rejectingProductHasWord (normalizeToCNF grammar) automaton

/-- Math Workspace anchor: h-85bf16fef3992327 (normalized_rejecting_product_flag_iff_inclusion). -/
theorem normalized_rejecting_product_flag_iff_inclusion {A : Type} [Fintype A] [DecidableEq A]
    (grammar : ContextFreeGrammar A) [DecidableEq grammar.NT] [Fintype grammar.NT] (automaton : DFA A Q)
    [DecidablePred (fun q => q ∈ automaton.accept)] :
    normalizedRejectingProductHasWord grammar automaton = false ↔
      ∀ word ∈ grammar.language, word ∈ automaton.accepts := by
  letI : DecidableEq (normalizeToCNF grammar).NT :=
    inferInstanceAs (DecidableEq (BinaryName (cnfTerminalStage grammar)))
  letI : Fintype (normalizeToCNF grammar).NT :=
    inferInstanceAs (Fintype (BinaryName (cnfTerminalStage grammar)))
  change rejectingProductHasWord (normalizeToCNF grammar) automaton = false ↔ _
  rw [rejecting_product_flag_iff_inclusion (d := automaton) (normalizeToCNF_normal (g := grammar)),
    normalizeToCNF_language (g := grammar)]

abbrev inclusionExample : ContextFreeGrammar (Fin 3) where
  NT := Fin 4
  initial := 0
  rules := {⟨0,[.nonterminal 1,.nonterminal 2]⟩,⟨0,[.nonterminal 1,.nonterminal 3]⟩,
    ⟨1,[.terminal 0]⟩,⟨2,[.terminal 1]⟩,⟨3,[.terminal 2]⟩}

set_option maxHeartbeats 800000 in
theorem inclusionExample_normal : InChomskyNormalForm inclusionExample := by
  constructor
  · unfold FreshStart
    decide
  · rintro ⟨a,rhs⟩ member
    change (⟨a,rhs⟩ : ContextFreeRule (Fin 3) (Fin 4)) ∈
      ({⟨0,[.nonterminal 1,.nonterminal 2]⟩,⟨0,[.nonterminal 1,.nonterminal 3]⟩,
        ⟨1,[.terminal 0]⟩,⟨2,[.terminal 1]⟩,⟨3,[.terminal 2]⟩} : Finset _) at member
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with h | h | h | h | h
    · exact Or.inr (Or.inr ⟨1,2,congrArg ContextFreeRule.output h⟩)
    · exact Or.inr (Or.inr ⟨1,3,congrArg ContextFreeRule.output h⟩)
    · exact Or.inr (Or.inl ⟨0,congrArg ContextFreeRule.output h⟩)
    · exact Or.inr (Or.inl ⟨1,congrArg ContextFreeRule.output h⟩)
    · exact Or.inr (Or.inl ⟨2,congrArg ContextFreeRule.output h⟩)

def inclusionWords (symbol : SententialSymbol inclusionExample) : Finset (List (Fin 3)) :=
  match symbol with
  | .terminal a => {[a]}
  | .nonterminal n =>
    match n.val with
    | 0 => {[0,1],[0,2]}
    | 1 => {[0]}
    | 2 => {[1]}
    | _ => {[2]}

private theorem inclusion_example_allowed :
    ∀ r ∈ inclusionExample.rules,
      finiteSentenceWords inclusionWords r.output ⊆ inclusionWords (.nonterminal r.input) := by decide

theorem inclusion_example_language (word : List (Fin 3)) :
    word ∈ inclusionExample.language ↔ word = [0,1] ∨ word = [0,2] := by
  constructor
  · intro present
    have terminal (w : List (Fin 3)) : w ∈ finiteSentenceWords inclusionWords (w.map Symbol.terminal) := by
      induction w with
      | nil => exact Finset.mem_singleton_self _
      | cons first rest ih =>
        exact finiteSentenceWords_cons.mpr ⟨[first],Finset.mem_singleton_self _,rest,ih,rfl⟩
    have declared := finite_sentence_derives_subset inclusion_example_allowed
      ((inclusionExample.mem_language_iff word).mp present) (terminal word)
    obtain ⟨left,h,right,r,eq⟩ := finiteSentenceWords_cons.mp declared
    obtain rfl : right = [] := Finset.mem_singleton.mp r
    rw [List.append_nil] at eq
    simpa [eq,inclusionWords] using h
  · rintro (rfl | rfl)
    · exact (language_iff_parse_tree _).mpr
        ⟨binaryTree (b := 1) (c := 2) (by decide)
          (lexicalTree (letter := 0) (by decide)) (lexicalTree (letter := 1) (by decide)),rfl⟩
    · exact (language_iff_parse_tree _).mpr
        ⟨binaryTree (b := 1) (c := 3) (by decide)
          (lexicalTree (letter := 0) (by decide)) (lexicalTree (letter := 2) (by decide)),rfl⟩

abbrev noC : DFA (Fin 3) Bool :=
  ⟨fun dead a => dead || (a == 2),false,{false}⟩

abbrev aThenBOrC : DFA (Fin 3) (Fin 4) :=
  ⟨fun state a =>
    match state.val with
    | 0 => if a = 0 then 1 else 3
    | 1 => if a = 0 then 3 else 2
    | _ => 3,0,{2}⟩

instance noC_accept_decidable : DecidablePred (fun q => q ∈ noC.accept) :=
  fun q => inferInstanceAs (Decidable (q = false))

instance aThenBOrC_accept_decidable : DecidablePred (fun q => q ∈ aThenBOrC.accept) :=
  fun q => inferInstanceAs (Decidable (q = 2))

theorem inclusion_example_paths :
    [noC.start,noC.eval [0],noC.eval [0,1],noC.eval [0,2]] = [false,false,false,true] ∧
    [aThenBOrC.start,aThenBOrC.eval [0],aThenBOrC.eval [0,1],aThenBOrC.eval [0,2]] =
      [0,1,2,2] := by decide

/-- Math Workspace anchor: h-782e40a16f12c66e (rejecting_noC_exact). -/
theorem rejecting_noC_exact (word : List (Fin 3)) :
    word ∈ (rejectingProduct inclusionExample noC).language ↔ word = [0,2] := by
  rw [rejecting_product_language (d := noC) inclusionExample_normal]
  change (word ∈ inclusionExample.language ∧ word ∉ noC.accepts) ↔ _
  rw [inclusion_example_language]
  constructor
  · rintro ⟨rfl | rfl,rejects⟩
    · exact (rejects (by change noC.eval [0,1] = false; decide)).elim
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl,by change noC.eval [0,2] ≠ false; decide⟩

theorem inclusion_example_second : ∀ word ∈ inclusionExample.language, word ∈ aThenBOrC.accepts := by
  intro word belongs
  change aThenBOrC.eval word = 2
  rcases (inclusion_example_language word).mp belongs with rfl | rfl <;> decide

/-- Math Workspace anchor: h-782e40a16f12c66e (inclusion_example_flags). -/
theorem inclusion_example_flags :
    rejectingProductHasWord inclusionExample noC = true ∧
      rejectingProductHasWord inclusionExample aThenBOrC = false := by
  refine ⟨(rejecting_product_flag_iff_witness (d := noC) inclusionExample_normal).mpr ?_,
    (rejecting_product_flag_iff_inclusion (d := aThenBOrC) inclusionExample_normal).mpr inclusion_example_second⟩
  exact ⟨[0,2],(inclusion_example_language _).mpr (Or.inr rfl),by change noC.eval [0,2] ≠ false; decide⟩

theorem rejecting_second_empty : (rejectingProduct inclusionExample aThenBOrC).language = 0 := by
  rw [rejecting_product_language (d := aThenBOrC) inclusionExample_normal]
  ext word
  change (word ∈ inclusionExample.language ∧ word ∉ aThenBOrC.accepts) ↔ False
  exact iff_of_false (fun ⟨left,right⟩ => right (inclusion_example_second word left)) id

end MathLibrary.MathematicalComputerScience.ContextFree
