import MathLibrary.MathematicalComputerScience.ContextFreeUnitRemoval

/-! Reachability calculations and the two boundary counterexamples of Chapter 6. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

abbrev cyclicUnitExample : ContextFreeGrammar Bool where
  NT := Fin 6
  initial := 0
  rules := {⟨0,[.nonterminal 1]⟩,⟨0,[.nonterminal 4]⟩,⟨0,[]⟩,
    ⟨1,[.nonterminal 2]⟩,⟨2,[.nonterminal 1]⟩,⟨2,[.nonterminal 3]⟩,
    ⟨2,[.terminal false]⟩,⟨3,[.terminal true]⟩,⟨4,[.nonterminal 5]⟩,
    ⟨5,[.nonterminal 4]⟩}

/-- Math Workspace anchor: h-ea954b7fb8ea5976 (cyclic_unit_reachable_sets). -/
theorem cyclic_unit_reachable_sets :
    [unitReachable cyclicUnitExample 0,unitReachable cyclicUnitExample 1,
      unitReachable cyclicUnitExample 2,unitReachable cyclicUnitExample 3,
      unitReachable cyclicUnitExample 4,unitReachable cyclicUnitExample 5] =
      [{0,1,2,3,4,5},{1,2,3},{1,2,3},{3},{4,5},{4,5}] := by decide

/-- Math Workspace anchor: h-ea954b7fb8ea5976 (cyclic_unit_result_rules). -/
theorem cyclic_unit_result_rules :
    unitFreeRules cyclicUnitExample =
      {⟨0,[.terminal false]⟩,⟨0,[.terminal true]⟩,⟨0,[]⟩,
        ⟨1,[.terminal false]⟩,⟨1,[.terminal true]⟩,⟨2,[.terminal false]⟩,
        ⟨2,[.terminal true]⟩,⟨3,[.terminal true]⟩} := by decide

abbrev nonfreshUnitExample : ContextFreeGrammar Unit where
  NT := Bool
  initial := false
  rules := {⟨false,[.nonterminal true,.nonterminal true]⟩,⟨false,[]⟩,
    ⟨true,[.nonterminal false]⟩,⟨true,[.terminal ()]⟩}

theorem nonfresh_unit_old_empty_only_start : OnlyInitialEmpty nonfreshUnitExample := by
  unfold OnlyInitialEmpty
  decide

theorem nonfresh_unit_start_on_rhs : ¬ FreshStart nonfreshUnitExample := by
  unfold FreshStart
  decide

theorem nonfresh_unit_copies_empty_to_nonstart :
    (⟨true,[]⟩ : ContextFreeRule Unit Bool) ∈ unitFreeRules nonfreshUnitExample := by decide

/-- Math Workspace anchor: h-cafd416a00e35278 (nonfresh_unit_result_not_only_start). -/
theorem nonfresh_unit_result_not_only_start : ¬ OnlyInitialEmpty (withoutUnit nonfreshUnitExample) := by
  intro only
  have same := only ⟨true,[]⟩ nonfresh_unit_copies_empty_to_nonstart rfl
  cases same

abbrev orderingExample : ContextFreeGrammar Unit where
  NT := Fin 3
  initial := 0
  rules := {⟨0,[.nonterminal 1,.nonterminal 2]⟩,⟨1,[.terminal ()]⟩,⟨2,[]⟩}

abbrev orderingUnitFirst : ContextFreeGrammar Unit where
  NT := Fin 3
  initial := 0
  rules := unitFreeRules orderingExample

abbrev orderingEpsilonFirst : ContextFreeGrammar Unit where
  NT := Fin 3
  initial := 0
  rules := (withoutEpsilon orderingExample).rules

abbrev epsilonAfterUnit : ContextFreeGrammar Unit where
  NT := Fin 3
  initial := 0
  rules := (withoutEpsilon orderingUnitFirst).rules

abbrev unitAfterEpsilon : ContextFreeGrammar Unit where
  NT := Fin 3
  initial := 0
  rules := unitFreeRules orderingEpsilonFirst

abbrev orderingBlindDelete : ContextFreeGrammar Unit where
  NT := Fin 3
  initial := 0
  rules := {⟨0,[.nonterminal 1,.nonterminal 2]⟩,⟨1,[.terminal ()]⟩}

theorem ordering_example_blind_delete_rules :
    orderingBlindDelete.rules = epsilonAfterUnit.rules.filter
      (fun r => (unitTarget (g := orderingExample) r.output).isNone) := by decide

theorem ordering_example_fresh : FreshStart orderingExample := by unfold FreshStart; decide

theorem ordering_example_unit_first_rules :
    unitFreeRules orderingExample = orderingExample.rules := by decide

theorem ordering_example_nullable :
    nullableSymbols orderingExample = {2} := by decide

theorem ordering_example_empty_after_unit_rules :
    epsilonAfterUnit.rules = ({⟨0,[.nonterminal 1,.nonterminal 2]⟩,
      ⟨0,[.nonterminal 1]⟩,⟨1,[.terminal ()]⟩} : Finset (ContextFreeRule Unit (Fin 3))) := by
  decide

theorem ordering_example_new_unit :
    (⟨0,[.nonterminal 1]⟩ : ContextFreeRule Unit (Fin 3)) ∈ epsilonAfterUnit.rules := by decide

theorem ordering_example_correct_rules :
    unitAfterEpsilon.rules = ({⟨0,[.nonterminal 1,.nonterminal 2]⟩,
      ⟨0,[.terminal ()]⟩,⟨1,[.terminal ()]⟩} : Finset (ContextFreeRule Unit (Fin 3))) := by
  decide

theorem ordering_example_correct_language : orderingExample.language = {([()] : List Unit)} := by
  have equality : unitAfterEpsilon.language = orderingExample.language :=
    (withoutUnit_language (g := orderingEpsilonFirst)).trans (withoutEpsilon_language (g := orderingExample))
  rw [← equality]
  ext word
  rw [language_iff_parse_tree]
  constructor
  · rintro ⟨tree,reads⟩
    cases tree with
    | production _ rhs present children =>
      rw [ordering_example_correct_rules,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at present
      rcases present with rule | rule | rule
      · have shape : rhs = [.nonterminal 1,.nonterminal 2] := congrArg ContextFreeRule.output rule
        subst rhs
        cases children with
        | cons first tail =>
          cases tail with
          | cons last rest =>
            cases last with
            | production _ other hasRule children =>
              rw [ordering_example_correct_rules,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hasRule
              rcases hasRule with bad | bad | bad
              · exact ((by decide : (2 : Fin 3) ≠ 0) (congrArg ContextFreeRule.input bad)).elim
              · exact ((by decide : (2 : Fin 3) ≠ 0) (congrArg ContextFreeRule.input bad)).elim
              · exact ((by decide : (2 : Fin 3) ≠ 1) (congrArg ContextFreeRule.input bad)).elim
      · have shape : rhs = [.terminal ()] := congrArg ContextFreeRule.output rule
        subst rhs
        cases children with
        | cons child tail =>
          cases child
          cases tail
          exact reads.symm
      · exact ((by decide : (0 : Fin 3) ≠ 1) (congrArg ContextFreeRule.input rule)).elim
  · intro member
    change word = [()] at member
    subst word
    exact ⟨lexicalTree (g := unitAfterEpsilon) (letter := ()) (by decide),rfl⟩

theorem ordering_example_blind_delete_empty : orderingBlindDelete.language = 0 :=
  (context_free_empty_iff_unproductive (g := orderingBlindDelete)).mpr (by decide)

/-- Math Workspace anchor: h-a3658dab413e78eb (ordering_example_blind_delete_loses_a). -/
theorem ordering_example_blind_delete_loses_a :
    ([()] : List Unit) ∈ orderingExample.language ∧ ([()] : List Unit) ∉ orderingBlindDelete.language := by
  constructor
  · rw [ordering_example_correct_language]
    rfl
  · rw [ordering_example_blind_delete_empty]
    exact fun impossible => impossible

end MathLibrary.MathematicalComputerScience.ContextFree
