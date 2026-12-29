import MathLibrary.MathematicalComputerScience.VisibleSummaryRelations

/-! Computing a summary is equivalent to having an actual run over any base stack. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.VisiblyPushdown

universe u v w x y
variable {C : Type u} {R : Type v} {I : Type w} {Q : Type x} {G : Type y}

namespace VPA

variable (machine : VPA C R I Q G) [Fintype Q] [DecidableEq Q] [Fintype G] [DecidableEq G]

/-- Math Workspace anchor: h-a879117f35f00120 (nested_run_iff_summary). -/
theorem nested_run_iff_summary (nested : NestedWord C R I) (p q : Q) (base finish : List G) :
    machine.Runs nested.word ⟨p,base⟩ ⟨q,finish⟩ ↔
      finish = base ∧ (p,q) ∈ machine.nestedSummary nested := by
  induction nested generalizing p q base finish with
  | nil =>
    simp only [NestedWord.word,Runs,nestedSummary,Summary.mem_identity,Config.mk.injEq]
    exact ⟨fun h => ⟨h.2.symm,h.1⟩,fun h => ⟨h.2,h.1.symm⟩⟩
  | internal a rest ih =>
    simp only [NestedWord.word,Runs,nestedSummary,Summary.mem_compose,mem_internalSummary]
    constructor
    · rintro ⟨⟨middle,nextStack⟩,⟨stackEq,first⟩,tail⟩
      change nextStack = base at stackEq
      subst nextStack
      obtain ⟨same,later⟩ := (ih middle q base finish).mp tail
      exact ⟨same,middle,first,later⟩
    · rintro ⟨same,middle,first,later⟩
      exact ⟨⟨middle,base⟩,⟨rfl,first⟩,(ih middle q base finish).mpr ⟨same,later⟩⟩
  | wrap c inside r rest innerIH restIH =>
    simp only [NestedWord.word,Runs,machine.runs_append,nestedSummary,Summary.mem_compose,mem_wrapSummary]
    constructor
    · rintro ⟨⟨entry,callStack⟩,⟨mark,first,callEq⟩,⟨⟨exit,innerStack⟩,innerRun,
        ⟨⟨middle,returnStack⟩,⟨popMark,popEq,ret⟩,restRun⟩⟩⟩
      obtain ⟨sameInner,summaryInner⟩ := (innerIH entry exit callStack innerStack).mp innerRun
      have sameMark : mark :: base = popMark :: returnStack := (sameInner.trans callEq).symm.trans popEq
      obtain ⟨rfl,rfl⟩ := List.cons.inj sameMark
      obtain ⟨sameFinish,summaryRest⟩ := (restIH middle q base finish).mp restRun
      exact ⟨sameFinish,middle,⟨entry,exit,mark,first,summaryInner,ret⟩,summaryRest⟩
    · rintro ⟨sameFinish,middle,⟨entry,exit,mark,first,summaryInner,ret⟩,summaryRest⟩
      exact ⟨⟨entry,mark :: base⟩,⟨mark,first,rfl⟩,⟨⟨exit,mark :: base⟩,
        (innerIH entry exit (mark :: base) (mark :: base)).mpr ⟨rfl,summaryInner⟩,
        ⟨⟨middle,base⟩,⟨mark,rfl,ret⟩,(restIH middle q base finish).mpr ⟨sameFinish,summaryRest⟩⟩⟩⟩

/-- Math Workspace anchor: h-a879117f35f00120 (wordSummary). -/
def wordSummary (word : List (Letter C R I)) : Set (Q × Q) :=
  {pair | machine.Runs word ⟨pair.1,[]⟩ ⟨pair.2,[]⟩}

/-- Math Workspace anchor: h-a879117f35f00120 (word_summary_eq_nested). -/
theorem word_summary_eq_nested (nested : NestedWord C R I) :
    machine.wordSummary nested.word = (machine.nestedSummary nested : Set (Q × Q)) := by
  ext pair
  rcases pair with ⟨p,q⟩
  change machine.Runs nested.word ⟨p,[]⟩ ⟨q,[]⟩ ↔ (p,q) ∈ machine.nestedSummary nested
  simpa only [true_and] using machine.nested_run_iff_summary nested p q [] []

/-- Math Workspace anchor: h-a879117f35f00120 (balanced_run_iff_word_summary). -/
theorem balanced_run_iff_word_summary {word : List (Letter C R I)} (matched : WellMatched word)
    (p q : Q) (base finish : List G) :
    machine.Runs word ⟨p,base⟩ ⟨q,finish⟩ ↔ finish = base ∧ (p,q) ∈ machine.wordSummary word := by
  obtain ⟨nested,rfl⟩ := well_matched_has_nesting matched
  rw [word_summary_eq_nested]
  exact machine.nested_run_iff_summary nested p q base finish

omit [Fintype Q] [DecidableEq Q] [Fintype G] [DecidableEq G] in
/-- Math Workspace anchor: h-29cc874f7f313c2f (word_summary_nil). -/
theorem word_summary_nil (p q : Q) :
    (p,q) ∈ machine.wordSummary [] ↔ p = q := by
  change (⟨p,[]⟩ : Config Q G) = ⟨q,[]⟩ ↔ p = q
  simp

omit [Fintype Q] [DecidableEq Q] [Fintype G] [DecidableEq G] in
/-- Math Workspace anchor: h-29cc874f7f313c2f (word_summary_internal). -/
theorem word_summary_internal (a : I) (p q : Q) :
    (p,q) ∈ machine.wordSummary [.internal a] ↔ q ∈ machine.onInternal p a := by
  change (∃ next, machine.Moves (.internal a) ⟨p,[]⟩ next ∧ next = ⟨q,[]⟩) ↔ _
  simp [Moves]

/-- Math Workspace anchor: h-29cc874f7f313c2f (word_summary_concat). -/
theorem word_summary_concat {left right : List (Letter C R I)}
    (leftMatched : WellMatched left) (rightMatched : WellMatched right) (p q : Q) :
    (p,q) ∈ machine.wordSummary (left ++ right) ↔
      ∃ middle, (p,middle) ∈ machine.wordSummary left ∧ (middle,q) ∈ machine.wordSummary right := by
  obtain ⟨leftTree,rfl⟩ := well_matched_has_nesting leftMatched
  obtain ⟨rightTree,rfl⟩ := well_matched_has_nesting rightMatched
  rw [← NestedWord.word_append,word_summary_eq_nested,nested_summary_append,
    machine.word_summary_eq_nested leftTree,machine.word_summary_eq_nested rightTree]
  exact Summary.mem_compose

/-- Math Workspace anchor: h-29cc874f7f313c2f (word_summary_wrap). -/
theorem word_summary_wrap {inside : List (Letter C R I)} (matched : WellMatched inside) (c : C) (r : R)
    (p q : Q) :
    (p,q) ∈ machine.wordSummary (.call c :: (inside ++ [.ret r])) ↔
      ∃ entry exit mark, (entry,mark) ∈ machine.onCall p c ∧
        (entry,exit) ∈ machine.wordSummary inside ∧ q ∈ machine.onReturn exit r mark := by
  obtain ⟨tree,rfl⟩ := well_matched_has_nesting matched
  change (p,q) ∈ machine.wordSummary (NestedWord.wrap c tree r .nil).word ↔ _
  rw [word_summary_eq_nested,machine.word_summary_eq_nested tree]
  change (p,q) ∈ (machine.wrapSummary c r (machine.nestedSummary tree)).compose Summary.identity ↔ _
  rw [Summary.compose_identity]
  exact machine.mem_wrapSummary

end VPA

end MathLibrary.MathematicalComputerScience.VisiblyPushdown
