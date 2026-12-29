import MathLibrary.MathematicalComputerScience.VisibleRunSummaries

/-! The four-state example where an exit set loses essential stack information. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace MathLibrary.MathematicalComputerScience.VisiblyPushdown

/- States 0, 1, 2, 3 stand for p, u, v, q. The marks are false and true. -/
/-- Math Workspace anchor: h-49d191f5c5cc8101 (crossedMarkMachine). -/
def crossedMarkMachine : VPA Unit Unit Unit (Fin 4) Bool where
  onCall p _ := if p = 0 then {(1,false),(2,true)} else ∅
  onReturn p _ mark := if (p = 1 ∧ mark = true) ∨ (p = 2 ∧ mark = false) then {3} else ∅
  onInternal p _ := if p = 1 then {2} else if p = 2 then {1} else ∅
  initial := {0}
  final := {3}

abbrev CrossedNested := NestedWord Unit Unit Unit

/-- Math Workspace anchor: h-463fb99ef685db5f (crossedInternalBlock). -/
def crossedInternalBlock : ℕ → CrossedNested
  | 0 => .nil
  | n+1 => .internal () (crossedInternalBlock n)

/-- Math Workspace anchor: h-463fb99ef685db5f (crossedWrappedBlock). -/
def crossedWrappedBlock (inner : CrossedNested) : CrossedNested :=
  .wrap () inner () .nil

/-- Math Workspace anchor: h-a43f69ad6c0e80f3 (crossed_mark_summary_examples). -/
theorem crossed_mark_summary_examples :
    crossedMarkMachine.nestedSummary (crossedWrappedBlock (crossedInternalBlock 0)) = ∅ ∧
      crossedMarkMachine.nestedSummary (crossedWrappedBlock (crossedInternalBlock 1)) = {(0,3)} ∧
      crossedMarkMachine.nestedSummary (crossedWrappedBlock (crossedInternalBlock 2)) = ∅ := by
  decide

/-- Math Workspace anchor: h-49d191f5c5cc8101 (crossed_mark_actual_summaries). -/
theorem crossed_mark_actual_summaries :
    crossedMarkMachine.wordSummary [.call (),.ret ()] = (∅ : Set (Fin 4 × Fin 4)) ∧
      crossedMarkMachine.wordSummary [.call (),.internal (),.ret ()] = {(0,3)} ∧
      crossedMarkMachine.wordSummary [.call (),.internal (),.internal (),.ret ()] = ∅ := by
  change crossedMarkMachine.wordSummary (crossedWrappedBlock (crossedInternalBlock 0)).word = _ ∧
    crossedMarkMachine.wordSummary (crossedWrappedBlock (crossedInternalBlock 1)).word = _ ∧
    crossedMarkMachine.wordSummary (crossedWrappedBlock (crossedInternalBlock 2)).word = _
  rw [crossedMarkMachine.word_summary_eq_nested,crossedMarkMachine.word_summary_eq_nested,
    crossedMarkMachine.word_summary_eq_nested,crossed_mark_summary_examples.1,
    crossed_mark_summary_examples.2.1,crossed_mark_summary_examples.2.2]
  simp

/-- Math Workspace anchor: h-a43f69ad6c0e80f3 (crossed_mark_two_paths). -/
theorem crossed_mark_two_paths :
    (crossedMarkMachine.Moves (.call ()) ⟨0,[]⟩ ⟨1,[false]⟩ ∧
     crossedMarkMachine.Moves (.internal ()) ⟨1,[false]⟩ ⟨2,[false]⟩ ∧
     crossedMarkMachine.Moves (.ret ()) ⟨2,[false]⟩ ⟨3,[]⟩) ∧
    (crossedMarkMachine.Moves (.call ()) ⟨0,[]⟩ ⟨2,[true]⟩ ∧
     crossedMarkMachine.Moves (.internal ()) ⟨2,[true]⟩ ⟨1,[true]⟩ ∧
     crossedMarkMachine.Moves (.ret ()) ⟨1,[true]⟩ ⟨3,[]⟩) := by
  exact ⟨⟨⟨false,by decide,rfl⟩,⟨rfl,by decide⟩,⟨false,rfl,by decide⟩⟩,
    ⟨⟨true,by decide,rfl⟩,⟨rfl,by decide⟩,⟨true,rfl,by decide⟩⟩⟩

/-- Math Workspace anchor: h-a43f69ad6c0e80f3 (crossed_double_internal_is_restricted_identity). -/
theorem crossed_double_internal_is_restricted_identity :
    crossedMarkMachine.nestedSummary (crossedInternalBlock 2) = {(1,1),(2,2)} ∧
      crossedMarkMachine.nestedSummary (crossedInternalBlock 2) ≠ Summary.identity := by
  decide

/-- Math Workspace anchor: h-778e683110c6dcdf (crossedEntries). -/
def crossedEntries : Finset (Fin 4) := {1,2}

/-- Math Workspace anchor: h-778e683110c6dcdf (crossedRestrict). -/
def crossedRestrict (relation : Summary (Fin 4)) : Summary (Fin 4) :=
  relation.filter (fun edge => edge.1 ∈ crossedEntries)

/-- Math Workspace anchor: h-0ba96aabc3cdee0d (crossed_restricted_summaries). -/
theorem crossed_restricted_summaries :
    crossedRestrict (crossedMarkMachine.nestedSummary (crossedInternalBlock 0)) = {(1,1),(2,2)} ∧
      crossedRestrict (crossedMarkMachine.nestedSummary (crossedInternalBlock 1)) = {(1,2),(2,1)} := by
  decide

/-- Math Workspace anchor: h-0ba96aabc3cdee0d (crossed_same_outlets_different_wraps). -/
theorem crossed_same_outlets_different_wraps :
    let emptyInner := crossedRestrict (crossedMarkMachine.nestedSummary (crossedInternalBlock 0))
    let oneLetter := crossedRestrict (crossedMarkMachine.nestedSummary (crossedInternalBlock 1))
    emptyInner.image Prod.snd = crossedEntries ∧ oneLetter.image Prod.snd = crossedEntries ∧
      crossedMarkMachine.wrapSummary () () emptyInner = ∅ ∧
      crossedMarkMachine.wrapSummary () () oneLetter = {(0,3)} := by
  decide

end MathLibrary.MathematicalComputerScience.VisiblyPushdown
