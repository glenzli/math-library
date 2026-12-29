import MathLibrary.MathematicalComputerScience.VisiblePushdownClosure
import MathLibrary.MathematicalComputerScience.VisibleSaturationEmptiness

/-! Inclusion by relative difference and the certified finite saturation procedure. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.VisiblyPushdown
namespace VPA

variable {C R I Q G Q' G' : Type*}
variable (left : VPA C R I Q G) [Fintype Q] [DecidableEq Q] [Fintype G] [DecidableEq G]
variable (right : VPA C R I Q' G') [Fintype Q'] [DecidableEq Q'] [Fintype G'] [DecidableEq G']

/-- Math Workspace anchor: h-00d6338d721e1a5b (differenceMachine). -/
def differenceMachine : VPA C R I (Summary Q × Summary Q') ((Summary Q × C) × (Summary Q' × C)) :=
  (left.determinize.productWith right.determinize.complementInW (· && ·)).asVPA

/-- Math Workspace anchor: h-00d6338d721e1a5b (difference_accepts_iff). -/
theorem difference_accepts_iff (word : List (Letter C R I)) :
    (left.differenceMachine right).accepts word ↔ left.accepts word ∧ ¬ right.accepts word := by
  rw [differenceMachine, DVPA.asVPA_accepts_iff, DVPA.product_accepts_and, DVPA.complement_accepts_iff,
    left.determinize_accepts, right.determinize_accepts]
  exact ⟨fun ⟨accepted, _, rejected⟩ => ⟨accepted, rejected⟩,
    fun ⟨accepted, rejected⟩ => ⟨accepted, accepted.1, rejected⟩⟩

variable (first : SaturationSearch C R I Q G) (second : SaturationSearch C R I Q' G')

omit [Fintype Q] [Fintype Q'] in
/-- Math Workspace anchor: h-00d6338d721e1a5b (differenceSearch). -/
def differenceSearch : SaturationSearch C R I (Summary Q × Summary Q') ((Summary Q × C) × (Summary Q' × C)) :=
  let leftSummaries := (first.states.product first.states).finsets
  let rightSummaries := (second.states.product second.states).finsets
  { calls := first.calls
    returns := first.returns
    internals := first.internals
    states := leftSummaries.product rightSummaries
    marks := (leftSummaries.product first.calls).product (rightSummaries.product first.calls)
    wrapFirst := first.wrapFirst }

variable [Fintype C] [DecidableEq C]

/-- Math Workspace anchor: h-00d6338d721e1a5b (inclusionCounterexample). -/
def inclusionCounterexample : Option (List (Letter C R I)) :=
  (left.differenceMachine right).acceptanceWitness (differenceSearch first second)

/-- Math Workspace anchor: h-00d6338d721e1a5b (inclusion_counterexample_sound). -/
theorem inclusion_counterexample_sound {word : List (Letter C R I)}
    (found : left.inclusionCounterexample right first second = some word) :
    left.accepts word ∧ ¬ right.accepts word := by
  exact (left.difference_accepts_iff right word).mp
    ((left.differenceMachine right).acceptance_witness_sound (differenceSearch first second) found).1

/-- Math Workspace anchor: h-00d6338d721e1a5b (inclusion_counterexample_none_iff). -/
theorem inclusion_counterexample_none_iff :
    left.inclusionCounterexample right first second = none ↔
      ∀ word : List (Letter C R I), left.accepts word → right.accepts word := by
  rw [inclusionCounterexample, VPA.acceptance_witness_none_iff]
  simp only [left.difference_accepts_iff]
  classical
  constructor
  · intro eliminates word accepted
    by_contra rejected
    exact eliminates word ⟨accepted, rejected⟩
  · rintro included word ⟨accepted, rejected⟩
    exact rejected (included word accepted)

/-- Math Workspace anchor: h-00d6338d721e1a5b (inclusionCheck). -/
def inclusionCheck : Bool := (left.inclusionCounterexample right first second).isNone

/-- Math Workspace anchor: h-00d6338d721e1a5b (inclusion_check_iff). -/
theorem inclusion_check_iff : left.inclusionCheck right first second = true ↔
    ∀ word : List (Letter C R I), left.accepts word → right.accepts word := by
  rw [← left.inclusion_counterexample_none_iff right first second]
  unfold inclusionCheck
  cases left.inclusionCounterexample right first second <;> simp

/-- Math Workspace anchor: h-00d6338d721e1a5b (equivalenceCheck). -/
def equivalenceCheck : Bool :=
  left.inclusionCheck right first second && right.inclusionCheck left second first

/-- Math Workspace anchor: h-00d6338d721e1a5b (equivalence_check_iff). -/
theorem equivalence_check_iff : left.equivalenceCheck right first second = true ↔
    ∀ word : List (Letter C R I), left.accepts word ↔ right.accepts word := by
  rw [equivalenceCheck, Bool.and_eq_true_iff, left.inclusion_check_iff, right.inclusion_check_iff]
  exact ⟨fun ⟨forward, backward⟩ word => ⟨forward word, backward word⟩,
    fun same => ⟨fun word => (same word).mp, fun word => (same word).mpr⟩⟩

end VPA
end MathLibrary.MathematicalComputerScience.VisiblyPushdown
