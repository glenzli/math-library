import MathLibrary.Combinatorics.FiniteClosures.ExtremeGenerators.MinimalGenerators
import MathLibrary.Combinatorics.AttributeClosure.Forward.Saturation
import Mathlib.Data.Fintype.Fin

/-! # Removing generators until no legal deletion remains -/

namespace MathLibrary.Combinatorics.FiniteClosures.DeletionProcesses

open ExtremeGenerators MathLibrary.Combinatorics.AttributeClosure.Forward

variable {α : Type*} [DecidableEq α]

/-- A legal move erases one present attribute and keeps the closure equal to the target. -/
def DeleteStep (c : ClosureOperator (Finset α)) (C B A : Finset α) : Prop :=
  ∃ x ∈ A, B = A.erase x ∧ c A = C ∧ c B = C

theorem deleteStep_wellFounded (c : ClosureOperator (Finset α)) (C : Finset α) :
    WellFounded (DeleteStep c C) := by
  apply Subrelation.wf (r := (measure Finset.card).rel) _ (measure Finset.card).wf
  intro B A h
  obtain ⟨x, present, rfl, _, _⟩ := h
  exact Finset.card_lt_card (Finset.erase_ssubset present)

/-- Finite traces of lawful deletions, with a generating set at the endpoint. -/
inductive DeletionTrace (c : ClosureOperator (Finset α)) (C : Finset α) :
    Finset α → Finset α → Prop
  | done {A} (generates : c A = C) : DeletionTrace c C A A
  | step {A B final} (move : DeleteStep c C B A) (rest : DeletionTrace c C B final) :
      DeletionTrace c C A final

theorem DeletionTrace.endpoint_generates {c : ClosureOperator (Finset α)} {C A B : Finset α}
    (trace : DeletionTrace c C A B) : c B = C := by
  induction trace with
  | done generates => exact generates
  | step _ _ ih => exact ih

def Terminal (c : ClosureOperator (Finset α)) (C A : Finset α) : Prop :=
  ∀ x ∈ A, c (A.erase x) ≠ C

theorem terminal_minimal (c : ClosureOperator (Finset α)) {C A : Finset α}
    (generates : c A = C) (terminal : Terminal c C A) : IsMinimalGenerator c C A := by
  refine ⟨generates, ?_⟩
  intro B proper alsoGenerates
  obtain ⟨x, inA, outB⟩ := Finset.not_subset.mp proper.2
  have inErase : B ⊆ A.erase x := fun y p =>
    Finset.mem_erase.mpr ⟨fun equal => outB (equal ▸ p), proper.subset p⟩
  have down : c (A.erase x) ⊆ C := generates ▸ c.monotone (Finset.erase_subset _ _)
  have up : C ⊆ c (A.erase x) := alsoGenerates ▸ c.monotone inErase
  exact terminal x inA (Finset.Subset.antisymm down up)

theorem exists_terminal_trace (c : ClosureOperator (Finset α)) {C A : Finset α}
    (generates : c A = C) : ∃ B, DeletionTrace c C A B ∧ Terminal c C B := by
  classical
  induction A using (deleteStep_wellFounded c C).induction with
  | _ A smaller =>
    by_cases terminal : Terminal c C A
    · exact ⟨A, DeletionTrace.done generates, terminal⟩
    have next : ∃ x ∈ A, c (A.erase x) = C := by
      by_contra absent
      exact terminal (fun x inside same => absent ⟨x, inside, same⟩)
    obtain ⟨x, present, same⟩ := next
    have move : DeleteStep c C (A.erase x) A := ⟨x, present, rfl, generates, same⟩
    obtain ⟨B, trace, stops⟩ := smaller (A.erase x) move same
    exact ⟨B, DeletionTrace.step move trace, stops⟩

/-- Every terminal trace under anti-exchange ends at the same extreme set. -/
theorem terminal_endpoint_eq_extremes (c : ClosureOperator (Finset α)) (exchange : AntiExchange c)
    {C A B : Finset α} (trace : DeletionTrace c C A B) (stops : Terminal c C B) :
    B = extremePoints c C := by
  have generated := trace.endpoint_generates
  have closed : c.IsClosed C := generated ▸ c.isClosed_closure B
  have minimal := terminal_minimal c generated stops
  have extremeGen := extreme_generates c exchange closed
  by_contra different
  have properlySmaller := Finset.ssubset_iff_subset_ne.mpr
    ⟨extreme_subset_generator c generated, Ne.symm different⟩
  exact minimal.2 _ properlySmaller extremeGen

/-- Having either of the first two attributes adds the other, while the third is independent. -/
def twoWayClosure : ClosureOperator (Finset (Fin 3)) :=
  closureOperator ({⟨{0}, {1}⟩, ⟨{1}, {0}⟩} : Finset (Rule (Fin 3)))

theorem twoWayClosure_apply (A : Finset (Fin 3)) :
    twoWayClosure A = if 0 ∈ A ∨ 1 ∈ A then A ∪ {0, 1} else A := by
  have check : ∀ B ∈ (Finset.univ : Finset (Fin 3)).powerset,
      twoWayClosure B = if 0 ∈ B ∨ 1 ∈ B then B ∪ {0, 1} else B := by decide
  exact check A (Finset.mem_powerset.mpr (Finset.subset_univ A))

theorem different_deletion_endpoints :
    DeletionTrace twoWayClosure {0, 1} {0, 1} {1} ∧ Terminal twoWayClosure {0, 1} {1} ∧
    DeletionTrace twoWayClosure {0, 1} {0, 1} {0} ∧ Terminal twoWayClosure {0, 1} {0} ∧
    ({0} : Finset (Fin 3)) ≠ {1} := by
  have eraseFirst : DeleteStep twoWayClosure {0, 1} {1} {0, 1} :=
    ⟨0, by decide, by decide, by decide, by decide⟩
  have eraseSecond : DeleteStep twoWayClosure {0, 1} {0} {0, 1} :=
    ⟨1, by decide, by decide, by decide, by decide⟩
  refine ⟨DeletionTrace.step eraseFirst (DeletionTrace.done (by decide)), ?_,
    DeletionTrace.step eraseSecond (DeletionTrace.done (by decide)), ?_, by decide⟩
  · unfold Terminal
    decide
  · unfold Terminal
    decide

end MathLibrary.Combinatorics.FiniteClosures.DeletionProcesses
