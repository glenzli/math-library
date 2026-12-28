import MathLibrary.Combinatorics.FiniteClosures.ExtremeGenerators.MinimalGenerators
import Mathlib.Order.UpperLower.Closure
import Mathlib.Data.Fintype.Fin

/-! # Upward closure on a finite chain -/

namespace MathLibrary.Combinatorics.FiniteClosures.ChainExample

open ExtremeGenerators

variable {α : Type*} [LinearOrder α] [Fintype α]

private def upwardMembers (A : Finset α) : Finset α :=
  Finset.univ.filter (fun x => ∃ a ∈ A, a ≤ x)

private theorem mem_upwardMembers (A : Finset α) (x : α) :
    x ∈ upwardMembers A ↔ ∃ a ∈ A, a ≤ x := by simp [upwardMembers]

/-- The finite closure operator whose value is the upward closure of the seed. -/
def upwardClosure : ClosureOperator (Finset α) where
  toFun := upwardMembers
  monotone' := by
    intro A B included x hit
    obtain ⟨a, member, ordered⟩ := (mem_upwardMembers A x).mp hit
    exact (mem_upwardMembers B x).mpr ⟨a, included member, ordered⟩
  le_closure' A x member := (mem_upwardMembers A x).mpr ⟨x, member, le_rfl⟩
  idempotent' A := by
    apply Finset.Subset.antisymm
    · intro x hit
      obtain ⟨b, intermediate, bx⟩ := (mem_upwardMembers _ x).mp hit
      obtain ⟨a, initial, ab⟩ := (mem_upwardMembers A b).mp intermediate
      exact (mem_upwardMembers A x).mpr ⟨a, initial, ab.trans bx⟩
    · intro x member
      exact (mem_upwardMembers _ x).mpr ⟨x, member, le_rfl⟩

theorem mem_upwardClosure (A : Finset α) (x : α) :
    x ∈ upwardClosure A ↔ ∃ a ∈ A, a ≤ x := mem_upwardMembers A x

theorem upwardClosure_coe (A : Finset α) :
    (upwardClosure A : Set α) = (upperClosure (A : Set α) : Set α) := by
  ext x
  exact (mem_upwardClosure A x).trans _root_.mem_upperClosure.symm

theorem upwardClosure_antiExchange : AntiExchange (upwardClosure : ClosureOperator (Finset α)) := by
  intro C closed x y different xOut yOut xFromY yFromX
  have source {a b : α} (outside : a ∉ C) (generated : a ∈ upwardClosure (insert b C)) : b ≤ a := by
    obtain ⟨point, present, below⟩ := (mem_upwardClosure _ _).mp generated
    rcases Finset.mem_insert.mp present with rfl | inC
    · exact below
    · have got := (mem_upwardClosure C a).mpr ⟨point, inC, below⟩
      exact (outside (closed.closure_eq ▸ got)).elim
  exact different (le_antisymm (source yOut yFromX) (source xOut xFromY))

/-- A nonempty closed set is the final segment beginning at its minimum. -/
theorem closed_chain_suffix {C : Finset α} (closed : upwardClosure.IsClosed C)
    (nonempty : C.Nonempty) (x : α) : x ∈ C ↔ C.min' nonempty ≤ x := by
  refine ⟨fun member => Finset.min'_le C x member, ?_⟩
  intro ordered
  have generated := (mem_upwardClosure C x).mpr ⟨C.min' nonempty, Finset.min'_mem C nonempty, ordered⟩
  exact closed.closure_eq ▸ generated

/-- The minimum is the single extreme point of a nonempty closed final segment. -/
theorem chain_extreme_singleton {C : Finset α} (nonempty : C.Nonempty) :
    extremePoints upwardClosure C = {C.min' nonempty} := by
  ext x
  rw [mem_extremePoints, Finset.mem_singleton]
  constructor
  · rintro ⟨inC, unavailable⟩
    by_contra different
    apply unavailable
    exact (mem_upwardClosure _ _).mpr ⟨C.min' nonempty,
      Finset.mem_erase.mpr ⟨Ne.symm different, Finset.min'_mem C nonempty⟩, Finset.min'_le C x inC⟩
  · rintro rfl
    refine ⟨Finset.min'_mem C nonempty, ?_⟩
    rintro generated
    obtain ⟨a, present, ordered⟩ := (mem_upwardClosure _ _).mp generated
    obtain ⟨different, inside⟩ := Finset.mem_erase.mp present
    exact different (le_antisymm ordered (Finset.min'_le C a inside))

theorem chain_minimum_generates {C : Finset α} (closed : upwardClosure.IsClosed C)
    (nonempty : C.Nonempty) : upwardClosure {C.min' nonempty} = C := by
  rw [← chain_extreme_singleton nonempty]
  exact extreme_generates upwardClosure upwardClosure_antiExchange closed

theorem chain_minimal_iff {C A : Finset α} (closed : upwardClosure.IsClosed C)
    (nonempty : C.Nonempty) : IsMinimalGenerator upwardClosure C A ↔ A = {C.min' nonempty} := by
  have ⟨_, _, only⟩ := unique_minimal_of_antiExchange upwardClosure upwardClosure_antiExchange closed
  have generates := chain_minimum_generates closed nonempty
  have minimum : IsMinimalGenerator upwardClosure C {C.min' nonempty} := by
    refine ⟨generates, ?_⟩
    intro B proper generatesB
    apply proper.2
    rw [← chain_extreme_singleton nonempty]
    exact extreme_subset_generator upwardClosure generatesB
  exact ⟨fun valid => (only A valid).trans (only _ minimum).symm, fun eq => eq.symm ▸ minimum⟩

end MathLibrary.Combinatorics.FiniteClosures.ChainExample
