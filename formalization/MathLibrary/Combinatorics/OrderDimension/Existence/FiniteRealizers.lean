import MathLibrary.Combinatorics.OrderDimension.AlternatingCycles.Reversibility
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# A realizer from all ordered incomparable pairs

One requested reversal is acyclic. Pairwise choices of extensions, together
with one ordinary extension, give a finite nonempty family for a finite poset.
-/

namespace MathLibrary.Combinatorics.OrderDimension

universe u

variable {P : Type u} [PartialOrder P]

/-- A cycle containing only one kind of requested reversal would compare its two ends. -/
theorem single_request_has_no_alternating_cycle {x y : P} (h : Incomparable x y) :
    ¬ HasAlternatingCycle (fun a b : P => a = x ∧ b = y) := by
  let request (a b : P) : Prop := a = x ∧ b = y
  change ¬ HasAlternatingCycle request
  have step_ends {a b : P} (edge : AlternatingStep request a b) : a = y ∧ x ≤ b := by
    obtain ⟨c, ⟨hcx, hay⟩, hcb⟩ := edge
    exact ⟨hay, hcx ▸ hcb⟩
  have path_ends {a b : P} (path : Relation.TransGen (AlternatingStep request) a b) :
      a = y ∧ x ≤ b := by
    induction path with
    | single edge => exact step_ends edge
    | tail _ edge ih => exact ⟨ih.1, (step_ends edge).2⟩
  rintro ⟨a, path⟩
  obtain ⟨hay, hxa⟩ := path_ends path
  exact h.1 (hay ▸ hxa)

/-- Each orientation of an incomparable pair can be reversed in some extension. -/
theorem exists_extension_reversing_pair {x y : P} (h : Incomparable x y) :
    ∃ E : ExtensionOrder P, E.Reverses x y := by
  obtain ⟨E, hE⟩ := (reversible_iff_no_alternating_cycle _).2
    (single_request_has_no_alternating_cycle h)
  exact ⟨E, hE ⟨rfl, rfl⟩⟩

/-- Index the family by the ordered incomparable pairs, with an extra index for an
ordinary extension. The extra index allows the same construction on chains and the empty poset. -/
theorem exists_finite_realizer (P : Type u) [PartialOrder P] [Finite P] :
    ∃ I : Type u, Nonempty I ∧ Finite I ∧ ∃ family : I → ExtensionOrder P, Realizes family := by
  classical
  letI : Fintype P := Fintype.ofFinite P
  have hEmpty : ¬ HasAlternatingCycle (fun _ _ : P => False) := by
    rintro ⟨_, path⟩
    cases path with
    | single edge | tail _ edge => exact edge.choose_spec.1
  obtain ⟨ordinary, _⟩ := (reversible_iff_no_alternating_cycle _).2 hEmpty
  let I := Option {p : P × P // Incomparable p.1 p.2}
  let family : I → ExtensionOrder P
    | none => ordinary
    | some p => Classical.choose (exists_extension_reversing_pair p.property)
  refine ⟨I, ⟨none⟩, inferInstanceAs (Finite (Option {p : P × P // Incomparable p.1 p.2})),
    family, ?_⟩
  intro x y
  refine ⟨fun h i => (family i).extends_le h, ?_⟩
  intro all
  by_contra hxy
  by_cases hyx : y ≤ x
  · have h : x = y := (family none).antisymm (all none) ((family none).extends_le hyx)
    exact hxy h.le
  · have incomparable : Incomparable x y := ⟨hxy, hyx⟩
    let p : {p : P × P // Incomparable p.1 p.2} := ⟨(x, y), incomparable⟩
    have flipped : (family (some p)).Reverses x y :=
      Classical.choose_spec (exists_extension_reversing_pair incomparable)
    exact flipped.2 (all (some p))

/-- The sizes of nonempty finite realizers have a least element. -/
theorem exists_order_dimension (P : Type u) [PartialOrder P] [Finite P] :
    ∃ d : ℕ, 0 < d ∧ (∃ family : Fin d → ExtensionOrder P, Realizes family) ∧
      ∀ k : ℕ, 0 < k → (∃ family : Fin k → ExtensionOrder P, Realizes family) → d ≤ k := by
  classical
  obtain ⟨I, inhabited, finite, family, realizes⟩ := exists_finite_realizer P
  letI : Nonempty I := inhabited
  letI : Finite I := finite
  letI : Fintype I := Fintype.ofFinite I
  let numbering := Fintype.equivFin I
  have reindexed : Realizes (fun i => family (numbering.symm i)) := by
    intro x y
    refine ⟨fun h i => (realizes x y).1 h _, fun agrees => (realizes x y).2 ?_⟩
    intro i
    simpa only [Equiv.symm_apply_apply] using agrees (numbering i)
  have exists_size : ∃ d : ℕ, 0 < d ∧ ∃ L : Fin d → ExtensionOrder P, Realizes L :=
    ⟨Fintype.card I, Fintype.card_pos, _, reindexed⟩
  obtain ⟨positive, representative⟩ := Nat.find_spec exists_size
  exact ⟨Nat.find exists_size, positive, representative, fun _ hL hr =>
    Nat.find_min' exists_size ⟨hL, hr⟩⟩

end MathLibrary.Combinatorics.OrderDimension
