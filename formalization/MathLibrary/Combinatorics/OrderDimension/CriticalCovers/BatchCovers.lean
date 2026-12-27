import MathLibrary.Combinatorics.OrderDimension.AlternatingCycles.Reversibility

/-!
# Covering critical pairs by reversible batches

The two criteria from Chapter 34 combine to describe realizers by covering
the critical pairs with batches containing no alternating cycles.
-/

namespace MathLibrary.Combinatorics.OrderDimension

universe u v

/-- A family of acyclic batches whose union contains all critical pairs. -/
structure AcyclicCriticalCover (P : Type u) [PartialOrder P] (I : Type v) where
  batch : I → P → P → Prop
  only_critical : ∀ i x y, batch i x y → CriticalPair x y
  covers : ∀ x y, CriticalPair x y → ∃ i, batch i x y
  acyclic : ∀ i, ¬ HasAlternatingCycle (batch i)

variable {P : Type u} [PartialOrder P]

/-- The index set of a realizer can also index an acyclic cover, in both directions. -/
theorem realizer_iff_acyclic_critical_cover [Finite P] {I : Type v} [Nonempty I] :
    (∃ family : I → ExtensionOrder P, Realizes family) ↔
      Nonempty (AcyclicCriticalCover P I) := by
  classical
  constructor
  · rintro ⟨family, realizes⟩
    let batch i x y := CriticalPair x y ∧ (family i).Reverses x y
    refine ⟨{ batch := batch, only_critical := fun _ _ _ h => h.1, covers := ?_, acyclic := ?_ }⟩
    · intro x y h
      obtain ⟨i, reversed⟩ := (realizes_iff_reverses_critical_pairs family).1 realizes x y h
      exact ⟨i, h, reversed⟩
    · intro i
      exact (reversible_iff_no_alternating_cycle (batch i)).1 ⟨family i, fun {_ _} h => h.2⟩
  · rintro ⟨cover⟩
    have reversible (i : I) := (reversible_iff_no_alternating_cycle (cover.batch i)).2 (cover.acyclic i)
    let family (i : I) := Classical.choose (reversible i)
    refine ⟨family, (realizes_iff_reverses_critical_pairs family).2 ?_⟩
    intro x y h
    obtain ⟨i, member⟩ := cover.covers x y h
    exact ⟨i, Classical.choose_spec (reversible i) member⟩

/-- A finite poset has no critical pairs exactly when all pairs are comparable. -/
theorem no_critical_pairs_iff_total [Finite P] :
    (∀ x y : P, ¬ CriticalPair x y) ↔ ∀ x y : P, x ≤ y ∨ y ≤ x := by
  classical
  constructor
  · intro noCritical x y
    by_contra notComparable
    have h : Incomparable x y := ⟨fun h => notComparable (Or.inl h), fun h => notComparable (Or.inr h)⟩
    obtain ⟨a, b, _, _, critical⟩ := critical_pair_below_above h
    exact noCritical a b critical
  · intro total x y critical
    exact (total x y).elim critical.1.1 critical.1.2

/-- Even without critical pairs, one keeps one extension in the positive-size convention. -/
theorem singleton_realizer_of_no_critical_pairs [Finite P] (h : ∀ x y : P, ¬ CriticalPair x y) :
    ∃ family : Fin 1 → ExtensionOrder P, Realizes family := by
  let chain : ExtensionOrder P := {
    rel := (· ≤ ·)
    extends_le := id
    trans := le_trans
    antisymm := le_antisymm
    total := no_critical_pairs_iff_total.1 h }
  exact ⟨fun _ => chain, fun _ _ => ⟨fun h _ => h, fun all => all 0⟩⟩

end MathLibrary.Combinatorics.OrderDimension
