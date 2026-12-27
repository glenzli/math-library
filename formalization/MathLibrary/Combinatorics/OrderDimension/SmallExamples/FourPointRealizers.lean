import MathLibrary.Combinatorics.IntervalOrders.Exercises.FourPointsAndStandardExample
import Mathlib.Data.Fintype.Prod

/-!
# Two four-point realizers

The two coordinate ranks of the diamond give the stated embedding. The other
four-point poset is the same order used in the interval exercise of Chapter 35.
-/

namespace MathLibrary.Combinatorics.OrderDimension.SmallExamples

open MathLibrary.Combinatorics.OrderDimension

private def extensionByRank {P : Type*} [PartialOrder P] (rank : P → Fin 4)
    (monotone : Monotone rank) (injective : Function.Injective rank) : ExtensionOrder P where
  rel x y := rank x ≤ rank y
  extends_le h := monotone h
  trans := le_trans
  antisymm h k := injective (le_antisymm h k)
  total _ _ := le_total _ _

private theorem realizer_needs_two {P : Type*} [PartialOrder P] {d : ℕ}
    {family : Fin d → ExtensionOrder P} (realizes : Realizes family) {x y : P}
    (incomparable : Incomparable x y) : 2 ≤ d := by
  classical
  have reversal {a b : P} (forbidden : ¬ a ≤ b) : ∃ i, (family i).Reverses a b := by
    have notAll : ¬ ∀ i, (family i).rel a b := fun all => forbidden ((realizes a b).2 all)
    obtain ⟨i, h⟩ := not_forall.mp notAll
    exact ⟨i, ((family i).total a b).resolve_left h, h⟩
  obtain ⟨i, hi⟩ := reversal incomparable.1
  obtain ⟨j, hj⟩ := reversal incomparable.2
  have distinct : i ≠ j := fun equal => hi.2 (equal.symm ▸ hj.1)
  have two : 1 < Fintype.card (Fin d) := Fintype.one_lt_card_iff_nontrivial.2 ⟨⟨i, j, distinct⟩⟩
  simpa only [Fintype.card_fin] using two

/-- Bottom, the two middle points and top are respectively `(0,0)`, `(1,0)`, `(0,1)`, `(1,1)`. -/
abbrev Diamond := Fin 2 × Fin 2

private def diamondFirst (x : Diamond) : Fin 4 := ⟨x.1.val + 2 * x.2.val, by omega⟩

private def diamondSecond (x : Diamond) : Fin 4 := diamondFirst x.swap

private theorem diamondFirst_monotone : Monotone diamondFirst := by
  intro x y h
  have first : x.1.val ≤ y.1.val := h.1
  have second : x.2.val ≤ y.2.val := h.2
  change x.1.val + 2 * x.2.val ≤ y.1.val + 2 * y.2.val
  omega

private theorem diamondFirst_injective : Function.Injective diamondFirst := by
  intro x y h
  have equal := congrArg Fin.val h
  change x.1.val + 2 * x.2.val = y.1.val + 2 * y.2.val at equal
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem diamondSecond_monotone : Monotone diamondSecond :=
  fun _ _ h => diamondFirst_monotone ⟨h.2, h.1⟩

private theorem diamondSecond_injective : Function.Injective diamondSecond := by
  intro x y h
  simpa only [Prod.swap_swap] using congrArg Prod.swap (diamondFirst_injective h)

private theorem diamond_rank_iff (x y : Diamond) :
    diamondFirst x ≤ diamondFirst y ∧ diamondSecond x ≤ diamondSecond y ↔ x ≤ y := by
  change (x.1.val + 2 * x.2.val ≤ y.1.val + 2 * y.2.val ∧
    x.2.val + 2 * x.1.val ≤ y.2.val + 2 * y.1.val) ↔ x.1.val ≤ y.1.val ∧ x.2.val ≤ y.2.val
  omega

/-- The orders `u<a<b<v` and `u<b<a<v`. -/
def diamondFamily (i : Fin 2) : ExtensionOrder Diamond :=
  if i = 0 then extensionByRank diamondFirst diamondFirst_monotone diamondFirst_injective
  else extensionByRank diamondSecond diamondSecond_monotone diamondSecond_injective

theorem diamond_realizes : Realizes diamondFamily := by
  intro x y
  refine ⟨fun h i => (diamondFamily i).extends_le h, fun agrees => (diamond_rank_iff x y).1 ⟨?_, ?_⟩⟩
  · simpa [diamondFamily, extensionByRank] using agrees 0
  · simpa [diamondFamily, extensionByRank] using agrees 1

/-- The position tuple is the corresponding chain-product embedding. -/
def diamondEmbedding : Diamond ↪o (Fin 2 → Fin 4) where
  toFun x i := if i = 0 then diamondFirst x else diamondSecond x
  inj' := by
    intro x y h
    apply diamondFirst_injective
    simpa using congrFun h (0 : Fin 2)
  map_rel_iff' := by
    intro x y
    refine ⟨fun h => (diamond_rank_iff x y).1 ⟨?_, ?_⟩, ?_⟩
    · simpa using h (0 : Fin 2)
    · simpa using h (1 : Fin 2)
    · intro h i
      change (if i = 0 then diamondFirst x else diamondSecond x) ≤
        (if i = 0 then diamondFirst y else diamondSecond y)
      by_cases zero : i = 0
      · simpa [zero] using diamondFirst_monotone h
      · simpa [zero] using diamondSecond_monotone h

/-- The actual rank pairs read using the textbook's one-based numbering. -/
theorem diamond_positions :
    let position (x : Diamond) := ((diamondEmbedding x 0).val + 1, (diamondEmbedding x 1).val + 1)
    position (0, 0) = (1, 1) ∧ position (1, 0) = (2, 3) ∧
      position (0, 1) = (3, 2) ∧ position (1, 1) = (4, 4) := by decide

theorem diamond_dimension_two :
    IsLeast {d : ℕ | ∃ family : Fin d → ExtensionOrder Diamond, Realizes family} 2 := by
  refine ⟨⟨diamondFamily, diamond_realizes⟩, ?_⟩
  rintro d ⟨family, realizes⟩
  exact realizer_needs_two realizes (x := (1, 0)) (y := (0, 1)) (by unfold Incomparable; decide)

namespace FourPointExercise

open MathLibrary.Combinatorics.IntervalOrders.Exercises.FourPoints (Point strict_comparisons)
open MathLibrary.Combinatorics.IntervalOrders.Exercises.FourPoints.Point

local instance : DecidableRel (fun x y : Point => x < y) := fun x y =>
  decidable_of_iff _ (strict_comparisons x y).symm

local instance : DecidableRel (fun x y : Point => x ≤ y) := fun x y =>
  decidable_of_iff (x = y ∨ x < y) ⟨fun h => h.elim Eq.le le_of_lt, fun h => (lt_or_eq_of_le h).symm⟩

private def firstRank : Point → Fin 4
  | a => 0
  | b => 1
  | c => 2
  | d => 3

private def secondRank : Point → Fin 4
  | a => 2
  | b => 0
  | c => 3
  | d => 1

/-- The orders `a<b<c<d` and `b<d<a<c`. -/
def family (i : Fin 2) : ExtensionOrder Point :=
  if i = 0 then extensionByRank firstRank (by intro x y; cases x <;> cases y <;> decide)
    (by intro x y; cases x <;> cases y <;> decide)
  else extensionByRank secondRank (by intro x y; cases x <;> cases y <;> decide)
    (by intro x y; cases x <;> cases y <;> decide)

/-- The six ordered incomparable pairs are precisely the two orientations of the three listed pairs. -/
theorem incomparable_pairs (x y : Point) : Incomparable x y ↔
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨ (x = c ∧ y = d) ∨ (x = d ∧ y = c) ∨
      (x = a ∧ y = d) ∨ (x = d ∧ y = a) := by
  unfold Incomparable
  cases x <;> cases y <;> decide

/-- The strict successors in the two-level order. -/
theorem successor_sets (x : Point) : {y : Point | x < y} =
    match x with
    | a => {c}
    | b => {c, d}
    | c => ∅
    | d => ∅ := by
  ext y
  cases x <;> cases y <;> simp [strict_comparisons]

/-- The three critical pairs of the exercise, with their orientations. -/
theorem critical_pairs (x y : Point) :
    CriticalPair x y ↔ (x = b ∧ y = a) ∨ (x = d ∧ y = c) ∨ (x = a ∧ y = d) := by
  unfold CriticalPair Incomparable
  cases x <;> cases y <;> decide

theorem specified_reversals :
    (family 0).Reverses b a ∧ (family 0).Reverses d c ∧ (family 1).Reverses a d := by
  simp [family, ExtensionOrder.Reverses, extensionByRank, firstRank, secondRank]

/-- The two specified orders reverse the complete list of critical pairs. -/
theorem realizes : Realizes family := by
  apply (realizes_iff_reverses_critical_pairs family).2
  intro x y critical
  rcases (critical_pairs x y).1 critical with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, specified_reversals.1⟩
  · exact ⟨0, specified_reversals.2.1⟩
  · exact ⟨1, specified_reversals.2.2⟩

theorem dimension_two :
    IsLeast {d : ℕ | ∃ family : Fin d → ExtensionOrder Point, Realizes family} 2 := by
  refine ⟨⟨family, realizes⟩, ?_⟩
  rintro d ⟨family, agrees⟩
  exact realizer_needs_two agrees ((incomparable_pairs a b).2 (Or.inl ⟨rfl, rfl⟩))

end FourPointExercise

end MathLibrary.Combinatorics.OrderDimension.SmallExamples
