import MathLibrary.Combinatorics.IntervalOrders.UnboundedDimension.EndpointIntervals
import MathLibrary.Combinatorics.OrderDimension.StandardExamples.StandardExample
import Mathlib.Data.Set.Insert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MathLibrary.Combinatorics.IntervalOrders.Exercises

open MathLibrary.Combinatorics.OrderDimension

namespace FourPoints

/-- The points of the poset in exercise 35.1. -/
inductive Point
  | a | b | c | d
  deriving DecidableEq

open Point

instance : Fintype Point where
  elems := {a, b, c, d}
  complete x := by cases x <;> decide

/-- The three prescribed strict comparisons. -/
inductive Before : Point → Point → Prop
  | ac : Before a c
  | bc : Before b c
  | bd : Before b d

instance : PartialOrder Point where
  le x y := x = y ∨ Before x y
  le_refl _ := Or.inl rfl
  le_trans := by
    intro x y z xy yz
    rcases xy with rfl | xy
    · exact yz
    rcases yz with rfl | yz
    · exact Or.inr xy
    cases xy <;> cases yz
  le_antisymm := by
    intro x y xy yx
    rcases xy with rfl | xy
    · rfl
    rcases yx with equal | yx
    · exact equal.symm
    cases xy <;> cases yx

private theorem lt_iff_before (x y : Point) : x < y ↔ Before x y := by
  rw [lt_iff_le_not_ge]
  change ((x = y ∨ Before x y) ∧ ¬ (y = x ∨ Before y x)) ↔ Before x y
  refine ⟨?_, fun h => ⟨Or.inr h, ?_⟩⟩
  · rintro ⟨rfl | h, forbidden⟩
    · exact (forbidden (Or.inl rfl)).elim
    · exact h
  · intro reverse
    cases h <;> rcases reverse with equal | backwards <;> first | cases equal | cases backwards

/-- The only strict comparisons are a<c, b<c, and b<d. -/
theorem strict_comparisons (x y : Point) :
    x < y ↔ (x = a ∧ y = c) ∨ (x = b ∧ y = c) ∨ (x = b ∧ y = d) := by
  rw [lt_iff_before]
  constructor
  · intro h
    cases h <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Before.ac
    · exact Before.bc
    · exact Before.bd

/-- The ordered list of predecessor sets: empty, {b}, {a,b}. -/
def predecessorStage (i : Fin 3) : Set Point :=
  match i.val with
  | 0 => ∅
  | 1 => {b}
  | _ => {a, b}

private def stageIndex : Point → Fin 3
  | a | b => 0
  | c => 2
  | d => 1

/-- The one-based number of the point's strict predecessor set. -/
def s (x : Point) : ℕ := (stageIndex x).val + 1

/-- The first predecessor set containing the point, or four if there is none. -/
def t : Point → ℕ
  | a => 3
  | b => 2
  | c | d => 4

theorem predecessor_at_stage (x : Point) :
    strictPred x = predecessorStage (stageIndex x) := by
  ext y
  change y < x ↔ y ∈ predecessorStage (stageIndex x)
  rw [strict_comparisons]
  cases x <;> cases y <;> norm_num [predecessorStage, stageIndex] <;> decide

/-- Each stage is attained, and the three actual predecessor sets are strictly nested. -/
theorem predecessor_sets_exact :
    Set.range (strictPred (P := Point)) = Set.range predecessorStage ∧
      predecessorStage 0 ⊂ predecessorStage 1 ∧ predecessorStage 1 ⊂ predecessorStage 2 := by
  refine ⟨?_, Set.empty_ssubset_singleton, ?_⟩
  · ext D
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨stageIndex x, (predecessor_at_stage x).symm⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨a, predecessor_at_stage a⟩
      · exact ⟨d, predecessor_at_stage d⟩
      · exact ⟨c, predecessor_at_stage c⟩
  · exact Set.ssubset_insert (by simp : a ∉ ({b} : Set Point))

theorem exact_indices : (s a, s b, s c, s d) = (1, 1, 3, 2) ∧
    (t a, t b, t c, t d) = (3, 2, 4, 4) :=
  ⟨rfl, rfl⟩

/-- Membership begins at the first numbered set, with four reserved for absence. -/
theorem first_membership (x : Point) (i : Fin 3) :
    x ∈ predecessorStage i ↔ t x ≤ i.val + 1 := by
  cases x <;> fin_cases i <;> norm_num [predecessorStage, t] <;> decide

/-- The intervals with real endpoints from the one-based recipe in (35.2). -/
noncomputable def interval : IntervalModel Point where
  left x := (s x : ℝ)
  right x := (t x : ℝ) - 1 / 2
  valid := by
    intro x
    cases x <;> norm_num [s, stageIndex, t]
  lt_iff := by
    intro x y
    rw [strict_comparisons]
    cases x <;> cases y <;> norm_num [s, stageIndex, t] <;> decide

/-- The solution's four closed intervals, interpreted as subsets of the real line. -/
theorem intervals_exact :
    Set.Icc (interval.left a) (interval.right a) = Set.Icc (1 : ℝ) (5 / 2) ∧
    Set.Icc (interval.left b) (interval.right b) = Set.Icc (1 : ℝ) (3 / 2) ∧
    Set.Icc (interval.left c) (interval.right c) = Set.Icc (3 : ℝ) (7 / 2) ∧
    Set.Icc (interval.left d) (interval.right d) = Set.Icc (2 : ℝ) (7 / 2) := by
  norm_num [interval, s, stageIndex, t]

theorem interval_comparisons (x y : Point) :
    interval.right x < interval.left y ↔
      (x = a ∧ y = c) ∨ (x = b ∧ y = c) ∨ (x = b ∧ y = d) :=
  (interval.lt_iff x y).symm.trans (strict_comparisons x y)

/-- The other three unordered pairs of intervals have explicit common points. -/
theorem other_pairs_overlap :
    (Set.Icc (interval.left a) (interval.right a) ∩
      Set.Icc (interval.left b) (interval.right b)).Nonempty ∧
    (Set.Icc (interval.left a) (interval.right a) ∩
      Set.Icc (interval.left d) (interval.right d)).Nonempty ∧
    (Set.Icc (interval.left c) (interval.right c) ∩
      Set.Icc (interval.left d) (interval.right d)).Nonempty := by
  refine ⟨⟨1, ?_⟩, ⟨2, ?_⟩, ⟨3, ?_⟩⟩ <;> norm_num [interval, s, stageIndex, t, Set.mem_Icc]

end FourPoints

namespace StandardExample

open StandardExamples
open StandardExamples.Vertex

/-- Any two different indices give the actual induced chains aᵢ<bⱼ and aⱼ<bᵢ. -/
def inducedTwoPlusTwo {n : ℕ} {i j : Fin n} (different : i ≠ j) : TwoPlusTwo (Vertex n) where
  a := lower i
  x := upper j
  b := lower j
  y := upper i
  left_chain := strict_comparison.mpr ⟨i, j, rfl, rfl, different⟩
  right_chain := strict_comparison.mpr ⟨j, i, rfl, rfl, different.symm⟩
  bottom_bottom := by simp [Incomparable, different, different.symm]
  bottom_top := by simp [Incomparable]
  top_bottom := by simp [Incomparable]
  top_top := by simp [Incomparable, different, different.symm]

/-- Every standard example with at least two indices fails the interval-order criterion. -/
theorem not_interval_order {n : ℕ} (bound : 2 ≤ n) : ¬ Nonempty (IntervalModel (Vertex n)) := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have different : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  exact fun model => (intervalModel_iff_no_twoPlusTwo.mp model) ⟨inducedTwoPlusTwo different⟩

/-- Every induced suborder of an interval order inherits a representation, so an
interval order omits all the standard examples with at least two indices. -/
theorem no_induced_standard_example {n : ℕ} (bound : 2 ≤ n)
    {P : Type*} [PartialOrder P] (model : IntervalModel P) : IsEmpty (Vertex n ↪o P) := by
  refine ⟨fun embedding => not_interval_order bound ⟨?_⟩⟩
  exact {
    left := fun x => model.left (embedding x)
    right := fun x => model.right (embedding x)
    valid := fun x => model.valid (embedding x)
    lt_iff := fun x y => embedding.lt_iff_lt.symm.trans (model.lt_iff (embedding x) (embedding y))
  }

/-- Arbitrarily large order dimension is attained by interval orders that omit
every standard example with at least two indices. -/
theorem unbounded_dimension_without_standard_examples (d : ℕ) :
    ∃ n : ℕ, 4 ≤ n ∧ Nonempty (IntervalModel (EndpointInterval n)) ∧
      (∀ m : ℕ, 2 ≤ m → IsEmpty (Vertex m ↪o EndpointInterval n)) ∧
      ∀ k : ℕ, k ≤ d → ¬ ∃ family : Fin k → ExtensionOrder (EndpointInterval n), Realizes family := by
  obtain ⟨n, large, ⟨model⟩, lower⟩ := endpoint_interval_dimension_unbounded d
  exact ⟨n, large, ⟨model⟩, fun _ bound => no_induced_standard_example bound model, lower⟩

end StandardExample

end MathLibrary.Combinatorics.IntervalOrders.Exercises
