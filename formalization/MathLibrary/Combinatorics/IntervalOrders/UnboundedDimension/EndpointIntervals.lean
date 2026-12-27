import MathLibrary.Combinatorics.IntervalOrders.Characterization.FiniteIntervals
import MathLibrary.Combinatorics.IntervalOrders.ShiftColoring.IncomingColors
import MathLibrary.Combinatorics.OrderDimension.Existence.FiniteRealizers
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

/-!
# Interval orders with unbounded dimension

Touching endpoint intervals give critical pairs. Consecutive such pairs
form alternating two-cycles, so any realizer colors the triple shift graph.
-/

namespace MathLibrary.Combinatorics.IntervalOrders

open MathLibrary.Combinatorics.OrderDimension

/-- These are the intervals whose two distinct endpoints lie in `Fin n`. -/
def EndpointInterval (n : ℕ) := ShiftPair (Fin n)

variable {n : ℕ}

private theorem separation_asymm {x y : EndpointInterval n} (h : x.last < y.first)
    (k : y.last < x.first) : False :=
  lt_irrefl x.first (x.increasing.trans (h.trans (y.increasing.trans k)))

instance : PartialOrder (EndpointInterval n) where
  le x y := x = y ∨ x.last < y.first
  lt x y := x.last < y.first
  le_refl _ := Or.inl rfl
  le_trans _ y _ h k := by
    rcases h with rfl | before
    · exact k
    rcases k with rfl | after
    · exact Or.inr before
    · exact Or.inr (before.trans (y.increasing.trans after))
  le_antisymm _ _ h k := by
    rcases h with equal | before
    · exact equal
    rcases k with equal | after
    · exact equal.symm
    · exact (separation_asymm before after).elim
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | after)
      · exact separation_asymm h h
      · exact separation_asymm h after
    · rintro ⟨h, notBack⟩
      exact h.resolve_left (fun e => notBack (Or.inl e.symm))

instance : Finite (EndpointInterval n) :=
  Finite.of_injective (fun x : EndpointInterval n => (x.first, x.last)) (by
    intro x y h
    cases x
    cases y
    simp_all)

/-- The order is represented by the actual closed intervals using those endpoints. -/
def endpointIntervalModel (n : ℕ) : IntervalModel (EndpointInterval n) where
  left x := (x.first.val : ℝ)
  right x := (x.last.val : ℝ)
  valid x := by exact_mod_cast x.increasing.le
  lt_iff _ _ := by exact Nat.cast_lt.symm

/-- The first interval in the touching pair associated to a triple. -/
def ShiftTriple.lower (t : ShiftTriple (Fin n)) : EndpointInterval n :=
  ⟨t.first, t.middle, t.first_lt_middle⟩

/-- The second interval in the touching pair associated to a triple. -/
def ShiftTriple.upper (t : ShiftTriple (Fin n)) : EndpointInterval n :=
  ⟨t.middle, t.last, t.middle_lt_last⟩

/-- The shared endpoint prevents strict separation, and the strict order of endpoints
gives both inclusions required of a critical pair. -/
theorem ShiftTriple.touching_critical (t : ShiftTriple (Fin n)) : CriticalPair t.lower t.upper := by
  have different : t.lower ≠ t.upper := fun h =>
    t.first_lt_middle.ne (congrArg (fun x : EndpointInterval n => x.first) h)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro (equal | separated)
    · exact different equal
    · exact lt_irrefl t.middle separated
  · rintro (equal | separated)
    · exact different equal.symm
    · exact (t.first_lt_middle.trans t.middle_lt_last).not_gt separated
  · intro x h
    exact (show x.last < t.first from h).trans t.first_lt_middle
  · intro y h
    exact t.middle_lt_last.trans (show t.last < y.first from h)

/-- Reverse the consecutive pairs `(x,y)` and `(y,z)` in the interval poset. -/
def consecutiveRequests (x y z : EndpointInterval n) (a b : EndpointInterval n) : Prop :=
  (a = x ∧ b = y) ∨ (a = y ∧ b = z)

/-- The comparison `x < z` and the equality between the middle intervals form a two-cycle. -/
theorem consecutiveRequests_have_cycle {x y z : EndpointInterval n} (hxz : x < z) :
    HasAlternatingCycle (consecutiveRequests x y z) := by
  have forward : AlternatingStep (consecutiveRequests x y z) y z :=
    ⟨x, Or.inl ⟨rfl, rfl⟩, hxz.le⟩
  have back : AlternatingStep (consecutiveRequests x y z) z y :=
    ⟨y, Or.inr ⟨rfl, rfl⟩, le_rfl⟩
  exact ⟨y, (Relation.TransGen.single forward).tail back⟩

/-- Color each increasing triple by an extension reversing its touching critical pair. -/
theorem triple_coloring_of_endpoint_realizer {I : Type*}
    {family : I → ExtensionOrder (EndpointInterval n)} (h : Realizes family) :
    ∃ color : ShiftTriple (Fin n) → I, ProperTripleColoring color := by
  classical
  have witness (t : ShiftTriple (Fin n)) : ∃ i, (family i).Reverses t.lower t.upper := by
    have noneAgree : ¬ ∀ i, (family i).rel t.lower t.upper :=
      fun agrees => t.touching_critical.1.1 ((h t.lower t.upper).2 agrees)
    obtain ⟨i, hi⟩ := not_forall.mp noneAgree
    exact ⟨i, ((family i).total _ _).resolve_left hi, hi⟩
  let color (t : ShiftTriple (Fin n)) := Classical.choose (witness t)
  refine ⟨color, ?_⟩
  intro a b c d ab bc cd same
  let first : ShiftTriple (Fin n) := ⟨a, b, c, ab, bc⟩
  let second : ShiftTriple (Fin n) := ⟨b, c, d, bc, cd⟩
  let requests := consecutiveRequests first.lower first.upper second.upper
  have flipsFirst : (family (color first)).Reverses first.lower first.upper :=
    Classical.choose_spec (witness first)
  have flipsSecond : (family (color first)).Reverses second.lower second.upper := by
    have eq : color first = color second := same
    rw [eq]
    exact Classical.choose_spec (witness second)
  have reversible : Reversible requests := by
    refine ⟨family (color first), ?_⟩
    intro x y member
    rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact flipsFirst
    · exact flipsSecond
  exact (reversible_iff_no_alternating_cycle requests).1 reversible (consecutiveRequests_have_cycle bc)

/-- The double-exponential bound holds for the size of every realizer of the endpoint order. -/
theorem endpoint_le_double_power {d : ℕ} {family : Fin d → ExtensionOrder (EndpointInterval n)}
    (h : Realizes family) : n ≤ 2 ^ (2 ^ d) := by
  obtain ⟨color, proper⟩ := triple_coloring_of_endpoint_realizer h
  obtain ⟨_, pairProper⟩ := pair_coloring_from_triples proper
  simpa only [Fintype.card_fin] using card_le_power_of_pair_coloring pairProper

/-- The same lower bound, expressed with real logarithms as in (35.3). -/
theorem endpoint_log_log_le {d : ℕ} (large : 4 ≤ n)
    {family : Fin d → ExtensionOrder (EndpointInterval n)} (h : Realizes family) :
    Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (d : ℝ) := by
  have big : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have base : (1 : ℝ) < 2 := by norm_num
  have bound : (n : ℝ) ≤ (2 : ℝ) ^ (2 ^ d : ℕ) := by exact_mod_cast endpoint_le_double_power h
  have first : Real.logb 2 (n : ℝ) ≤ (2 : ℝ) ^ d := by
    apply (Real.logb_le_iff_le_rpow base (zero_lt_one.trans big)).2
    rw [show (2 : ℝ) ^ d = ((2 ^ d : ℕ) : ℝ) by simp, Real.rpow_natCast]
    exact bound
  apply (Real.logb_le_iff_le_rpow base (Real.logb_pos base big)).2
  simpa only [Real.rpow_natCast] using first

/-- The least positive size of a realizer satisfies both displayed forms of the bound. -/
theorem endpoint_order_dimension (n : ℕ) (large : 4 ≤ n) :
    ∃ d : ℕ, IsLeast {k : ℕ | 0 < k ∧ ∃ L : Fin k → ExtensionOrder (EndpointInterval n), Realizes L} d ∧
      n ≤ 2 ^ (2 ^ d) ∧ Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (d : ℝ) := by
  obtain ⟨d, positive, ⟨family, realizes⟩, minimal⟩ := exists_order_dimension (EndpointInterval n)
  exact ⟨d, ⟨⟨positive, family, realizes⟩, fun _ h => minimal _ h.1 h.2⟩,
    endpoint_le_double_power realizes, endpoint_log_log_le large realizes⟩

/-- For every size bound, some finite interval order has no realizer of that size or smaller. -/
theorem endpoint_interval_dimension_unbounded (d : ℕ) :
    ∃ n : ℕ, 4 ≤ n ∧ Nonempty (IntervalModel (EndpointInterval n)) ∧
      ∀ k : ℕ, k ≤ d → ¬ ∃ family : Fin k → ExtensionOrder (EndpointInterval n), Realizes family := by
  let n := 2 ^ (2 ^ d) + 4
  refine ⟨n, Nat.le_add_left 4 _, ⟨endpointIntervalModel n⟩, ?_⟩
  rintro k hk ⟨family, realizes⟩
  have powers : (2 : ℕ) ^ (2 ^ k) ≤ 2 ^ (2 ^ d) :=
    pow_le_pow_right' (by decide) (pow_le_pow_right' (by decide) hk)
  have bound := (endpoint_le_double_power realizes).trans powers
  dsimp [n] at bound
  omega

end MathLibrary.Combinatorics.IntervalOrders
