import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Mathlib reuse: proper distance functions and escape to infinity

The textbook proposition follows directly from the cited Mathlib declarations.
The anonymous examples below replay its exact semantics without adding any
new named theorem that duplicates the library.
-/

open Set Filter Metric Topology Function

variable {X : Type*} [MetricSpace X] [ProperSpace X]

-- Real-valued nonnegative continuous proper function, with compact sublevels.
example (o : X) :
    (∀ x, 0 ≤ dist o x) ∧ Continuous (dist o) ∧
      ∀ b : ℝ, IsCompact {x | dist o x ≤ b} := by
  refine ⟨fun _ => dist_nonneg,(isProperMap_dist o).continuous,fun b => ?_⟩
  convert isCompact_closedBall o b using 1
  ext x
  exact Metric.mem_closedBall'.symm

-- The distance function is genuinely proper in Mathlib's standard sense.
example (o : X) : IsProperMap (dist o) :=
  isProperMap_dist o

-- The exact original eventual-escape quantifier, not merely a limit abbreviation.
example (o : X) (a : ℕ → X) :
    (∀ K : Set X, IsCompact K → ∃ n₀ : ℕ, ∀ n ≥ n₀, a n ∉ K) ↔
      Tendsto (fun n => dist o (a n)) atTop atTop := by
  change (∀ K : Set X, IsCompact K → ∃ n₀ : ℕ, ∀ n ≥ n₀, a n ∉ K) ↔
    Tendsto (dist o ∘ a) atTop atTop
  rw [← tendsto_comap_iff, comap_dist_left_atTop_eq_cocompact o]
  rw [Filter.hasBasis_cocompact.tendsto_right_iff]
  simp only [Filter.eventually_atTop, mem_compl_iff]

-- Replacing the center gives the same escape behavior, since both equivalent
-- conditions are literally the same cocompact-filter convergence condition.
example (o p : X) (a : ℕ → X) :
    Tendsto (fun n => dist o (a n)) atTop atTop ↔
      Tendsto (fun n => dist p (a n)) atTop atTop := by
  change Tendsto (dist o ∘ a) atTop atTop ↔ Tendsto (dist p ∘ a) atTop atTop
  rw [← tendsto_comap_iff, ← tendsto_comap_iff,
    comap_dist_left_atTop_eq_cocompact o, comap_dist_left_atTop_eq_cocompact p]
