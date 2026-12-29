import MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding.IntervalModel.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.List.Induction
import Mathlib.Data.List.OfFn

/-!
# Arithmetic intervals for an arbitrary finite block law

The probability of a history is the mass of its cylinder of full blocks. The
ratio of child and parent cylinder masses gives the conditional row whenever
the parent is positive. Zero-mass prefixes use a uniform fallback, which
cannot change the probability assigned to a full block.
-/

open scoped BigOperators

namespace MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding

/-- A probability model on all words of one fixed finite length. -/
structure FiniteBlockLaw (α : Type*) [Fintype α] (n : ℕ) where
  weight : (Fin n → α) → ℝ
  nonneg : ∀ w, 0 ≤ weight w
  total : ∑ w, weight w = 1

namespace FiniteBlockLaw

variable {α : Type*} [Fintype α] {n : ℕ}

noncomputable section

open scoped Classical in
/-- The probability of the set of blocks beginning with the specified history. -/
def prefixMass (P : FiniteBlockLaw α n) (history : List α) : ℝ :=
  ∑ w, if history <+: List.ofFn w then P.weight w else 0

theorem prefixMass_nonneg (P : FiniteBlockLaw α n) (history : List α) :
    0 ≤ P.prefixMass history := by
  classical
  unfold prefixMass
  refine Finset.sum_nonneg fun w _ => ?_
  split
  · exact P.nonneg w
  · exact le_rfl

theorem prefixMass_nil (P : FiniteBlockLaw α n) : P.prefixMass [] = 1 := by
  classical
  simp [prefixMass, P.total]

open scoped Classical in
private theorem sum_child_indicator (history word : List α) (hn : history.length < word.length)
    (value : ℝ) :
    (∑ a : α, if history ++ [a] <+: word then value else 0) =
      if history <+: word then value else 0 := by
  classical
  by_cases hp : history <+: word
  · rw [if_pos hp]
    obtain ⟨rest, rfl⟩ := hp
    cases rest with
    | nil => simp at hn
    | cons b tail =>
      simp [List.prefix_append_right_inj]
  · rw [if_neg hp]
    refine Finset.sum_eq_zero fun a _ => ?_
    exact if_neg (fun hh => hp ((List.prefix_append history [a]).trans hh))

/-- A proper history cylinder is partitioned by its next symbol. -/
theorem prefixMass_sum_children (P : FiniteBlockLaw α n) (history : List α)
    (hn : history.length < n) : ∑ a, P.prefixMass (history ++ [a]) = P.prefixMass history := by
  classical
  unfold prefixMass
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => sum_child_indicator history (List.ofFn w)
    (by simpa using hn) (P.weight w)

theorem prefixMass_child_le (P : FiniteBlockLaw α n) (history : List α) (a : α) :
    P.prefixMass (history ++ [a]) ≤ P.prefixMass history := by
  classical
  unfold prefixMass
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hp : history ++ [a] <+: List.ofFn w
  · simp [hp, (List.prefix_append history [a]).trans hp]
  · by_cases hh : history <+: List.ofFn w
    · simpa [hp, hh] using P.nonneg w
    · simp [hp, hh]

theorem prefixMass_full (P : FiniteBlockLaw α n) (w : Fin n → α) :
    P.prefixMass (List.ofFn w) = P.weight w := by
  classical
  have he (v : Fin n → α) : List.ofFn w <+: List.ofFn v ↔ v = w := by
    refine ⟨fun h => (List.ofFn_injective (h.eq_of_length (by simp))).symm, ?_⟩
    rintro rfl
    exact List.prefix_rfl
  simp [prefixMass, he]

variable [Nonempty α]

/-- Conditional ratios where they are defined, and a uniform row elsewhere. -/
def conditionals (P : FiniteBlockLaw α n) : ConditionalTable α := by
  classical
  let row (w : List α) (a : α) : ℝ :=
    if w.length < n ∧ 0 < P.prefixMass w then
      P.prefixMass (w ++ [a]) / P.prefixMass w
    else
      1 / (Fintype.card α : ℝ)
  refine ⟨row, ?_, ?_⟩
  · intro w a
    by_cases hp : w.length < n ∧ 0 < P.prefixMass w
    · simpa [row, hp] using div_nonneg (P.prefixMass_nonneg (w ++ [a])) hp.2.le
    · simp [row, hp]
  · intro w
    by_cases hp : w.length < n ∧ 0 < P.prefixMass w
    · simp only [row, if_pos hp, div_eq_mul_inv]
      rw [← Finset.sum_mul, P.prefixMass_sum_children w hp.1, mul_inv_cancel₀ hp.2.ne']
    · have hn : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp [row, hp, div_eq_mul_inv, hn]

theorem conditional_ratio (P : FiniteBlockLaw α n) {w : List α}
    (hn : w.length < n) (hp : 0 < P.prefixMass w) (a : α) :
    P.conditionals.probability w a = P.prefixMass (w ++ [a]) / P.prefixMass w := by
  simp [conditionals, hn, hp]

/-- The conditional product recovers every real history probability, including
zero-mass prefixes. -/
theorem conditional_mass_eq_prefixMass (P : FiniteBlockLaw α n) (w : List α) (hn : w.length ≤ n) :
    P.conditionals.mass w = P.prefixMass w := by
  induction w using List.reverseRecOn with
  | nil => simp [ConditionalTable.mass, ConditionalTable.massFrom, prefixMass_nil]
  | append_singleton w a ih =>
    have hl : w.length < n := by simpa using hn
    rw [ConditionalTable.mass_append_singleton, ih hl.le]
    by_cases hp : 0 < P.prefixMass w
    · rw [P.conditional_ratio hl hp]
      calc
        _ = P.prefixMass (w ++ [a]) * (P.prefixMass w * (P.prefixMass w)⁻¹) := by
          rw [div_eq_mul_inv]
          ring
        _ = _ := by rw [mul_inv_cancel₀ hp.ne', mul_one]
    · have hz : P.prefixMass w = 0 :=
        le_antisymm (le_of_not_gt hp) (P.prefixMass_nonneg w)
      rw [hz, zero_mul]
      exact (le_antisymm ((P.prefixMass_child_le w a).trans_eq hz)
        (P.prefixMass_nonneg (w ++ [a]))).symm

variable [LinearOrder α]

/-- At every prefix up to the prescribed block length, the interval width
is exactly the probability of its block cylinder. -/
theorem prefix_interval_width (P : FiniteBlockLaw α n) (w : List α) (hn : w.length ≤ n) :
    (P.conditionals.interval w).width = P.prefixMass w :=
  (P.conditionals.interval_width w).trans (P.conditional_mass_eq_prefixMass w hn)

/-- Math Workspace anchor: #h-86270747e4c0da84

A finite block law produces the correct interval width for every full block.
Different blocks at the fixed length have disjoint half-open intervals.
-/
theorem block_interval_model (P : FiniteBlockLaw α n) :
    (∀ w : Fin n → α, (P.conditionals.interval (List.ofFn w)).width = P.weight w) ∧
      ∀ w v : Fin n → α, w ≠ v →
      Disjoint (P.conditionals.interval (List.ofFn w)).region
        (P.conditionals.interval (List.ofFn v)).region := by
  constructor
  · intro w
    rw [ConditionalTable.interval_width, P.conditional_mass_eq_prefixMass _ (by simp),
      P.prefixMass_full]
  · exact fun w v h => P.conditionals.interval_disjoint_at_length (by simp)
      (fun hh => h (List.ofFn_injective hh))

end

end FiniteBlockLaw

end MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding
