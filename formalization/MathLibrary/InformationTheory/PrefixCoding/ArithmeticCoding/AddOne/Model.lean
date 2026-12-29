import MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding.GridCode.Encoder
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Add-one prediction for arithmetic intervals
-/

open scoped BigOperators

namespace MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem sum_history_counts (w : List α) : ∑ a, w.count a = w.length := by
  have h : ∀ a ∈ (w : Multiset α), a ∈ (Finset.univ : Finset α) := by simp
  simpa only [Multiset.coe_count, Multiset.coe_card] using Multiset.sum_count_eq_card h

variable [Nonempty α]

omit [DecidableEq α] in
private theorem count_denominator_pos (w : List α) :
    0 < (w.length : ℝ) + (Fintype.card α : ℝ) := by
  have hk : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  positivity

/-- One initial count for each symbol defines the model at a shared history. -/
def addOneTable : ConditionalTable α where
  probability w a := ((w.count a : ℝ) + 1) / ((w.length : ℝ) + (Fintype.card α : ℝ))
  nonneg w a := div_nonneg (by positivity) (count_denominator_pos w).le
  total w := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    simp only [← Nat.cast_sum, sum_history_counts, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    exact div_self (count_denominator_pos w).ne'

theorem addOneTable_probability (w : List α) (a : α) :
    (addOneTable : ConditionalTable α).probability w a =
      ((w.count a : ℝ) + 1) / ((w.length : ℝ) + (Fintype.card α : ℝ)) :=
  rfl

theorem addOne_probability_pos (w : List α) (a : α) :
    0 < (addOneTable : ConditionalTable α).probability w a :=
  div_pos (by positivity) (count_denominator_pos w)

/-- Math Workspace anchor: #h-6bbea7f65d816425

Every symbol has positive probability and each conditional row sums to one.
-/
theorem addOne_probability_normalized (w : List α) :
    (∀ a, 0 < (addOneTable : ConditionalTable α).probability w a) ∧
      ∑ a, (addOneTable : ConditionalTable α).probability w a = 1 :=
  ⟨addOne_probability_pos w, addOneTable.total w⟩

theorem addOne_mass_pos (w : List α) : 0 < (addOneTable : ConditionalTable α).mass w := by
  induction w using List.reverseRecOn with
  | nil => simp [ConditionalTable.mass, ConditionalTable.massFrom]
  | append_singleton w a ih =>
      rw [ConditionalTable.mass_append_singleton]
      exact mul_pos ih (addOne_probability_pos w a)

omit [Nonempty α] in
private theorem factorial_counts_append (w : List α) (a : α) :
    (∏ i, (((w ++ [a]).count i).factorial : ℝ)) =
      ((w.count a : ℝ) + 1) * ∏ i, ((w.count i).factorial : ℝ) := by
  calc
    _ = ∏ i, (if i = a then (w.count a : ℝ) + 1 else 1) * ((w.count i).factorial : ℝ) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i = a
      · subst i
        simp [Nat.factorial_succ]
      · simp [hi, Ne.symm hi]
    _ = _ := by rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']

omit [DecidableEq α] in
private theorem count_rising_factorial_pos (n : ℕ) : 0 < (Fintype.card α).ascFactorial n := by
  have hk : 0 < Fintype.card α := Fintype.card_pos
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [hk]
  exact Nat.ascFactorial_pos _ _

/-- Multiplying the successive count ratios gives the exact factorial mass. -/
theorem addOne_mass_rising_factorial (w : List α) :
    (addOneTable : ConditionalTable α).mass w =
      (∏ a, ((w.count a).factorial : ℝ)) / ((Fintype.card α).ascFactorial w.length : ℝ) := by
  induction w using List.reverseRecOn with
  | nil => simp [ConditionalTable.mass, ConditionalTable.massFrom]
  | append_singleton w a ih =>
      rw [ConditionalTable.mass_append_singleton, ih, addOneTable_probability,
        factorial_counts_append]
      simp only [List.length_append, List.length_singleton, Nat.ascFactorial_succ,
        Nat.cast_mul, Nat.cast_add]
      have hd : (((Fintype.card α).ascFactorial w.length : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (count_rising_factorial_pos (α := α) w.length).ne'
      have hk := (count_denominator_pos w).ne'
      have hk' : (Fintype.card α : ℝ) + (w.length : ℝ) ≠ 0 := by simpa only [add_comm] using hk
      field_simp
      ring

/-- The add-one mass depends only on the counts and the alphabet size. -/
theorem addOne_mass_factorial (w : List α) :
    (addOneTable : ConditionalTable α).mass w =
      ((Fintype.card α - 1).factorial : ℝ) * (∏ a, ((w.count a).factorial : ℝ)) /
        ((Fintype.card α + w.length - 1).factorial : ℝ) := by
  have hNat := Nat.factorial_mul_ascFactorial' (Fintype.card α) w.length Fintype.card_pos
  have hReal : ((Fintype.card α - 1).factorial : ℝ) *
      ((Fintype.card α).ascFactorial w.length : ℝ) =
        ((Fintype.card α + w.length - 1).factorial : ℝ) := by exact_mod_cast hNat
  rw [addOne_mass_rising_factorial, ← hReal]
  have hd : (((Fintype.card α).ascFactorial w.length : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (count_rising_factorial_pos (α := α) w.length).ne'
  have hf : ((Fintype.card α - 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem addOne_decode_shortest [LinearOrder α] (w : List α) :
    (addOneTable : ConditionalTable α).decode w.length
      (gridCentre (addOneTable.shortestBits w (addOne_mass_pos w))) = some w :=
  addOneTable.decode_grid (addOneTable.shortestBits_spec w (addOne_mass_pos w)).1

end

end MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding
