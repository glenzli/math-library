import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Counting CYK split checks

For width l there are n + 1 - l starting points and l - 1 internal cuts.
The formula counts actual interval-and-cut combinations per binary rule.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

open Finset
open scoped BigOperators

private theorem sum_range_eq_choose_two (n : ℕ) :
    (∑ k ∈ range n, k) = n.choose 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right]
    exact Nat.add_comm _ _

private theorem sum_predecessors (n : ℕ) :
    (∑ k ∈ range (n+2), (k-1)) = (n+1).choose 2 := by
  rw [sum_range_succ']
  simp only [Nat.add_sub_cancel, Nat.zero_sub, Nat.add_zero]
  exact sum_range_eq_choose_two _

def intervalCutCount (n : ℕ) : ℕ :=
  ∑ length ∈ range (n+1), (n+1-length)*(length-1)

theorem intervalCutCount_succ (n : ℕ) :
    intervalCutCount (n+1) = intervalCutCount n + (n+1).choose 2 := by
  have widen : ∀ length ∈ range (n+1), (n+1+1-length)*(length-1) =
      (n+1-length)*(length-1) + (length-1) := by
    intro length member
    have bound := mem_range.mp member
    have shift : n+1+1-length = (n+1-length)+1 := by omega
    rw [shift, Nat.add_mul, Nat.one_mul]
  unfold intervalCutCount
  rw [← sum_predecessors, sum_range_succ (f := fun length => (n+1+1-length)*(length-1)),
    sum_range_succ (f := fun length => length-1)]
  rw [sum_congr rfl widen, sum_add_distrib]
  have last : (n+1+1-(n+1))*(n+1-1) = n+1-1 := by simp
  rw [last, Nat.add_assoc]

theorem intervalCutCount_eq_choose (n : ℕ) : intervalCutCount n = (n+1).choose 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [intervalCutCount_succ, ih, Nat.choose_succ_succ]
    exact Nat.add_comm _ _

/-- Math Workspace anchor: h-345bfd8d23d07171 (width sum eq choose). -/
theorem width_sum_eq_choose (n : ℕ) :
    (∑ length ∈ Icc 2 n, (n-length+1)*(length-1)) = (n+1).choose 3 := by
  rw [← intervalCutCount_eq_choose, intervalCutCount]
  calc
    _ = ∑ length ∈ Icc 2 n, (n+1-length)*(length-1) := by
      apply sum_congr rfl
      intro length inside
      have bound := (mem_Icc.mp inside).2
      have offsets : n - length + 1 = n + 1 - length := by omega
      rw [offsets]
    _ = _ := by
      apply sum_subset
      · intro length inside
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp inside).2)
      · intro length outer notInner
        have bound : length ≤ n := Nat.le_of_lt_succ (mem_range.mp outer)
        have short : length < 2 := by
          by_contra no
          exact notInner (mem_Icc.mpr ⟨by omega,bound⟩)
        have zero : length-1 = 0 := by omega
        rw [zero, Nat.mul_zero]

def intervalCount (n : ℕ) : ℕ := ∑ k ∈ range n, (n-k)

theorem intervalCount_eq_choose (n : ℕ) : intervalCount n = (n+1).choose 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have shift : ∀ k ∈ range n, n+1-k = n-k+1 := by
      intro k member
      have bound := mem_range.mp member
      omega
    calc
      intervalCount (n+1) = intervalCount n + (n+1) := by
        unfold intervalCount
        rw [sum_range_succ, sum_congr rfl shift, sum_add_distrib]
        have ones : (∑ _k ∈ range n, (1 : ℕ)) = n := by simp
        rw [ones]
        omega
      _ = _ := by
        rw [ih]
        have pascal := Nat.choose_succ_succ (n+1) 1
        change (n+1+1).choose 2 = (n+1).choose 1 + (n+1).choose 2 at pascal
        rw [pascal,Nat.choose_one_right]
        exact Nat.add_comm _ _

theorem interval_width_count (n : ℕ) :
    (∑ length ∈ Icc 1 n, (n-length+1)) = (n+1).choose 2 := by
  rw [← intervalCount_eq_choose, intervalCount]
  refine sum_bij (fun length _ => length-1) ?_ ?_ ?_ ?_
  · intro length inside
    obtain ⟨pos, bound⟩ := mem_Icc.mp inside
    have within : length - 1 < n := by omega
    exact mem_range.mpr within
  · intro length first other second same
    have h := (mem_Icc.mp first).1
    have k := (mem_Icc.mp second).1
    change length - 1 = other - 1 at same
    omega
  · intro k member
    have lt := mem_range.mp member
    have same : k + 1 - 1 = k := by omega
    exact ⟨k+1,mem_Icc.mpr ⟨by omega,by omega⟩,same⟩
  · intro length inside
    obtain ⟨pos,bound⟩ := mem_Icc.mp inside
    change n - length + 1 = n - (length - 1)
    omega

def fullChartScanCount (inputLength nonterminals lexicalRules binaryRules : ℕ) : ℕ :=
  nonterminals * intervalCount inputLength + inputLength * lexicalRules +
    binaryRules * intervalCutCount inputLength

/-- Math Workspace anchor: h-1fa0eb1eaaebf942 (full chart scan formula). -/
theorem full_chart_scan_formula (n nonterminals lexicalRules binaryRules : ℕ) :
    fullChartScanCount n nonterminals lexicalRules binaryRules =
      nonterminals * (n+1).choose 2 + n * lexicalRules + binaryRules * (n+1).choose 3 := by
  rw [fullChartScanCount, intervalCount_eq_choose, intervalCutCount_eq_choose]

/-- Math Workspace anchor: h-345bfd8d23d07171 (seven rules length eight). -/
theorem seven_rules_length_eight :
    7 * intervalCutCount 8 = 588 ∧ 7 * intervalCutCount 1 = 0 := by decide

end MathLibrary.MathematicalComputerScience.ContextFree
