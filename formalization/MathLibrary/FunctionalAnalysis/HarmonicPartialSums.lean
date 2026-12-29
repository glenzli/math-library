import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Archimedean
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Harmonic partial sums
-/

open Filter
open scoped Topology

namespace MathLibrary.FunctionalAnalysis

/-- The real partial sums of the harmonic series.

Math Workspace anchor: h-94e01e9c50f137ec
-/
noncomputable def harmonicPartialSum (m : ℕ) : ℝ := harmonic m

theorem harmonicPartialSum_eq_sum (m : ℕ) :
    harmonicPartialSum m = ∑ j ∈ Finset.range m, 1 / ((j + 1 : ℕ) : ℝ) := by
  simp only [harmonicPartialSum, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]

theorem harmonicPartialSum_abs_succ_sub (m : ℕ) :
    |harmonicPartialSum (m + 1) - harmonicPartialSum m| = 1 / ((m : ℝ) + 1) := by
  rw [harmonicPartialSum_eq_sum, Finset.sum_range_succ, ← harmonicPartialSum_eq_sum,
    add_sub_cancel_left, Nat.cast_add, Nat.cast_one, abs_of_nonneg (by positivity)]

/-- The adjacent differences tend to zero.

Math Workspace anchor: h-94e01e9c50f137ec
-/
theorem harmonicPartialSum_adjacent_tendsto_zero :
    Tendsto (fun m : ℕ => |harmonicPartialSum (m + 1) - harmonicPartialSum m|)
      atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, harmonicPartialSum_abs_succ_sub,
    abs_of_nonneg (by positivity)]
  have hNm : (N : ℝ) ≤ m := by exact_mod_cast hm
  have hden : 1 / ε < (m : ℝ) + 1 := by linarith
  have hmul := (div_lt_iff₀ hε).mp hden
  exact (div_lt_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hmul)

theorem harmonicPartialSum_add_sub (m n : ℕ) :
    harmonicPartialSum (m + n) - harmonicPartialSum m =
      ∑ j ∈ Finset.range n, 1 / ((m + j + 1 : ℕ) : ℝ) := by
  rw [harmonicPartialSum_eq_sum, harmonicPartialSum_eq_sum, Finset.sum_range_add,
    add_sub_cancel_left]

/-- Every dyadic block after a positive index contributes at least a half.

Math Workspace anchor: h-94e01e9c50f137ec
-/
theorem harmonicPartialSum_double_sub_ge_half (m : ℕ) (hm : 0 < m) :
    1 / 2 ≤ harmonicPartialSum (2 * m) - harmonicPartialSum m := by
  rw [two_mul, harmonicPartialSum_add_sub]
  calc
    (1 : ℝ) / 2 = ∑ _j ∈ Finset.range m, 1 / ((m : ℝ) + m) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hpos : (0 : ℝ) < m := by exact_mod_cast hm
      field_simp
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      apply one_div_le_one_div_of_le (by positivity)
      have hjm := Finset.mem_range.mp hj
      exact_mod_cast (show m + j + 1 ≤ m + m by omega)

/-- The dyadic gap violates the Cauchy condition at tolerance a half.

Math Workspace anchor: h-94e01e9c50f137ec
-/
theorem harmonicPartialSum_not_cauchy :
    ¬ CauchySeq (fun m : ℕ => harmonicPartialSum (m + 1)) := by
  intro h
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp h (1 / 2) (by norm_num)
  have hN2m : N ≤ 2 * (N + 1) - 1 := by omega
  have hsmall := hN (2 * (N + 1) - 1) hN2m N le_rfl
  change dist (harmonicPartialSum (2 * (N + 1) - 1 + 1)) (harmonicPartialSum (N + 1)) < _ at hsmall
  rw [show 2 * (N + 1) - 1 + 1 = 2 * (N + 1) by omega, Real.dist_eq] at hsmall
  exact (not_lt_of_ge (harmonicPartialSum_double_sub_ge_half (N + 1) (by omega)))
    ((le_abs_self _).trans_lt hsmall)

end MathLibrary.FunctionalAnalysis
