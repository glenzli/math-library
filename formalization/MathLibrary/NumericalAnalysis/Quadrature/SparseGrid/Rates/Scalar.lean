import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Tail.Exact
import Mathlib.Algebra.Order.Ring.GeomSum

/-! # Geometric row estimates for real level cutoffs -/

open Finset

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

noncomputable section

/-- The geometric loss at level n for a real exponent. -/
def decay (r : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ (-r * (n : ℝ))

/-- The geometric sum constant for positive decay. -/
def geometricConstant (r : ℝ) : ℝ := (1 - (2 : ℝ) ^ (-r))⁻¹

theorem decay_eq (r : ℝ) (n : ℕ) : decay r n = ((2 : ℝ) ^ (-r)) ^ n := by
  rw [decay, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]

theorem decay_ratio_lt_one {r : ℝ} (hr : 0 < r) : (2 : ℝ) ^ (-r) < 1 := by
  rw [← Real.rpow_zero (2 : ℝ)]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr hr)

theorem geometricConstant_pos {r : ℝ} (hr : 0 < r) : 0 < geometricConstant r :=
  inv_pos.mpr (sub_pos.mpr (decay_ratio_lt_one hr))

theorem decay_summable {r : ℝ} (hr : 0 < r) : Summable (decay r) := by
  exact (summable_geometric_of_lt_one (by positivity : 0 ≤ (2 : ℝ)^(-r))
    (decay_ratio_lt_one hr)).congr (fun n => (decay_eq r n).symm)

theorem decay_tsum {r : ℝ} (hr : 0 < r) : (∑' n, decay r n) = geometricConstant r := by
  simp_rw [decay_eq]
  rw [tsum_geometric_of_lt_one (by positivity) (decay_ratio_lt_one hr), geometricConstant]

/-- A geometric row beyond a real cutoff costs at most its continuous exponential tail. -/
theorem row_tail_le {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (∑' n : ℕ, if t < (n : ℝ) then decay r n else 0) ≤
      geometricConstant r * (2 : ℝ) ^ (-r * max t 0) := by
  by_cases h : 0 ≤ t
  · have cut (n : ℕ) : t < (n : ℝ) ↔ ⌊t⌋₊ + 1 ≤ n := by
      rw [← not_le, ← Nat.le_floor_iff h]
      omega
    simp_rw [cut, decay_eq]
    rw [geometric_tail_from (by positivity) (decay_ratio_lt_one hr),
      mul_comm, ← geometricConstant, max_eq_left h]
    apply mul_le_mul_of_nonneg_left _ (geometricConstant_pos hr).le
    rw [← decay_eq, decay]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    exact mul_le_mul_of_nonpos_left (Nat.lt_floor_add_one t).le (neg_nonpos.mpr hr.le)
  · have ht := le_of_not_ge h
    have cut (n : ℕ) : t < (n : ℝ) := (lt_of_not_ge h).trans_le (Nat.cast_nonneg n)
    simp_rw [if_pos (cut _)]
    rw [decay_tsum hr, max_eq_right ht, mul_zero, Real.rpow_zero, mul_one]

/-- The finite growing geometric row is bounded by twice the exponential at its cutoff. -/
theorem row_cost_le {t : ℝ} (ht : 0 ≤ t) :
    (∑ n ∈ range (⌊t⌋₊ + 1), (2 : ℝ) ^ n) ≤ 2 * (2 : ℝ) ^ t := by
  have ht' : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
  calc
    _ = (2 : ℝ) ^ (⌊t⌋₊ + 1) - 1 := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
      ring
    (2 : ℝ) ^ (⌊t⌋₊ + 1) - 1 ≤ (2 : ℝ) ^ (⌊t⌋₊ + 1) := sub_le_self _ (by norm_num)
    _ = 2 * (2 : ℝ) ^ (⌊t⌋₊ : ℝ) := by
      rw [pow_succ, Real.rpow_natCast, mul_comm]
    _ ≤ 2 * (2 : ℝ) ^ t :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht') (by norm_num)

/-- A slow coordinate contributes a constant up to X and a summable loss thereafter. -/
def slowGuard (r X : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ (-r * max ((n : ℝ) - X) 0)

theorem slowGuard_le_one {r X : ℝ} (hr : 0 ≤ r) (n : ℕ) : slowGuard r X n ≤ 1 := by
  rw [slowGuard, ← Real.rpow_zero (2 : ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (le_max_right _ _))

theorem slowGuard_eq_one {r X : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ X) :
    slowGuard r X n = 1 := by
  rw [slowGuard, max_eq_right (sub_nonpos.mpr hn), mul_zero, Real.rpow_zero]

theorem slowGuard_sum_bound {r X : ℝ} (hr : 0 < r) (hX : 0 ≤ X) :
    Summable (slowGuard r X) ∧
      (∑' n, slowGuard r X n) ≤ (1 + geometricConstant r) * (1 + X) := by
  let start := ⌊X⌋₊ + 1
  let scale := (2 : ℝ) ^ (-r * ((start : ℝ) - X))
  have above : X ≤ (start : ℝ) := by
    dsimp [start]
    exact_mod_cast (Nat.lt_floor_add_one X).le
  have extra (n : ℕ) : slowGuard r X (n + start) = scale * decay r n := by
    have s : 0 ≤ (↑(n + start) : ℝ) - X := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [slowGuard, max_eq_left s, decay, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  have series : Summable (slowGuard r X) := (summable_nat_add_iff start).mp
    (((decay_summable hr).mul_left scale).congr (fun n => (extra n).symm))
  refine ⟨series, ?_⟩
  have finite_sum : (∑ n ∈ range start, slowGuard r X n) = (start : ℝ) := by
    calc
      _ = ∑ n ∈ range start, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro n hn
        exact slowGuard_eq_one ((Nat.le_floor_iff hX).mp (by
          have h := mem_range.mp hn
          dsimp [start] at h
          omega))
      _ = (start : ℝ) := by simp
  have sc_le : scale ≤ 1 := by
    dsimp [scale]
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (sub_nonneg.mpr above))
  have bound : (start : ℝ) ≤ 1 + X := by
    dsimp [start]
    push_cast
    linarith [Nat.floor_le hX]
  calc
    _ = (∑ n ∈ range start, slowGuard r X n) + ∑' n, slowGuard r X (n + start) :=
      (series.sum_add_tsum_nat_add start).symm
    _ = (start : ℝ) + scale * geometricConstant r := by
      simp_rw [finite_sum, extra, tsum_mul_left, decay_tsum hr]
    _ ≤ (1 + X) + 1 * geometricConstant r :=
      add_le_add bound (mul_le_mul_of_nonneg_right sc_le (geometricConstant_pos hr).le)
    _ ≤ (1 + geometricConstant r) * (1 + X) := by
      nlinarith [mul_nonneg (geometricConstant_pos hr).le hX]

end
end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
