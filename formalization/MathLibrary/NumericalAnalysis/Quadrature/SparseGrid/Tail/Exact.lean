import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The exact two-direction geometric tail in Exercise 18.5 -/

open Finset

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

noncomputable section

private abbrev half : ℝ := 1 / 2

/-- A geometric tail beginning at the specified natural cutoff. -/
theorem geometric_tail_from {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (n : ℕ) :
    (∑' i : ℕ, if n ≤ i then r ^ i else 0) = r ^ n * (1 - r)⁻¹ := by
  let g := fun i : ℕ => if n ≤ i then r ^ i else 0
  have summation : Summable g := by
    have eq : g = ({i : ℕ | n ≤ i} : Set ℕ).indicator (fun i => r ^ i) :=
      funext (fun i => by simp [g, Set.indicator_apply])
    rw [eq]
    exact (summable_geometric_of_lt_one hr₀ hr₁).indicator {i | n ≤ i}
  have initial : (∑ i ∈ range n, g i) = 0 := by
    apply sum_eq_zero
    intro i hi
    exact if_neg (not_le_of_gt (mem_range.mp hi))
  have sum := summation.sum_add_tsum_nat_add n
  rw [initial, zero_add] at sum
  rw [← sum]
  simp only [g, Nat.le_add_left, if_true, pow_add, tsum_mul_right]
  rw [tsum_geometric_of_lt_one hr₀ hr₁, mul_comm]

/-- The original envelope on a pair of levels excluded by the weighted cutoff. -/
def oneThreeExcluded (K : ℕ) (p : ℕ × ℕ) : ℝ :=
  if 4 * K < 2 * p.1 + 4 * p.2 then half ^ p.1 * half ^ (3 * p.2) else 0

private def rowTerm (K j i : ℕ) : ℝ := oneThreeExcluded K (i, j)

private theorem cubed_half_power (j : ℕ) :
    half ^ (3 * j) = (1 / 8 : ℝ) ^ j := by
  rw [pow_mul]
  norm_num

private theorem rowTerm_summable (K j : ℕ) : Summable (rowTerm K j) := by
  have eq : rowTerm K j =
      ({i : ℕ | 4 * K < 2 * i + 4 * j} : Set ℕ).indicator (fun i => half ^ i * half ^ (3 * j)) :=
    funext (fun i => by simp [rowTerm, oneThreeExcluded, Set.indicator_apply])
  rw [eq]
  exact (summable_geometric_two.mul_right (half ^ (3 * j))).indicator {i | 4 * K < 2 * i + 4 * j}

private theorem oneThree_sum_by_rows (K : ℕ) :
    (∑' p : ℕ × ℕ, oneThreeExcluded K p) = ∑' j : ℕ, ∑' i : ℕ, rowTerm K j i := by
  let envelope := fun p : ℕ × ℕ => half ^ p.2 * half ^ (3 * p.1)
  have envelope_summable : Summable envelope := by
    have ep (p : ℕ × ℕ) : 0 ≤ envelope p := by unfold envelope; positivity
    refine (@summable_prod_of_nonneg ℕ ℕ envelope ep).mpr ⟨?_, ?_⟩
    · intro j
      change Summable (fun i : ℕ => half ^ i * half ^ (3 * j))
      exact summable_geometric_two.mul_right (half ^ (3 * j))
    · change Summable (fun j : ℕ => ∑' i : ℕ, half ^ i * half ^ (3 * j))
      simp_rw [tsum_mul_right, tsum_geometric_two, cubed_half_power]
      exact (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)).mul_left _
  have positive (p : ℕ × ℕ) : 0 ≤ rowTerm K p.1 p.2 := by
    unfold rowTerm oneThreeExcluded
    split_ifs <;> positivity
  have bounded (p : ℕ × ℕ) : rowTerm K p.1 p.2 ≤ envelope p := by
    unfold rowTerm oneThreeExcluded envelope
    split_ifs
    · exact le_rfl
    · positivity
  have summable := Summable.of_nonneg_of_le positive bounded envelope_summable
  rw [← summable.tsum_prod]
  exact ((Equiv.prodComm ℕ ℕ).tsum_eq (oneThreeExcluded K)).symm

/-- Math Workspace anchor: h-4f8ae132dc02cc0a
The exact horizontal tail for each row whose second level is at most K. -/
theorem oneThree_row_below (K j : ℕ) (hj : j ≤ K) :
    (∑' i : ℕ, rowTerm K j i) = half ^ (2 * K) * half ^ j := by
  have cutoff (i : ℕ) : (4 * K < 2 * i + 4 * j) ↔ 2 * (K - j) + 1 ≤ i := by omega
  have row_eq : rowTerm K j =
      fun i => (if 2 * (K - j) + 1 ≤ i then half ^ i else 0) * half ^ (3 * j) := by
    funext i
    simp only [rowTerm, oneThreeExcluded, cutoff]
    split_ifs <;> simp
  rw [row_eq, tsum_mul_right, geometric_tail_from (by norm_num : (0 : ℝ) ≤ half) (by norm_num)]
  have scale : (1 - half)⁻¹ = (2 : ℝ) := by norm_num
  rw [scale, pow_succ]
  have half_twice : half * 2 = (1 : ℝ) := by norm_num
  rw [mul_assoc _ half 2, half_twice, mul_one, ← pow_add, ← pow_add]
  congr 1
  omega

/-- Math Workspace anchor: h-4f8ae132dc02cc0a
All first-axis levels are excluded when the second-axis level exceeds K. -/
theorem oneThree_row_above (K j : ℕ) (hj : K < j) :
    (∑' i : ℕ, rowTerm K j i) = 2 * (1 / 8 : ℝ) ^ j := by
  have eq : rowTerm K j = fun i => half ^ i * half ^ (3 * j) := by
    funext i
    unfold rowTerm oneThreeExcluded
    exact if_pos (by omega)
  rw [eq, tsum_mul_right, tsum_geometric_two, cubed_half_power]

private theorem row_sums_summable (K : ℕ) : Summable (fun j : ℕ => ∑' i : ℕ, rowTerm K j i) := by
  have positive (j : ℕ) : 0 ≤ ∑' i : ℕ, rowTerm K j i := tsum_nonneg (fun i => by
    unfold rowTerm oneThreeExcluded
    split_ifs <;> positivity)
  have bound (j : ℕ) : (∑' i : ℕ, rowTerm K j i) ≤ 2 * (1 / 8 : ℝ) ^ j := by
    calc
      _ ≤ ∑' i : ℕ, half ^ i * half ^ (3 * j) := by
        apply (rowTerm_summable K j).tsum_le_tsum _ (summable_geometric_two.mul_right _)
        intro i
        unfold rowTerm oneThreeExcluded
        split_ifs
        · exact le_rfl
        · positivity
      _ = _ := by rw [tsum_mul_right, tsum_geometric_two, cubed_half_power]
  exact Summable.of_nonneg_of_le positive bound
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)).mul_left _)

/-- Math Workspace anchor: h-bca317eead367d24
The two source pieces of the tail, split at the second-axis level K. -/
theorem oneThree_split_tail (K : ℕ) :
    (∑ j ∈ range (K + 1), ∑' i : ℕ, rowTerm K j i) = half ^ (2 * K) * (2 - half ^ K) ∧
      (∑' j : ℕ, ∑' i : ℕ, rowTerm K (j + (K + 1)) i) = (2 / 7 : ℝ) * half ^ (3 * K) := by
  constructor
  · have sums : (∑ j ∈ range (K + 1), ∑' i : ℕ, rowTerm K j i) =
        ∑ j ∈ range (K + 1), half ^ (2 * K) * half ^ j :=
      sum_congr rfl (fun j hj => oneThree_row_below K j (Nat.le_of_lt_succ (mem_range.mp hj)))
    rw [sums, ← Finset.mul_sum, geom_sum_eq (by norm_num : half ≠ 1), pow_succ]
    congr 1
    have h : half - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [h]
    field_simp
    ring
  · have rows (j : ℕ) : (∑' i : ℕ, rowTerm K (j + (K + 1)) i) =
        (1 / 8 : ℝ) ^ j * (2 * (1 / 8 : ℝ) ^ (K + 1)) := by
      rw [oneThree_row_above K (j + (K + 1)) (by omega), pow_add]
      ring
    simp_rw [rows]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num), pow_succ]
    have h : (1 - (1 / 8 : ℝ))⁻¹ = 8 / 7 := by norm_num
    rw [h, ← cubed_half_power K]
    ring

/-- Math Workspace anchor: h-bca317eead367d24
Exercise 18.5, with the exact constants for every nonnegative integer K. -/
theorem oneThree_excluded_exact (K : ℕ) :
    (∑' p : ℕ × ℕ, oneThreeExcluded K p) =
      2 * half ^ (2 * K) - (5 / 7 : ℝ) * half ^ (3 * K) := by
  rw [oneThree_sum_by_rows, ← (row_sums_summable K).sum_add_tsum_nat_add (K + 1),
    (oneThree_split_tail K).1, (oneThree_split_tail K).2]
  have power : half ^ (2 * K) * half ^ K = half ^ (3 * K) := by rw [← pow_add]; congr 1; omega
  rw [mul_sub, mul_comm (half ^ (2 * K)) 2, power]
  ring

/-- Math Workspace anchor: h-bca317eead367d24
In real exponents the principal decay has exactly the source's base-two scale. -/
theorem oneThree_tail_scale (K : ℕ) :
    (∑' p : ℕ × ℕ, oneThreeExcluded K p) =
      (2 : ℝ) ^ (1 - 2 * (K : ℝ)) - (5 / 7 : ℝ) * (2 : ℝ) ^ (-3 * (K : ℝ)) := by
  rw [oneThree_excluded_exact, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  rw [show (2 : ℝ) * (K : ℝ) = (↑(2 * K) : ℝ) by push_cast; rfl,
    show (-3 : ℝ) * (K : ℝ) = -(↑(3 * K) : ℝ) by push_cast; ring,
    Real.rpow_natCast, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  simp only [div_eq_mul_inv, one_mul, inv_pow]

end
end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
