import MathLibrary.GeometricMeasureTheory.FourCornerCantor.FourCornerCantorCode
import Mathlib.Analysis.Real.OfDigits

/-! # Zero Lebesgue length of the diagonal sum of the four-corner set -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace MathLibrary.GeometricMeasureTheory

private def diagonalDigit (a b : Bool) : Fin 3 :=
  if a then (if b then 2 else 1) else (if b then 1 else 0)

private abbrev embedDigit (d : Fin 3) : Fin 4 := Fin.castLE (by decide) d

private theorem add_cantor_digit_sums (a b : ℕ → Bool) :
    (∑' j, (if a j then (3 : ℝ) else 0) * (1 / 4 : ℝ) ^ (j + 1)) +
        (∑' j, (if b j then (3 : ℝ) else 0) * (1 / 4 : ℝ) ^ (j + 1)) =
      3 * Real.ofDigits (fun j => embedDigit (diagonalDigit (a j) (b j))) := by
  have hSummable (bits : ℕ → Bool) :
      Summable (fun j => (if bits j then (3 : ℝ) else 0) * (1 / 4 : ℝ) ^ (j + 1)) := by
    convert (Real.summable_ofDigitsTerm (digits := fun j => if bits j then (3 : Fin 4) else 0))
      using 1
    funext j
    cases hj : bits j <;> norm_num [hj, Real.ofDigitsTerm, ← inv_pow]
  rw [← (hSummable a).tsum_add (hSummable b), Real.ofDigits, ← tsum_mul_left]
  apply tsum_congr
  intro j
  cases ha : a j <;> cases hb : b j <;>
    norm_num [ha, hb, Real.ofDigitsTerm, diagonalDigit, ← inv_pow]
  ring

private theorem diagonal_digits_le_two_thirds (digits : ℕ → Fin 3) :
    Real.ofDigits (fun j => embedDigit (digits j)) ≤ 2 / 3 := by
  have hTerm (j : ℕ) : Real.ofDigitsTerm (fun k => embedDigit (digits k)) j ≤
      (2 / 3 : ℝ) * Real.ofDigitsTerm (fun _ => Fin.last 3) j := by
    have hDigit : ((digits j).val : ℝ) ≤ 2 := by
      exact_mod_cast Nat.le_of_lt_succ (digits j).isLt
    change ((digits j).val : ℝ) * ((4 : ℝ) ^ (j + 1))⁻¹ ≤
      (2 / 3 : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹)
    rw [show (2 / 3 : ℝ) * (3 * ((4 : ℝ) ^ (j + 1))⁻¹) =
      2 * ((4 : ℝ) ^ (j + 1))⁻¹ by ring]
    exact mul_le_mul_of_nonneg_right hDigit (by positivity)
  calc
    _ ≤ ∑' j, (2 / 3 : ℝ) * Real.ofDigitsTerm (fun _ => Fin.last 3) j :=
      Real.summable_ofDigitsTerm.tsum_mono (Real.summable_ofDigitsTerm.mul_left _) hTerm
    _ = _ := by rw [tsum_mul_left, ← Real.ofDigits, Real.ofDigits_const_last_eq_one 3, mul_one]

private def prefixStart {n : ℕ} (w : Fin n → Fin 3) : ℝ :=
  3 * ∑ j : Fin n, ((w j).val : ℝ) * ((4 : ℝ) ^ (j.val + 1))⁻¹

private def diagonalInterval {n : ℕ} (w : Fin n → Fin 3) : Set ℝ :=
  Icc (prefixStart w) (prefixStart w + 2 * ((4 : ℝ) ^ n)⁻¹)

private theorem subset_diagonal_intervals (n : ℕ) :
    fourCornerCantorSet + fourCornerCantorSet ⊆ ⋃ w : Fin n → Fin 3, diagonalInterval w := by
  rintro z ⟨x, ⟨a, rfl⟩, y, ⟨b, rfl⟩, rfl⟩
  let digits (j : ℕ) := diagonalDigit (a j) (b j)
  refine mem_iUnion.2 ⟨fun j => digits j, ?_⟩
  change (∑' j, (if a j then (3 : ℝ) else 0) * (1 / 4 : ℝ) ^ (j + 1)) +
      (∑' j, (if b j then (3 : ℝ) else 0) * (1 / 4 : ℝ) ^ (j + 1)) ∈ _
  rw [add_cantor_digit_sums]
  have hExpansion := Real.ofDigits_eq_sum_add_ofDigits (fun j => embedDigit (digits j)) n
  rw [← Fin.sum_univ_eq_sum_range] at hExpansion
  change 3 * Real.ofDigits (fun j => embedDigit (digits j)) ∈ diagonalInterval (fun j => digits j)
  rw [hExpansion]
  have hWeight : 0 ≤ ((4 : ℝ) ^ n)⁻¹ := by positivity
  have hTailNonneg := Real.ofDigits_nonneg (digits := fun j => embedDigit (digits (j + n)))
  have hTailLe := diagonal_digits_le_two_thirds (fun j => digits (j + n))
  change _ ∈ Icc
      (3 * ∑ j : Fin n, Real.ofDigitsTerm (fun k => embedDigit (digits k)) j)
      ((3 * ∑ j : Fin n, Real.ofDigitsTerm (fun k => embedDigit (digits k)) j) +
        2 * ((4 : ℝ) ^ n)⁻¹)
  constructor
  · nlinarith [mul_nonneg hWeight hTailNonneg]
  · nlinarith [mul_le_mul_of_nonneg_right hTailLe hWeight]

/-- The `3 ^ n` actual prefix intervals, of length `2 * 4⁻ⁿ`, bound the
Lebesgue measure of the diagonal sum. -/
theorem four_corner_cantor_add_self_volume_le (n : ℕ) :
    (volume : Measure ℝ) (fourCornerCantorSet + fourCornerCantorSet) ≤
      ENNReal.ofReal (2 * (3 / 4 : ℝ) ^ n) := by
  calc
    _ ≤ volume (⋃ w : Fin n → Fin 3, diagonalInterval w) :=
      measure_mono (subset_diagonal_intervals n)
    _ ≤ ∑ w : Fin n → Fin 3, volume (diagonalInterval w) :=
      measure_iUnion_fintype_le volume diagonalInterval
    _ = (↑(3 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * ((4 : ℝ) ^ n)⁻¹) := by
      simp only [diagonalInterval, Real.volume_Icc, add_sub_cancel_left, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    _ = _ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      push_cast
      rw [div_pow, div_eq_mul_inv]
      ring

/-- The true arithmetic sum of the two literal base-four Cantor sets is
Lebesgue null. -/
theorem four_corner_cantor_add_self_volume_zero :
    (volume : Measure ℝ) (fourCornerCantorSet + fourCornerCantorSet) = 0 := by
  have hPow : Tendsto (fun n : ℕ => (3 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hBound : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (3 / 4 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hPow.const_mul 2)
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hBound
    four_corner_cantor_add_self_volume_le) (zero_le _)

end MathLibrary.GeometricMeasureTheory
