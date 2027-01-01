import MathLibrary.ApproximationTheory.IntegerWeightedCoefficientDecay

namespace MathLibrary.ApproximationTheory.IntegerWeightedTwelveCoefficients
open MathLibrary.ApproximationTheory.MinimalLayerWeights
open MathLibrary.ApproximationTheory.IntegerWeightedSparseIndex
open MathLibrary.ApproximationTheory.IntegerWeightedMergedWeights
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientSeries
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientDecay
open scoped BigOperators Classical
noncomputable section

def iW12 : Fin 2 → ℕ := ![1, 2]

theorem i_w12_zero : iW12 0 = 1 := rfl

theorem i_w12_one : iW12 1 = 2 := rfl

theorem i_w12_pos : ∀ i, 0 < iW12 i := by
  intro i
  fin_cases i <;> norm_num [iW12]

theorem i_w12_primitive : iGCD iW12 = 1 := by
  have H := i_gcd_dvd iW12 0
  rw [i_w12_zero] at H
  exact Nat.dvd_one.mp H

theorem i_series12_factor :
    iCSeries iW12 = (iDen 1)⁻¹ * PowerSeries.expand 2 (by decide) gSeries := by
  rw [i_cseries_rational iW12 i_w12_pos, Fin.prod_univ_two, i_w12_zero, i_w12_one,
    pow_one, i_factor_fraction (by decide : 0 < (2 : ℕ))]
  have H : (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ * (1 - PowerSeries.X) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp)
  calc
    _ = ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹ * (1 - PowerSeries.X)) *
        ((iDen 1)⁻¹ * ((1 - PowerSeries.X ^ 2) * (iDen 2)⁻¹)) := by ring
    _ = _ := by rw [H, one_mul]

/-- Math Workspace anchor: h-1c5f994a5f05c820 -/
theorem i_series12_rational :
    iCSeries iW12 = (1 - PowerSeries.X ^ 2) * (iDen 1)⁻¹ * (iDen 2)⁻¹ := by
  rw [i_series12_factor, i_factor_fraction (by decide : 0 < (2 : ℕ))]
  ring

theorem i_series12_den_mul :
    iDen 1 * iCSeries iW12 = PowerSeries.expand 2 (by decide) gSeries := by
  rw [i_series12_factor, ← mul_assoc, PowerSeries.mul_inv_cancel _ (by simp [iDen]), one_mul]

theorem i_v12_expanded (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.expand 2 (by decide) gSeries) =
      if 2 ∣ n then gV (n / 2) else 0 := by
  rw [PowerSeries.coeff_expand, g_coeff]

theorem i_c12_succ (n : ℕ) :
    iCoeff iW12 (n + 1) - (1/2 : ℝ) * iCoeff iW12 n =
      if 2 ∣ n + 1 then gV ((n + 1) / 2) else 0 := by
  have H := congrArg (PowerSeries.coeff (n + 1)) i_series12_den_mul
  simp only [iDen, pow_one, sub_mul, one_mul, map_sub, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, iCSeries,
    PowerSeries.coeff_mk, i_v12_expanded] at H
  exact H

theorem i_c12_odd (k : ℕ) :
    iCoeff iW12 (2 * k + 1) = (1/2 : ℝ) * iCoeff iW12 (2 * k) := by
  have H := i_c12_succ (2 * k)
  rw [if_neg (show ¬ 2 ∣ 2 * k + 1 by omega)] at H
  linarith

theorem i_c12_even_recurrence (k : ℕ) :
    iCoeff iW12 (2 * (k + 1)) = (1/4 : ℝ) * iCoeff iW12 (2 * k) - (1/2 : ℝ) ^ (k + 1) := by
  have H := i_c12_succ (2 * k + 1)
  have h : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  rw [h, if_pos (show 2 ∣ 2 * (k + 1) from ⟨k + 1, rfl⟩), Nat.mul_div_cancel_left _ (by decide : 0 < (2 : ℕ)),
    i_c12_odd, gV, if_neg (show k + 1 ≠ 0 by omega)] at H
  linarith

/-- Math Workspace anchor: h-1c5f994a5f05c820 -/
theorem i_c12_even (k : ℕ) :
    iCoeff iW12 (2 * k) = 3 * (1/4 : ℝ) ^ k - 2 * (1/2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num [i_coeff_zero i_w12_pos]
  | succ k ih =>
    rw [i_c12_even_recurrence, ih]
    simp only [pow_succ]
    ring

theorem i_geometric_two_sum (k : ℕ) :
    ∑ j ∈ Finset.range k, (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ (k + 1) - 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ (2 : ℝ) (k + 1)]
    ring

/-- Math Workspace anchor: h-1c5f994a5f05c820 -/
theorem i_c12_even_finite (k : ℕ) :
    iCoeff iW12 (2 * k) = (1/4 : ℝ) ^ k *
      (1 - ∑ j ∈ Finset.range k, (2 : ℝ) ^ (j + 1)) := by
  rw [i_c12_even, i_geometric_two_sum, pow_succ]
  have h : (1/4 : ℝ) ^ k * (2 : ℝ) ^ k = (1/2 : ℝ) ^ k := by
    rw [← mul_pow]
    norm_num
  calc
    _ = 3 * (1/4 : ℝ) ^ k - 2 * ((1/4 : ℝ) ^ k * (2 : ℝ) ^ k) := by rw [h]
    _ = _ := by ring

/-- Math Workspace anchor: h-1c5f994a5f05c820 -/
theorem i_c12_complete :
    iW12 0 = 1 ∧ iW12 1 = 2 ∧ iGCD iW12 = 1 ∧
    iCSeries iW12 = (1 - PowerSeries.X ^ 2) * (iDen 1)⁻¹ * (iDen 2)⁻¹ ∧
    (∀ k : ℕ, iCoeff iW12 (2 * k) = (1/4 : ℝ) ^ k *
      (1 - ∑ j ∈ Finset.range k, (2 : ℝ) ^ (j + 1))) ∧
    (∀ k : ℕ, iCoeff iW12 (2 * k) = 3 * (1/4 : ℝ) ^ k - 2 * (1/2 : ℝ) ^ k) ∧
    (∀ k : ℕ, iCoeff iW12 (2 * k + 1) = (1/2 : ℝ) * iCoeff iW12 (2 * k)) :=
  ⟨i_w12_zero, i_w12_one, i_w12_primitive, i_series12_rational,
    i_c12_even_finite, i_c12_even, i_c12_odd⟩

end
end MathLibrary.ApproximationTheory.IntegerWeightedTwelveCoefficients
