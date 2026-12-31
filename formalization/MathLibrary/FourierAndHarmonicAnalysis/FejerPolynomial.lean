import MathLibrary.FourierAndHarmonicAnalysis.FejerKernel
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

open Finset Filter MeasureTheory
open scoped BigOperators Topology

namespace MathLibrary.FourierAndHarmonicAnalysis

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem mean_finite_modes (s : Finset ℤ) (a : ℤ → ℂ) (n : ℕ) (x : PeriodicCircle) :
    fejer_mean (fun z => ∑ j ∈ s, a j * fourier j z) n x =
      ∑ j ∈ s, a j * fejer_mean (fourier j) n x := by
  calc
    _ = ∑ k ∈ frequency_band n, ∑ j ∈ s,
        a j * ((fejer_weight n k : ℂ) * fourierCoeff (fourier j) k * fourier k x) := by
      rw [fejer_mean_frequency]
      refine sum_congr rfl fun k _ => ?_
      rw [fourier_coeff_sum_modes, mul_sum, sum_mul]
      exact sum_congr rfl fun j _ => by ring
    _ = ∑ j ∈ s, ∑ k ∈ frequency_band n,
        a j * ((fejer_weight n k : ℂ) * fourierCoeff (fourier j) k * fourier k x) := sum_comm
    _ = _ := by simp only [fejer_mean_frequency, mul_sum]

private theorem partial_sum_finite_modes (s : Finset ℤ) (a : ℤ → ℂ) (n : ℕ)
    (hs : s ⊆ frequency_band n) (x : PeriodicCircle) :
    partial_sum (fun z => ∑ j ∈ s, a j * fourier j z) n x =
      ∑ j ∈ s, a j * fourier j x := by
  have hfilter : (frequency_band n).filter (fun k => k ∈ s) = s := by
    ext k
    simp only [mem_filter]
    exact ⟨And.right, fun hk => ⟨hs hk, hk⟩⟩
  simp only [partial_sum, fourier_coeff_sum_modes_indicator, ite_mul, zero_mul, ← sum_filter,
    hfilter]

private def polynomial_frequencies : Finset ℤ := {0, 1, -1, 3, -3}

private def polynomial_coefficient (k : ℤ) : ℂ :=
  if k = 0 then 2 else if k.natAbs = 1 then 1 / 2 else if k.natAbs = 3 then 1 else 0

/-- The exercise's concrete trigonometric polynomial on the period-`2π` circle. -/
def fejer_example_polynomial (x : PeriodicCircle) : ℂ :=
  ∑ k ∈ polynomial_frequencies, polynomial_coefficient k * fourier k x

private theorem evaluate_example_support (A : ℤ → ℂ) :
    (∑ k ∈ polynomial_frequencies, polynomial_coefficient k * A k) =
      2 * A 0 + (1 / 2 : ℂ) * (A 1 + A (-1)) + (A 3 + A (-3)) := by
  norm_num [polynomial_frequencies, polynomial_coefficient, sum_insert]
  ring

private theorem opposite_modes_real (k : ℤ) (x : ℝ) :
    fourier k (x : PeriodicCircle) + fourier (-k) (x : PeriodicCircle) =
      2 * (Real.cos ((k : ℝ) * x) : ℂ) := by
  rw [fourier_real k x, fourier_real (-k) x, Complex.ofReal_cos, Complex.cos]
  simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Int.cast_neg, neg_mul]
  ring

private theorem mean_of_mode_pair (n : ℕ) (k : ℤ) (x : ℝ) :
    fejer_mean (fourier k) n (x : PeriodicCircle) +
      fejer_mean (fourier (-k)) n (x : PeriodicCircle) =
      if n < k.natAbs then 0
      else (fejer_weight n k : ℂ) * (2 * (Real.cos ((k : ℝ) * x) : ℂ)) := by
  rw [fejer_mean_mode n k, fejer_mean_mode n (-k)]
  have hw : fejer_weight n (-k) = fejer_weight n k := by simp [fejer_weight]
  simp only [Int.natAbs_neg, hw]
  split_ifs
  · exact zero_add 0
  · rw [← mul_add, opposite_modes_real]

private theorem polynomial_mean_expanded (n : ℕ) (x : PeriodicCircle) :
    fejer_mean fejer_example_polynomial n x =
      2 + (1 / 2 : ℂ) * (fejer_mean (fourier 1) n x + fejer_mean (fourier (-1)) n x) +
        (fejer_mean (fourier 3) n x + fejer_mean (fourier (-3)) n x) := by
  unfold fejer_example_polynomial
  rw [mean_finite_modes, evaluate_example_support (fun k => fejer_mean (fourier k) n x),
    (fejer_mean_mode_zero n x).2, mul_one]

/-- Math Workspace anchor: h-a6a73965ff32503b

The circle polynomial agrees with the trigonometric expression in the exercise. -/
theorem fejer_example_polynomial_real (x : ℝ) :
    fejer_example_polynomial (x : PeriodicCircle) =
      (↑(2 + Real.cos x + 2 * Real.cos (3 * x)) : ℂ) := by
  rw [fejer_example_polynomial, evaluate_example_support, fourier_zero,
    opposite_modes_real 1 x, opposite_modes_real 3 x]
  push_cast
  norm_num
  ring

/-- Math Workspace anchor: h-a6a73965ff32503b

The polynomial has the coefficients at `0, ±1, ±3` stated in the paired solution. -/
theorem fejer_example_polynomial_fourier_coeff (k : ℤ) :
    fourierCoeff fejer_example_polynomial k =
      if k = 0 then 2 else if k.natAbs = 1 then 1 / 2 else if k.natAbs = 3 then 1 else 0 := by
  unfold fejer_example_polynomial
  rw [fourier_coeff_sum_modes_indicator]
  by_cases hk : k ∈ polynomial_frequencies
  · rw [if_pos hk, polynomial_coefficient]
  · rw [if_neg hk]
    simp only [polynomial_frequencies, mem_insert, mem_singleton] at hk
    have h0 : k ≠ 0 := by omega
    have h1 : k.natAbs ≠ 1 := by omega
    have h3 : k.natAbs ≠ 3 := by omega
    rw [if_neg h0, if_neg h1, if_neg h3]

/-- Math Workspace anchor: h-a6a73965ff32503b

The first average is the constant `2`. -/
theorem fejer_example_polynomial_order_zero (x : ℝ) :
    fejer_mean fejer_example_polynomial 0 (x : PeriodicCircle) = 2 := by
  rw [fejer_mean_order_zero, fejer_example_polynomial_fourier_coeff]
  norm_num

/-- Math Workspace anchor: h-a6a73965ff32503b

The average ending at order `2` keeps only the constant and the first harmonic. -/
theorem fejer_example_polynomial_order_two (x : ℝ) :
    fejer_mean fejer_example_polynomial 2 (x : PeriodicCircle) =
      (↑(2 + (2 / 3 : ℝ) * Real.cos x) : ℂ) := by
  rw [polynomial_mean_expanded 2 x, mean_of_mode_pair 2 1 x, mean_of_mode_pair 2 3 x]
  push_cast
  norm_num [fejer_weight]
  ring

/-- Math Workspace anchor: h-a6a73965ff32503b

For at least four averaged partial sums, both harmonics have their stated weights. -/
theorem fejer_example_polynomial_many (N : ℕ) (hN : 4 ≤ N) (x : ℝ) :
    fejer_mean fejer_example_polynomial (N - 1) (x : PeriodicCircle) =
      (↑(2 + (1 - 1 / (N : ℝ)) * Real.cos x +
        2 * (1 - 3 / (N : ℝ)) * Real.cos (3 * x)) : ℂ) := by
  have h1 : ¬N - 1 < (1 : ℤ).natAbs := by norm_num; omega
  have h3 : ¬N - 1 < (3 : ℤ).natAbs := by norm_num; omega
  have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, sub_add_cancel]
  rw [polynomial_mean_expanded (N - 1) x, mean_of_mode_pair (N - 1) 1 x,
    mean_of_mode_pair (N - 1) 3 x, if_neg h1, if_neg h3]
  norm_num [fejer_weight, hcast]
  ring

/-- Math Workspace anchor: h-a6a73965ff32503b

The signed error is the source's cosine combination divided by the averaging length. -/
theorem fejer_example_polynomial_error (N : ℕ) (hN : 4 ≤ N) (x : ℝ) :
    fejer_mean fejer_example_polynomial (N - 1) (x : PeriodicCircle) -
        fejer_example_polynomial (x : PeriodicCircle) =
      (↑(-(Real.cos x + 6 * Real.cos (3 * x)) / (N : ℝ)) : ℂ) := by
  rw [fejer_example_polynomial_many N hN, fejer_example_polynomial_real, ← Complex.ofReal_sub]
  congr 1
  ring

/-- Math Workspace anchor: h-a6a73965ff32503b

The uniform error over the real line is exactly `7/N`, attained at zero. -/
theorem fejer_example_polynomial_error_sup (N : ℕ) (hN : 4 ≤ N) :
    sSup (Set.range fun x : ℝ =>
      ‖fejer_mean fejer_example_polynomial (N - 1) (x : PeriodicCircle) -
        fejer_example_polynomial (x : PeriodicCircle)‖) = 7 / (N : ℝ) := by
  let error (x : ℝ) := ‖fejer_mean fejer_example_polynomial (N - 1) (x : PeriodicCircle) -
    fejer_example_polynomial (x : PeriodicCircle)‖
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hbound (x : ℝ) : error x ≤ 7 / (N : ℝ) := by
    dsimp only [error]
    rw [fejer_example_polynomial_error N hN, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hpos]
    apply div_le_div_of_nonneg_right _ hpos.le
    calc
      _ ≤ |Real.cos x| + |6 * Real.cos (3 * x)| := abs_add_le _ _
      _ ≤ 7 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
        linarith [Real.abs_cos_le_one x, Real.abs_cos_le_one (3 * x)]
  have hzero : error 0 = 7 / (N : ℝ) := by
    dsimp only [error]
    rw [fejer_example_polynomial_error N hN, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    norm_num
  have hub : ∀ b ∈ Set.range error, b ≤ 7 / (N : ℝ) := by
    rintro _ ⟨x, rfl⟩
    exact hbound x
  exact le_antisymm (csSup_le (Set.range_nonempty error) hub)
    (hzero ▸ le_csSup ⟨_, hub⟩ ⟨0, rfl⟩)

/-- Math Workspace anchor: h-a6a73965ff32503b

The last ordinary partial sum already equals the polynomial for `N ≥ 4`. -/
theorem fejer_example_polynomial_last_partial_sum (N : ℕ) (hN : 4 ≤ N) (x : ℝ) :
    partial_sum fejer_example_polynomial (N - 1) (x : PeriodicCircle) =
      fejer_example_polynomial (x : PeriodicCircle) := by
  unfold fejer_example_polynomial
  apply partial_sum_finite_modes
  intro k hk
  simp only [polynomial_frequencies, mem_insert, mem_singleton] at hk
  simp only [frequency_band, mem_Icc]
  omega

/-- The computed uniform error of this polynomial tends to zero. -/
theorem fejer_example_polynomial_tendsto :
    Tendsto (fun N : ℕ => sSup (Set.range fun x : ℝ =>
      ‖fejer_mean fejer_example_polynomial (N - 1) (x : PeriodicCircle) -
        fejer_example_polynomial (x : PeriodicCircle)‖)) atTop (𝓝 0) := by
  apply (tendsto_const_div_atTop_nhds_zero_nat (7 : ℝ)).congr'
  exact (eventually_ge_atTop (4 : ℕ)).mono fun _ hN =>
    (fejer_example_polynomial_error_sup _ hN).symm

private def one_sub_cos_sq_frequencies : Finset ℤ := {0, 1, -1, 2, -2}

private def one_sub_cos_sq_coefficient (k : ℤ) : ℂ :=
  if k = 0 then 3 / 2 else if k.natAbs = 1 then -1 else if k.natAbs = 2 then 1 / 4 else 0

/-- The trigonometric polynomial from the example of a negative ordinary partial sum. -/
def one_sub_cos_sq_polynomial (x : PeriodicCircle) : ℂ :=
  ∑ k ∈ one_sub_cos_sq_frequencies, one_sub_cos_sq_coefficient k * fourier k x

private theorem one_sub_cos_sq_expand_modes (A : ℤ → ℂ) :
    (∑ k ∈ one_sub_cos_sq_frequencies, one_sub_cos_sq_coefficient k * A k) =
      (3 / 2 : ℂ) * A 0 - (A 1 + A (-1)) + (1 / 4 : ℂ) * (A 2 + A (-2)) := by
  norm_num [one_sub_cos_sq_frequencies, one_sub_cos_sq_coefficient, sum_insert]
  ring

/-- Math Workspace anchor: h-dc4ab63c4e245661

The constructed polynomial is the square claimed on the real line. -/
theorem one_sub_cos_sq_polynomial_real (x : ℝ) :
    one_sub_cos_sq_polynomial (x : PeriodicCircle) = (↑((1 - Real.cos x) ^ 2 : ℝ) : ℂ) := by
  rw [one_sub_cos_sq_polynomial, one_sub_cos_sq_expand_modes, fourier_zero,
    opposite_modes_real 1 x, opposite_modes_real 2 x]
  have h1 : ((1 : ℤ) : ℝ) * x = x := by simp
  have h2 : ((2 : ℤ) : ℝ) * x = 2 * x := by norm_num
  rw [h1, h2, Real.cos_two_mul]
  push_cast
  ring

/-- Math Workspace anchor: h-dc4ab63c4e245661

The square in the example is nonnegative everywhere. -/
theorem one_sub_cos_sq_polynomial_nonneg (x : ℝ) :
    0 ≤ (one_sub_cos_sq_polynomial (x : PeriodicCircle)).re := by
  rw [one_sub_cos_sq_polynomial_real, Complex.ofReal_re]
  exact sq_nonneg _

/-- The constant, first harmonics and second harmonics are the full Fourier expansion. -/
theorem one_sub_cos_sq_fourier_coeff (k : ℤ) :
    fourierCoeff one_sub_cos_sq_polynomial k =
      if k = 0 then 3 / 2 else if k.natAbs = 1 then -1 else if k.natAbs = 2 then 1 / 4 else 0 := by
  unfold one_sub_cos_sq_polynomial
  rw [fourier_coeff_sum_modes_indicator]
  by_cases hk : k ∈ one_sub_cos_sq_frequencies
  · rw [if_pos hk, one_sub_cos_sq_coefficient]
  · rw [if_neg hk]
    simp only [one_sub_cos_sq_frequencies, mem_insert, mem_singleton] at hk
    have h0 : k ≠ 0 := by omega
    have h1 : k.natAbs ≠ 1 := by omega
    have h2 : k.natAbs ≠ 2 := by omega
    rw [if_neg h0, if_neg h1, if_neg h2]

/-- Math Workspace anchor: h-dc4ab63c4e245661

The zeroth partial sum is the constant three halves. -/
theorem one_sub_cos_sq_partial_zero (x : ℝ) :
    partial_sum one_sub_cos_sq_polynomial 0 (x : PeriodicCircle) = (3 / 2 : ℂ) := by
  have hband : frequency_band 0 = {0} := by simp [frequency_band]
  rw [partial_sum, hband, sum_singleton, one_sub_cos_sq_fourier_coeff, fourier_zero]
  norm_num

/-- Math Workspace anchor: h-dc4ab63c4e245661

The first ordinary partial sum removes the second harmonic. -/
theorem one_sub_cos_sq_partial_one (x : ℝ) :
    partial_sum one_sub_cos_sq_polynomial 1 (x : PeriodicCircle) =
      (↑((3 / 2 : ℝ) - 2 * Real.cos x) : ℂ) := by
  have hband : frequency_band 1 = ({0, 1, -1} : Finset ℤ) := by
    ext k
    simp only [frequency_band, Nat.cast_one, mem_Icc, mem_insert, mem_singleton]
    omega
  have hsum (A : ℤ → ℂ) :
      (∑ k ∈ frequency_band 1, fourierCoeff one_sub_cos_sq_polynomial k * A k) =
        (3 / 2 : ℂ) * A 0 - (A 1 + A (-1)) := by
    rw [hband]
    simp_rw [one_sub_cos_sq_fourier_coeff]
    norm_num [sum_insert]
    ring
  rw [partial_sum, hsum (fun k => fourier k (x : PeriodicCircle)), fourier_zero,
    opposite_modes_real 1 x]
  push_cast
  norm_num

/-- Math Workspace anchor: h-dc4ab63c4e245661

At zero the first ordinary partial sum takes the negative value of the example. -/
theorem one_sub_cos_sq_partial_at_zero :
    partial_sum one_sub_cos_sq_polynomial 1 ((0 : ℝ) : PeriodicCircle) = (-1 / 2 : ℂ) := by
  rw [one_sub_cos_sq_partial_one, Real.cos_zero]
  norm_num

/-- Math Workspace anchor: h-dc4ab63c4e245661

Averaging the zeroth and first partial sums gives the stated cosine expression. -/
theorem one_sub_cos_sq_fejer_one (x : ℝ) :
    fejer_mean one_sub_cos_sq_polynomial 1 (x : PeriodicCircle) =
      (↑((3 / 2 : ℝ) - Real.cos x) : ℂ) := by
  rw [fejer_mean, show (1 : ℕ) + 1 = 2 from rfl, sum_range_succ, sum_range_one,
    one_sub_cos_sq_partial_zero, one_sub_cos_sq_partial_one]
  push_cast
  norm_num
  ring

/-- Math Workspace anchor: h-dc4ab63c4e245661

The first Fejér mean is real and at least one half everywhere. -/
theorem one_sub_cos_sq_fejer_lower (x : ℝ) :
    (fejer_mean one_sub_cos_sq_polynomial 1 (x : PeriodicCircle)).im = 0 ∧
      (1 / 2 : ℝ) ≤ (fejer_mean one_sub_cos_sq_polynomial 1 (x : PeriodicCircle)).re := by
  rw [one_sub_cos_sq_fejer_one, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, by linarith [Real.cos_le_one x]⟩

end
end MathLibrary.FourierAndHarmonicAnalysis
