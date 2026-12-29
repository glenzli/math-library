import MathLibrary.NumericalAnalysis.Quadrature.Gaussian.Stability.Error

/-! # Romberg extrapolation with independent levels and with shared node values -/

open Finset
open MathLibrary.NumericalAnalysis.Quadrature.Gaussian (Rule)

namespace MathLibrary.NumericalAnalysis.Quadrature.Romberg

noncomputable section

/-- Math Workspace anchor: h-3e20fcc57185975c
The Romberg entry in row `r` and column `j`, used for `j ≤ r`. -/
def entry (base : ℕ → ℝ) (r : ℕ) : ℕ → ℝ
  | 0 => base r
  | j + 1 =>
    ((4 : ℝ) ^ (j + 1) * entry base r j - entry base (r - 1) j) / ((4 : ℝ) ^ (j + 1) - 1)
termination_by j => j

/-- Math Workspace anchor: h-3e20fcc57185975c
The zeroth column is the actual trapezoidal rule on the dyadic refinement of `initial` panels. -/
def trapezoidalEntry (f : ℝ → ℝ) (initial : ℕ) (a b : ℝ) (r j : ℕ) : ℝ :=
  entry (fun level => trapezoidal_integral f (initial * 2 ^ level) a b) r j

/-- Math Workspace anchor: h-3e20fcc57185975c
Every common base-column value is preserved by the recurrence. -/
theorem entry_const (c : ℝ) (r j : ℕ) : entry (fun _ => c) r j = c := by
  induction j generalizing r with
  | zero => rw [entry]
  | succ j ih =>
    rw [entry, ih, ih]
    have power : (1 : ℝ) < (4 : ℝ) ^ (j + 1) :=
      one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)
    apply (div_eq_iff (sub_ne_zero.mpr power.ne')).mpr
    ring

/-- Math Workspace anchor: h-9ae533f98f1ede26
Two actual recurrence steps give the coefficients on the three successive base values. -/
theorem entry_two_two (base : ℕ → ℝ) :
    entry base 2 2 = (64 * base 2 - 20 * base 1 + base 0) / 45 := by
  norm_num [entry]
  ring

/-- Math Workspace anchor: h-9ae533f98f1ede26
These are exactly the three real trapezoidal values, with four, two, and one panels. -/
theorem trapezoidalEntry_two_two_levels (f : ℝ → ℝ) (a b : ℝ) :
    trapezoidalEntry f 1 a b 2 2 =
      (64 * trapezoidal_integral f 4 a b - 20 * trapezoidal_integral f 2 a b +
        trapezoidal_integral f 1 a b) / 45 := by
  rw [trapezoidalEntry, entry_two_two]
  norm_num

/-- Math Workspace anchor: h-9ae533f98f1ede26
The five shared physical sample nodes with their combined weights. -/
def twoColumnRule (a b : ℝ) : Rule 5 :=
  let h := (b - a) / 4
  ⟨![a, a + h, a + 2 * h, a + 3 * h, b],
    fun i => (2 * h / 45) * (![7, 32, 12, 32, 7] : Fin 5 → ℝ) i⟩

/-- Math Workspace anchor: h-9ae533f98f1ede26
Collecting the same node values in all three trapezoidal sums gives the five-point rule. -/
theorem trapezoidalEntry_two_two_nodes (f : ℝ → ℝ) (a b : ℝ) :
    trapezoidalEntry f 1 a b 2 2 = (twoColumnRule a b).eval f := by
  let h := (b - a) / 4
  have t₁ : trapezoidal_integral f 1 a b = 2 * h * (f a + f b) := by
    rw [trapezoidal_integral_one]
    dsimp [h]
    ring
  have t₂ : trapezoidal_integral f 2 a b = 2 * h * ((f a + f b) / 2 + f (a + 2 * h)) := by
    have width : (b - a) / 2 = 2 * h := by dsimp [h]; ring
    norm_num [trapezoidal_integral, sum_range_succ, width]
  have t₄ : trapezoidal_integral f 4 a b =
      h * ((f a + f b) / 2 + f (a + h) + f (a + 2 * h) + f (a + 3 * h)) := by
    norm_num [trapezoidal_integral, sum_range_succ, mul_div_assoc, ← show h = (b - a) / 4 from rfl]
    ring_nf
    simp
  rw [trapezoidalEntry_two_two_levels, t₁, t₂, t₄]
  simp only [Rule.eval, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change _ = (2 * h / 45) * 7 * f a +
    ((2 * h / 45) * 32 * f (a + h) + ((2 * h / 45) * 12 * f (a + 2 * h) +
      ((2 * h / 45) * 32 * f (a + 3 * h) + (2 * h / 45) * 7 * f b)))
  ring

private def levelRule : Rule 3 := ⟨![1, 2, 4], ![1 / 45, -20 / 45, 64 / 45]⟩

/-- Offsets on the three original levels, indexed in increasing panel count. -/
def levelOffset (offset : Fin 3 → ℝ) (r : ℕ) : ℝ :=
  if present : r < 3 then offset ⟨r, present⟩ else 0

private theorem independent_level_change (base : ℕ → ℝ) (offset : Fin 3 → ℝ) :
    entry (fun r => base r + levelOffset offset r) 2 2 - entry base 2 2 =
      ∑ i, levelRule.weights i * offset i := by
  rw [entry_two_two, entry_two_two, Fin.sum_univ_three]
  change (64 * (base 2 + offset 2) - 20 * (base 1 + offset 1) + (base 0 + offset 0)) / 45 -
    (64 * base 2 - 20 * base 1 + base 0) / 45 =
      (1 / 45) * offset 0 + (-20 / 45) * offset 1 + (64 / 45) * offset 2
  ring

/-- Math Workspace anchor: h-f979dc0dc7e79652
Independent perturbations of the three trapezoidal inputs have sharp factor `17/9`. -/
theorem trapezoidal_levels_sharp (base : ℕ → ℝ) {δ : ℝ} (nonnegative : 0 ≤ δ) :
    (∀ offset : Fin 3 → ℝ, (∀ i, |offset i| ≤ δ) →
      |entry (fun r => base r + levelOffset offset r) 2 2 - entry base 2 2| ≤ (17 / 9) * δ) ∧
    ∃ offset : Fin 3 → ℝ, (∀ i, |offset i| ≤ δ) ∧
      |entry (fun r => base r + levelOffset offset r) 2 2 - entry base 2 2| = (17 / 9) * δ := by
  have sum_abs : (∑ i, |levelRule.weights i|) = (17 / 9 : ℝ) := by
    rw [Fin.sum_univ_three]
    change |(1 / 45 : ℝ)| + |(-20 / 45 : ℝ)| + |(64 / 45 : ℝ)| = 17 / 9
    norm_num
  obtain ⟨upper, offset, bounded, exact_bound⟩ := levelRule.sharp_sample_error nonnegative
  refine ⟨fun candidate input_bound => ?_, ⟨offset, bounded, ?_⟩⟩
  · rw [independent_level_change, ← sum_abs]
    exact upper candidate input_bound
  · rwa [independent_level_change, ← sum_abs]

private theorem five_weights_total {a b : ℝ} (ordered : a < b) :
    (∑ i, |(twoColumnRule a b).weights i|) = b - a := by
  let h := (b - a) / 4
  let w : Fin 5 → ℝ := ![7, 32, 12, 32, 7]
  have h_nonnegative : 0 ≤ h := div_nonneg (sub_nonneg.mpr ordered.le) (by norm_num)
  have scale : 0 ≤ 2 * h / 45 := by positivity
  have positive (i : Fin 5) : 0 ≤ w i := by
    fin_cases i <;> norm_num [w]
  have total : (∑ i, w i) = 90 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (7 : ℝ) + (32 + (12 + (32 + 7))) = 90
    norm_num
  change (∑ i, |(2 * h / 45) * w i|) = b - a
  simp only [abs_mul, abs_of_nonneg scale, abs_of_nonneg (positive _), ← mul_sum, total]
  dsimp [h]
  ring

private theorem five_shared_change (f : ℝ → ℝ) (a b : ℝ) (offset : Fin 5 → ℝ) :
    (∑ i, (twoColumnRule a b).weights i * (f ((twoColumnRule a b).nodes i) + offset i)) -
      trapezoidalEntry f 1 a b 2 2 = ∑ i, (twoColumnRule a b).weights i * offset i := by
  rw [trapezoidalEntry_two_two_nodes]
  simp only [Rule.eval, mul_add, sum_add_distrib, add_sub_cancel_left]

/-- Math Workspace anchor: h-f979dc0dc7e79652
Perturbing the five shared function values has sharp factor `b-a` for the actual formula. -/
theorem shared_samples_sharp {a b : ℝ} (ordered : a < b) (f : ℝ → ℝ) {ε : ℝ}
    (nonnegative : 0 ≤ ε) :
    (∀ offset : Fin 5 → ℝ, (∀ i, |offset i| ≤ ε) →
      |(∑ i, (twoColumnRule a b).weights i * (f ((twoColumnRule a b).nodes i) + offset i)) -
        trapezoidalEntry f 1 a b 2 2| ≤ (b - a) * ε) ∧
    ∃ offset : Fin 5 → ℝ, (∀ i, |offset i| ≤ ε) ∧
      |(∑ i, (twoColumnRule a b).weights i * (f ((twoColumnRule a b).nodes i) + offset i)) -
        trapezoidalEntry f 1 a b 2 2| = (b - a) * ε := by
  have total := five_weights_total ordered
  obtain ⟨upper, offset, bounded, exact_bound⟩ := (twoColumnRule a b).sharp_sample_error nonnegative
  refine ⟨fun candidate input_bound => ?_, ⟨offset, bounded, ?_⟩⟩
  · rw [five_shared_change, ← total]
    exact upper candidate input_bound
  · rwa [five_shared_change, ← total]

end

end MathLibrary.NumericalAnalysis.Quadrature.Romberg
