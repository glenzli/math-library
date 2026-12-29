import MathLibrary.NumericalAnalysis.Quadrature.Romberg.Weights.ColumnWeights

/-! # Derivative-bound guarantee for an arbitrary Romberg column -/

open Finset Polynomial Set intervalIntegral
open MathLibrary.NumericalAnalysis.Interpolation
open MathLibrary.NumericalAnalysis.Quadrature.EulerMaclaurin

namespace MathLibrary.NumericalAnalysis.Quadrature.Romberg

noncomputable section

/-- Math Workspace anchor: h-4138e7f461762294
The normalized Bernoulli and weighted coarser-grid constant in (10.6). -/
def columnErrorConstant (j : ℕ) : ℝ :=
  (|(normalizedBernoulli (2 * j + 2)).eval 0| + bernoulliSupNorm (2 * j + 2)) *
    ∑ i : Fin (j + 1), |columnWeight j i| * (4 : ℝ) ^ ((j + 1) * i.val)

private theorem endpoint_jump_bound {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ}
    {a b M : ℝ} {j : ℕ} (ordered : a < b)
    (smooth : ClosedIntervalDerivatives f d (2 * j + 2) a b)
    (bounded : ∀ x ∈ Icc a b, |d (2 * j + 2) x| ≤ M) :
    |d (2 * j + 1) b - d (2 * j + 1) a| ≤ (b - a) * M := by
  have integral : (∫ x in a..b, d (2 * j + 2) x) = d (2 * j + 1) b - d (2 * j + 1) a := by
    apply integral_eq_sub_of_hasDeriv_right
    · rw [uIcc_of_le ordered.le]
      exact smooth.continuous _ (by omega)
    · rw [min_eq_left ordered.le, max_eq_right ordered.le]
      intro x hx
      exact (smooth.next (2 * j + 1) (by omega) x hx).hasDerivWithinAt
    · exact (smooth.continuous _ le_rfl).intervalIntegrable_of_Icc ordered.le
  rw [← integral]
  have h := norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M)
    (f := d (2 * j + 2)) (by
      intro x hx
      rw [Real.norm_eq_abs]
      apply bounded
      simpa only [uIcc_of_le ordered.le] using uIoc_subset_uIcc hx)
  simpa only [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ordered), mul_comm] using h

private def retained (d : ℕ → ℝ → ℝ) (a b : ℝ) (initial j s : ℕ) : ℝ :=
  endpointCoefficient d a b j * dyadicStep a b initial s ^ (2 * j + 2) +
    baseRemainder d a b initial (j + 1) s

private theorem bound_retained {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {a b M : ℝ}
    {initial j : ℕ} (ordered : a < b) (positive : 0 < initial)
    (smooth : ClosedIntervalDerivatives f d (2 * j + 2) a b)
    (bounded : ∀ x ∈ Icc a b, |d (2 * j + 2) x| ≤ M) (s : ℕ) :
    |retained d a b initial j s| ≤
      (b - a) * M * (|(normalizedBernoulli (2 * j + 2)).eval 0| + bernoulliSupNorm (2 * j + 2)) *
        dyadicStep a b initial s ^ (2 * j + 2) := by
  let h := dyadicStep a b initial s
  let β := |(normalizedBernoulli (2 * j + 2)).eval 0|
  let B := bernoulliSupNorm (2 * j + 2)
  have pow_nonnegative : 0 ≤ h ^ (2 * j + 2) :=
    pow_nonneg (dyadicStep_pos ordered positive s).le _
  have M_nonnegative : 0 ≤ M := (abs_nonneg _).trans (bounded a ⟨le_rfl, ordered.le⟩)
  have B_nonnegative : 0 ≤ B := norm_nonneg _
  let high : C(Icc a b, ℝ) := ⟨fun t => d (2 * j + 2) t,
    continuousOn_iff_continuous_restrict.mp (smooth.continuous _ le_rfl)⟩
  have high_norm : ‖high‖ ≤ M := (high.norm_le M_nonnegative).mpr fun t => by
    simpa only [high, ContinuousMap.coe_mk, Real.norm_eq_abs] using bounded t.val t.prop
  have rem := (eulerMaclaurin_remainder_bounds (p := j + 1) (n := initial * 2 ^ s)
    ordered (Nat.mul_pos positive (by positivity)) (Nat.succ_pos _) smooth).1
  change |baseRemainder d a b initial (j + 1) s| ≤
    (b - a) * B * h ^ (2 * j + 2) * ‖high‖ at rem
  have rem_est := rem.trans (mul_le_mul_of_nonneg_left high_norm
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr ordered.le) B_nonnegative) pow_nonnegative))
  have endpoint :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (endpoint_jump_bound ordered smooth bounded) (abs_nonneg
        ((normalizedBernoulli (2 * j + 2)).eval 0))) pow_nonnegative
  change |endpointCoefficient d a b j * h ^ (2 * j + 2) +
    baseRemainder d a b initial (j + 1) s| ≤ (b - a) * M * (β + B) * h ^ (2 * j + 2)
  refine (abs_add_le _ _).trans ?_
  rw [endpointCoefficient, abs_mul, abs_mul, abs_of_nonneg pow_nonnegative]
  calc
    _ ≤ β * ((b - a) * M) * h ^ (2 * j + 2) + (b - a) * B * h ^ (2 * j + 2) * M :=
      add_le_add endpoint rem_est
    _ = _ := by ring

private theorem entry_retained {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {a b : ℝ}
    {initial r j : ℕ} (ordered : a < b) (positive : 0 < initial) (valid : j ≤ r)
    (smooth : ClosedIntervalDerivatives f d (2 * j + 2) a b) :
    trapezoidalEntry f initial a b r j - (∫ x in a..b, f x) =
      entry (retained d a b initial j) r j := by
  rw [trapezoidalEntry_sub_integral]
  have base (s : ℕ) : trapezoidal_error f (initial * 2 ^ s) a b =
      (∑ k ∈ range j, endpointCoefficient d a b k * dyadicStep a b initial s ^ (2 * k + 2)) +
        retained d a b initial j s := by
    have full : trapezoidal_error f (initial * 2 ^ s) a b =
        (∑ k ∈ range (j + 1), endpointCoefficient d a b k *
          dyadicStep a b initial s ^ (2 * k + 2)) + baseRemainder d a b initial (j + 1) s := by
      rw [eulerMaclaurin_signed_error ordered (Nat.mul_pos positive (by positivity))
        (Nat.succ_pos j) smooth]
      simp only [endpointCoefficient, dyadicStep, baseRemainder, sub_eq_add_neg]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    rw [full, sum_range_succ, retained, add_assoc]
  rw [funext base, entry_dyadic_expansion (endpointCoefficient d a b)
    (retained d a b initial j) a b initial j r j valid]
  have empty : (range j).filter (fun k => j ≤ k) = ∅ :=
    filter_eq_empty_iff.mpr fun _ hk => Nat.not_le.mpr (mem_range.mp hk)
  rw [empty, sum_empty, zero_add]

private theorem coarser_mesh_power (a b : ℝ) (initial : ℕ) {r j : ℕ} (valid : j ≤ r)
    (i : Fin (j + 1)) :
    dyadicStep a b initial (r - i.val) ^ (2 * j + 2) =
      (4 : ℝ) ^ ((j + 1) * i.val) * dyadicStep a b initial r ^ (2 * j + 2) := by
  rw [dyadicStep_sub a b initial ((Nat.le_of_lt_succ i.isLt).trans valid), mul_pow, ← pow_mul,
    show i.val * (2 * j + 2) = 2 * ((j + 1) * i.val) by ring,
    pow_mul (2 : ℝ) 2]
  norm_num

/-- Math Workspace anchor: h-4138e7f461762294
The actual Romberg error for every valid row is bounded by the original constant and mesh power. -/
theorem romberg_general_derivative_error {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {a b M : ℝ}
    {initial r j : ℕ} (ordered : a < b) (positive : 0 < initial) (valid : j ≤ r)
    (smooth : ClosedIntervalDerivatives f d (2 * j + 2) a b)
    (bounded : ∀ x ∈ Icc a b, |d (2 * j + 2) x| ≤ M) :
    |trapezoidalEntry f initial a b r j - (∫ x in a..b, f x)| ≤
      (b - a) * M * columnErrorConstant j * dyadicStep a b initial r ^ (2 * j + 2) := by
  rw [entry_retained ordered positive valid smooth, entry_column_weights valid]
  let C := (b - a) * M * (|(normalizedBernoulli (2 * j + 2)).eval 0| + bernoulliSupNorm (2 * j + 2))
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin (j + 1), |columnWeight j i| * (C * dyadicStep a b initial (r - i.val) ^ (2 * j + 2)) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (bound_retained ordered positive smooth bounded _) (abs_nonneg _)
    _ = _ := by
      simp_rw [coarser_mesh_power a b initial valid]
      simp only [columnErrorConstant, C, mul_assoc, mul_sum, sum_mul]
      apply sum_congr rfl
      intro i _
      ring

end

end MathLibrary.NumericalAnalysis.Quadrature.Romberg
