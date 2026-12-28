import MathLibrary.Analysis.TakagiThirdSlopes.TakagiDyadicSlopes
import MathLibrary.Analysis.TakagiCriticalModulus.TakagiHolderModulus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped BigOperators Interval

private theorem sum_range_pairs (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), f k = ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
    simp only [Finset.sum_range_succ, ih]
    ring

/-- The exact sum of squared secant slopes before weighting by the common cell width.

Math Workspace anchor: h-29eeaf59f1ff3f79
-/
theorem sum_takagiDyadicSlope_sq (n : ℕ) :
    ∑ k ∈ Finset.range (2 ^ n), takagiDyadicSlope n k ^ 2 = (2 : ℝ)^n * n := by
  induction n with
  | zero =>
    have hOne : takagi (1 : ℝ) = 0 := by simpa only [Int.cast_one] using takagi_intCast 1
    norm_num [Finset.sum_range_succ, takagiDyadicSlope, dyadicNode, hOne]
  | succ n ih =>
    rw [show (2 : ℕ)^(n + 1) = 2 * 2^n by rw [pow_succ, mul_comm], sum_range_pairs]
    calc
      _ = ∑ k ∈ Finset.range (2 ^ n), (2 * takagiDyadicSlope n k ^ 2 + 2) := by
        apply Finset.sum_congr rfl
        intro k hk
        have ⟨hLeft, hRight⟩ := takagiDyadicSlope_succ_even_odd (Finset.mem_range.1 hk)
        rw [hLeft, hRight]
        ring
      _ = 2 * ((2 : ℝ)^n * n) + 2 * (2 : ℝ)^n := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih]
        simp [nsmul_eq_mul, mul_comm]
      _ = _ := by
        rw [Nat.cast_succ, pow_succ]
        ring

/-- The ordinary derivative equals the secant slope almost everywhere on each cell.

Math Workspace anchor: h-29eeaf59f1ff3f79
-/
theorem ae_deriv_takagi_interpolant_cell {n k : ℕ} (hk : k < 2 ^ n) :
    deriv (dyadicLinearInterp takagi n) =ᵐ[volume.restrict (Ι (dyadicNode n k) (dyadicNode n (k + 1)))]
      (fun _ => takagiDyadicSlope n k) := by
  have hOrder : dyadicNode n k ≤ dyadicNode n (k + 1) := by
    apply sub_nonneg.mp
    rw [dyadicNode_width]
    positivity
  change ∀ᵐ x ∂volume.restrict (Ι (dyadicNode n k) (dyadicNode n (k + 1))),
    deriv (dyadicLinearInterp takagi n) x = takagiDyadicSlope n k
  rw [uIoc_of_le hOrder, ae_restrict_iff' measurableSet_Ioc]
  have hAtom : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ dyadicNode n (k + 1) := by simp [ae_iff]
  filter_upwards [hAtom] with x hne hx
  exact (hasDerivAt_dyadicLinearInterp_takagi hk ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩).deriv

private theorem ae_takagi_interpolant_deriv_sq_cell {n k : ℕ} (hk : k < 2 ^ n) :
    (fun x => |deriv (dyadicLinearInterp takagi n) x| ^ 2)
      =ᵐ[volume.restrict (Ι (dyadicNode n k) (dyadicNode n (k + 1)))] (fun _ => takagiDyadicSlope n k ^ 2) :=
  (ae_deriv_takagi_interpolant_cell hk).mono fun _ h => by simp only [h, sq_abs]

private theorem intervalIntegrable_takagi_interpolant_deriv_sq_cell {n k : ℕ} (hk : k < 2 ^ n) :
    IntervalIntegrable (fun x => |deriv (dyadicLinearInterp takagi n) x| ^ 2) volume
      (dyadicNode n k) (dyadicNode n (k + 1)) :=
  (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => takagiDyadicSlope n k ^ 2) volume
    (dyadicNode n k) (dyadicNode n (k + 1))).congr_ae (ae_takagi_interpolant_deriv_sq_cell hk).symm

theorem intervalIntegrable_takagi_interpolant_deriv_sq (n : ℕ) :
    IntervalIntegrable (fun x => |deriv (dyadicLinearInterp takagi n) x| ^ 2) volume 0 1 := by
  simpa only [dyadicNode_zero, dyadicNode_full] using
    (IntervalIntegrable.trans_iterate (a := dyadicNode n) (n := 2 ^ n)
      (fun k hk => intervalIntegrable_takagi_interpolant_deriv_sq_cell hk))

theorem integral_takagi_interpolant_deriv_sq_cell {n k : ℕ} (hk : k < 2 ^ n) :
    (∫ x in dyadicNode n k..dyadicNode n (k + 1), |deriv (dyadicLinearInterp takagi n) x| ^ 2) =
      (1 / 2 : ℝ)^n * takagiDyadicSlope n k ^ 2 := by
  rw [intervalIntegral.integral_congr_ae_restrict (ae_takagi_interpolant_deriv_sq_cell hk),
    intervalIntegral.integral_const, smul_eq_mul, dyadicNode_width]

/-- The exact Lebesgue energy of the ordinary derivative of the `n`th interpolant.

Math Workspace anchor: h-29eeaf59f1ff3f79
-/
theorem integral_takagi_interpolant_deriv_sq (n : ℕ) :
    (∫ x in (0 : ℝ)..1, |deriv (dyadicLinearInterp takagi n) x| ^ 2) = (n : ℝ) := by
  have hCells := (intervalIntegral.sum_integral_adjacent_intervals (a := dyadicNode n) (n := 2 ^ n)
    (fun k hk => intervalIntegrable_takagi_interpolant_deriv_sq_cell hk)).symm
  rw [dyadicNode_zero, dyadicNode_full] at hCells
  rw [hCells]
  calc
    _ = ∑ k ∈ Finset.range (2 ^ n), (1 / 2 : ℝ)^n * takagiDyadicSlope n k ^ 2 :=
      Finset.sum_congr rfl fun k hk => integral_takagi_interpolant_deriv_sq_cell (Finset.mem_range.1 hk)
    _ = (1 / 2 : ℝ)^n * ∑ k ∈ Finset.range (2 ^ n), takagiDyadicSlope n k ^ 2 := by rw [Finset.mul_sum]
    _ = _ := by
      rw [sum_takagiDyadicSlope_sq, ← mul_assoc, ← mul_pow]
      norm_num

/-- The same exact Lebesgue integral over the closed interval.

Math Workspace anchor: h-29eeaf59f1ff3f79
-/
theorem setIntegral_takagi_interpolant_deriv_sq (n : ℕ) :
    (∫ x in Icc (0 : ℝ) 1, |deriv (dyadicLinearInterp takagi n) x| ^ 2) = (n : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact integral_takagi_interpolant_deriv_sq n

/-- Uniform convergence of the interpolants concerns the functions themselves.

Math Workspace anchor: h-29eeaf59f1ff3f79
-/
theorem tendstoUniformlyOn_takagi_dyadicLinearInterp :
    TendstoUniformlyOn (dyadicLinearInterp takagi) takagi atTop (Icc (0 : ℝ) 1) := by
  have hHolder := holderOnWith_takagi (α := 1 / 2) (by norm_num) (by norm_num)
  exact tendstoUniformlyOn_dyadicLinearInterp (hHolder.continuousOn (Real.toNNReal_pos.2 (by norm_num)))

/-- The squared derivative integrals diverge despite the uniform limit.

Math Workspace anchor: h-29eeaf59f1ff3f79
-/
theorem tendsto_takagi_interpolant_deriv_sq_energy_atTop :
    Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..1, |deriv (dyadicLinearInterp takagi n) x| ^ 2) atTop atTop := by
  simp_rw [integral_takagi_interpolant_deriv_sq]
  exact tendsto_natCast_atTop_atTop

end MathLibrary.Analysis
