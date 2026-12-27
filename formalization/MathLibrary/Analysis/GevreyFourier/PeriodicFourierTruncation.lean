import MathLibrary.Analysis.GevreyFourier.PeriodicFourierReconstruction
import MathLibrary.Analysis.GevreyFourier.TwoPiFourierPartialSum
import MathLibrary.Analysis.GevreyFourier.IntegerStretchedExponentialMoments

namespace MathLibrary.Analysis

open MeasureTheory Set
open scoped ContDiff ENat

local notation "τ" => (2 * Real.pi)
local notation "C₂π" => (fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi))

private theorem two_pi_fourier_partial_sum_derivatives (f : ℝ → ℂ) (N : ℕ) :
    ContDiff ℝ ∞ (twoPiFourierPartialSum f N) ∧ ∀ (j : ℕ) (t : ℝ),
      iteratedDeriv j (twoPiFourierPartialSum f N) t =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (Complex.I * (k : ℂ)) ^ j * C₂π f k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) := by
  let K : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let term (j : ℕ) (k : ℤ) (t : ℝ) :=
    (Complex.I * (k : ℂ)) ^ j * C₂π f k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))
  have hDerivative (j : ℕ) (t : ℝ) :
      HasDerivAt (fun x : ℝ => ∑ k ∈ K, term j k x) (∑ k ∈ K, term (j + 1) k t) t := by
    refine HasDerivAt.fun_sum (fun k _ => ?_)
    let z := Complex.I * (k : ℂ)
    have hPhase : HasDerivAt (fun x : ℝ => Complex.exp (z * (x : ℂ)))
        (Complex.exp (z * (t : ℂ)) * z) t := by
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id (t : ℂ)).const_mul z).cexp).comp_ofReal
    change HasDerivAt (fun x : ℝ => z ^ j * C₂π f k * Complex.exp (z * (x : ℂ)))
      (z ^ (j + 1) * C₂π f k * Complex.exp (z * (t : ℂ))) t
    rw [show z ^ (j + 1) * C₂π f k * Complex.exp (z * (t : ℂ)) =
      z ^ j * C₂π f k * (Complex.exp (z * (t : ℂ)) * z) by rw [pow_succ]; ring]
    exact hPhase.const_mul _
  have hIterated (j : ℕ) :
      iteratedDeriv j (twoPiFourierPartialSum f N) = fun t : ℝ => ∑ k ∈ K, term j k t := by
    induction j with
    | zero =>
        funext t
        simp only [iteratedDeriv_zero, twoPiFourierPartialSum, K, term, pow_zero, one_mul]
    | succ j ih =>
        rw [iteratedDeriv_succ, ih]
        exact funext (fun t => (hDerivative j t).deriv)
  refine ⟨?_, fun j t => congrFun (hIterated j) t⟩
  apply contDiff_of_differentiable_iteratedDeriv
  intro j _
  rw [hIterated j]
  exact fun t => (hDerivative j t).differentiableAt

/-- Pointwise control of each actual derivative of a Fourier truncation error
with the half-decay moment as an explicit constant. -/
theorem norm_iteratedDeriv_sub_twoPiFourierPartialSum_le {f : ℝ → ℂ} {C c s : ℝ}
    (hContinuous : Continuous f) (hPeriodic : Function.Periodic f τ)
    (hC : 0 < C) (hc : 0 < c) (hs : 0 < s)
    (hCoeff : ∀ k : ℤ, ‖C₂π f k‖ ≤ C * Real.exp (-c * |(k : ℝ)| ^ (1 / s)))
    (j N : ℕ) (t : ℝ) :
    ‖iteratedDeriv j (f - twoPiFourierPartialSum f N) t‖ ≤
      (C * ∑' k : ℤ, |(k : ℝ)| ^ j * Real.exp (-(c / 2) * |(k : ℝ)| ^ (1 / s))) *
        Real.exp (-(c / 2) * ((N : ℝ) + 1) ^ (1 / s)) := by
  let K : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let tail : Set ℤ := {k | N < k.natAbs}
  let term (k : ℤ) :=
    (Complex.I * (k : ℂ)) ^ j * C₂π f k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))
  have hTailSet : {k : ℤ | k ∉ K} = tail := by
    ext k
    change (k ∉ Finset.Icc (-(N : ℤ)) (N : ℤ)) ↔ N < k.natAbs
    rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs, not_le]
    exact_mod_cast (Iff.rfl : N < k.natAbs ↔ N < k.natAbs)
  have hTermNorm (k : ℤ) : ‖term k‖ = |(k : ℝ)| ^ j * ‖C₂π f k‖ := by
    have hPhase : ‖Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))‖ = 1 := by
      rw [mul_assoc, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]
    simp only [term, norm_mul, norm_pow, hPhase, mul_one, Complex.norm_I, one_mul,
      Complex.norm_intCast]
  have hMajorant (n : ℕ) := ((int_stretched_exp_moment_bound hc hs).2 n).1
  have hCompare (n : ℕ) (k : ℤ) : |(k : ℝ)| ^ n * ‖C₂π f k‖ ≤
      C * (|(k : ℝ)| ^ n * Real.exp (-c * |(k : ℝ)| ^ (1 / s))) := by
    calc
      _ ≤ |(k : ℝ)| ^ n * (C * Real.exp (-c * |(k : ℝ)| ^ (1 / s))) :=
        mul_le_mul_of_nonneg_left (hCoeff k) (pow_nonneg (abs_nonneg _) _)
      _ = _ := by ring
  have hMoments (n : ℕ) : Summable (fun k : ℤ => |(k : ℝ)| ^ n * ‖C₂π f k‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (hCompare n) ((hMajorant n).mul_left C)
  have hReconstruct := periodic_fourier_reconstruction_of_summable_moments
    hContinuous hPeriodic hMoments
  have hSeries : HasSum term (iteratedDeriv j f t) := hReconstruct.2 j t
  have hPartial := two_pi_fourier_partial_sum_derivatives f N
  have hOrder : (j : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hError :
      iteratedDeriv j (f - twoPiFourierPartialSum f N) t = ∑' k : tail, term k := by
    rw [iteratedDeriv_sub ((hReconstruct.1.of_le hOrder).contDiffAt)
      ((hPartial.1.of_le hOrder).contDiffAt), hPartial.2 j t]
    change iteratedDeriv j f t - (∑ k ∈ K, term k) = _
    have hSplit : (∑ k ∈ K, term k) + (∑' k : {k : ℤ | k ∉ K}, term k) =
        iteratedDeriv j f t :=
      (hSeries.summable.sum_add_tsum_subtype_compl K).trans hSeries.tsum_eq
    rw [hTailSet] at hSplit
    rw [← hSplit, add_sub_cancel_left]
  have hNormTail : Summable (fun k : tail => ‖term k‖) := by
    simpa only [hTermNorm] using (hMoments j).subtype tail
  have hMajorantTail := ((hMajorant j).subtype tail).mul_left C
  rw [hError]
  calc
    _ ≤ ∑' k : tail, ‖term k‖ := norm_tsum_le_tsum_norm hNormTail
    _ ≤ ∑' k : tail, C * (|(k.1 : ℝ)| ^ j * Real.exp (-c * |(k.1 : ℝ)| ^ (1 / s))) :=
      Summable.tsum_mono hNormTail hMajorantTail (fun k => (hTermNorm k).le.trans (hCompare j k))
    _ = C * ∑' k : tail, |(k.1 : ℝ)| ^ j * Real.exp (-c * |(k.1 : ℝ)| ^ (1 / s)) :=
      tsum_mul_left
    _ ≤ C * (Real.exp (-(c / 2) * ((N : ℝ) + 1) ^ (1 / s)) *
        ∑' k : ℤ, |(k : ℝ)| ^ j * Real.exp (-(c / 2) * |(k : ℝ)| ^ (1 / s))) :=
      mul_le_mul_of_nonneg_left (int_stretched_exp_moment_tail_le hc hs j N) hC.le
    _ = _ := by ring

/-- For every derivative order there is one positive constant controlling
the uniform Fourier truncation error for every truncation index.

Math Workspace anchor: h-99d253ef3e9bb68f
-/
theorem periodic_fourier_truncation_error_of_stretched_exp {f : ℝ → ℂ} {C c s : ℝ}
    (hContinuous : Continuous f) (hPeriodic : Function.Periodic f τ)
    (hC : 0 < C) (hc : 0 < c) (hs : 0 < s)
    (hCoeff : ∀ k : ℤ, ‖C₂π f k‖ ≤ C * Real.exp (-c * |(k : ℝ)| ^ (1 / s))) (j : ℕ) :
    ∃ Cj > 0, ∀ N : ℕ,
      sSup (range (fun t : ℝ => ‖iteratedDeriv j (f - twoPiFourierPartialSum f N) t‖)) ≤
        Cj * Real.exp (-(c / 2) * ((N : ℝ) + 1) ^ (1 / s)) := by
  let moment (k : ℤ) := |(k : ℝ)| ^ j * Real.exp (-(c / 2) * |(k : ℝ)| ^ (1 / s))
  have hMoment : Summable moment := ((int_stretched_exp_moment_bound (half_pos hc) hs).2 j).1
  have hOne : 0 < moment 1 := by
    simp only [moment, Int.cast_one, abs_one, one_pow, Real.one_rpow, mul_one, one_mul]
    exact Real.exp_pos _
  have hPositive : 0 < ∑' k : ℤ, moment k :=
    hOne.trans_le (hMoment.le_tsum 1 (fun k _ => by positivity))
  refine ⟨C * ∑' k : ℤ, moment k, mul_pos hC hPositive, fun N => ?_⟩
  apply csSup_le (range_nonempty _)
  rintro - ⟨t, rfl⟩
  exact norm_iteratedDeriv_sub_twoPiFourierPartialSum_le hContinuous hPeriodic
    hC hc hs hCoeff j N t

end MathLibrary.Analysis
