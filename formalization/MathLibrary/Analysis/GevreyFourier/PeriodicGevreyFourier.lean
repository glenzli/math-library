import MathLibrary.Analysis.GevreyFourier.PeriodicFourierDerivative
import MathLibrary.Analysis.GevreyFourier.PeriodicFourierReconstruction
import MathLibrary.Analysis.GevreyFourier.GevreyFourierDecay
import MathLibrary.Analysis.GevreyFourier.IntegerStretchedExponentialMoments

namespace MathLibrary.Analysis

open MeasureTheory Set
open scoped ContDiff ENat

local notation "τ" => (2 * Real.pi)
local notation "C₂π" => (fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi))

/-- Stretched-exponential decay of the Fourier coefficients of a continuous
periodic function implies one Gevrey derivative bound on the entire real line. -/
theorem periodic_fourier_gevrey_of_stretched_exp {f : ℝ → ℂ} {s C c : ℝ}
    (hContinuous : Continuous f) (hPeriodic : Function.Periodic f τ)
    (hs : 0 < s) (hC : 0 < C) (hc : 0 < c)
    (hDecay : ∀ k : ℤ, ‖C₂π f k‖ ≤ C * Real.exp (-(c * |(k : ℝ)| ^ (1 / s)))) :
    ContDiff ℝ ∞ f ∧ ∃ B A : ℝ, 0 < B ∧ 0 < A ∧
      ∀ (n : ℕ) (t : ℝ), ‖iteratedDeriv n f t‖ ≤ B * A ^ n * (n.factorial : ℝ) ^ s := by
  let W := ∑' k : ℤ, Real.exp (-(c / 2) * |(k : ℝ)| ^ (1 / s))
  let A := (s / (c / 2)) ^ s
  have hA : 0 < A := Real.rpow_pos_of_pos (div_pos hs (half_pos hc)) _
  obtain ⟨hW, hMajorant⟩ := int_stretched_exp_moment_bound hc hs
  have hCompare (n : ℕ) (k : ℤ) :
      |(k : ℝ)| ^ n * ‖C₂π f k‖ ≤ C * (|(k : ℝ)| ^ n * Real.exp (-c * |(k : ℝ)| ^ (1 / s))) := by
    calc
      _ ≤ |(k : ℝ)| ^ n * (C * Real.exp (-(c * |(k : ℝ)| ^ (1 / s)))) :=
        mul_le_mul_of_nonneg_left (hDecay k) (pow_nonneg (abs_nonneg _) _)
      _ = _ := by rw [neg_mul]; ring
  have hMajorantSum (n : ℕ) :
      Summable (fun k : ℤ => C * (|(k : ℝ)| ^ n * Real.exp (-c * |(k : ℝ)| ^ (1 / s)))) :=
    (hMajorant n).1.mul_left C
  have hMoments (n : ℕ) : Summable (fun k : ℤ => |(k : ℝ)| ^ n * ‖C₂π f k‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (hCompare n) (hMajorantSum n)
  refine ⟨(periodic_fourier_reconstruction_of_summable_moments hContinuous hPeriodic hMoments).1,
    C * W, A, mul_pos hC hW, hA, ?_⟩
  intro n t
  calc
    ‖iteratedDeriv n f t‖ ≤ ∑' k : ℤ, |(k : ℝ)| ^ n * ‖C₂π f k‖ :=
      norm_iteratedDeriv_le_periodic_fourier_moment hContinuous hPeriodic hMoments n t
    _ ≤ ∑' k : ℤ, C * (|(k : ℝ)| ^ n * Real.exp (-c * |(k : ℝ)| ^ (1 / s))) :=
      Summable.tsum_mono (hMoments n) (hMajorantSum n) (hCompare n)
    _ = C * ∑' k : ℤ, |(k : ℝ)| ^ n * Real.exp (-c * |(k : ℝ)| ^ (1 / s)) := tsum_mul_left
    _ ≤ C * (W * A ^ n * (n.factorial : ℝ) ^ s) :=
      mul_le_mul_of_nonneg_left (hMajorant n).2 hC.le
    _ = _ := by ring

/-- A continuous `2π`-periodic function is Gevrey of order `s` exactly when
its normalized Fourier coefficients decay at stretched-exponential order `1 / s`.

Math Workspace anchor: h-618de6d6a068ee4b
-/
theorem periodic_gevrey_iff_fourier_stretched_exp {f : ℝ → ℂ} {s : ℝ}
    (hContinuous : Continuous f) (hPeriodic : Function.Periodic f τ) (hs : 1 ≤ s) :
    (ContDiff ℝ ∞ f ∧ ∃ B A : ℝ, 0 < B ∧ 0 < A ∧
      ∀ (n : ℕ) (t : ℝ), t ∈ Icc 0 τ → ‖iteratedDeriv n f t‖ ≤ B * A ^ n * (n.factorial : ℝ) ^ s)
    ↔ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ k : ℤ, ‖C₂π f k‖ ≤ C * Real.exp (-(c * |(k : ℝ)| ^ (1 / s))) := by
  have hsPos : 0 < s := zero_lt_one.trans_le hs
  constructor
  · rintro ⟨hSmooth, B, A, hB, hA, hBound⟩
    obtain ⟨C, c, hC, hc, hOptimize⟩ :=
      exists_stretched_exp_bound_of_factorial_power_bounds hsPos hA hB
    refine ⟨C, c, hC, hc, fun k => ?_⟩
    exact hOptimize (r := |(k : ℝ)|) (u := ‖C₂π f k‖) (abs_nonneg _)
      (fun n => abs_int_pow_mul_norm_fourierCoeffOn_two_pi_le hSmooth hPeriodic (hBound n) k)
  · rintro ⟨C, c, hC, hc, hDecay⟩
    obtain ⟨hSmooth, B, A, hB, hA, hBound⟩ :=
      periodic_fourier_gevrey_of_stretched_exp hContinuous hPeriodic hsPos hC hc hDecay
    exact ⟨hSmooth, B, A, hB, hA, fun n t _ => hBound n t⟩

end MathLibrary.Analysis
