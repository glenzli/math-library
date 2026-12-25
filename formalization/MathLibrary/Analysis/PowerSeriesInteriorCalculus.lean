import MathLibrary.Analysis.FunctionSequences
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Filter Finset Set Metric FormalMultilinearSeries
open scoped ContDiff ENNReal Interval NNReal Topology

/-! # Interior calculus of real power series

Mathlib's scalar formal series give the radius and analytic expansions.
The oriented Darboux integral is the limit of the integrated polynomial
partial sums on closed subintervals of the convergence disk.
-/

namespace MathLibrary.Analysis

private theorem derivativeSeries_ofScalars {f : ℝ → ℝ} {c : ℕ → ℝ} {R : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f (ofScalars ℝ c) 0 R) :
    HasFPowerSeriesOnBall (deriv f) (ofScalars ℝ fun n ↦ ((n : ℝ) + 1) * c (n + 1)) 0 R := by
  let ev : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
  have he :
      ev.compFormalMultilinearSeries (ofScalars ℝ c).derivSeries =
        ofScalars ℝ (fun n ↦ ((n : ℝ) + 1) * c (n + 1)) := by
    funext n
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply MultilinearMap.ext_ring
    change (ofScalars ℝ c).derivSeries.coeff n 1 =
      ofScalars ℝ (fun k ↦ ((k : ℝ) + 1) * c (k + 1)) n (fun _ ↦ (1 : ℝ))
    rw [derivSeries_coeff_one, coeff_ofScalars, ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one]
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have h' := ev.comp_hasFPowerSeriesOnBall h.fderiv
  rw [he] at h'
  exact h'

private def fallingCoeff (c : ℕ → ℝ) (k n : ℕ) : ℝ :=
  ((n + k).descFactorial k : ℝ) * c (n + k)

private theorem fallingCoeff_succ (c : ℕ → ℝ) (k n : ℕ) :
    fallingCoeff c (k + 1) n = ((n : ℝ) + 1) * fallingCoeff c k (n + 1) := by
  have hnk : n + (k + 1) = n + 1 + k := by omega
  rw [fallingCoeff, Nat.descFactorial_succ, hnk, show n + 1 + k - k = n + 1 by omega]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, fallingCoeff, mul_assoc]

private theorem iteratedDerivSeries_ofScalars {f : ℝ → ℝ} {c : ℕ → ℝ} {R : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f (ofScalars ℝ c) 0 R) (k : ℕ) :
    HasFPowerSeriesOnBall (iteratedDeriv k f) (ofScalars ℝ (fallingCoeff c k)) 0 R := by
  induction k with
  | zero =>
    have hz : fallingCoeff c 0 = c := funext fun n ↦ by simp [fallingCoeff]
    rwa [iteratedDeriv_zero, hz]
  | succ k ih =>
    rw [iteratedDeriv_succ, show fallingCoeff c (k + 1) = _ from funext (fallingCoeff_succ c k)]
    exact derivativeSeries_ofScalars ih

/-- Each derivative is given by the shifted falling-factorial series.
Its partial sums converge uniformly on every smaller closed interval,
and the derivative at zero recovers the original coefficient. -/
theorem power_series_interior_derivatives {c : ℕ → ℝ}
    (hR : 0 < (ofScalars ℝ c).radius) (k : ℕ) :
    let P := ofScalars ℝ c
    let f := ofScalarsSum c (E := ℝ)
    let term (n : ℕ) (x : ℝ) := ((n + k).descFactorial k : ℝ) * c (n + k) * x ^ n
    ContDiffOn ℝ ∞ f (eball 0 P.radius) ∧
    (∀ x ∈ eball (0 : ℝ) P.radius, HasSum (fun n ↦ term n x) (iteratedDeriv k f x)) ∧
    (∀ r : ℝ≥0, (r : ℝ≥0∞) < P.radius →
      TendstoUniformlyOn (fun N x ↦ ∑ n ∈ range N, term n x) (iteratedDeriv k f)
        atTop (closedBall 0 (r : ℝ))) ∧ c k = iteratedDeriv k f 0 / (k.factorial : ℝ) := by
  intro P f term
  have h := P.hasFPowerSeriesOnBall hR
  have hk := iteratedDerivSeries_ofScalars h k
  refine ⟨h.analyticOnNhd.contDiffOn_of_completeSpace, ?_, ?_, ?_⟩
  · intro x hx
    simpa only [ofScalars_apply_eq, smul_eq_mul, zero_add, fallingCoeff, term] using hk.hasSum hx
  · intro r hr
    obtain ⟨s, hrs, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
    have hsubset : closedBall (0 : ℝ) r ⊆ ball 0 (s : ℝ) :=
      closedBall_subset_ball (by exact_mod_cast hrs)
    have huni := (hk.tendstoUniformlyOn hs).mono hsubset
    simpa only [FormalMultilinearSeries.partialSum, ofScalars_apply_eq, smul_eq_mul, zero_add,
      fallingCoeff, term] using huni
  · have hcenter := h.factorial_smul (1 : ℝ) k
    rw [← iteratedDeriv_eq_iteratedFDeriv] at hcenter
    rw [eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero k)]
    simpa only [P, ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul, mul_comm] using hcenter

/-- The oriented Darboux integral of a real power series on an interior
interval starting at zero is the sum of the termwise integrals. -/
theorem power_series_darboux_integral {c : ℕ → ℝ} {x : ℝ}
    (hx : x ∈ eball (0 : ℝ) (ofScalars ℝ c).radius) :
    let f := ofScalarsSum c (E := ℝ)
    let integratedTerm (n : ℕ) := c n / ((n : ℝ) + 1) * x ^ (n + 1)
    Darboux.IntegrableOn f (min 0 x) (max 0 x) ∧
      HasSum integratedTerm (Darboux.orientedIntegral f 0 x) := by
  intro f integratedTerm
  let P := ofScalars ℝ c
  let poly (N : ℕ) (y : ℝ) := ∑ n ∈ range N, c n * y ^ n
  have hrad : (‖x‖₊ : ℝ≥0∞) < P.radius := mem_eball_zero_iff.mp hx
  have hR : 0 < P.radius := (zero_le _).trans_lt hrad
  have hpoly (N : ℕ) : Continuous (poly N) :=
    continuous_finset_sum _ fun _ _ ↦ continuous_const.mul (continuous_id.pow _)
  have hsegment : uIcc (0 : ℝ) x ⊆ closedBall 0 ‖x‖ := by
    have h₀ : (0 : ℝ) ∈ Icc (-|x|) |x| := ⟨neg_nonpos.mpr (abs_nonneg x), abs_nonneg x⟩
    have hₓ : x ∈ Icc (-|x|) |x| := ⟨neg_abs_le x, le_abs_self x⟩
    intro y hy
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_le.mpr (uIcc_subset_Icc h₀ hₓ hy)
  have huni₀ := (power_series_interior_derivatives (c := c) hR 0).2.2.1 ‖x‖₊ hrad
  have huni : TendstoUniformlyOn poly f atTop (uIcc 0 x) := by
    simpa only [Nat.add_zero, Nat.descFactorial_zero, Nat.cast_one, one_mul, iteratedDeriv_zero,
      poly, f] using huni₀.mono hsegment
  have hlimit : Darboux.IntegrableOn f (min 0 x) (max 0 x) ∧
      Tendsto (fun N ↦ Darboux.orientedIntegral (poly N) 0 x) atTop
        (𝓝 (Darboux.orientedIntegral f 0 x)) := by
    rcases le_or_gt 0 x with hpos | hneg
    · rw [uIcc_of_le hpos] at huni
      rw [min_eq_left hpos, max_eq_right hpos]
      obtain ⟨hi, _, ht⟩ := darboux_integral_uniform_limit hpos
        (fun N ↦ Darboux.integrableOn_of_continuousOn hpos (hpoly N).continuousOn) huni
      exact ⟨hi, by simpa only [Darboux.orientedIntegral_of_le hpos] using ht⟩
    · rw [uIcc_of_ge hneg.le] at huni
      rw [min_eq_right hneg.le, max_eq_left hneg.le]
      obtain ⟨hi, _, ht⟩ := darboux_integral_uniform_limit hneg.le
        (fun N ↦ Darboux.integrableOn_of_continuousOn hneg.le (hpoly N).continuousOn) huni
      exact ⟨hi, by simpa only [Darboux.orientedIntegral_of_lt hneg] using ht.neg⟩
  have hcutoff (N : ℕ) : Darboux.orientedIntegral (poly N) 0 x = ∑ n ∈ range N, integratedTerm n := by
    have hterm (n : ℕ) : Continuous (fun y : ℝ ↦ c n * y ^ n) :=
      continuous_const.mul (continuous_id.pow _)
    rw [Darboux.orientedIntegral_eq_intervalIntegral_of_continuousOn (hpoly N).continuousOn]
    change (∫ y in 0..x, ∑ n ∈ range N, c n * y ^ n) = _
    rw [intervalIntegral.integral_finset_sum (fun n _ ↦ (hterm n).intervalIntegrable 0 x)]
    apply sum_congr rfl
    intro n _
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
    dsimp only [integratedTerm]
    ring
  have hsP : Summable (fun n ↦ ‖c n * x ^ n‖) := by
    simpa only [P, ofScalars_apply_eq, smul_eq_mul] using P.summable_norm_apply hx
  have hs : Summable integratedTerm := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hsP.mul_left ‖x‖)
    have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    calc
      _ = (‖x‖ * ‖c n * x ^ n‖) / ((n : ℝ) + 1) := by
        dsimp only [integratedTerm]
        rw [norm_mul, norm_div, Real.norm_of_nonneg (zero_le_one.trans hden),
          pow_succ, norm_mul, norm_mul]
        ring
      _ ≤ _ := div_le_self (by positivity) hden
  have hv := hlimit.2
  simp_rw [hcutoff] at hv
  have heq := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat hv
  exact ⟨hlimit.1, heq ▸ hs.hasSum⟩

end MathLibrary.Analysis
