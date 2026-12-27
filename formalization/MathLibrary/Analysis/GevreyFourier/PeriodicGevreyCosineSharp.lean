import MathLibrary.Analysis.Gevrey.Defs
import MathLibrary.Analysis.GevreyFourier.PeriodicGevreyCosineSeries
import MathLibrary.Analysis.GevreyFourier.PeriodicGevreyFourier
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace MathLibrary.Analysis

open Filter Set
open scoped ContDiff ENat Topology

local notation "τ" => (2 * Real.pi)
local notation "C₂π" => (fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi))

private theorem not_faster_stretched_exp_bound {a b C c : ℝ}
    (ha : 0 < a) (hab : a < b) (hC : 0 < C) (hc : 0 < c) :
    ¬ (∀ n : ℕ, Real.exp (-(((n : ℝ) + 1) ^ a)) ≤
      C * Real.exp (-(c * ((n : ℝ) + 1) ^ b))) := by
  intro hBound
  let r (n : ℕ) := (n : ℝ) + 1
  have hLog (n : ℕ) : c * r n ^ b - r n ^ a ≤ Real.log C := by
    apply (Real.le_log_iff_exp_le hC).mpr
    calc
      _ = Real.exp (-(r n ^ a)) * Real.exp (c * r n ^ b) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ (C * Real.exp (-(c * r n ^ b))) * Real.exp (c * r n ^ b) :=
        mul_le_mul_of_nonneg_right (hBound n) (Real.exp_pos _).le
      _ = C := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hR : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hGap := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp hR
  have hGrow := (tendsto_rpow_atTop ha).comp hR
  obtain ⟨n, hn, hLarge⟩ := ((hGap.eventually_gt_atTop (2 / c)).and
    (hGrow.eventually_gt_atTop (Real.log C))).exists
  have hr : 0 < r n := by dsimp [r]; positivity
  have hTwo : 2 ≤ c * r n ^ (b - a) := by
    have h := (div_le_iff₀ hc).mp hn.le
    simpa only [Function.comp_apply, mul_comm c] using h
  have hFactor : r n ^ (b - a) * r n ^ a = r n ^ b := by
    rw [← Real.rpow_add hr, sub_add_cancel]
  have hScaled := mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hr.le a)
  rw [mul_assoc, hFactor] at hScaled
  change Real.log C < r n ^ a at hLarge
  linarith only [hLog n, hLarge, hScaled]

private theorem norm_iteratedDeriv_complex_gevreyCosineSeries {s : ℝ}
    (hs : ContDiff ℝ ∞ (gevreyCosineSeries s)) (n : ℕ) (t : ℝ) :
    ‖iteratedDeriv n (fun x : ℝ => (gevreyCosineSeries s x : ℂ)) t‖ =
      |iteratedDeriv n (gevreyCosineSeries s) t| := by
  simpa only [Function.comp_def, Complex.ofRealLI_apply, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    Real.norm_eq_abs] using Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      (hs.contDiffAt (x := t)) (i := n) (WithTop.coe_le_coe.mpr le_top)

private theorem norm_fourierCoeffOn_gevreyCosineSeries_of_ne_zero {s : ℝ}
    (hs : 0 < s) {k : ℤ} (hk : k ≠ 0) :
    ‖C₂π (fun t : ℝ => (gevreyCosineSeries s t : ℂ)) k‖ =
      Real.exp (-((|(k : ℝ)|) ^ (1 / s))) / 2 := by
  rw [fourierCoeffOn_gevreyCosineSeries hs k, gevreyCosineCoeff, if_neg hk]
  change ‖((Real.exp (-((|(k : ℝ)|) ^ (1 / s))) / 2 : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- The real cosine series is Gevrey of order `s` on the line and belongs to no
strictly smaller Gevrey class of order at least one.

Math Workspace anchor: h-539f41a714dfd96a
-/
theorem gevreyCosineSeries_exact_order {s : ℝ} (hs : 1 ≤ s) :
    GevreyOn s (gevreyCosineSeries s) univ ∧
      ∀ σ : ℝ, 1 ≤ σ → σ < s → ¬ GevreyOn σ (gevreyCosineSeries s) univ := by
  have hsPos : 0 < s := zero_lt_one.trans_le hs
  obtain ⟨hContinuous, hPeriodic⟩ := gevreyCosineSeries_continuous_periodic hsPos
  have hDecay (k : ℤ) : ‖C₂π (fun t : ℝ => (gevreyCosineSeries s t : ℂ)) k‖ ≤
      (1 / 2 : ℝ) * Real.exp (-(1 * |(k : ℝ)| ^ (1 / s))) := by
    by_cases hk : k = 0
    · rw [fourierCoeffOn_gevreyCosineSeries hsPos k, gevreyCosineCoeff, if_pos hk,
        Complex.ofReal_zero, norm_zero]
      positivity
    · rw [norm_fourierCoeffOn_gevreyCosineSeries_of_ne_zero hsPos hk, one_mul, div_eq_mul_inv]
      exact le_of_eq (by ring)
  obtain ⟨hSmoothC, B, A, hB, hA, hBound⟩ := periodic_fourier_gevrey_of_stretched_exp
    hContinuous hPeriodic hsPos (by norm_num) zero_lt_one hDecay
  have hSmooth : ContDiff ℝ ∞ (gevreyCosineSeries s) := by
    simpa only [Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.contDiff.comp hSmoothC
  refine ⟨⟨hSmooth.contDiffOn, ?_⟩, ?_⟩
  · intro a b hAB
    refine ⟨B, A, hB, hA, fun n t _ => ?_⟩
    rw [← norm_iteratedDeriv_complex_gevreyCosineSeries hSmooth n t]
    exact hBound n t
  · intro σ hσ hσs hG
    obtain ⟨D, E, hD, hE, hBoundR⟩ := hG.2 (subset_univ (Icc 0 τ))
    have hComplexSmooth : ContDiff ℝ ∞ (fun t : ℝ => (gevreyCosineSeries s t : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hSmooth
    have hComplexBound (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 τ) :
        ‖iteratedDeriv n (fun t : ℝ => (gevreyCosineSeries s t : ℂ)) t‖ ≤
          D * E ^ n * (n.factorial : ℝ) ^ σ := by
      rw [norm_iteratedDeriv_complex_gevreyCosineSeries hSmooth n t]
      exact hBoundR n t ht
    obtain ⟨C, c, hC, hc, hCoeff⟩ :=
      (periodic_gevrey_iff_fourier_stretched_exp hContinuous hPeriodic hσ).mp
        ⟨hComplexSmooth, D, E, hD, hE, hComplexBound⟩
    have hRate := one_div_lt_one_div_of_lt (zero_lt_one.trans_le hσ) hσs
    apply not_faster_stretched_exp_bound (one_div_pos.mpr hsPos) hRate (mul_pos two_pos hC) hc
    intro n
    let k : ℤ := ((n + 1 : ℕ) : ℤ)
    have hk : k ≠ 0 := by dsimp [k]; omega
    have h := hCoeff k
    rw [norm_fourierCoeffOn_gevreyCosineSeries_of_ne_zero hsPos hk] at h
    have hkAbs : |(k : ℝ)| = (n : ℝ) + 1 := by
      simp [k, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
    rw [hkAbs] at h
    calc
      _ = 2 * (Real.exp (-(((n : ℝ) + 1) ^ (1 / s))) / 2) := by ring
      _ ≤ 2 * (C * Real.exp (-(c * ((n : ℝ) + 1) ^ (1 / σ)))) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
      _ = _ := by ring

/-- A uniformly faster Fourier truncation rate would violate the lower bound
at zero for all sufficiently large truncation indices.

Math Workspace anchor: h-539f41a714dfd96a
-/
theorem gevreyCosineSeries_no_faster_uniform_partialSum_decay {s β : ℝ}
    (hs : 1 ≤ s) (hβ : 1 / s < β) :
    ¬ (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (N : ℕ) (t : ℝ),
      ‖(gevreyCosineSeries s t : ℂ) -
        twoPiFourierPartialSum (fun x : ℝ => (gevreyCosineSeries s x : ℂ)) N t‖ ≤
        C * Real.exp (-(c * ((N : ℝ) + 1) ^ β))) := by
  rintro ⟨C, c, hC, hc, h⟩
  have hsPos := zero_lt_one.trans_le hs
  exact not_faster_stretched_exp_bound (one_div_pos.mpr hsPos) hβ hC hc
    (fun N => (gevreyCosineSeries_partialSum_tail_lower hsPos N).trans (h N 0))

/-- The series whose weights are `exp(-k^(1/3))` has exact order three and is
in particular outside the Gevrey class of order two.

Math Workspace anchor: h-362dbee8d10baded
-/
theorem gevreyCosineSeries_order_three_not_two :
    GevreyOn 3 (gevreyCosineSeries 3) univ ∧ ¬ GevreyOn 2 (gevreyCosineSeries 3) univ := by
  obtain ⟨hG, hSharp⟩ := gevreyCosineSeries_exact_order (s := 3) (by norm_num)
  exact ⟨hG, hSharp 2 (by norm_num) (by norm_num)⟩

end MathLibrary.Analysis
