import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open Filter MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.Analysis

private theorem integrable_real_tsum_of_summable_integral_norm {μ : Measure ℝ} {F : ℕ → ℝ → ℝ}
    (hInt : ∀ n, Integrable (F n) μ) (hSum : Summable fun n => ∫ x, ‖F n x‖ ∂μ) :
    Integrable (fun x => ∑' n, F n x) μ := by
  have hMeas (n : ℕ) : AEMeasurable (fun x => ‖F n x‖ₑ) μ := (hInt n).1.enorm
  have hFinite : (∫⁻ x, ∑' n, ‖F n x‖ₑ ∂μ) < ∞ := by
    have hNorm (n : ℕ) : (∫⁻ x, ‖F n x‖ₑ ∂μ) = ENNReal.ofReal (∫ x, ‖F n x‖ ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hInt n).norm (ae_of_all _ fun _ => norm_nonneg _)]
      simp only [ofReal_norm_eq_enorm]
    rw [lintegral_tsum hMeas]
    simp_rw [hNorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hSum]
    exact ENNReal.ofReal_lt_top
  have hAE : ∀ᵐ x ∂μ, Summable fun n => ‖F n x‖ :=
    (ae_lt_top' (AEMeasurable.ennreal_tsum hMeas) hFinite.ne).mono fun x hx =>
      ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hx.ne
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun N => (Finset.range N).aestronglyMeasurable_fun_sum fun n _ => (hInt n).1)
    (hAE.mono fun _ hx => hx.of_norm.hasSum.tendsto_sum_nat), ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  exact (lintegral_mono fun _ => enorm_tsum_le_tsum_enorm).trans_lt hFinite

/-- Summability of the derivatives in `L¹` and convergence at the left endpoint imply
convergence everywhere on the interval and absolute continuity of the actual pointwise sum. -/
theorem absolutelyContinuousOnInterval_tsum_of_summable_deriv_integrals
    {u : ℕ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hu : ∀ n, AbsolutelyContinuousOnInterval (u n) a b)
    (hDeriv : Summable fun n => ∫ x in a..b, |deriv (u n) x|)
    (hStart : Summable fun n => u n a) :
    AbsolutelyContinuousOnInterval (fun x => ∑' n, u n x) a b ∧
      ∀ x ∈ Icc a b, Summable fun n => u n x := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let F : ℕ → ℝ → ℝ := fun n => deriv (u n)
  let D : ℝ → ℝ := fun x => ∑' n, F n x
  have hInt (n : ℕ) : Integrable (F n) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hu n).intervalIntegrable_deriv
  have hNorms : Summable fun n => ∫ x, ‖F n x‖ ∂μ := by
    simpa only [F, μ, Real.norm_eq_abs, intervalIntegral.integral_of_le hab] using hDeriv
  have hD : IntervalIntegrable D volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (integrable_real_tsum_of_summable_integral_norm hInt hNorms)
  have hPoint (x : ℝ) (hx : x ∈ Icc a b) :
      HasSum (fun n => u n x) ((∑' n, u n a) + ∫ t in a..x, D t) := by
    let ν := (volume : Measure ℝ).restrict (Ioc a x)
    have hLe : ν ≤ μ := Measure.restrict_mono (Ioc_subset_Ioc le_rfl hx.2) le_rfl
    have hLocal : Summable fun n => ∫ t, ‖F n t‖ ∂ν :=
      Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun n => integral_mono_measure hLe (ae_of_all _ fun _ => norm_nonneg _) (hInt n).norm)
        hNorms
    have hIntegrated := hasSum_integral_of_summable_integral_norm
      (fun n => (hInt n).mono_measure hLe) hLocal
    have hSeries := hStart.hasSum.add hIntegrated
    have hFTC (n : ℕ) : u n a + (∫ t, F n t ∂ν) = u n x := by
      have hSub : uIcc a x ⊆ uIcc a b := by
        rw [uIcc_of_le hx.1, uIcc_of_le hab]
        exact Icc_subset_Icc le_rfl hx.2
      have hFTC := ((hu n).mono hSub).integral_deriv_eq_sub
      rw [intervalIntegral.integral_of_le hx.1] at hFTC
      change u n a + (∫ t in Ioc a x, deriv (u n) t) = u n x
      linarith
    change HasSum (fun n => u n a + ∫ t, F n t ∂ν)
      ((∑' n, u n a) + ∫ t, D t ∂ν) at hSeries
    simpa only [hFTC, intervalIntegral.integral_of_le hx.1, ν] using hSeries
  refine ⟨?_, fun x hx => (hPoint x hx).summable⟩
  have hPrimitive := hD.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  rw [absolutelyContinuousOnInterval_iff] at hPrimitive ⊢
  intro ε hε
  obtain ⟨δ, hδ, hBound⟩ := hPrimitive ε hε
  refine ⟨δ, hδ, fun E hE hSmall => ?_⟩
  have hDistances :
      (∑ i ∈ Finset.range E.1, dist (∑' n, u n (E.2 i).1) (∑' n, u n (E.2 i).2)) =
        ∑ i ∈ Finset.range E.1, dist (∫ t in a..(E.2 i).1, D t) (∫ t in a..(E.2 i).2, D t) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hLeft := (hE.1 i hi).1
    have hRight := (hE.1 i hi).2
    rw [uIcc_of_le hab] at hLeft hRight
    rw [(hPoint _ hLeft).tsum_eq, (hPoint _ hRight).tsum_eq, dist_add_left]
  rw [hDistances]
  exact hBound E hE hSmall

end MathLibrary.Analysis
