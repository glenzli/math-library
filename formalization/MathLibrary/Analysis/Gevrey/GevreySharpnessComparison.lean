import MathLibrary.Analysis.Gevrey.GevreyFlatDecayGeneral
import MathLibrary.Analysis.Gevrey.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

namespace MathLibrary.Analysis

open Filter Set
open scoped ContDiff ENat Topology

/-- If a function vanishes to the left of zero and has a positive exponential
lower bound to its right, its local Gevrey order is at least `1 + 1 / p`. -/
theorem not_gevreyOn_of_zero_left_of_exp_lower_bound {g : ℝ → ℝ} {p σ c₁ r : ℝ}
    (hp : 0 < p) (hσ : 1 ≤ σ) (hCritical : σ < 1 + p⁻¹)
    (hLeft : EqOn g (0 : ℝ → ℝ) (Iio 0)) (hc₁ : 0 < c₁) (hr : 0 < r)
    (hLower : ∀ ⦃x : ℝ⦄, 0 < x → x ≤ r → c₁ * Real.exp (-(x ^ (-p))) ≤ g x)
    {U : Set ℝ} (hU : IsOpen U) (hOrigin : (0 : ℝ) ∈ U) :
    ¬ GevreyOn σ g U := by
  intro hG
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hU 0 hOrigin
  let ρ := min (δ / 2) r
  have hρ : 0 < ρ := lt_min (half_pos hδ) hr
  have hρr : ρ ≤ r := min_le_right _ _
  have hSub : Icc (0 : ℝ) ρ ⊆ U := by
    intro x hx
    apply hBall
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact (hx.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hSmooth := hG.1
  obtain ⟨C, A, hC, hA, hGevrey⟩ := hG.2 hSub
  have hZero : (0 : ℝ) ∈ Icc 0 ρ := left_mem_Icc.mpr hρ.le
  have hFinite (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hSame (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 ρ) :
      iteratedDerivWithin n g (Icc 0 ρ) x = iteratedDeriv n g x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hρ)
      ((hSmooth.of_le (hFinite n)).contDiffAt (hU.mem_nhds (hSub hx))) hx
  have hFlat (n : ℕ) : iteratedDerivWithin n g (Icc 0 ρ) 0 = 0 := by
    rw [hSame n hZero]
    have hWithin := hSmooth.continuousOn_iteratedDerivWithin (hFinite n) hU.uniqueDiffOn
    have hContinuous : ContinuousOn (iteratedDeriv n g) U :=
      hWithin.congr (iteratedDerivWithin_of_isOpen hU).symm
    have hAtZero := (hContinuous 0 (hSub hZero)).continuousAt (hU.mem_nhds (hSub hZero))
    have hLeftDerivative : iteratedDeriv n g =ᶠ[𝓝[<] (0 : ℝ)] (0 : ℝ → ℝ) := by
      apply eventually_mem_nhdsWithin.mono
      intro x hx
      simpa only [iteratedDeriv_const_zero, Pi.zero_apply] using
        (hLeft.iteratedDeriv_of_isOpen isOpen_Iio n hx)
    exact tendsto_nhds_unique_of_eventuallyEq
      (hAtZero.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hLeftDerivative
  have hClosed : ContDiffOn ℝ ∞ g (Icc 0 ρ) := hSmooth.mono hSub
  have hWithinBound (n : ℕ) (x : ℝ) (hx : x ∈ Icc 0 ρ) :
      |iteratedDerivWithin n g (Icc 0 ρ) x| ≤ C * A ^ n * (n.factorial : ℝ) ^ σ := by
    rw [hSame n hx]
    exact hGevrey n x hx
  rcases eq_or_lt_of_le hσ with heq | hAbove
  · subst σ
    let x : ℝ := min ρ (2 * A)⁻¹
    have hx : 0 < x := lt_min hρ (inv_pos.mpr (by positivity))
    have hxρ : x ≤ ρ := min_le_left _ _
    have hAx : A * x < 1 := by
      calc
        A * x ≤ A * (2 * A)⁻¹ := mul_le_mul_of_nonneg_left (min_le_right _ _) hA.le
        _ = 1 / 2 := by field_simp [hA.ne']
        _ < 1 := by norm_num
    have hBounds : ∀ᶠ n : ℕ in atTop, |g x| ≤ C * (A * x) ^ n := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      simpa only [sub_self, Real.rpow_zero, mul_one] using
        gevrey_flat_taylor_bound hClosed hFlat hWithinBound hx hxρ hn
    have hLimit : Tendsto (fun n : ℕ => C * (A * x) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hA.le hx.le) hAx).const_mul C
    have hZeroBound : |g x| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hLimit hBounds
    have hPositive : 0 < g x :=
      (mul_pos hc₁ (Real.exp_pos _)).trans_le (hLower hx (hxρ.trans hρr))
    exact (not_lt_of_ge hZeroBound) (hPositive.trans_le (le_abs_self _))
  · let q : ℝ := (σ - 1)⁻¹
    have hDifference : 0 < σ - 1 := sub_pos.mpr hAbove
    have hq : 0 < q := inv_pos.mpr hDifference
    have hqp : p < q := by
      have hLess : σ - 1 < p⁻¹ := by linarith only [hCritical]
      have hProduct : (σ - 1) * p < 1 :=
        (lt_div_iff₀ hp).mp (by simpa only [one_div] using hLess)
      change p < (σ - 1)⁻¹
      rw [← one_div]
      exact (lt_div_iff₀ hDifference).mpr (by simpa only [mul_comm] using hProduct)
    obtain ⟨c, hc, radius, hRadius, hDecay⟩ :=
      gevrey_flat_exp_decay hρ hA hC hAbove hClosed hFlat hWithinBound
    have hPowPos : 0 < q - p := sub_pos.mpr hqp
    have hVanishing : Tendsto (fun x : ℝ => x ^ (q - p)) (𝓝[>] 0) (𝓝 0) := by
      have hCont := Real.continuousAt_rpow_const 0 (q - p) (Or.inr hPowPos.le)
      simpa only [Real.zero_rpow hPowPos.ne'] using hCont.tendsto.mono_left nhdsWithin_le_nhds
    have hDiverging : Tendsto (fun x : ℝ => x ^ (-q)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hq)
    have hNear : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < min radius ρ :=
      (eventually_lt_nhds (lt_min hRadius hρ)).filter_mono nhdsWithin_le_nhds
    have hRight : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := eventually_mem_nhdsWithin
    let K := Real.log C - Real.log c₁
    obtain ⟨x, hx, hxNear, hxVanishing, hxDiverging⟩ :=
      (hRight.and (hNear.and ((hVanishing.eventually_lt_const (half_pos hc)).and
        (hDiverging.eventually_gt_atTop (K / (c / 2)))))).exists
    have hxRadius : x < radius := hxNear.trans_le (min_le_left _ _)
    have hxr : x ≤ r := hxNear.le.trans ((min_le_right _ _).trans hρr)
    have hAtX := (hLower hx hxr).trans ((le_abs_self _).trans (hDecay x hx hxRadius))
    have hLog := Real.log_le_log (mul_pos hc₁ (Real.exp_pos _)) hAtX
    rw [Real.log_mul hc₁.ne' (Real.exp_ne_zero _), Real.log_exp,
      Real.log_mul hC.ne' (Real.exp_ne_zero _), Real.log_exp] at hLog
    have hUpper : c * x ^ (-q) - x ^ (-p) ≤ K := by
      change Real.log c₁ + -(x ^ (-p)) ≤ Real.log C + -c * x ^ (-q) at hLog
      dsimp only [K]
      linarith only [hLog]
    have hPowers : x ^ (-q) * x ^ (q - p) = x ^ (-p) := by
      rw [← Real.rpow_add hx, show -q + (q - p) = -p by ring]
    have hGap : K < c * x ^ (-q) - x ^ (-p) := by
      calc
        K < x ^ (-q) * (c / 2) := (div_lt_iff₀ (half_pos hc)).mp hxDiverging
        _ < x ^ (-q) * (c - x ^ (q - p)) :=
          mul_lt_mul_of_pos_left (by linarith only [hxVanishing]) (Real.rpow_pos_of_pos hx _)
        _ = _ := by rw [mul_sub, hPowers, mul_comm (x ^ (-q)) c]
    exact (not_lt_of_ge hUpper) hGap

end MathLibrary.Analysis
