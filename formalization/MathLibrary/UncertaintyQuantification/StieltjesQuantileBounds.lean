import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathLibrary.UncertaintyQuantification

open Filter Set
open scoped Topology

noncomputable section

/-- The book's left quantile, the infimum of the superlevel set at probability `p`. -/
def cdfLeftQuantile (F : StieltjesFunction ℝ) (p : ℝ) : ℝ := sInf {x | p ≤ F x}

theorem cdf_superlevel_nonempty (F : StieltjesFunction ℝ)
    (hTop : Tendsto F atTop (𝓝 1)) {p : ℝ} (hp : p < 1) :
    ({x | p ≤ F x} : Set ℝ).Nonempty := by
  obtain ⟨x, hx⟩ := (hTop.eventually_const_lt hp).exists
  exact ⟨x, hx.le⟩

theorem cdf_superlevel_bddBelow (F : StieltjesFunction ℝ)
    (hBot : Tendsto F atBot (𝓝 0)) {p : ℝ} (hp : 0 < p) :
    BddBelow ({x | p ≤ F x} : Set ℝ) := by
  obtain ⟨x, hx⟩ := (hBot.eventually_lt_const hp).exists
  refine ⟨x, fun y hy => ?_⟩
  exact le_of_not_gt (fun h => (not_le_of_gt hx) (hy.trans (F.mono h.le)))

/-- Math Workspace anchor: h-df1fd71f1f9822c0

The threshold equivalence uses right continuity at a jump, so it applies to atoms. -/
theorem cdfLeftQuantile_le_iff (F : StieltjesFunction ℝ)
    (hBot : Tendsto F atBot (𝓝 0)) (hTop : Tendsto F atTop (𝓝 1))
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (x : ℝ) :
    cdfLeftQuantile F p ≤ x ↔ p ≤ F x := by
  constructor
  · intro hQuantile
    apply le_of_not_gt
    intro hx
    haveI : Nonempty (Ioi x) := ⟨⟨x + 1, show x < x + 1 by linarith⟩⟩
    have hAfter : ∃ y : Ioi x, F y < p := by
      by_contra h
      have hAll (y : Ioi x) : p ≤ F y := le_of_not_gt (fun hy => h ⟨y, hy⟩)
      have hInf : p ≤ ⨅ y : Ioi x, F y := le_ciInf hAll
      rw [F.iInf_Ioi_eq x] at hInf
      exact (not_le_of_gt hx) hInf
    obtain ⟨y, hy⟩ := hAfter
    have hLower : (y : ℝ) ≤ cdfLeftQuantile F p := by
      apply le_csInf (cdf_superlevel_nonempty F hTop hp₁)
      intro z hz
      exact le_of_not_gt (fun h => (not_le_of_gt hy) (hz.trans (F.mono h.le)))
    exact (not_lt_of_ge hQuantile) (y.property.trans_le hLower)
  · exact csInf_le (cdf_superlevel_bddBelow F hBot hp₀)

/-- Uniform CDF discrepancy as the supremum of absolute pointwise differences. -/
def cdfUniformError (F G : StieltjesFunction ℝ) : ℝ := sSup (range fun x => |F x - G x|)

theorem cdf_unit_bounds (F : StieltjesFunction ℝ)
    (hBot : Tendsto F atBot (𝓝 0)) (hTop : Tendsto F atTop (𝓝 1)) (x : ℝ) :
    0 ≤ F x ∧ F x ≤ 1 :=
  ⟨le_of_tendsto hBot ((eventually_le_atBot x).mono fun _ h => F.mono h),
   ge_of_tendsto hTop ((eventually_ge_atTop x).mono fun _ h => F.mono h)⟩

theorem cdf_pointwise_error_le (F G : StieltjesFunction ℝ)
    (hF₀ : Tendsto F atBot (𝓝 0)) (hF₁ : Tendsto F atTop (𝓝 1))
    (hG₀ : Tendsto G atBot (𝓝 0)) (hG₁ : Tendsto G atTop (𝓝 1))
    {ε : ℝ} (hError : cdfUniformError F G ≤ ε) (x : ℝ) : |F x - G x| ≤ ε := by
  have hBounded : BddAbove (range fun y => |F y - G y|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hF := cdf_unit_bounds F hF₀ hF₁ y
    have hG := cdf_unit_bounds G hG₀ hG₁ y
    exact abs_le.mpr ⟨by linarith [hF.1, hG.2], by linarith [hF.2, hG.1]⟩
  exact (le_csSup hBounded ⟨x, rfl⟩).trans hError

/-- Math Workspace anchor: h-7e92742fd56ddb98

Theorem 20.1. A uniform CDF error gives probability-axis brackets for the left quantiles. -/
theorem cdf_quantile_probability_bracket (F G : StieltjesFunction ℝ)
    (hF₀ : Tendsto F atBot (𝓝 0)) (hF₁ : Tendsto F atTop (𝓝 1))
    (hG₀ : Tendsto G atBot (𝓝 0)) (hG₁ : Tendsto G atTop (𝓝 1))
    {p ε : ℝ} (hError : cdfUniformError F G ≤ ε)
    (hLow : 0 < p - ε) (hMiddle : p - ε ≤ p + ε) (hHigh : p + ε < 1) :
    cdfLeftQuantile F (p - ε) ≤ cdfLeftQuantile G p ∧
      cdfLeftQuantile G p ≤ cdfLeftQuantile F (p + ε) := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : p < 1 := by linarith
  have hPlus : 0 < p + ε := hLow.trans_le hMiddle
  have hPoint := cdf_pointwise_error_le F G hF₀ hF₁ hG₀ hG₁ hError
  constructor
  · apply csInf_le_csInf (cdf_superlevel_bddBelow F hF₀ hLow) (cdf_superlevel_nonempty G hG₁ hp₁)
    intro x hx
    have hxErr := (abs_le.mp (hPoint x)).1
    change p ≤ G x at hx
    change p - ε ≤ F x
    linarith
  · apply csInf_le_csInf (cdf_superlevel_bddBelow G hG₀ hp₀) (cdf_superlevel_nonempty F hF₁ hHigh)
    intro x hx
    have hxErr := (abs_le.mp (hPoint x)).2
    change p + ε ≤ F x at hx
    change p ≤ G x
    linarith

/-- Math Workspace anchor: h-bd38d04e262010ae

Proposition 20.3. A positive lower slope near the exact quantile converts a
uniform CDF error to a bound on the real-axis quantile error. -/
theorem cdf_quantile_local_slope_bound (F G : StieltjesFunction ℝ)
    (hF₀ : Tendsto F atBot (𝓝 0)) (hF₁ : Tendsto F atTop (𝓝 1))
    (hG₀ : Tendsto G atBot (𝓝 0)) (hG₁ : Tendsto G atTop (𝓝 1))
    {p ε c d : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hc : 0 < c) (hd : 0 < d)
    (hAt : F (cdfLeftQuantile F p) = p)
    (hGrowth : ∀ x y : ℝ, cdfLeftQuantile F p - d ≤ x → x ≤ y →
      y ≤ cdfLeftQuantile F p + d → c * (y - x) ≤ F y - F x)
    (hError : cdfUniformError F G ≤ ε) (hSmall : ε < c * d) :
    |cdfLeftQuantile G p - cdfLeftQuantile F p| ≤ ε / c := by
  let q := cdfLeftQuantile F p
  let Q := cdfLeftQuantile G p
  let ρ := ε / c
  change F q = p at hAt
  change |Q - q| ≤ ρ
  have hPoint := cdf_pointwise_error_le F G hF₀ hF₁ hG₀ hG₁ hError
  have hρ₀ : 0 ≤ ρ := div_nonneg ((abs_nonneg (F q - G q)).trans (hPoint q)) hc.le
  have hρd : ρ < d := (div_lt_iff₀ hc).mpr (by simpa [mul_comm d c] using hSmall)
  have hScale : c * ρ = ε := by
    change c * (ε / c) = ε
    rw [mul_comm, div_mul_cancel₀ _ hc.ne']
  have hQuantile := cdfLeftQuantile_le_iff G hG₀ hG₁ hp₀ hp₁
  have hUpper : Q ≤ q + ρ := by
    have hF := hGrowth q (q + ρ) (sub_le_self q hd.le) (by linarith) (by linarith)
    rw [show q + ρ - q = ρ by ring, hScale, hAt] at hF
    exact (hQuantile _).mpr (by linarith [(abs_le.mp (hPoint (q + ρ))).2])
  have hLower : q - ρ ≤ Q := by
    apply le_of_not_gt
    intro hGap
    let h := min d (q - Q)
    have hρh : ρ < h := lt_min hρd (by linarith)
    have hh₀ : 0 ≤ h := hρ₀.trans hρh.le
    have hhd : h ≤ d := min_le_left d (q - Q)
    have hTest : Q ≤ q - h := by linarith [min_le_right d (q - Q)]
    have hG := (hQuantile (q - h)).mp hTest
    have hF := hGrowth (q - h) q (by linarith) (by linarith) (by linarith)
    rw [show q - (q - h) = h by ring, hAt] at hF
    have hScaleStrict : ε < c * h := hScale ▸ mul_lt_mul_of_pos_left hρh hc
    linarith [(abs_le.mp (hPoint (q - h))).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end

end MathLibrary.UncertaintyQuantification
