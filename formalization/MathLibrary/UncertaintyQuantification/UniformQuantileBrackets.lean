import MathLibrary.UncertaintyQuantification.StieltjesQuantileBounds
import Mathlib.Tactic.NormNum

namespace MathLibrary.UncertaintyQuantification

open Filter Set
open scoped Topology

noncomputable section

/-- The CDF of the uniform distribution on the real unit interval. -/
def unitUniformCDF : StieltjesFunction ℝ where
  toFun x := min 1 (max 0 x)
  mono' _ _ h := min_le_min_left 1 (max_le_max_left 0 h)
  right_continuous' _ := (continuous_const.min (continuous_const.max continuous_id)).continuousWithinAt

theorem unitUniformCDF_atBot : Tendsto unitUniformCDF atBot (𝓝 0) := by
  have hConst : Tendsto (fun _ : ℝ => (0 : ℝ)) atBot (𝓝 0) := tendsto_const_nhds
  apply hConst.congr'
  filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
  change 0 = min (1 : ℝ) (max 0 x)
  rw [max_eq_left hx, min_eq_right zero_le_one]

theorem unitUniformCDF_atTop : Tendsto unitUniformCDF atTop (𝓝 1) := by
  have hConst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  apply hConst.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  change 1 = min (1 : ℝ) (max 0 x)
  rw [max_eq_right (zero_le_one.trans hx), min_eq_left hx]

theorem unitUniformCDF_quantile {u : ℝ} (h₀ : 0 < u) (h₁ : u < 1) :
    cdfLeftQuantile unitUniformCDF u = u := by
  have hLevel : {x | u ≤ unitUniformCDF x} = Ici u := by
    ext x
    change u ≤ min 1 (max 0 x) ↔ u ≤ x
    rw [le_min_iff, le_max_iff]
    constructor
    · rintro ⟨_, h⟩
      exact h.resolve_left h₀.not_ge
    · exact fun hx => ⟨h₁.le, Or.inr hx⟩
  rw [cdfLeftQuantile, hLevel, csInf_Ici]

/-- Math Workspace anchor: h-9429994f5a9dbaa5

Exercise 20.4. Both deterministic arguments give the same bracket, one via
probability-axis inversion and one via unit local growth. -/
theorem uniform_quantile_on_both_brackets (G : StieltjesFunction ℝ)
    (hG₀ : Tendsto G atBot (𝓝 0)) (hG₁ : Tendsto G atTop (𝓝 1))
    (hError : cdfUniformError unitUniformCDF G ≤ 1 / 20) :
    cdfLeftQuantile G (3 / 10) ∈ Icc (1 / 4) (7 / 20) ∧
      |cdfLeftQuantile G (3 / 10) - 3 / 10| ≤ 1 / 20 := by
  have hQ : cdfLeftQuantile unitUniformCDF (3 / 10) = 3 / 10 :=
    unitUniformCDF_quantile (by norm_num) (by norm_num)
  constructor
  · have h := cdf_quantile_probability_bracket unitUniformCDF G unitUniformCDF_atBot
      unitUniformCDF_atTop hG₀ hG₁ (p := 3 / 10) hError (by norm_num) (by norm_num) (by norm_num)
    rw [unitUniformCDF_quantile (by norm_num) (by norm_num),
      unitUniformCDF_quantile (by norm_num) (by norm_num)] at h
    norm_num at h ⊢
    exact h
  · have hAt : unitUniformCDF (cdfLeftQuantile unitUniformCDF (3 / 10)) = 3 / 10 := by
      rw [hQ]
      change min 1 (max 0 (3 / 10 : ℝ)) = 3 / 10
      norm_num
    have hSlope : ∀ x y : ℝ, cdfLeftQuantile unitUniformCDF (3 / 10) - 1 / 10 ≤ x → x ≤ y →
        y ≤ cdfLeftQuantile unitUniformCDF (3 / 10) + 1 / 10 →
        1 * (y - x) ≤ unitUniformCDF y - unitUniformCDF x := by
      intro x y hx hxy hy
      rw [hQ] at hx hy
      have hx₀ : 0 ≤ x := by linarith
      have hy₁ : y ≤ 1 := by linarith
      change 1 * (y - x) ≤ min 1 (max 0 y) - min 1 (max 0 x)
      simp [max_eq_right hx₀, max_eq_right (hx₀.trans hxy), min_eq_right (hxy.trans hy₁),
        min_eq_right hy₁]
    have h := cdf_quantile_local_slope_bound unitUniformCDF G unitUniformCDF_atBot
      unitUniformCDF_atTop hG₀ hG₁ (by norm_num : 0 < (3 / 10 : ℝ)) (by norm_num)
      (by norm_num : 0 < (1 : ℝ)) (by norm_num : 0 < (1 / 10 : ℝ)) hAt hSlope hError (by norm_num)
    simpa only [hQ, div_one] using h

end

end MathLibrary.UncertaintyQuantification
