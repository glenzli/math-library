import MathLibrary.UncertaintyQuantification.EmpiricalMedianBracket
import MathLibrary.UncertaintyQuantification.UniformQuantileBrackets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.UncertaintyQuantification

open Filter MeasureTheory Set
open scoped NNReal Topology

noncomputable section

/-- The three atoms at `0`, `2`, and `5`, with masses `1/4`, `1/2`, and `1/4`. -/
def threePointCDF : StieltjesFunction ℝ :=
  (1 / 4 : ℝ≥0) • observationCDF 0 + (1 / 2 : ℝ≥0) • observationCDF 2 +
    (1 / 4 : ℝ≥0) • observationCDF 5

theorem threePointCDF_apply (x : ℝ) :
    threePointCDF x =
      (if 0 ≤ x then 1 / 4 else 0) + (if 2 ≤ x then 1 / 2 else 0) +
      (if 5 ≤ x then 1 / 4 else 0) := by
  have smulApply (c : ℝ≥0) (G : StieltjesFunction ℝ) : (c • G) x = (c : ℝ) * G x := rfl
  simp [threePointCDF, smulApply, observationCDF, mul_ite]

theorem threePointCDF_atBot : Tendsto threePointCDF atBot (𝓝 0) := by
  have hConst : Tendsto (fun _ : ℝ => (0 : ℝ)) atBot (𝓝 0) := tendsto_const_nhds
  apply hConst.congr'
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  rw [threePointCDF_apply]
  simp [not_le.mpr hx, show ¬ (2 : ℝ) ≤ x by linarith, show ¬ (5 : ℝ) ≤ x by linarith]

theorem threePointCDF_atTop : Tendsto threePointCDF atTop (𝓝 1) := by
  have hConst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  apply hConst.congr'
  filter_upwards [eventually_ge_atTop (5 : ℝ)] with x hx
  rw [threePointCDF_apply]
  norm_num [show (0 : ℝ) ≤ x by linarith, show (2 : ℝ) ≤ x by linarith, hx]

/-- The measurable real-line extension of the exercise's inverse on `(0,1)`. -/
def threePointInverse (u : ℝ) : ℝ := if u ≤ 1 / 4 then 0 else if u ≤ 3 / 4 then 2 else 5

theorem threePointInverse_measurable : Measurable threePointInverse := by
  apply Measurable.piecewise measurableSet_Iic measurable_const
  exact Measurable.piecewise measurableSet_Iic measurable_const measurable_const

theorem threePointLeftQuantile {u : ℝ} (hu : 0 < u) (hTop : u ≤ 1) :
    cdfLeftQuantile threePointCDF u = threePointInverse u := by
  have hLevel : {x | u ≤ threePointCDF x} = Ici (threePointInverse u) := by
    ext x
    change u ≤ threePointCDF x ↔ threePointInverse u ≤ x
    rw [threePointCDF_apply, threePointInverse]
    split_ifs <;> constructor <;> intro h <;> linarith
  rw [cdfLeftQuantile, hLevel, csInf_Ici]

theorem threePointInverse_law :
    Measure.map (cdfLeftQuantile threePointCDF) unitUniformCDF.measure = threePointCDF.measure := by
  let μ := unitUniformCDF.measure
  change Measure.map (cdfLeftQuantile threePointCDF) μ = threePointCDF.measure
  haveI : IsProbabilityMeasure μ := ⟨by
    change unitUniformCDF.measure univ = 1
    rw [StieltjesFunction.measure_univ _ unitUniformCDF_atBot unitUniformCDF_atTop, sub_zero,
      ENNReal.ofReal_one]⟩
  have hSupport : ∀ᵐ u ∂μ, u ∈ Ioc (0 : ℝ) 1 := by
    change Ioc (0 : ℝ) 1 ∈ ae μ
    rw [mem_ae_iff_prob_eq_one measurableSet_Ioc]
    change unitUniformCDF.measure (Ioc (0 : ℝ) 1) = 1
    rw [StieltjesFunction.measure_Ioc]
    norm_num [unitUniformCDF]
  have hEq : cdfLeftQuantile threePointCDF =ᵐ[μ] threePointInverse := by
    filter_upwards [hSupport] with u hu
    exact threePointLeftQuantile hu.1 hu.2
  rw [Measure.map_congr hEq]
  haveI : IsProbabilityMeasure (Measure.map threePointInverse μ) :=
    Measure.isProbabilityMeasure_map threePointInverse_measurable.aemeasurable
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply threePointInverse_measurable measurableSet_Iic,
    StieltjesFunction.measure_Iic _ threePointCDF_atBot, sub_zero, threePointCDF_apply]
  have hUniform (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) : μ (Iic p) = ENNReal.ofReal p := by
    change unitUniformCDF.measure (Iic p) = ENNReal.ofReal p
    rw [StieltjesFunction.measure_Iic _ unitUniformCDF_atBot, sub_zero]
    simp [unitUniformCDF, max_eq_right h₀, min_eq_right h₁]
  by_cases h0 : 0 ≤ x
  · by_cases h2 : 2 ≤ x
    · by_cases h5 : 5 ≤ x
      · have hPreimage : threePointInverse ⁻¹' Iic x = univ := by
          ext u
          simp only [mem_preimage, mem_Iic, mem_univ, iff_true, threePointInverse]
          split_ifs <;> linarith
        rw [hPreimage, measure_univ]
        norm_num [h0, h2, h5]
      · have hPreimage : threePointInverse ⁻¹' Iic x = Iic (3 / 4 : ℝ) := by
          ext u
          simp only [mem_preimage, mem_Iic, threePointInverse]
          split_ifs <;> constructor <;> intro hu <;> linarith
        rw [hPreimage, hUniform _ (by norm_num) (by norm_num)]
        norm_num [h0, h2, h5]
    · have h5 : ¬ 5 ≤ x := by linarith
      have hPreimage : threePointInverse ⁻¹' Iic x = Iic (1 / 4 : ℝ) := by
        ext u
        simp only [mem_preimage, mem_Iic, threePointInverse]
        split_ifs <;> constructor <;> intro hu <;> linarith
      rw [hPreimage, hUniform _ (by norm_num) (by norm_num)]
      norm_num [h0, h2, h5]
  · have h2 : ¬ 2 ≤ x := by linarith
    have h5 : ¬ 5 ≤ x := by linarith
    have hPreimage : threePointInverse ⁻¹' Iic x = ∅ := by
      ext u
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, threePointInverse]
      split_ifs <;> linarith
    rw [hPreimage, measure_empty]
    norm_num [h0, h2, h5]

/-- Math Workspace anchor: h-754acd4fb8fbfadb

Exercise 20.5. The inverse, its distribution, and the non-strict threshold at `x = 2`. -/
theorem three_point_inverse_sampling_exercise :
    (∀ u : ℝ, 0 < u → u < 1 → cdfLeftQuantile threePointCDF u =
      if u ≤ 1 / 4 then 0 else if u ≤ 3 / 4 then 2 else 5) ∧
    Measure.map (cdfLeftQuantile threePointCDF) unitUniformCDF.measure = threePointCDF.measure ∧
    threePointCDF 2 = 3 / 4 ∧
    (∀ u : ℝ, 0 < u → u < 1 → (cdfLeftQuantile threePointCDF u ≤ 2 ↔ u ≤ 3 / 4)) ∧
    cdfLeftQuantile threePointCDF (3 / 4) = 2 := by
  have hAt : threePointCDF 2 = 3 / 4 := by norm_num [threePointCDF_apply]
  refine ⟨fun _ hu hU => threePointLeftQuantile hu hU.le, threePointInverse_law, hAt, ?_, ?_⟩
  · intro u hu hU
    simpa only [hAt] using cdfLeftQuantile_le_iff threePointCDF threePointCDF_atBot
      threePointCDF_atTop hu hU 2
  · rw [threePointLeftQuantile (by norm_num) (by norm_num)]
    norm_num [threePointInverse]

end

end MathLibrary.UncertaintyQuantification
