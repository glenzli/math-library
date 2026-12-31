import MathLibrary.UncertaintyQuantification.IIDGeneralizedInverseSampling
import MathLibrary.UncertaintyQuantification.ClosedQuantileIntervalContent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.UncertaintyQuantification

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

noncomputable section

abbrev TwoOuterSample := Fin 2 → ℝ

def twoOuterProductLaw (F : StieltjesFunction ℝ) : Measure TwoOuterSample :=
  Measure.pi fun _ : Fin 2 => F.measure

/-- The left ray ends at the minimum and the right ray starts at the maximum. -/
def twoOuterWindowContent (F : StieltjesFunction ℝ) (x : TwoOuterSample) (i : Fin 2) : ℝ :=
  if i = 0 then F.measure.real (Iic (min (x 0) (x 1)))
  else F.measure.real (Ici (max (x 0) (x 1)))

def twoOuterLowerContentChoice (F : StieltjesFunction ℝ) (x : TwoOuterSample) : Fin 2 :=
  if twoOuterWindowContent F x 0 ≤ twoOuterWindowContent F x 1 then 0 else 1

theorem twoOuterLowerContentChoice_value (F : StieltjesFunction ℝ) (x : TwoOuterSample) :
    twoOuterWindowContent F x (twoOuterLowerContentChoice F x) =
      min (twoOuterWindowContent F x 0) (twoOuterWindowContent F x 1) := by
  unfold twoOuterLowerContentChoice
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_lt (lt_of_not_ge h))).symm

def twoOuterUniformBox (p : ℝ) : Set TwoOuterSample := pi univ fun _ => Icc p (1 - p)

theorem twoOuterUniformBox_probability {p : ℝ} (hp : 0 ≤ p) :
    twoOuterProductLaw unitUniformCDF (twoOuterUniformBox p) = ENNReal.ofReal (max (1 - 2 * p) 0 ^ (2 : ℕ)) := by
  haveI : IsProbabilityMeasure unitUniformCDF.measure := ⟨by
    rw [StieltjesFunction.measure_univ _ unitUniformCDF_atBot unitUniformCDF_atTop, sub_zero, ENNReal.ofReal_one]⟩
  unfold twoOuterProductLaw twoOuterUniformBox
  rw [Measure.pi_pi, Fin.prod_univ_two]
  by_cases hp₁ : p ≤ 1
  · have hMass : unitUniformCDF.measure (Icc p (1 - p)) = ENNReal.ofReal (1 - 2 * p) := by
      rw [StieltjesFunction.measure_Icc, unitUniformCDF_leftLim,
        unitUniformCDF_eq_on_unit hp hp₁,
        unitUniformCDF_eq_on_unit (sub_nonneg.mpr hp₁) (sub_le_self _ hp)]
      congr 1
      ring
    rw [hMass, ENNReal.ofReal_pow (le_max_right _ _), ENNReal.ofReal_max, ENNReal.ofReal_zero,
      max_eq_left (zero_le _), pow_two]
  · have hEmpty : Icc p (1 - p) = ∅ := Icc_eq_empty (by linarith)
    have hZero : max (1 - 2 * p) 0 = 0 := max_eq_right (by linarith)
    simp [hEmpty, hZero]

theorem twoOuterUniform_ae_interior :
    ∀ᵐ u ∂twoOuterProductLaw unitUniformCDF, ∀ i, u i ∈ Ioo (0 : ℝ) 1 := by
  haveI : IsProbabilityMeasure unitUniformCDF.measure := ⟨by
    rw [StieltjesFunction.measure_univ _ unitUniformCDF_atBot unitUniformCDF_atTop, sub_zero, ENNReal.ofReal_one]⟩
  have hInterior : unitUniformCDF.measure (Ioo (0 : ℝ) 1) = 1 :=
    (mem_ae_iff_prob_eq_one measurableSet_Ioo).1 unitUniform_measure_ae_interior
  haveI : IsProbabilityMeasure (twoOuterProductLaw unitUniformCDF) := by
    unfold twoOuterProductLaw
    infer_instance
  have hFull : pi univ (fun _ : Fin 2 => Ioo (0 : ℝ) 1) ∈ ae (twoOuterProductLaw unitUniformCDF) := by
    apply (mem_ae_iff_prob_eq_one (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)).2
    unfold twoOuterProductLaw
    rw [Measure.pi_pi]
    simp [hInterior]
  have hAE : ∀ᵐ u ∂twoOuterProductLaw unitUniformCDF, u ∈ pi univ (fun _ : Fin 2 => Ioo (0 : ℝ) 1) := hFull
  simpa only [Set.mem_pi, mem_univ, true_implies] using hAE

theorem twoOuterQuantile_sample_extrema (F : StieltjesFunction ℝ)
    (hBot : Tendsto F atBot (𝓝 0)) (hTop : Tendsto F atTop (𝓝 1))
    (u : TwoOuterSample) (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) :
    min (cdfLeftQuantile F (u 0)) (cdfLeftQuantile F (u 1)) = cdfLeftQuantile F (min (u 0) (u 1)) ∧
    max (cdfLeftQuantile F (u 0)) (cdfLeftQuantile F (u 1)) = cdfLeftQuantile F (max (u 0) (u 1)) := by
  have hm := cdfLeftQuantile_monotoneOn_interior F hBot hTop
  by_cases h : u 0 ≤ u 1
  · rw [min_eq_left h, max_eq_right h, min_eq_left (hm (hu 0) (hu 1) h),
      max_eq_right (hm (hu 0) (hu 1) h)]
    exact ⟨rfl, rfl⟩
  · have h' := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right h', max_eq_left h', min_eq_right (hm (hu 1) (hu 0) h'),
      max_eq_left (hm (hu 1) (hu 0) h')]
    exact ⟨rfl, rfl⟩

theorem twoOuterWindowContent_uniform_lower (F : StieltjesFunction ℝ)
    (hBot : Tendsto F atBot (𝓝 0)) (hTop : Tendsto F atTop (𝓝 1))
    (u : TwoOuterSample) (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) :
    min (u 0) (u 1) ≤ twoOuterWindowContent F (fun i => cdfLeftQuantile F (u i)) 0 ∧
    1 - max (u 0) (u 1) ≤ twoOuterWindowContent F (fun i => cdfLeftQuantile F (u i)) 1 := by
  obtain ⟨hMin, hMax⟩ := twoOuterQuantile_sample_extrema F hBot hTop u hu
  have hMin₀ : 0 < min (u 0) (u 1) := lt_min (hu 0).1 (hu 1).1
  have hMax₁ : max (u 0) (u 1) < 1 := max_lt (hu 0).2 (hu 1).2
  have hMin₁ := (min_le_left (u 0) (u 1)).trans_lt (hu 0).2
  have hMax₀ := (hu 0).1.trans_le (le_max_left (u 0) (u 1))
  constructor
  · change min (u 0) (u 1) ≤ F.measure.real
      (Iic (min (cdfLeftQuantile F (u 0)) (cdfLeftQuantile F (u 1))))
    rw [hMin]
    exact (closed_quantile_ray_content F hBot hTop hMin₀ hMin₁).1.2
  · have hNe : (1 : Fin 2) ≠ 0 := by decide
    simp only [twoOuterWindowContent, if_neg hNe]
    rw [hMax]
    exact (closed_quantile_ray_content F hBot hTop hMax₀ hMax₁).2.2

theorem twoOuter_inverse_aemeasurable (F : StieltjesFunction ℝ)
    (hBot : Tendsto F atBot (𝓝 0)) (hTop : Tendsto F atTop (𝓝 1)) :
    AEMeasurable (fun (u : TwoOuterSample) i => cdfLeftQuantile F (u i)) (twoOuterProductLaw unitUniformCDF) := by
  haveI : IsProbabilityMeasure unitUniformCDF.measure := ⟨by
    rw [StieltjesFunction.measure_univ _ unitUniformCDF_atBot unitUniformCDF_atTop, sub_zero, ENNReal.ofReal_one]⟩
  apply aemeasurable_pi_lambda _
  intro i
  exact (cdfLeftQuantile_aemeasurable_unitUniform F hBot hTop).comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => unitUniformCDF.measure) i)

/-- Exercise 23.5, lower bound. The sample-dependent choice may be any rule. -/
theorem twoOuterWindow_content_confidence (F : StieltjesFunction ℝ)
    (hBot : Tendsto F atBot (𝓝 0)) (hTop : Tendsto F atTop (𝓝 1))
    (choose : TwoOuterSample → Fin 2) {p : ℝ} (hp : 0 ≤ p) :
    ENNReal.ofReal (max (1 - 2 * p) 0 ^ (2 : ℕ)) ≤
      twoOuterProductLaw F {x | p ≤ twoOuterWindowContent F x (choose x)} := by
  let T (u : TwoOuterSample) (i : Fin 2) := cdfLeftQuantile F (u i)
  let E : Set TwoOuterSample := {x | p ≤ twoOuterWindowContent F x (choose x)}
  have hMap : (twoOuterProductLaw unitUniformCDF).map T = twoOuterProductLaw F :=
    iid_cdfLeftQuantile_sampling F hBot hTop
  have hSub : twoOuterUniformBox p ≤ᵐ[twoOuterProductLaw unitUniformCDF] T ⁻¹' E := by
    filter_upwards [twoOuterUniform_ae_interior] with u hu hBox
    have hp0 := hBox 0 (mem_univ (0 : Fin 2))
    have hp1 := hBox 1 (mem_univ (1 : Fin 2))
    obtain ⟨hLeft, hRight⟩ := twoOuterWindowContent_uniform_lower F hBot hTop u hu
    change p ≤ twoOuterWindowContent F (T u) (choose (T u))
    generalize choose (T u) = i
    fin_cases i
    · exact (le_min hp0.1 hp1.1).trans hLeft
    · exact (by linarith [max_le hp0.2 hp1.2] : p ≤ 1 - max (u 0) (u 1)).trans hRight
  rw [← twoOuterUniformBox_probability hp, ← hMap]
  exact (measure_mono_ae hSub).trans (Measure.le_map_apply (twoOuter_inverse_aemeasurable F hBot hTop) E)

theorem twoOuterWindowContent_of_continuous (F : StieltjesFunction ℝ)
    (hBot : Tendsto F atBot (𝓝 0)) (hTop : Tendsto F atTop (𝓝 1)) (hCont : Continuous F)
    (x : TwoOuterSample) :
    twoOuterWindowContent F x 0 = F (min (x 0) (x 1)) ∧
    twoOuterWindowContent F x 1 = 1 - F (max (x 0) (x 1)) := by
  have hLeft (t : ℝ) : Function.leftLim F t = F t :=
    leftLim_eq_of_tendsto (NeBot.ne inferInstance) (hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  constructor
  · simp [twoOuterWindowContent]
    rw [measureReal_def, StieltjesFunction.measure_Iic _ hBot, sub_zero,
      ENNReal.toReal_ofReal (cdf_unit_bounds F hBot hTop _).1]
  · have hNe : (1 : Fin 2) ≠ 0 := by decide
    simp only [twoOuterWindowContent, if_neg hNe]
    rw [measureReal_def, StieltjesFunction.measure_Ici _ hTop, hLeft,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (cdf_unit_bounds F hBot hTop _).2)]

theorem twoOuterWindowContent_continuous_inverse (F : StieltjesFunction ℝ)
    (hBot : Tendsto F atBot (𝓝 0)) (hTop : Tendsto F atTop (𝓝 1)) (hCont : Continuous F)
    (u : TwoOuterSample) (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) :
    twoOuterWindowContent F (fun i => cdfLeftQuantile F (u i)) 0 = min (u 0) (u 1) ∧
    twoOuterWindowContent F (fun i => cdfLeftQuantile F (u i)) 1 = 1 - max (u 0) (u 1) := by
  have hFAt (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) : F (cdfLeftQuantile F v) = v := by
    obtain ⟨hL, hR⟩ := cdfLeftQuantile_jump_bracket F hBot hTop hv.1 hv.2
    have hLeft : Function.leftLim F (cdfLeftQuantile F v) = F (cdfLeftQuantile F v) :=
      leftLim_eq_of_tendsto (NeBot.ne inferInstance) (hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [hLeft] at hL
    exact hL.antisymm hR
  have hMin : min (u 0) (u 1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (hu 0).1 (hu 1).1, (min_le_left _ _).trans_lt (hu 0).2⟩
  have hMax : max (u 0) (u 1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨(hu 0).1.trans_le (le_max_left _ _), max_lt (hu 0).2 (hu 1).2⟩
  obtain ⟨hMinX, hMaxX⟩ := twoOuterQuantile_sample_extrema F hBot hTop u hu
  obtain ⟨h0, h1⟩ := twoOuterWindowContent_of_continuous F hBot hTop hCont
    (fun i => cdfLeftQuantile F (u i))
  change twoOuterWindowContent F (fun i => cdfLeftQuantile F (u i)) 0 =
    F (min (cdfLeftQuantile F (u 0)) (cdfLeftQuantile F (u 1))) at h0
  change twoOuterWindowContent F (fun i => cdfLeftQuantile F (u i)) 1 =
    1 - F (max (cdfLeftQuantile F (u 0)) (cdfLeftQuantile F (u 1))) at h1
  rw [hMinX, hFAt _ hMin] at h0
  rw [hMaxX, hFAt _ hMax] at h1
  exact ⟨h0, h1⟩

/-- Exercise 23.5, sharpness. Choosing the smaller content gives equality for continuous laws. -/
theorem twoOuterWindow_content_confidence_exact (F : StieltjesFunction ℝ)
    (hBot : Tendsto F atBot (𝓝 0)) (hTop : Tendsto F atTop (𝓝 1)) (hCont : Continuous F)
    {p : ℝ} (hp : 0 ≤ p) :
    twoOuterProductLaw F {x | p ≤ twoOuterWindowContent F x (twoOuterLowerContentChoice F x)} =
      ENNReal.ofReal (max (1 - 2 * p) 0 ^ (2 : ℕ)) := by
  let T (u : TwoOuterSample) (i : Fin 2) := cdfLeftQuantile F (u i)
  let E : Set TwoOuterSample := {x | p ≤ twoOuterWindowContent F x (twoOuterLowerContentChoice F x)}
  have hMap : (twoOuterProductLaw unitUniformCDF).map T = twoOuterProductLaw F :=
    iid_cdfLeftQuantile_sampling F hBot hTop
  have hF : Measurable F := F.mono.measurable
  have hCoord (i : Fin 2) : Measurable (fun x : TwoOuterSample => x i) := measurable_pi_apply i
  have hMin : Measurable fun x : TwoOuterSample => F (min (x 0) (x 1)) := hF.comp ((hCoord 0).min (hCoord 1))
  have hMax : Measurable fun x : TwoOuterSample => 1 - F (max (x 0) (x 1)) :=
    measurable_const.sub (hF.comp ((hCoord 0).max (hCoord 1)))
  have hE : MeasurableSet E := by
    have hSet : E = (fun x : TwoOuterSample => min (F (min (x 0) (x 1))) (1 - F (max (x 0) (x 1)))) ⁻¹' Ici p := by
      ext x
      rw [show x ∈ E ↔ p ≤ twoOuterWindowContent F x (twoOuterLowerContentChoice F x) from Iff.rfl,
        twoOuterLowerContentChoice_value]
      obtain ⟨h0, h1⟩ := twoOuterWindowContent_of_continuous F hBot hTop hCont x
      rw [h0, h1]
      rfl
    rw [hSet]
    exact (hMin.min hMax) measurableSet_Ici
  have hEq : T ⁻¹' E =ᵐ[twoOuterProductLaw unitUniformCDF] twoOuterUniformBox p := by
    filter_upwards [twoOuterUniform_ae_interior] with u hu
    apply propext
    change p ≤ twoOuterWindowContent F (T u) (twoOuterLowerContentChoice F (T u)) ↔ u ∈ twoOuterUniformBox p
    obtain ⟨hLeft, hRight⟩ := twoOuterWindowContent_continuous_inverse F hBot hTop hCont u hu
    rw [twoOuterLowerContentChoice_value]
    change p ≤ min (twoOuterWindowContent F (fun i => cdfLeftQuantile F (u i)) 0)
      (twoOuterWindowContent F (fun i => cdfLeftQuantile F (u i)) 1) ↔ _
    rw [hLeft, hRight, le_min_iff, le_min_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, hUpper⟩
      have hMax : max (u 0) (u 1) ≤ 1 - p := by linarith
      intro i _
      fin_cases i
      · exact ⟨h0, (le_max_left _ _).trans hMax⟩
      · exact ⟨h1, (le_max_right _ _).trans hMax⟩
    · intro hBox
      have h0 := hBox 0 (mem_univ (0 : Fin 2))
      have h1 := hBox 1 (mem_univ (1 : Fin 2))
      exact ⟨⟨h0.1, h1.1⟩, by linarith [max_le h0.2 h1.2]⟩
  rw [← twoOuterUniformBox_probability hp]
  calc
    twoOuterProductLaw F E = ((twoOuterProductLaw unitUniformCDF).map T) E := by rw [hMap]
    _ = twoOuterProductLaw unitUniformCDF (T ⁻¹' E) :=
      Measure.map_apply_of_aemeasurable (twoOuter_inverse_aemeasurable F hBot hTop) hE
    _ = _ := measure_congr hEq

/-- Math Workspace anchor: h-0fc76df2171c61f4

Exercise 23.5. The uniform lower bound for all choices and continuous-law sharpness. -/
theorem two_outer_window_tolerance_sharpness (F : StieltjesFunction ℝ)
    (hBot : Tendsto F atBot (𝓝 0)) (hTop : Tendsto F atTop (𝓝 1))
    {p : ℝ} (hp : 0 ≤ p) :
    (∀ choose : TwoOuterSample → Fin 2, ENNReal.ofReal (max (1 - 2 * p) 0 ^ (2 : ℕ)) ≤
      twoOuterProductLaw F {x | p ≤ twoOuterWindowContent F x (choose x)}) ∧
    (Continuous F →
      twoOuterProductLaw F {x | p ≤ twoOuterWindowContent F x (twoOuterLowerContentChoice F x)} =
        ENNReal.ofReal (max (1 - 2 * p) 0 ^ (2 : ℕ))) :=
  ⟨fun choose => twoOuterWindow_content_confidence F hBot hTop choose hp,
    fun hCont => twoOuterWindow_content_confidence_exact F hBot hTop hCont hp⟩

end

end MathLibrary.UncertaintyQuantification
