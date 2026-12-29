import MathLibrary.InformationTheory.RateDistortion.ScalarGaussian.CoordinateChanges.MeasureModel
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-!
# Invariance under simultaneous invertible coordinate changes
-/

open scoped ENNReal NNReal
open Classical MeasureTheory InformationTheory ProbabilityTheory Set Filter

namespace MathLibrary.InformationTheory.RateDistortion.ScalarGaussian

noncomputable section

theorem klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  letI : IsFiniteMeasure (μ.map e) := Measure.isFiniteMeasure_map _ _
  letI : IsFiniteMeasure (ν.map e) := Measure.isFiniteMeasure_map _ _
  have hac : μ.map e ≪ ν.map e ↔ μ ≪ ν := by
    constructor
    · intro h
      have h' := e.symm.measurableEmbedding.absolutelyContinuous_map h
      simpa using h'
    · exact e.measurableEmbedding.absolutelyContinuous_map
  by_cases h : μ ≪ ν
  · rw [klDiv_eq_lintegral_klFun_of_ac (hac.mpr h), klDiv_eq_lintegral_klFun_of_ac h,
      lintegral_map_equiv _ e]
    refine lintegral_congr_ae ?_
    filter_upwards [e.measurableEmbedding.rnDeriv_map μ ν] with x hx
    rw [hx]
  · rw [klDiv_of_not_ac (fun he => h (hac.mp he)), klDiv_of_not_ac h]

theorem inputLaw_coordinate_map (μ : RealJointLaw) (e f : ℝ ≃ᵐ ℝ) :
    inputLaw (μ.map (e.prodCongr f)) = (inputLaw μ).map e := by
  rw [inputLaw, Measure.map_map measurable_fst (e.prodCongr f).measurable,
    inputLaw, Measure.map_map e.measurable measurable_fst]
  rfl

theorem outputLaw_coordinate_map (μ : RealJointLaw) (e f : ℝ ≃ᵐ ℝ) :
    outputLaw (μ.map (e.prodCongr f)) = (outputLaw μ).map f := by
  rw [outputLaw, Measure.map_map measurable_snd (e.prodCongr f).measurable,
    outputLaw, Measure.map_map f.measurable measurable_snd]
  rfl

theorem mutualInformationNats_coordinate_map (μ : RealJointLaw) [IsProbabilityMeasure μ]
    (e f : ℝ ≃ᵐ ℝ) :
    mutualInformationNats (μ.map (e.prodCongr f)) = mutualInformationNats μ := by
  rw [mutualInformationNats, productMarginals, inputLaw_coordinate_map, outputLaw_coordinate_map,
    Measure.map_prod_map _ _ e.measurable f.measurable]
  exact klDiv_map_measurableEquiv μ (productMarginals μ) (e.prodCongr f)

theorem squareDistortion_coordinate_map (μ : RealJointLaw) (e : ℝ ≃ᵐ ℝ) (k : ℝ≥0∞)
    (h : ∀ x y, ENNReal.ofReal ((e x-e y)^2) = k * ENNReal.ofReal ((x-y)^2)) :
    squareDistortion (μ.map (e.prodCongr e)) = k * squareDistortion μ := by
  rw [squareDistortion, squareDistortion, lintegral_map_equiv _ (e.prodCongr e)]
  calc
    _ = ∫⁻ w, k * ENNReal.ofReal (squareLoss w) ∂μ := lintegral_congr (fun w => h w.1 w.2)
    _ = _ := lintegral_const_mul k
      (show Measurable (fun w => ENNReal.ofReal (squareLoss w)) from
        ENNReal.measurable_ofReal.comp measurable_squareLoss)

theorem scalarRateDistortion_coordinate_map (p : Measure ℝ) (D k : ℝ≥0∞)
    (e : ℝ ≃ᵐ ℝ) (hk₀ : k ≠ 0) (hk₁ : k ≠ ⊤)
    (h : ∀ x y, ENNReal.ofReal ((e x-e y)^2) = k * ENNReal.ofReal ((x-y)^2)) :
    scalarRateDistortion (p.map e) D = scalarRateDistortion p (D/k) := by
  have hbudget (u : ℝ≥0∞) : u ≤ D/k ↔ k*u ≤ D := by
    rw [mul_comm k u]
    exact ENNReal.le_div_iff_mul_le (Or.inl hk₀) (Or.inl hk₁)
  apply le_antisymm
  · apply le_scalarRateDistortion
    intro μ hμ
    obtain ⟨hprob, hp, hD⟩ := hμ
    letI : IsProbabilityMeasure μ := hprob
    have hm : isAdmissible (p.map e) D (μ.map (e.prodCongr e)) :=
      ⟨μ.isProbabilityMeasure_map (e.prodCongr e).measurable.aemeasurable,
        by rw [inputLaw_coordinate_map, hp],
        by rw [squareDistortion_coordinate_map μ e k h]; exact (hbudget _).mp hD⟩
    exact (scalarRateDistortion_le hm).trans (mutualInformationNats_coordinate_map μ e e).le
  · apply le_scalarRateDistortion
    intro μ hμ
    obtain ⟨hprob, hp, hD⟩ := hμ
    letI : IsProbabilityMeasure μ := hprob
    let ν : RealJointLaw := μ.map (e.symm.prodCongr e.symm)
    letI : IsProbabilityMeasure ν :=
      μ.isProbabilityMeasure_map (e.symm.prodCongr e.symm).measurable.aemeasurable
    have hre : ν.map (e.prodCongr e) = μ := by
      change (μ.map ((e.prodCongr e).symm : ℝ × ℝ ≃ᵐ ℝ × ℝ)).map (e.prodCongr e) = μ
      simp
    have hn : isAdmissible p (D/k) ν := by
      refine ⟨inferInstance, ?_, (hbudget _).mpr ?_⟩
      · change inputLaw (μ.map (e.symm.prodCongr e.symm)) = p
        rw [inputLaw_coordinate_map, hp]
        simp
      · rw [← squareDistortion_coordinate_map ν e k h, hre]
        exact hD
    have hI := mutualInformationNats_coordinate_map ν e e
    rw [hre] at hI
    exact (scalarRateDistortion_le hn).trans hI.ge

theorem scalarRateDistortion_translate (p : Measure ℝ) (D : ℝ≥0∞) (m : ℝ) :
    scalarRateDistortion (p.map (fun x => x + m)) D = scalarRateDistortion p D := by
  have h := scalarRateDistortion_coordinate_map p D 1 (MeasurableEquiv.addRight m)
    one_ne_zero ENNReal.one_ne_top (by
      intro x y
      change ENNReal.ofReal (((x+m)-(y+m))^2) = 1 * ENNReal.ofReal ((x-y)^2)
      rw [one_mul]
      congr 1
      ring)
  simpa only [MeasurableEquiv.coe_addRight, div_one] using h

/-- Math Workspace anchor: #h-6ddc24871d462472

Scaling both variables by a nonzero factor rescales the admissible distortion
by the square of that factor and preserves the attainable information values. -/
theorem scalarRateDistortion_scale (p : Measure ℝ) (D : ℝ≥0∞) (c : ℝ) (hc : c ≠ 0) :
    scalarRateDistortion (p.map (fun x => c*x)) D =
      scalarRateDistortion p (D / ENNReal.ofReal (c^2)) := by
  have h := scalarRateDistortion_coordinate_map p D (ENNReal.ofReal (c^2))
    (MeasurableEquiv.mulLeft₀ c hc) (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hc)).ne'
    ENNReal.ofReal_ne_top (by
      intro x y
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      change (c*x-c*y)^2 = c^2*(x-y)^2
      ring)
  exact h

theorem scalarRateDistortion_scale_zero (p : Measure ℝ) [IsProbabilityMeasure p] (D : ℝ≥0∞) :
    scalarRateDistortion (p.map (fun x : ℝ => (0:ℝ)*x)) D = 0 := by
  simp only [zero_mul, Measure.map_const, measure_univ, one_smul]
  exact scalarRateDistortion_dirac 0 D

end

end MathLibrary.InformationTheory.RateDistortion.ScalarGaussian
