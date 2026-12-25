import MathLibrary.Probability.ConditionalExpectation.TriangularObservation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set
open scoped MeasureTheory ENNReal

namespace MathLibrary.Probability

noncomputable section

private theorem triangle_lower_observation_moment {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (n : ℕ) :
    (∫ z in Prod.snd ⁻¹' Iic a, z.2 ^ n ∂triangleLaw) = 2 * a ^ (n + 2) / (n + 2) := by
  rw [← setIntegral_map (f := fun y : ℝ => y ^ n) (s := Iic a) measurableSet_Iic
    (measurable_id.pow_const n).aestronglyMeasurable measurable_snd.aemeasurable, triangle_map_snd,
    triangleMarginalDensity, withDensity_indicator measurableSet_Ioo,
    restrict_withDensity measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have he : Iic a ∩ Ioo (0 : ℝ) 1 = Ioc 0 a := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_lt ha'⟩⟩
  rw [he, integral_withDensity_eq_integral_toReal_smul
    (f := fun y : ℝ => ENNReal.ofReal (2*y)) (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ y in Ioc (0 : ℝ) a, 2 * y ^ (n + 1) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro y hy
      change (ENNReal.ofReal (2 * y)).toReal • y ^ n = 2 * y ^ (n + 1)
      rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hy.1.le), smul_eq_mul, pow_succ']
      ring
    _ = _ := by
      rw [← intervalIntegral.integral_of_le ha, intervalIntegral.integral_const_mul, integral_pow]
      norm_num [pow_succ, add_assoc, div_eq_mul_inv]
      ring

/-- A Boolean label records whether the upper observation exceeds one half. -/
def triangleCoarseLabel (z : ℝ × ℝ) : Bool := if z.2 ≤ 1 / 2 then false else true

/-- The information retained by the Boolean label. -/
abbrev triangleCoarseInfo := MeasurableSpace.comap triangleCoarseLabel inferInstance

/-- Conditional prediction from the two positive-mass coarse labels. -/
def triangleCoarsePrediction (z : ℝ × ℝ) : ℝ := if z.2 ≤ 1 / 2 then 1 / 6 else 7 / 18

private abbrev lowLabel : Set (ℝ × ℝ) := Prod.snd ⁻¹' Iic (1 / 2)

private theorem triangle_low_measurable : MeasurableSet[triangleInfo] lowLabel :=
  ⟨Iic (1 / 2), measurableSet_Iic, rfl⟩

private theorem triangle_coarse_le : triangleCoarseInfo ≤ triangleInfo :=
  (show Measurable[triangleInfo] triangleCoarseLabel from
    measurable_const.ite triangle_low_measurable measurable_const).comap_le

private theorem coarsePrediction_measurable : Measurable[triangleCoarseInfo] triangleCoarsePrediction := by
  have he : triangleCoarsePrediction = (fun b : Bool => cond b (7 / 18 : ℝ) (1 / 6)) ∘ triangleCoarseLabel := by
    funext z
    simp [triangleCoarsePrediction, triangleCoarseLabel]
  rw [he]
  exact Measurable.of_discrete.comp (Measurable.of_comap_le le_rfl)

private theorem triangle_half_L2 : MemLp (fun z : ℝ × ℝ => z.2 / 2) 2 triangleLaw := by
  refine MemLp.of_bound ((measurable_snd.div_const 2).aestronglyMeasurable) 1 ?_
  filter_upwards [ae_triangle_snd] with z hz
  rw [Real.norm_of_nonneg (div_nonneg hz.1.le (by norm_num))]
  linarith [hz.2]

private theorem triangle_half_integrable : Integrable (fun z : ℝ × ℝ => z.2 / 2) triangleLaw :=
  triangle_half_L2.integrable (by norm_num)

private theorem coarsePrediction_L2 : MemLp triangleCoarsePrediction 2 triangleLaw := by
  have hm : triangleCoarseInfo ≤ (inferInstance : MeasurableSpace (ℝ × ℝ)) :=
    triangle_coarse_le.trans measurable_snd.comap_le
  refine MemLp.of_bound (coarsePrediction_measurable.mono hm le_rfl).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun z => by
    by_cases h : z.2 ≤ 1 / 2 <;> norm_num [triangleCoarsePrediction, h, Real.norm_eq_abs]

private theorem coarsePrediction_integrable : Integrable triangleCoarsePrediction triangleLaw :=
  coarsePrediction_L2.integrable (by norm_num)

/-- The two label masses and the contributions of the fine conditional mean to each label. -/
theorem triangle_coarse_label_stats : triangleLaw.real lowLabel = 1 / 4 ∧
    triangleLaw.real lowLabelᶜ = 3 / 4 ∧
    (∫ z in lowLabel, z.2 / 2 ∂triangleLaw) = 1 / 24 ∧
    (∫ z in lowLabelᶜ, z.2 / 2 ∂triangleLaw) = 7 / 24 := by
  have hLow : MeasurableSet lowLabel := measurable_snd measurableSet_Iic
  have hmass := triangle_lower_observation_moment (a := 1 / 2) (by norm_num) (by norm_num) 0
  norm_num [setIntegral_const, smul_eq_mul] at hmass
  have hLeft := triangle_lower_observation_moment (a := 1 / 2) (by norm_num) (by norm_num) 1
  norm_num at hLeft
  have hLeft' : (∫ z in lowLabel, z.2 / 2 ∂triangleLaw) = 1 / 24 := by rw [integral_div, hLeft]; norm_num
  have hAll : (∫ z, z.2 / 2 ∂triangleLaw) = 1 / 3 := by
    have h := triangle_marginal_moment 1
    norm_num at h
    rw [integral_div, h]
    norm_num
  have hR := integral_add_compl hLow triangle_half_integrable
  rw [hLeft', hAll] at hR
  refine ⟨hmass, ?_, hLeft', by linarith⟩
  rw [measureReal_compl hLow, probReal_univ, hmass]
  norm_num

private theorem coarsePrediction_integrals :
    (∫ z in lowLabel, triangleCoarsePrediction z ∂triangleLaw) = 1 / 24 ∧
      (∫ z in lowLabelᶜ, triangleCoarsePrediction z ∂triangleLaw) = 7 / 24 := by
  have hLow : MeasurableSet lowLabel := measurable_snd measurableSet_Iic
  have hl (z : ℝ × ℝ) (hz : z ∈ lowLabel) : triangleCoarsePrediction z = 1 / 6 :=
    if_pos hz
  have hh (z : ℝ × ℝ) (hz : z ∈ lowLabelᶜ) : triangleCoarsePrediction z = 7 / 18 :=
    if_neg hz
  constructor
  · rw [setIntegral_congr_fun hLow hl, setIntegral_const, smul_eq_mul, triangle_coarse_label_stats.1]
    norm_num
  · rw [setIntegral_congr_fun hLow.compl hh, setIntegral_const, smul_eq_mul, triangle_coarse_label_stats.2.1]
    norm_num

private theorem coarsePrediction_ae_eq_condExp_half : triangleCoarsePrediction =ᵐ[triangleLaw]
    triangleLaw[(fun z : ℝ × ℝ => z.2 / 2) | triangleCoarseInfo] := by
  have hm : triangleCoarseInfo ≤ (inferInstance : MeasurableSpace (ℝ × ℝ)) :=
    triangle_coarse_le.trans measurable_snd.comap_le
  refine ae_eq_condExp_of_forall_setIntegral_eq hm triangle_half_integrable
      (fun _ _ _ => coarsePrediction_integrable.integrableOn) ?_ coarsePrediction_measurable.aestronglyMeasurable
  rintro _ ⟨B, _, rfl⟩ _
  have hLow : MeasurableSet lowLabel := measurable_snd measurableSet_Iic
  have hgroups (z : ℝ × ℝ) : z ∈ triangleCoarseLabel ⁻¹' B ↔
      (z ∈ lowLabel ∧ false ∈ B) ∨ (z ∉ lowLabel ∧ true ∈ B) := by
    change (if z.2 ≤ 1 / 2 then false else true) ∈ B ↔ _
    by_cases hz : z ∈ lowLabel
    · rw [if_pos (show z.2 ≤ 1 / 2 from hz)]
      simp only [hz, true_and, not_true_eq_false, false_and, or_false]
    · rw [if_neg (show ¬ z.2 ≤ 1 / 2 from hz)]
      simp only [hz, false_and, not_false_eq_true, true_and, false_or]
  by_cases hF : false ∈ B <;> by_cases hT : true ∈ B
  · have he : triangleCoarseLabel ⁻¹' B = univ := by
      ext z
      simp only [hgroups, hF, hT, and_true, mem_univ, iff_true]
      exact em _
    rw [he, setIntegral_univ, setIntegral_univ, ← integral_add_compl hLow coarsePrediction_integrable,
      ← integral_add_compl hLow triangle_half_integrable, coarsePrediction_integrals.1,
      coarsePrediction_integrals.2, triangle_coarse_label_stats.2.2.1, triangle_coarse_label_stats.2.2.2]
  · have he : triangleCoarseLabel ⁻¹' B = lowLabel := by
      ext z
      simp [hgroups, hF, hT]
    rw [he, coarsePrediction_integrals.1, triangle_coarse_label_stats.2.2.1]
  · have he : triangleCoarseLabel ⁻¹' B = lowLabelᶜ := by
      ext z
      simp [hgroups, hF, hT]
    rw [he, coarsePrediction_integrals.2, triangle_coarse_label_stats.2.2.2]
  · have he : triangleCoarseLabel ⁻¹' B = ∅ := by
      ext z
      simp [hgroups, hF, hT]
    rw [he, setIntegral_empty, setIntegral_empty]

/-- The coarser prediction is the conditional expectation of the original readout. -/
theorem triangle_coarse_prediction_ae : triangleCoarsePrediction =ᵐ[triangleLaw]
    triangleLaw[Prod.fst | triangleCoarseInfo] :=
  coarsePrediction_ae_eq_condExp_half.trans
    ((condExp_congr_ae triangle_mean_variance.1.symm).trans
      (condExp_condExp_of_le triangle_coarse_le measurable_snd.comap_le))

private theorem coarsePrediction_second_moment :
    (∫ z, triangleCoarsePrediction z ^ 2 ∂triangleLaw) = 13 / 108 := by
  have hLow : MeasurableSet lowLabel := measurable_snd measurableSet_Iic
  have hl (z : ℝ × ℝ) (hz : z ∈ lowLabel) : triangleCoarsePrediction z ^ 2 = (1 / 6 : ℝ) ^ 2 := by
    rw [triangleCoarsePrediction, if_pos (show z.2 ≤ 1 / 2 from hz)]
  have hh (z : ℝ × ℝ) (hz : z ∈ lowLabelᶜ) : triangleCoarsePrediction z ^ 2 = (7 / 18 : ℝ) ^ 2 := by
    rw [triangleCoarsePrediction, if_neg (show ¬ z.2 ≤ 1 / 2 from hz)]
  rw [← integral_add_compl hLow coarsePrediction_L2.integrable_sq, setIntegral_congr_fun hLow hl,
    setIntegral_congr_fun hLow.compl hh, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    triangle_coarse_label_stats.1, triangle_coarse_label_stats.2.1]
  norm_num

private theorem triangle_coarse_displacement :
    (∫ z, (z.2 / 2 - triangleCoarsePrediction z) ^ 2 ∂triangleLaw) = 1 / 216 := by
  have hM2 : (∫ z, (z.2 / 2) ^ 2 ∂triangleLaw) = 1 / 8 := by
    have he (z : ℝ × ℝ) : (z.2 / 2) ^ 2 = z.2 ^ 2 / 4 := by ring
    simp_rw [he]
    rw [integral_div, triangle_marginal_moment 2]
    norm_num
  have hm : triangleCoarseInfo ≤ (inferInstance : MeasurableSpace (ℝ × ℝ)) :=
    triangle_coarse_le.trans measurable_snd.comap_le
  have h := (conditional_mean_squared_loss (μ := triangleLaw) hm triangle_half_L2
    (memLp_const (0 : ℝ)) stronglyMeasurable_const.aestronglyMeasurable).1
  have hD : (∫ z, (z.2 / 2 - (triangleLaw[(fun z : ℝ × ℝ => z.2 / 2) | triangleCoarseInfo]) z) ^ 2
      ∂triangleLaw) = (∫ z, (z.2 / 2 - triangleCoarsePrediction z) ^ 2 ∂triangleLaw) := by
    apply integral_congr_ae
    filter_upwards [coarsePrediction_ae_eq_condExp_half] with z hz
    rw [hz]
  have hV : (∫ z, ((triangleLaw[(fun z : ℝ × ℝ => z.2 / 2) | triangleCoarseInfo]) z - 0) ^ 2
      ∂triangleLaw) = 13 / 108 := by
    rw [← coarsePrediction_second_moment]
    apply integral_congr_ae
    filter_upwards [coarsePrediction_ae_eq_condExp_half] with z hz
    rw [sub_zero, hz]
  rw [hD, hV] at h
  simp only [sub_zero, hM2] at h
  linarith

/-- Using only the label increases the optimal squared prediction risk by `1/216`. -/
theorem triangle_coarse_risk_increase :
    (∫ z, (z.1 - triangleCoarsePrediction z) ^ 2 ∂triangleLaw) -
      (∫ z, (z.1 - z.2 / 2) ^ 2 ∂triangleLaw) = 1 / 216 := by
  have hf : AEStronglyMeasurable[triangleInfo] triangleCoarsePrediction triangleLaw :=
    (coarsePrediction_measurable.mono triangle_coarse_le le_rfl).aestronglyMeasurable
  have h := (conditional_mean_squared_loss (m := triangleInfo) measurable_snd.comap_le
    triangle_fst_L2 coarsePrediction_L2 hf).1
  have hExact : (∫ z, (z.1 - (triangleLaw[Prod.fst | triangleInfo]) z) ^ 2 ∂triangleLaw) =
      (∫ z, (z.1 - z.2 / 2) ^ 2 ∂triangleLaw) := by
    apply integral_congr_ae
    filter_upwards [triangle_mean_variance.1] with z hz
    rw [hz]
  have hShift : (∫ z, ((triangleLaw[Prod.fst | triangleInfo]) z - triangleCoarsePrediction z) ^ 2
      ∂triangleLaw) = 1 / 216 := by
    rw [← triangle_coarse_displacement]
    apply integral_congr_ae
    filter_upwards [triangle_mean_variance.1] with z hz
    rw [hz]
  rw [hExact, hShift] at h
  linarith

/-- The label prediction minimizes squared loss over square-integrable label predictors. -/
theorem triangle_coarse_optimal {V : ℝ × ℝ → ℝ} (hV : MemLp V 2 triangleLaw)
    (hLabel : AEStronglyMeasurable[triangleCoarseInfo] V triangleLaw) :
    (∫ z, (z.1 - triangleCoarsePrediction z) ^ 2 ∂triangleLaw) ≤
      ∫ z, (z.1 - V z) ^ 2 ∂triangleLaw := by
  have h := (conditional_mean_squared_loss (m := triangleCoarseInfo)
    (triangle_coarse_le.trans measurable_snd.comap_le) triangle_fst_L2 hV hLabel).2.1
  have he : (∫ z, (z.1 - (triangleLaw[Prod.fst | triangleCoarseInfo]) z) ^ 2 ∂triangleLaw) =
      (∫ z, (z.1 - triangleCoarsePrediction z) ^ 2 ∂triangleLaw) := by
    apply integral_congr_ae
    filter_upwards [triangle_coarse_prediction_ae] with z hz
    rw [hz]
  rwa [he] at h

end

end MathLibrary.Probability
