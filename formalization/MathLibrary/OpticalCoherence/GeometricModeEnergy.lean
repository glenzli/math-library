import MathLibrary.OpticalCoherence.ModeEnergyExamples
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Summable

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

abbrev CountableModeSample := ℕ → ℝ×ℝ

def countableModeMeasure (w : ℕ → ℝ) : Measure CountableModeSample :=
  Measure.infinitePi (fun j => modeGaussianPair (w j))

instance countableModeMeasureProb (w : ℕ → ℝ) : IsProbabilityMeasure (countableModeMeasure w) := by
  unfold countableModeMeasure
  infer_instance

def countableModeCoordinate (j : ℕ) (p : CountableModeSample) : ℝ :=
  modeSquaredRadius (p j)

def countableModePartial (J : ℕ) (p : CountableModeSample) : ℝ :=
  ∑ j ∈ Finset.range J, countableModeCoordinate j p

def countableModeTotal (p : CountableModeSample) : ℝ :=
  ∑' j, countableModeCoordinate j p

theorem countable_mode_coordinate_nonneg (j : ℕ) (p : CountableModeSample) :
    0 ≤ countableModeCoordinate j p := by unfold countableModeCoordinate modeSquaredRadius; positivity

theorem countable_mode_coordinate_measurable (j : ℕ) : Measurable (countableModeCoordinate j) :=
  mode_squared_radius_measurable.comp (measurable_pi_apply j)

theorem countable_mode_partial_nonneg (J : ℕ) (p : CountableModeSample) :
    0 ≤ countableModePartial J p := Finset.sum_nonneg fun j _ => countable_mode_coordinate_nonneg j p

theorem countable_mode_partial_measurable (J : ℕ) : Measurable (countableModePartial J) := by
  unfold countableModePartial
  exact Finset.measurable_sum _ fun j _ => countable_mode_coordinate_measurable j

theorem countable_mode_total_nonneg (p : CountableModeSample) :
    0 ≤ countableModeTotal p := tsum_nonneg fun j => countable_mode_coordinate_nonneg j p

theorem countable_mode_coordinate_law (w : ℕ → ℝ) (j : ℕ) :
    Measure.map (countableModeCoordinate j) (countableModeMeasure w) = modeEnergyMeasure (w j) := by
  unfold countableModeCoordinate countableModeMeasure modeEnergyMeasure
  rw [show (fun p:CountableModeSample => modeSquaredRadius (p j)) =
      modeSquaredRadius ∘ (fun p:CountableModeSample => p j) by rfl,
    ← Measure.map_map mode_squared_radius_measurable (measurable_pi_apply j),
    Measure.infinitePi_map_eval]

/-- Math Workspace anchor: h-0b2eba0d04ef21d8。实际可数产品坐标的指数边缘概率律。 -/
theorem countable_mode_coordinate_exponential (w : ℕ → ℝ) (hw : ∀ j, 0 < w j) (j : ℕ) :
    Measure.map (countableModeCoordinate j) (countableModeMeasure w) = expMeasure (1/w j) := by
  rw [countable_mode_coordinate_law,mode_energy_exponential _ (hw j)]

/-- Math Workspace anchor: h-0b2eba0d04ef21d8。实际可数独立模态。 -/
theorem countable_mode_independent (w : ℕ → ℝ) :
    iIndepFun countableModeCoordinate (countableModeMeasure w) := by
  unfold countableModeCoordinate countableModeMeasure
  exact iIndepFun_infinitePi (fun _ : ℕ => mode_squared_radius_measurable)

theorem countable_mode_coordinate_integrable (w : ℕ → ℝ) (j : ℕ) :
    Integrable (countableModeCoordinate j) (countableModeMeasure w) := by
  have h := mode_gaussian_square_integrable (w j)
  have he : Measure.map (fun p:CountableModeSample => p j) (countableModeMeasure w) =
      modeGaussianPair (w j) := Measure.infinitePi_map_eval _ _
  rw [← he] at h
  exact (integrable_map_measure mode_squared_radius_measurable.aestronglyMeasurable
    (measurable_pi_apply j).aemeasurable).mp h

theorem countable_mode_coordinate_mean (w : ℕ → ℝ) (hw : ∀ i, 0 < w i) (j : ℕ) :
    (∫ p, countableModeCoordinate j p ∂countableModeMeasure w) = w j := by
  have h : (∫ p, countableModeCoordinate j p ∂countableModeMeasure w) =
      ∫ x:ℝ, x ∂modeEnergyMeasure (w j) := by
    rw [← countable_mode_coordinate_law w j,
      integral_map (countable_mode_coordinate_measurable j).aemeasurable
        (show AEStronglyMeasurable (fun x:ℝ => x) _ from aestronglyMeasurable_id)]
  rw [h,mode_energy_exponential _ (hw j)]
  exact gaussian_mode_energy_mean_actual _ (hw j)

theorem countable_mode_coordinate_mgf (w : ℕ → ℝ) (hw : ∀ i, 0 < w i) (j : ℕ)
    (t : ℝ) (ht : t < 1/w j) :
    (∫ p, Real.exp (t*countableModeCoordinate j p) ∂countableModeMeasure w) =
      1/(1-w j*t) := by
  have h : (∫ p, Real.exp (t*countableModeCoordinate j p) ∂countableModeMeasure w) =
      ∫ x:ℝ, Real.exp (t*x) ∂modeEnergyMeasure (w j) := by
    rw [← countable_mode_coordinate_law w j,
      integral_map (countable_mode_coordinate_measurable j).aemeasurable (by fun_prop)]
  rw [h,mode_energy_exponential _ (hw j),exponential_actual_mgf _ t (div_pos zero_lt_one (hw j)) ht]
  have h₁ : 0 < 1/w j-t := sub_pos.mpr ht
  have h₂ : 0 < 1-w j*t := by
    have hh := (lt_div_iff₀ (hw j)).mp ht
    linarith
  field_simp [(hw j).ne',h₁.ne',h₂.ne']

theorem countable_mode_lintegral_sum (w : ℕ → ℝ) (hw : ∀ i, 0 < w i)
    (hws : Summable w) :
    (∫⁻ p, ∑' j, ENNReal.ofReal (countableModeCoordinate j p) ∂countableModeMeasure w) =
      ENNReal.ofReal (∑' j,w j) := by
  rw [lintegral_tsum (fun j => (countable_mode_coordinate_measurable j).aemeasurable.ennreal_ofReal),
    ENNReal.ofReal_tsum_of_nonneg (fun i => (hw i).le) hws]
  congr 1
  funext j
  rw [← ofReal_integral_eq_lintegral_ofReal (countable_mode_coordinate_integrable w j)
    (Eventually.of_forall (countable_mode_coordinate_nonneg j)),countable_mode_coordinate_mean w hw j]

/-- Math Workspace anchor: h-0b2eba0d04ef21d8。实际无限非负能量和几乎处处可和。 -/
theorem countable_mode_summable_ae (w : ℕ → ℝ) (hw : ∀ i, 0 < w i) (hws : Summable w) :
    ∀ᵐ p ∂countableModeMeasure w, Summable (fun j => countableModeCoordinate j p) := by
  have hF : AEMeasurable (fun p:CountableModeSample => ∑' j, ENNReal.ofReal (countableModeCoordinate j p))
      (countableModeMeasure w) :=
    AEMeasurable.ennreal_tsum (fun j => (countable_mode_coordinate_measurable j).aemeasurable.ennreal_ofReal)
  have hfin : (∫⁻ p, ∑' j, ENNReal.ofReal (countableModeCoordinate j p) ∂countableModeMeasure w) ≠ ∞ := by
    rw [countable_mode_lintegral_sum w hw hws]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' hF hfin] with p hp
  let f : ℕ → NNReal := fun j => ⟨countableModeCoordinate j p,countable_mode_coordinate_nonneg j p⟩
  have he : (∑' j:ℕ,(f j:ℝ≥0∞)) = ∑' j, ENNReal.ofReal (countableModeCoordinate j p) := by
    congr 1
    funext j
    exact ENNReal.ofReal_coe_nnreal.symm
  change Summable (fun j => (f j : ℝ))
  exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp (he ▸ hp.ne)

theorem countable_mode_total_ae_ennreal (w : ℕ → ℝ) (hw : ∀ i, 0 < w i) (hws : Summable w) :
    (fun p => ENNReal.ofReal (countableModeTotal p)) =ᵐ[countableModeMeasure w]
      fun p => ∑' j, ENNReal.ofReal (countableModeCoordinate j p) := by
  filter_upwards [countable_mode_summable_ae w hw hws] with p hp
  unfold countableModeTotal
  exact ENNReal.ofReal_tsum_of_nonneg (fun j => countable_mode_coordinate_nonneg j p) hp

theorem countable_mode_total_aemeasurable (w : ℕ → ℝ) (hw : ∀ i, 0 < w i) (hws : Summable w) :
    AEMeasurable countableModeTotal (countableModeMeasure w) := by
  have hm : AEMeasurable (fun p:CountableModeSample => ∑' j, ENNReal.ofReal (countableModeCoordinate j p))
      (countableModeMeasure w) :=
    AEMeasurable.ennreal_tsum (fun j => (countable_mode_coordinate_measurable j).aemeasurable.ennreal_ofReal)
  refine hm.ennreal_toReal.congr ?_
  filter_upwards [countable_mode_total_ae_ennreal w hw hws] with p hp
  rw [← hp,ENNReal.toReal_ofReal (countable_mode_total_nonneg p)]

/-- Math Workspace anchor: h-0b2eba0d04ef21d8。实际全量可积。 -/
theorem countable_mode_total_integrable (w : ℕ → ℝ) (hw : ∀ i, 0 < w i) (hws : Summable w) :
    Integrable countableModeTotal (countableModeMeasure w) := by
  refine ⟨(countable_mode_total_aemeasurable w hw hws).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall countable_mode_total_nonneg),
    lintegral_congr_ae (countable_mode_total_ae_ennreal w hw hws),countable_mode_lintegral_sum w hw hws]
  exact ENNReal.ofReal_lt_top

/-- Math Workspace anchor: h-0b2eba0d04ef21d8。实际全量均值为谱和。 -/
theorem countable_mode_total_mean (w : ℕ → ℝ) (hw : ∀ i, 0 < w i) (hws : Summable w) :
    (∫ p, countableModeTotal p ∂countableModeMeasure w) = ∑' j,w j := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall countable_mode_total_nonneg)
    (countable_mode_total_integrable w hw hws).aestronglyMeasurable,
    lintegral_congr_ae (countable_mode_total_ae_ennreal w hw hws),countable_mode_lintegral_sum w hw hws,
    ENNReal.toReal_ofReal (tsum_nonneg fun j => (hw j).le)]

theorem countable_mode_partial_integrable (w : ℕ → ℝ) (J : ℕ) :
    Integrable (countableModePartial J) (countableModeMeasure w) := by
  unfold countableModePartial
  exact integrable_finset_sum _ fun j _ => countable_mode_coordinate_integrable w j

theorem countable_mode_partial_mean (w : ℕ → ℝ) (hw : ∀ i, 0 < w i) (J : ℕ) :
    (∫ p, countableModePartial J p ∂countableModeMeasure w) = ∑ j ∈ Finset.range J,w j := by
  unfold countableModePartial
  rw [integral_finset_sum _ (fun i _ => countable_mode_coordinate_integrable w i)]
  simp_rw [countable_mode_coordinate_mean w hw]

theorem countable_mode_partial_tendsto (w : ℕ → ℝ) (hw : ∀ i, 0 < w i) (hws : Summable w) :
    ∀ᵐ p ∂countableModeMeasure w, Tendsto (fun J => countableModePartial J p) atTop (𝓝 (countableModeTotal p)) := by
  filter_upwards [countable_mode_summable_ae w hw hws] with p hp
  exact hp.hasSum.tendsto_sum_nat

theorem countable_mode_partial_le_total (w : ℕ → ℝ) (hw : ∀ i, 0 < w i)
    (hws : Summable w) (J : ℕ) :
    ∀ᵐ p ∂countableModeMeasure w, countableModePartial J p ≤ countableModeTotal p := by
  filter_upwards [countable_mode_summable_ae w hw hws] with p hp
  exact hp.sum_le_tsum _ fun i _ => countable_mode_coordinate_nonneg i p

/-- Math Workspace anchor: h-0b2eba0d04ef21d8。独立概率有限 MGF 乘积。 -/
theorem countable_mode_partial_mgf (w : ℕ → ℝ) (hw : ∀ i, 0 < w i)
    (J : ℕ) (t : ℝ) (ht : ∀ j, t < 1/w j) :
    mgf (countableModePartial J) (countableModeMeasure w) t =
      ∏ j ∈ Finset.range J, (1-w j*t)⁻¹ := by
  let S := Finset.range J
  let X := fun j (p:CountableModeSample) => Real.exp (t*countableModeCoordinate j p)
  have hI : iIndepFun X (countableModeMeasure w) := by
    unfold X countableModeCoordinate countableModeMeasure
    exact iIndepFun_infinitePi (fun j:ℕ => (Real.continuous_exp.comp
      (continuous_const.mul (by unfold modeSquaredRadius;fun_prop : Continuous modeSquaredRadius))).measurable)
  have hM : ∀ j, Measurable (X j) := fun j => Real.measurable_exp.comp
    (measurable_const.mul (countable_mode_coordinate_measurable j))
  have hprod := (hI.restrict S).integral_fun_prod_eq_prod_integral
    (fun j => (hM j).aestronglyMeasurable)
  unfold mgf countableModePartial
  simp_rw [Finset.mul_sum,Real.exp_sum]
  change (∫ p, ∏ j ∈ S, X j p ∂countableModeMeasure w) = _
  have hprod' : (∫ p, ∏ j ∈ S, X j p ∂countableModeMeasure w) =
      ∏ j ∈ S, ∫ p, X j p ∂countableModeMeasure w := by
    simp only [Finset.restrict] at hprod
    rw [← Finset.prod_coe_sort]
    convert hprod using 1
    congr 1
    funext p
    exact (Finset.prod_coe_sort S (fun j => X j p)).symm
  rw [hprod']
  unfold X
  simp_rw [countable_mode_coordinate_mgf w hw _ t (ht _),one_div]
  rfl

theorem countable_mode_partial_exp_integrable (w : ℕ → ℝ) (hw : ∀ i, 0 < w i)
    (J : ℕ) (t : ℝ) (ht : ∀ j, t < 1/w j) :
    Integrable (fun p => Real.exp (t*countableModePartial J p)) (countableModeMeasure w) := by
  apply mgf_pos_iff.mp
  rw [countable_mode_partial_mgf w hw J t ht]
  apply Finset.prod_pos
  intro j _
  apply inv_pos.mpr
  have h := (lt_div_iff₀ (hw j)).mp (ht j)
  linarith

theorem countable_mode_total_laplace_integrable (w : ℕ → ℝ) (hw : ∀ i, 0 < w i)
    (hws : Summable w) (s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun p => Real.exp (-s*countableModeTotal p)) (countableModeMeasure w) := by
  refine (integrable_const (1:ℝ)).mono'
    (Real.continuous_exp.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.mul (countable_mode_total_aemeasurable w hw hws).aestronglyMeasurable)) ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (countable_mode_total_nonneg p)

/-- Math Workspace anchor: h-0b2eba0d04ef21d8。真实 Laplace 控制收敛。 -/
theorem countable_mode_laplace_tendsto (w : ℕ → ℝ) (hw : ∀ i, 0 < w i)
    (hws : Summable w) (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun J => mgf (countableModePartial J) (countableModeMeasure w) (-s)) atTop
      (𝓝 (mgf countableModeTotal (countableModeMeasure w) (-s))) := by
  unfold mgf
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro J
    exact (Real.measurable_exp.comp (measurable_const.mul (countable_mode_partial_measurable J))).aestronglyMeasurable
  · exact integrable_const _
  · intro J
    filter_upwards with p
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (countable_mode_partial_nonneg J p)
  · filter_upwards [countable_mode_partial_tendsto w hw hws] with p hp
    exact (Real.continuous_exp.tendsto _).comp (hp.const_mul (-s))

/-- Math Workspace anchor: h-0b2eba0d04ef21d8。同耦合实际截断差与谱尾界。 -/
theorem countable_mode_laplace_tail_bounds (w : ℕ → ℝ) (hw : ∀ i, 0 < w i)
    (hws : Summable w) (s : ℝ) (hs : 0 ≤ s) (J : ℕ) :
    let μ := countableModeMeasure w
    0 ≤ mgf (countableModePartial J) μ (-s)-mgf countableModeTotal μ (-s) ∧
    mgf (countableModePartial J) μ (-s)-mgf countableModeTotal μ (-s) ≤
      s*(∑' j,w (j+J)) := by
  dsimp only
  let μ := countableModeMeasure w
  have hQ := countable_mode_total_integrable w hw hws
  have hP := countable_mode_partial_integrable w J
  have hQi := countable_mode_total_laplace_integrable w hw hws s hs
  have hPi := countable_mode_partial_exp_integrable w hw J (-s) (fun j => by linarith [div_pos zero_lt_one (hw j)])
  have hle := countable_mode_partial_le_total w hw hws J
  unfold mgf
  constructor
  · apply sub_nonneg.mpr
    exact integral_mono_ae hQi hPi (hle.mono fun _ h => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hs)))
  · have hI : Integrable (fun p => s*(countableModeTotal p-countableModePartial J p)) μ :=
      (hQ.sub hP).const_mul s
    have hpt : ∀ᵐ p ∂μ, Real.exp (-s*countableModePartial J p) - Real.exp (-s*countableModeTotal p) ≤
        s*(countableModeTotal p-countableModePartial J p) := by
      filter_upwards [hle] with p hp
      let a := countableModePartial J p
      let d := countableModeTotal p - a
      have hd : 0 ≤ d := sub_nonneg.mpr hp
      have ha : 0 ≤ a := countable_mode_partial_nonneg J p
      have h1 : 0 ≤ 1-Real.exp (-s*d) := by
        apply sub_nonneg.mpr
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hd
      have h2 : Real.exp (-s*a) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) ha
      have h3 : 1-Real.exp (-s*d) ≤ s*d := by linarith [Real.add_one_le_exp (-s*d)]
      calc
        _ = Real.exp (-s*a)*(1-Real.exp (-s*d)) := by
          have h' : -s*countableModeTotal p = -s*a+(-s*d) := by unfold d a;ring
          rw [h',Real.exp_add]
          ring
        _ ≤ 1*(1-Real.exp (-s*d)) := mul_le_mul_of_nonneg_right h2 h1
        _ ≤ _ := by rw [one_mul];exact h3
    have h := integral_mono_ae (hPi.sub hQi) hI hpt
    change (∫ p, Real.exp (-s*countableModePartial J p) - Real.exp (-s*countableModeTotal p) ∂μ) ≤ _ at h
    rw [integral_sub hPi hQi,integral_const_mul,integral_sub hQ hP,
      countable_mode_total_mean w hw hws,countable_mode_partial_mean w hw J] at h
    have htail := hws.sum_add_tsum_nat_add J
    rw [show (∑' j,w j)-(∑ j ∈ Finset.range J,w j) = ∑' j,w (j+J) by linarith] at h
    exact h

def geometricModeWeight (L b : ℝ) (j : ℕ) := L*b^j

theorem geometric_mode_positive (L b : ℝ) (hL : 0 < L) (hb : 0 < b) (j : ℕ) :
    0 < geometricModeWeight L b j := by unfold geometricModeWeight;positivity

theorem geometric_mode_summable (L b : ℝ) (hb : 0 < b) (hb1 : b < 1) :
    Summable (geometricModeWeight L b) := (summable_geometric_of_lt_one hb.le hb1).mul_left L

/-- Math Workspace anchor: h-0b2eba0d04ef21d8。所有正阶的几何谱幂和。 -/
theorem geometric_mode_power_sum (L b : ℝ) (_hL : 0 < L) (hb : 0 < b) (hb1 : b < 1)
    (m : ℕ) (hm : 0 < m) :
    (∑' j, (geometricModeWeight L b j)^m) = L^m/(1-b^m) := by
  have hbm : b^m < 1 := pow_lt_one₀ hb.le hb1 (by omega)
  have hh (j : ℕ) : (geometricModeWeight L b j)^m = L^m*(b^m)^j := by
    unfold geometricModeWeight
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm j m]
  simp_rw [hh]
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by positivity) hbm,div_eq_mul_inv]

theorem geometric_mode_tail (L b : ℝ) (hb : 0 < b) (hb1 : b < 1) (J : ℕ) :
    (∑' j, geometricModeWeight L b (j+J)) = L*b^J/(1-b) := by
  have hh (j : ℕ) : geometricModeWeight L b (j+J) = (L*b^J)*b^j := by
    unfold geometricModeWeight
    rw [pow_add]
    ring
  simp_rw [hh]
  rw [tsum_mul_left,tsum_geometric_of_lt_one hb.le hb1,div_eq_mul_inv]

/-- Math Workspace anchor: h-0b2eba0d04ef21d8。几何谱有效模数。 -/
theorem geometric_mode_effective_number (L b : ℝ) (hL : 0 < L) (hb : 0 < b) (hb1 : b < 1) :
    (∑' j,geometricModeWeight L b j)^2/(∑' j,(geometricModeWeight L b j)^2) =
      (1+b)/(1-b) := by
  have h1 := geometric_mode_power_sum L b hL hb hb1 1 (by omega)
  simp only [pow_one] at h1
  rw [h1,geometric_mode_power_sum L b hL hb hb1 2 (by omega)]
  have hb2 : 0 < 1-b^2 := by
    have h := pow_lt_one₀ hb.le hb1 (by decide : 2 ≠ 0)
    linarith
  have hb0 : 0 < 1-b := sub_pos.mpr hb1
  field_simp [hL.ne',hb2.ne',hb0.ne']
  ring

/-- Math Workspace anchor: h-0b2eba0d04ef21d8。几何谱真实有限 Laplace 变换及误差界。 -/
theorem geometric_mode_laplace_and_tail (L b : ℝ) (hL : 0 < L) (hb : 0 < b) (hb1 : b < 1)
    (s : ℝ) (hs : 0 ≤ s) (J : ℕ) :
    let μ := countableModeMeasure (geometricModeWeight L b)
    mgf (countableModePartial J) μ (-s) =
      ∏ j ∈ Finset.range J, (1+s*L*b^j)⁻¹ ∧
    0 ≤ mgf (countableModePartial J) μ (-s)-mgf countableModeTotal μ (-s) ∧
    mgf (countableModePartial J) μ (-s)-mgf countableModeTotal μ (-s) ≤ s*L*b^J/(1-b) := by
  have hw := geometric_mode_positive L b hL hb
  have hws := geometric_mode_summable L b hb hb1
  obtain ⟨h1,h2⟩ := countable_mode_laplace_tail_bounds _ hw hws s hs J
  dsimp only at h1 h2 ⊢
  refine ⟨?_,h1,?_⟩
  · rw [countable_mode_partial_mgf _ hw J (-s) (fun j => by linarith [div_pos zero_lt_one (hw j)])]
    unfold geometricModeWeight
    congr 1
    funext j
    ring_nf
  · rw [geometric_mode_tail L b hb hb1 J] at h2
    convert h2 using 1
    ring

end MathLibrary.OpticalCoherence
