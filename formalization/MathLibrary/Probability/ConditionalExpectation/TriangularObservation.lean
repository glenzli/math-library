import MathLibrary.Probability.ConditionalExpectation.ObservedDensity
import MathLibrary.Probability.ConditionalExpectation.Risk
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set ProbabilityTheory
open scoped MeasureTheory ENNReal

namespace MathLibrary.Probability

noncomputable section

private def triangleRegion : Set (ℝ × ℝ) := {z | z.1 ∈ Ioo 0 z.2 ∧ z.2 ∈ Ioo 0 1}

private theorem measurableSet_triangleRegion : MeasurableSet triangleRegion := by
  exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd) |>.inter (measurable_snd measurableSet_Ioo)

/-- The joint density for the uniform open-triangle observation model. -/
def triangleDensity : ℝ × ℝ → ℝ≥0∞ := triangleRegion.indicator (fun _ => 2)

theorem triangleDensity_measurable : Measurable triangleDensity :=
  measurable_const.indicator measurableSet_triangleRegion

/-- The probability law on coordinates `(x,y)` for `0 < x < y < 1`. -/
def triangleLaw : Measure (ℝ × ℝ) := ((volume : Measure ℝ).prod volume).withDensity triangleDensity

/-- The marginal density of the upper observation. -/
def triangleMarginalDensity : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) 1).indicator
  (fun y => ENNReal.ofReal (2 * y))

private theorem triangle_section (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
    (fun x => triangleDensity (x,y)) = (Ioo (0 : ℝ) y).indicator (fun _ => 2) := by
  classical
  funext x
  simp [triangleDensity, triangleRegion, indicator, hy.1, hy.2]

private theorem triangle_marginal_density : observation_marginal triangleDensity = triangleMarginalDensity := by
  classical
  funext y
  by_cases hy : y ∈ Ioo (0 : ℝ) 1
  · rw [observation_marginal, triangle_section y hy, lintegral_indicator_const measurableSet_Ioo,
      triangleMarginalDensity, indicator_of_mem hy, Real.volume_Ioo, sub_zero,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
  · have hz : (fun x => triangleDensity (x,y)) = fun _ => 0 := by
      funext x
      have hxy : (x,y) ∉ triangleRegion := fun h => hy h.2
      exact indicator_of_notMem hxy _
    rw [observation_marginal, hz, lintegral_zero, triangleMarginalDensity, indicator_of_notMem hy]

/-- The observation `Y` has marginal Lebesgue density `2*y` on `(0,1)`. -/
theorem triangle_map_snd : triangleLaw.map Prod.snd = volume.withDensity triangleMarginalDensity := by
  rw [triangleLaw, map_snd_withDensity_eq_observation_marginal triangleDensity_measurable,
    triangle_marginal_density]

/-- Integrate a measurable function of the upper observation against its marginal density. -/
theorem triangle_integral_snd (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ z, g z.2 ∂triangleLaw) = ∫ y in Ioo (0 : ℝ) 1, 2 * y * g y := by
  rw [← integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable,
    triangle_map_snd, triangleMarginalDensity, withDensity_indicator measurableSet_Ioo]
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun y : ℝ => ENNReal.ofReal (2 * y))
    (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with y hy
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hy.1.le), smul_eq_mul]

private theorem integral_pow_Ioo (a b : ℝ) (hab : a ≤ b) (n : ℕ) :
    (∫ y in Ioo a b, y ^ n) = (b ^ (n + 1) - a ^ (n + 1)) / (n + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab, integral_pow]

instance triangleLaw_isProbabilityMeasure : IsProbabilityMeasure triangleLaw := by
  have hint := triangle_integral_snd (fun _ => 1) measurable_const
  rw [integral_const, smul_eq_mul, mul_one] at hint
  have he : (∫ y in Ioo (0 : ℝ) 1, 2 * y * 1) = 1 := by
    simp only [mul_one]
    rw [integral_const_mul]
    have hp := integral_pow_Ioo 0 1 (by norm_num) 1
    norm_num at hp
    rw [hp]
    norm_num
  rw [he] at hint
  have hfinite : triangleLaw univ ≠ ∞ := by
    intro ht
    simp [measureReal_def, ht] at hint
  exact ⟨by rw [← ENNReal.ofReal_toReal hfinite, ← measureReal_def, hint, ENNReal.ofReal_one]⟩

/-- An explicit version of the conditional kernel of the first coordinate given the second. -/
def triangleConditional := observed_density_kernel triangleDensity triangleDensity_measurable

/-- On every observation in `(0,1)`, the explicit conditional law is uniform on `(0,y)`. -/
theorem triangle_conditional_uniform {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    triangleConditional y = (ENNReal.ofReal y)⁻¹ • volume.restrict (Ioo 0 y) := by
  classical
  have hMarg : observation_marginal triangleDensity y = ENNReal.ofReal (2 * y) := by
    rw [triangle_marginal_density, triangleMarginalDensity, indicator_of_mem hy]
  have hpos : 0 < (2 : ℝ) * y := mul_pos (by norm_num) hy.1
  rw [triangleConditional, observed_density_kernel_of_valid triangleDensity_measurable y
    (by rw [hMarg]; exact (ENNReal.ofReal_pos.mpr hpos).ne')
    (by rw [hMarg]; exact ENNReal.ofReal_ne_top), hMarg]
  have hd : (fun x => triangleDensity (x,y) / ENNReal.ofReal (2 * y)) =
      (Ioo (0 : ℝ) y).indicator (fun _ => (ENNReal.ofReal y)⁻¹) := by
    funext x
    rw [congrFun (triangle_section y hy) x]
    by_cases hx : x ∈ Ioo (0 : ℝ) y
    · rw [indicator_of_mem hx, indicator_of_mem hx, ← ENNReal.ofReal_ofNat,
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ← one_div]
      simpa only [mul_one] using ENNReal.mul_div_mul_left 1 (ENNReal.ofReal y)
        (by norm_num : ENNReal.ofReal 2 ≠ 0) ENNReal.ofReal_ne_top
    · simp only [indicator_of_notMem hx, ENNReal.zero_div]
  rw [hd, withDensity_indicator measurableSet_Ioo, withDensity_const]

private theorem triangle_conditional_moment {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    (∫ x, x ^ n ∂triangleConditional y) = y ^ n / (n + 1) := by
  rw [triangle_conditional_uniform hy, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hy.1.le, smul_eq_mul, integral_pow_Ioo 0 y hy.1.le n]
  simp only [pow_succ _ n, mul_zero, sub_zero]
  field_simp [hy.1.ne']

private theorem ae_triangle_support : ∀ᵐ z ∂triangleLaw, z ∈ triangleRegion := by
  refine ae_iff.mpr ?_
  have hc : {z | z ∉ triangleRegion} = triangleRegionᶜ := rfl
  rw [hc, triangleLaw, triangleDensity, withDensity_indicator measurableSet_triangleRegion,
    withDensity_const, Measure.smul_apply, Measure.restrict_apply measurableSet_triangleRegion.compl,
    compl_inter_self, measure_empty, smul_zero]

/-- The upper observation belongs to `(0,1)` almost surely. -/
theorem ae_triangle_snd : ∀ᵐ z ∂triangleLaw, z.2 ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [ae_triangle_support] with z hz
  exact hz.2

/-- All nonnegative integer moments of the upper observation from its marginal density. -/
theorem triangle_marginal_moment (n : ℕ) :
    (∫ z, z.2 ^ n ∂triangleLaw) = 2 / (n + 2) := by
  rw [triangle_integral_snd (fun y => y ^ n) (measurable_id.pow_const n)]
  have he (y : ℝ) : (2 : ℝ) * y * y ^ n = 2 * y ^ (n + 1) := by rw [pow_succ']; ring
  simp_rw [he]
  rw [integral_const_mul, integral_pow_Ioo 0 1 (by norm_num)]
  norm_num [pow_succ, div_eq_mul_inv, add_assoc]

private theorem triangle_fst_memLp (n : ℕ) (p : ℝ≥0∞) :
    MemLp (fun z : ℝ × ℝ => z.1 ^ n) p triangleLaw := by
  refine MemLp.of_bound (measurable_fst.pow_const n).aestronglyMeasurable 1 ?_
  filter_upwards [ae_triangle_support] with z hz
  rw [Real.norm_of_nonneg (pow_nonneg hz.1.1.le _)]
  exact pow_le_one₀ hz.1.1.le (hz.1.2.trans hz.2.2).le

/-- The information carried by the exact upper observation. -/
abbrev triangleInfo := (borel ℝ).comap (Prod.snd : ℝ × ℝ → ℝ)

/-- The conditional coordinate moments in the original model. -/
theorem triangle_conditional_moment_ae (n : ℕ) :
    triangleLaw[(fun z : ℝ × ℝ => z.1 ^ n) | triangleInfo] =ᵐ[triangleLaw]
      fun z => z.2 ^ n / (n + 1) := by
  have hLaw : triangleLaw.map (fun z : ℝ × ℝ => (z.1,z.2)) = triangleLaw := Measure.map_id
  have h := (condExp_ae_eq_integral_observed_density_kernel (μ := triangleLaw)
    triangleDensity_measurable measurable_fst measurable_snd hLaw (measurable_id.pow_const n)
    (memLp_one_iff_integrable.mp (triangle_fst_memLp n 1))).2
  refine h.trans ?_
  filter_upwards [ae_triangle_snd] with z hz
  exact triangle_conditional_moment hz n

/-- The readout is square-integrable under the triangular law. -/
theorem triangle_fst_L2 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 triangleLaw := by
  simpa only [pow_one] using triangle_fst_memLp 1 2

/-- Under the full upper observation the conditional mean and variance are `y/2` and `y^2/12`. -/
theorem triangle_mean_variance :
    (triangleLaw[Prod.fst | triangleInfo] =ᵐ[triangleLaw] fun z => z.2 / 2) ∧
      (Var[Prod.fst; triangleLaw | triangleInfo] =ᵐ[triangleLaw] fun z => z.2 ^ 2 / 12) := by
  have hm : triangleLaw[Prod.fst | triangleInfo] =ᵐ[triangleLaw] fun z => z.2 / 2 := by
    simpa only [pow_one, Nat.cast_one, one_add_one_eq_two] using triangle_conditional_moment_ae 1
  have hv : Var[Prod.fst; triangleLaw | triangleInfo] =ᵐ[triangleLaw]
      triangleLaw[(fun z : ℝ × ℝ => z.1 ^ 2) | triangleInfo] - triangleLaw[Prod.fst | triangleInfo] ^ 2 :=
    condVar_ae_eq_condExp_sq_sub_sq_condExp measurable_snd.comap_le triangle_fst_L2
  have h₂ := triangle_conditional_moment_ae 2
  refine ⟨hm, ?_⟩
  filter_upwards [hv, hm, h₂] with z hz hz₁ hz₂
  rw [hz]
  change (triangleLaw[(fun z : ℝ × ℝ => z.1 ^ 2) | triangleInfo]) z -
    (triangleLaw[Prod.fst | triangleInfo]) z ^ 2 = z.2 ^ 2 / 12
  rw [hz₁, hz₂]
  norm_num
  ring

/-- The unconditional best constant, conditional risk, constant risk, and their difference. -/
theorem triangle_prediction_risks :
    let mean := ∫ z, z.1 ∂triangleLaw
    let observedRisk := ∫ z, (z.1 - z.2 / 2) ^ 2 ∂triangleLaw
    let constantRisk := ∫ z, (z.1 - mean) ^ 2 ∂triangleLaw
    mean = 1 / 3 ∧ observedRisk = 1 / 24 ∧ constantRisk = 1 / 18 ∧ constantRisk - observedRisk = 1 / 72 := by
  dsimp only
  have hY : (∫ z, z.2 ∂triangleLaw) = 2 / 3 := by
    simpa only [pow_one, Nat.cast_one, show (1 : ℝ) + 2 = 3 by norm_num] using triangle_marginal_moment 1
  have hY₂ : (∫ z, z.2 ^ 2 ∂triangleLaw) = 1 / 2 := by
    have h := triangle_marginal_moment 2
    norm_num at h
    exact h
  have hμ : (∫ z, z.1 ∂triangleLaw) = 1 / 3 := by
    rw [← integral_condExp (m := triangleInfo) measurable_snd.comap_le, integral_congr_ae triangle_mean_variance.1,
      integral_div, hY]
    norm_num
  have hObserved : (∫ z, (z.1 - z.2 / 2) ^ 2 ∂triangleLaw) = 1 / 24 := by
    calc
      _ = ∫ z, (z.1 - (triangleLaw[Prod.fst | triangleInfo]) z) ^ 2 ∂triangleLaw := by
        apply integral_congr_ae
        filter_upwards [triangle_mean_variance.1] with z hz
        rw [hz]
      _ = ∫ z, Var[Prod.fst; triangleLaw | triangleInfo] z ∂triangleLaw := by
        exact (integral_condExp (m := triangleInfo) measurable_snd.comap_le).symm
      _ = 1 / 24 := by rw [integral_congr_ae triangle_mean_variance.2, integral_div, hY₂]; norm_num
  have hX₂ : (∫ z, z.1 ^ 2 ∂triangleLaw) = 1 / 6 := by
    rw [← integral_condExp (m := triangleInfo) measurable_snd.comap_le,
      integral_congr_ae (triangle_conditional_moment_ae 2), integral_div, hY₂]
    norm_num
  have hConst : (∫ z, (z.1 - ∫ w, w.1 ∂triangleLaw) ^ 2 ∂triangleLaw) = 1 / 18 := by
    rw [← variance_eq_integral measurable_fst.aemeasurable, variance_eq_sub triangle_fst_L2]
    change (∫ z, z.1 ^ 2 ∂triangleLaw) - (∫ z, z.1 ∂triangleLaw) ^ 2 = 1 / 18
    rw [hX₂, hμ]
    norm_num
  exact ⟨hμ, hObserved, hConst, by rw [hConst, hObserved]; norm_num⟩

/-- Every square-integrable prediction based on the full observation incurs risk at least `1/24`. -/
theorem triangle_observed_risk_lower_bound {V : ℝ × ℝ → ℝ} (hV : MemLp V 2 triangleLaw)
    (hObs : AEStronglyMeasurable[triangleInfo] V triangleLaw) :
    1 / 24 ≤ ∫ z, (z.1 - V z) ^ 2 ∂triangleLaw := by
  have h := (conditional_mean_squared_loss (m := triangleInfo) measurable_snd.comap_le
    triangle_fst_L2 hV hObs).2.1
  have he : (∫ z, (z.1 - (triangleLaw[Prod.fst | triangleInfo]) z) ^ 2 ∂triangleLaw) =
      (∫ z, (z.1 - z.2 / 2) ^ 2 ∂triangleLaw) := by
    apply integral_congr_ae
    filter_upwards [triangle_mean_variance.1] with z hz
    rw [hz]
  rwa [he, triangle_prediction_risks.2.1] at h

/-- Among constant predictions, the unconditional mean attains risk `1/18`. -/
theorem triangle_constant_risk_lower_bound (c : ℝ) :
    1 / 18 ≤ ∫ z, (z.1 - c) ^ 2 ∂triangleLaw := by
  have h := (conditional_mean_squared_loss (m := ⊥) bot_le triangle_fst_L2
    (memLp_const c) stronglyMeasurable_const.aestronglyMeasurable).2.1
  rwa [condExp_bot, triangle_prediction_risks.2.2.1] at h

/-- The upper tail of the conditional uniform law, with zero value below the threshold. -/
theorem triangle_conditional_tail {y t : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    (triangleConditional y).real (Ici t) = max (y - t) 0 / y := by
  have hi : Ici t ∩ Ioo 0 y = Ico t y := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, ht.trans_le h.1, h.2⟩
  rw [triangle_conditional_uniform hy, measureReal_def, Measure.smul_apply,
    Measure.restrict_apply measurableSet_Ici, hi, Real.volume_Ico, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hy.1.le, ENNReal.toReal_ofReal', div_eq_inv_mul]

/-- The conditional probability of the threshold event under the given observation. -/
theorem triangle_upper_tail_ae {t : ℝ} (ht : 0 < t) :
    triangleLaw[(Prod.fst ⁻¹' Ici t).indicator (fun _ => (1 : ℝ)) | triangleInfo] =ᵐ[triangleLaw]
      fun z => max (z.2 - t) 0 / z.2 := by
  have hLaw : triangleLaw.map (fun z : ℝ × ℝ => (z.1,z.2)) = triangleLaw := Measure.map_id
  have h := condExp_indicator_ae_eq_observed_density_kernel (μ := triangleLaw) (A := Ici t)
    triangleDensity_measurable measurable_fst measurable_snd hLaw measurableSet_Ici
  refine h.trans ?_
  filter_upwards [ae_triangle_snd] with z hz
  exact triangle_conditional_tail hz ht

private theorem triangle_integral_tail {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (∫ y in Ioo (0 : ℝ) 1, 2 * y * (max (y - t) 0 / y)) = (1 - t) ^ 2 := by
  classical
  have he (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      2 * y * (max (y - t) 0 / y) = (Ioo t 1).indicator (fun y => 2 * (y - t)) y := by
    by_cases hty : t < y
    · rw [indicator_of_mem (show y ∈ Ioo t 1 from ⟨hty, hy.2⟩), max_eq_left (sub_nonneg.mpr hty.le)]
      field_simp [hy.1.ne']
    · rw [indicator_of_notMem (fun h : y ∈ Ioo t 1 => hty h.1),
        max_eq_right (sub_nonpos.mpr (le_of_not_gt hty)), zero_div, mul_zero]
  calc
    _ = ∫ y in Ioo (0 : ℝ) 1, (Ioo t 1).indicator (fun y => 2 * (y - t)) y :=
      setIntegral_congr_fun measurableSet_Ioo he
    _ = ∫ y in Ioo t 1, 2 * (y - t) := by
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr (Ioo_subset_Ioo_left ht.le)]
    _ = (1 - t) ^ 2 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht'.le,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
          (f := fun x : ℝ => x) (g := fun _ => t)
          (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
      ring

/-- Averaging the threshold version recovers the unconditional tail probability. -/
theorem triangle_upper_tail {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    triangleLaw.real (Prod.fst ⁻¹' Ici t) = (1 - t) ^ 2 := by
  have hEvent : MeasurableSet (Prod.fst ⁻¹' Ici t : Set (ℝ × ℝ)) := measurable_fst measurableSet_Ici
  calc
    _ = ∫ z, (Prod.fst ⁻¹' Ici t).indicator (fun _ => (1 : ℝ)) z ∂triangleLaw := by
      rw [integral_indicator_const 1 hEvent, smul_eq_mul, mul_one]
    _ = ∫ z, (triangleLaw[(Prod.fst ⁻¹' Ici t).indicator (fun _ => (1 : ℝ)) | triangleInfo]) z ∂triangleLaw :=
      (integral_condExp (m := triangleInfo) measurable_snd.comap_le).symm
    _ = ∫ z, max (z.2 - t) 0 / z.2 ∂triangleLaw := integral_congr_ae (triangle_upper_tail_ae ht)
    _ = (1 - t) ^ 2 := by
      rw [triangle_integral_snd (fun y => max (y - t) 0 / y) (by fun_prop)]
      exact triangle_integral_tail ht ht'

theorem triangle_one_third_tail : triangleLaw.real (Prod.fst ⁻¹' Ici (1 / 3)) = 4 / 9 := by
  rw [triangle_upper_tail (by norm_num) (by norm_num)]
  norm_num

end

end MathLibrary.Probability
