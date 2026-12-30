import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace MathLibrary.ClassicalNumberTheory

open Filter Set MeasureTheory
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The real tail probability of a random variable on a probability space. -/
noncomputable def fareyMomentTail (μ : Measure Ω) (G : Ω → ℝ) (t : ℝ) : ℝ :=
  (μ {ω | t<G ω}).toReal

/-- The exact tail-weighted integrand in the layer-cake expression, with
the factor p outside the integral. -/
noncomputable def fareyMomentTailIntegrand (μ : Measure Ω) (G : Ω → ℝ) (p t : ℝ) : ℝ :=
  fareyMomentTail μ G t * t^(p-1)

private theorem tail_nonneg (μ : Measure Ω) (G : Ω → ℝ) (t : ℝ) :
    0≤fareyMomentTail μ G t := ENNReal.toReal_nonneg

private theorem tail_le_one (μ : Measure Ω) [IsProbabilityMeasure μ] (G : Ω → ℝ) (t : ℝ) :
    fareyMomentTail μ G t≤1 := by
  simpa [fareyMomentTail] using ENNReal.toReal_mono (show μ univ ≠ ∞ by simp)
    (measure_mono (subset_univ ({ω | t<G ω} : Set Ω)))

private theorem tail_measurable (μ : Measure Ω) [IsProbabilityMeasure μ] (G : Ω → ℝ) :
    Measurable (fareyMomentTail μ G) := by
  apply Antitone.measurable
  intro a b hab
  exact ENNReal.toReal_mono (measure_ne_top μ _)
    (measure_mono (fun ω hω => lt_of_le_of_lt hab hω))

private theorem tail_integrand_measurable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → ℝ) (p : ℝ) : Measurable (fareyMomentTailIntegrand μ G p) :=
  (tail_measurable μ G).mul (measurable_id.pow measurable_const)

/-- The exact standard-library nonnegative layer-cake formula is applied
to the actual random variable; the extended-real integral may be infinite.
Math Workspace anchor: h-40b65c912fa9da83 -/
theorem farey_tail_layer_cake (μ : Measure Ω) (G : Ω → ℝ)
    (hG : 0≤ᵐ[μ] G) (hm : AEMeasurable G μ) {p : ℝ} (hp : 0<p) :
    (∫⁻ ω, ENNReal.ofReal (G ω ^ p) ∂μ) =
      ENNReal.ofReal p * ∫⁻ t in Ioi (0:ℝ),
        μ {ω | t<G ω} * ENNReal.ofReal (t^(p-1)) :=
  lintegral_rpow_eq_lintegral_meas_lt_mul μ hG hm hp

private theorem moment_finite_iff_tail_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → ℝ) (hG : 0≤ᵐ[μ] G) (hm : AEMeasurable G μ) {p : ℝ} (hp : 0<p) :
    (∫⁻ ω, ENNReal.ofReal (G ω ^ p) ∂μ)<∞ ↔
      IntegrableOn (fareyMomentTailIntegrand μ G p) (Ioi 0) := by
  rw [farey_tail_layer_cake μ G hG hm hp]
  have hconv : (∫⁻ t in Ioi (0:ℝ), μ {ω | t<G ω} * ENNReal.ofReal (t^(p-1))) =
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (fareyMomentTailIntegrand μ G p t) := by
    apply lintegral_congr
    intro t
    rw [fareyMomentTailIntegrand,ENNReal.ofReal_mul (tail_nonneg μ G t),fareyMomentTail,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [hconv,ENNReal.mul_lt_top_iff]
  have hp' : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hnon : 0≤ᵐ[volume.restrict (Ioi (0:ℝ))] fareyMomentTailIntegrand μ G p := by
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t ht
    exact mul_nonneg (tail_nonneg μ G t) (Real.rpow_nonneg (mem_Ioi.mp ht).le _)
  have he := lintegral_ofReal_ne_top_iff_integrable
    (tail_integrand_measurable μ G p).aestronglyMeasurable hnon
  simp only [ENNReal.ofReal_lt_top,true_and,hp',false_or]
  rw [← lt_top_iff_ne_top] at he
  exact ⟨fun hh => he.mp (by rcases hh with h|h; exact h; rw [h]; exact ENNReal.zero_lt_top),
    fun hh => Or.inl (he.mpr hh)⟩

private theorem tail_integrand_initial (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → ℝ) {p T : ℝ} (hp : 0<p) (hT : 0<T) :
    IntegrableOn (fareyMomentTailIntegrand μ G p) (Ioc 0 T) := by
  have hf : IntegrableOn (fun t : ℝ => t^(p-1)) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1<p-1))
  apply hf.mono' (tail_integrand_measurable μ G p).aestronglyMeasurable
  filter_upwards [self_mem_ae_restrict (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) T))] with t ht
  have ht0 : 0<t := ht.1
  have hr := Real.rpow_nonneg ht0.le (p-1)
  have hnon : 0≤fareyMomentTailIntegrand μ G p t := mul_nonneg (tail_nonneg μ G t) hr
  rw [Real.norm_eq_abs,abs_of_nonneg hnon]
  exact mul_le_of_le_one_left hr (tail_le_one μ G t)

private theorem tail_integrand_factor (μ : Measure Ω) (G : Ω → ℝ) (p : ℝ) {t : ℝ} (ht : 0<t) :
    fareyMomentTailIntegrand μ G p t =
      (t^2 * fareyMomentTail μ G t) * t^(p-3) := by
  have he : t^2 * t^(p-3) = t^(p-1) := by
    rw [← Real.rpow_two,← Real.rpow_add ht]
    congr 1
    ring
  rw [fareyMomentTailIntegrand,← he]
  ring

/-- Tail equivalent to 2/t² gives two-sided comparison of the actual
layer-cake integrand with t^(p−3); the cutoff is positive.
Math Workspace anchor: h-40b65c912fa9da83 -/
theorem farey_tail_integrand_comparison (μ : Measure Ω) (G : Ω → ℝ) (p : ℝ)
    (htail : Tendsto (fun t : ℝ => t^2 * fareyMomentTail μ G t) atTop (𝓝 2)) :
    ∃ T : ℝ, 0<T ∧ ∀ t>T, t^(p-3) ≤ fareyMomentTailIntegrand μ G p t ∧
      fareyMomentTailIntegrand μ G p t ≤ 3*t^(p-3) := by
  have hl := htail.eventually_const_lt (show (1:ℝ)<2 by norm_num)
  have hu := htail.eventually_lt_const (show (2:ℝ)<3 by norm_num)
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hl.and hu)
  refine ⟨max 1 a,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun t ht => ?_⟩
  have ht0 : 0<t := lt_trans (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) ht
  have h := ha t ((le_max_right _ _).trans ht.le)
  rw [tail_integrand_factor μ G p ht0]
  have hr := Real.rpow_nonneg ht0.le (p-3)
  exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonneg_right h.1.le hr,
    mul_le_mul_of_nonneg_right h.2.le hr⟩

/-- The moment of every nonnegative real random variable whose tail satisfies
the given Farey asymptotic is finite exactly when 0<p<2. This includes
the critical p=2 divergence without requiring any interchange of finite-N moments.
Math Workspace anchor: h-40b65c912fa9da83 -/
theorem farey_tail_moment_finite_iff (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → ℝ) (hG : 0≤ᵐ[μ] G) (hm : AEMeasurable G μ) {p : ℝ} (hp : 0<p)
    (htail : Tendsto (fun t : ℝ => t^2 * fareyMomentTail μ G t) atTop (𝓝 2)) :
    (∫⁻ ω, ENNReal.ofReal (G ω ^ p) ∂μ) < ∞ ↔ p<2 := by
  rw [moment_finite_iff_tail_integrable μ G hG hm hp]
  obtain ⟨T,hT,hcomp⟩ := farey_tail_integrand_comparison μ G p htail
  constructor
  · intro h
    have hfar : IntegrableOn (fareyMomentTailIntegrand μ G p) (Ioi T) :=
      h.mono_set (Ioi_subset_Ioi hT.le)
    have hpow : IntegrableOn (fun t : ℝ => t^(p-3)) (Ioi T) := by
      apply hfar.mono' (measurable_id.pow measurable_const).aestronglyMeasurable
      filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi T))] with t ht
      change ‖t^(p-3)‖ ≤ fareyMomentTailIntegrand μ G p t
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hT.trans ht).le _)]
      exact (hcomp t ht).1
    have hh := (integrableOn_Ioi_rpow_iff hT).mp hpow
    linarith
  · intro h
    have hpow : IntegrableOn (fun t : ℝ => t^(p-3)) (Ioi T) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hT
    have hmajor : IntegrableOn (fun t : ℝ => 3*t^(p-3)) (Ioi T) :=
      hpow.const_mul 3
    have hfar : IntegrableOn (fareyMomentTailIntegrand μ G p) (Ioi T) := by
      apply hmajor.mono' (tail_integrand_measurable μ G p).aestronglyMeasurable
      filter_upwards [self_mem_ae_restrict (measurableSet_Ioi : MeasurableSet (Ioi T))] with t ht
      have ht0 : 0<t := hT.trans ht
      have hnon : 0≤fareyMomentTailIntegrand μ G p t :=
        mul_nonneg (tail_nonneg μ G t) (Real.rpow_nonneg ht0.le _)
      rw [Real.norm_eq_abs,abs_of_nonneg hnon]
      exact (hcomp t ht).2
    have hnear := tail_integrand_initial μ G hp hT
    have hu : Ioc (0:ℝ) T ∪ Ioi T = Ioi 0 := by
      ext t; simp only [mem_union,mem_Ioc,mem_Ioi]; constructor <;> intro h
      · rcases h with h|h <;> linarith
      · by_cases hh : t≤T
        · exact Or.inl ⟨h,hh⟩
        · exact Or.inr (lt_of_not_ge hh)
    rw [←hu]
    exact hnear.union hfar

/-- The critical comparison integral is logarithmic, exactly as in the
worked answer; in particular the integral tends to infinity at the critical power.
Math Workspace anchor: h-40b65c912fa9da83 -/
theorem farey_critical_comparison_log :
    (∀ R : ℝ, 1≤R → (∫ t in (1:ℝ)..R, t^((2:ℝ)-3)) = Real.log R) ∧
    Tendsto (fun R : ℝ => ∫ t in (1:ℝ)..R, t^((2:ℝ)-3)) atTop atTop := by
  have h : ∀ R : ℝ, 1≤R → (∫ t in (1:ℝ)..R, t^((2:ℝ)-3)) = Real.log R := by
    intro R hR
    simp only [show (2:ℝ)-3 = -1 by norm_num,Real.rpow_neg_one]
    rw [integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hR),div_one]
  exact ⟨h,Real.tendsto_log_atTop.congr' (by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    exact (h R hR).symm)⟩

end MathLibrary.ClassicalNumberTheory
