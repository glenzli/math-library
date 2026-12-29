import MathLibrary.OpticalCoherence.TemporalTwoBandSpectralMeasures
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal ComplexConjugate ProbabilityTheory Topology
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-149c0eb21d2384ad。真实偶概率谱有限二阶矩的小延迟实际极限及真实矩形高斯比较。 -/
def evenDensityFactor (p:ℝ→ℝ) (τ:ℝ) : ℝ := ∫ x,p x*Real.cos (x*τ)

/-- Math Workspace anchor: h-149c0eb21d2384ad。真实偶概率谱有限二阶矩的小延迟实际极限及真实矩形高斯比较。 -/
theorem even_density_factor_integrable (p:ℝ→ℝ) (hp:Measurable p) (hi:Integrable p volume)
    (hn:∀ x,0≤p x) (τ:ℝ) : Integrable (fun x=>p x*Real.cos (x*τ)) volume := by
  apply hi.mono' (hp.mul (Real.continuous_cos.measurable.comp (measurable_id.mul_const τ))).aestronglyMeasurable
  filter_upwards [] with x
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hn x),Real.norm_eq_abs]
  exact mul_le_of_le_one_right (hn x) (Real.abs_cos_le_one _)

/-- Math Workspace anchor: h-149c0eb21d2384ad。真实偶概率谱有限二阶矩的小延迟实际极限及真实矩形高斯比较。 -/
theorem even_density_characteristic (p:ℝ→ℝ) (hp:Measurable p) (hi:Integrable p volume)
    (hn:∀ x,0≤p x) (he:∀ x,p (-x)=p x) (τ:ℝ) :
    spectralCharacteristic (spectralDensityMeasure p) τ=(evenDensityFactor p τ:ℂ) := by
  let f:ℝ→ℂ:=fun x=>(p x:ℂ)*phase (x*τ)
  have hf:Integrable f volume:=by
    apply hi.mono' (Complex.continuous_ofReal.measurable.comp hp |>.mul
        (temporal_phase_continuous.measurable.comp (measurable_id.mul_const τ))).aestronglyMeasurable
    filter_upwards [] with x
    simp [norm_phase,Real.norm_eq_abs,abs_of_nonneg (hn x)]
  have hg:Integrable (fun x=>f (-x)) volume:=by
    exact (Measure.measurePreserving_neg (volume:Measure ℝ)).integrable_comp_of_integrable hf
  have hs:∫ x,f (-x)=∫ x,f x:=by
    exact (Measure.measurePreserving_neg (volume:Measure ℝ)).integral_comp measurableEmbedding_neg f
  rw [spectral_characteristic_density p hp hn τ]
  change (∫ x,f x)=_
  calc
    _ = (1/2:ℂ)*(∫ x,f x+f (-x)) := by rw [integral_add hf hg,hs]; ring
    _ = ∫ x,(1/2:ℂ)*(f x+f (-x)) := (integral_const_mul _ _).symm
    _ = ∫ x,((p x*Real.cos (x*τ):ℝ):ℂ) := by
      apply integral_congr_ae
      filter_upwards [] with x
      have h:=symmetric_phase_average (x*τ)
      simp only [f,he,neg_mul,Complex.ofReal_mul]
      rw [←h]
      ring
    _ = _ := integral_complex_ofReal

/-- Math Workspace anchor: h-149c0eb21d2384ad。真实偶概率谱有限二阶矩的小延迟实际极限及真实矩形高斯比较。 -/
theorem even_density_one_sub_cos (x τ:ℝ) :
    1-Real.cos (x*τ)=τ^2*(x^2/2*Real.sinc (x*τ/2)^2) := by
  by_cases hz:x*τ/2=0
  · have hz':x*τ=0:=by linarith
    rw [hz,hz',Real.cos_zero,Real.sinc_zero]
    rcases mul_eq_zero.mp hz' with hx|ht
    · simp [hx]
    · simp [ht]
  · rw [Real.sinc_of_ne_zero hz]
    have hs:=Real.sin_sq_add_cos_sq (x*τ/2)
    have hc:=Real.cos_two_mul (x*τ/2)
    rw [show 2*(x*τ/2)=x*τ by ring] at hc
    rw [hc]
    have hxt:x*τ≠0:=by intro h;apply hz;rw [h];norm_num
    calc
      _=2*Real.sin (x*τ/2)^2 := by linarith
      _=_ := by
        have hx:x≠0:=fun h=>hxt (by simp [h])
        have ht:τ≠0:=fun h=>hxt (by simp [h])
        field_simp [hx,ht]

/-- Math Workspace anchor: h-149c0eb21d2384ad。真实偶概率谱有限二阶矩的小延迟实际极限及真实矩形高斯比较。 -/
def evenDensityQuotientIntegrand (p:ℝ→ℝ) (τ x:ℝ) : ℝ :=
  (x^2*p x/2)*Real.sinc (x*τ/2)^2

/-- Math Workspace anchor: h-149c0eb21d2384ad。真实偶概率谱有限二阶矩的小延迟实际极限及真实矩形高斯比较。 -/
theorem even_density_quotient_bound (p:ℝ→ℝ) (hn:∀ x,0≤p x) (τ x:ℝ) :
    0≤evenDensityQuotientIntegrand p τ x ∧
    evenDensityQuotientIntegrand p τ x≤x^2*p x/2 := by
  have h:Real.sinc (x*τ/2)^2≤1:=by
    have h₁:=Real.abs_sinc_le_one (x*τ/2)
    rw [←sq_abs]
    nlinarith [abs_nonneg (Real.sinc (x*τ/2))]
  have hp:=hn x
  exact ⟨by unfold evenDensityQuotientIntegrand;positivity,
    mul_le_of_le_one_right (by positivity) h⟩

/-- Math Workspace anchor: h-149c0eb21d2384ad。真实偶概率谱有限二阶矩的小延迟实际极限及真实矩形高斯比较。 -/
theorem even_density_moment_half_integrable (p:ℝ→ℝ) (hm:Integrable (fun x=>x^2*p x) volume) :
    Integrable (fun x=>x^2*p x/2) volume := by
  convert hm.const_mul (1/2:ℝ) using 1
  ext x
  ring

/-- Math Workspace anchor: h-149c0eb21d2384ad。真实偶概率谱有限二阶矩的小延迟实际极限及真实矩形高斯比较。 -/
theorem even_density_quotient_integrable (p:ℝ→ℝ) (hp:Measurable p) (hn:∀ x,0≤p x)
    (hm:Integrable (fun x=>x^2*p x) volume) (τ:ℝ) :
    Integrable (evenDensityQuotientIntegrand p τ) volume := by
  refine (even_density_moment_half_integrable p hm).mono' ?_ ?_
  · unfold evenDensityQuotientIntegrand
    fun_prop
  · filter_upwards [] with x
    obtain ⟨h₁,h₂⟩:=even_density_quotient_bound p hn τ x
    simpa [Real.norm_eq_abs,abs_of_nonneg h₁] using h₂

/-- Math Workspace anchor: h-149c0eb21d2384ad。真实偶概率谱有限二阶矩的小延迟实际极限及真实矩形高斯比较。 -/
theorem even_density_factor_difference (p:ℝ→ℝ) (hp:Measurable p) (hi:Integrable p volume)
    (hn:∀ x,0≤p x) (h1:(∫ x,p x)=1) (τ:ℝ) :
    1-evenDensityFactor p τ=τ^2*(∫ x,evenDensityQuotientIntegrand p τ x) := by
  unfold evenDensityFactor
  rw [←h1,←integral_sub hi (even_density_factor_integrable p hp hi hn τ),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  have h:=even_density_one_sub_cos x τ
  calc
    _=p x*(1-Real.cos (x*τ)) := by ring
    _=_ := by rw [h];unfold evenDensityQuotientIntegrand;ring

/-- Math Workspace anchor: h-149c0eb21d2384ad。真实偶概率谱有限二阶矩的小延迟实际极限及真实矩形高斯比较。 -/
theorem even_density_factor_lower_bound (p:ℝ→ℝ) (hp:Measurable p) (hi:Integrable p volume)
    (hn:∀ x,0≤p x) (h1:(∫ x,p x)=1) (hm:Integrable (fun x=>x^2*p x) volume) (τ:ℝ) :
    1-(∫ x,x^2*p x)*τ^2/2≤evenDensityFactor p τ := by
  have h:=even_density_factor_difference p hp hi hn h1 τ
  have hq:=integral_mono (even_density_quotient_integrable p hp hn hm τ)
    (even_density_moment_half_integrable p hm) (fun x=>(even_density_quotient_bound p hn τ x).2)
  have hhalf:(∫ x,x^2*p x/2)=(∫ x,x^2*p x)/2:=by simp [div_eq_mul_inv,integral_mul_const]
  rw [hhalf] at hq
  nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg τ)]

/-- Math Workspace anchor: h-149c0eb21d2384ad。真实偶概率谱有限二阶矩的小延迟实际极限及真实矩形高斯比较。 -/
theorem even_density_factor_eventually_positive (p:ℝ→ℝ) (hp:Measurable p) (hi:Integrable p volume)
    (hn:∀ x,0≤p x) (h1:(∫ x,p x)=1) (hm:Integrable (fun x=>x^2*p x) volume) :
    ∀ᶠ τ in 𝓝 (0:ℝ),0<evenDensityFactor p τ := by
  have hc:Continuous (fun τ:ℝ=>1-(∫ x,x^2*p x)*τ^2/2):=by fun_prop
  have hpos:(0:ℝ)<1-(∫ x,x^2*p x)*(0:ℝ)^2/2:=by norm_num
  have hnear : ∀ᶠ τ in 𝓝 (0:ℝ),0<1-(∫ x,x^2*p x)*τ^2/2:=
    hc.continuousAt (isOpen_Ioi.mem_nhds hpos)
  filter_upwards [hnear] with τ hτ
  exact hτ.trans_le (even_density_factor_lower_bound p hp hi hn h1 hm τ)

/-- Math Workspace anchor: h-149c0eb21d2384ad。真实偶概率谱有限二阶矩的小延迟实际极限及真实矩形高斯比较。 -/
theorem even_density_quotient_integral_limit (p:ℝ→ℝ) (hp:Measurable p) (hn:∀ x,0≤p x)
    (hm:Integrable (fun x=>x^2*p x) volume) :
    Tendsto (fun τ=>∫ x,evenDensityQuotientIntegrand p τ x) (𝓝 (0:ℝ))
      (𝓝 ((∫ x,x^2*p x)/2)) := by
  have hhalf:(∫ x,x^2*p x/2)=(∫ x,x^2*p x)/2:=by simp [div_eq_mul_inv,integral_mul_const]
  rw [←hhalf]
  apply tendsto_integral_filter_of_dominated_convergence (fun x=>x^2*p x/2)
  · exact Eventually.of_forall (fun τ=>(even_density_quotient_integrable p hp hn hm τ).aestronglyMeasurable)
  · exact Eventually.of_forall (fun τ=>Eventually.of_forall fun x=>by
      obtain ⟨h₁,h₂⟩:=even_density_quotient_bound p hn τ x
      simpa [Real.norm_eq_abs,abs_of_nonneg h₁] using h₂)
  · exact even_density_moment_half_integrable p hm
  · filter_upwards [] with x
    have hc:Continuous (fun τ:ℝ=>evenDensityQuotientIntegrand p τ x):=by
      unfold evenDensityQuotientIntegrand
      fun_prop
    simpa [evenDensityQuotientIntegrand] using hc.continuousAt.tendsto (x:=0)

/-- Math Workspace anchor: h-149c0eb21d2384ad。真实偶概率谱有限二阶矩的小延迟实际极限及真实矩形高斯比较。 -/
def evenDensityTemporalField (I ω₀:ℝ) : ℝ→ℝ→ℂ :=
  randomFrequencyField I ω₀ id (fun _=>0)

/-- Math Workspace anchor: h-149c0eb21d2384ad。真实偶概率谱有限二阶矩的小延迟实际极限及真实矩形高斯比较。 -/
theorem even_density_actual_correlation (p:ℝ→ℝ) (hp:Measurable p) (hi:Integrable p volume)
    (hn:∀ x,0≤p x) (h1:(∫ x,p x)=1) (he:∀ x,p (-x)=p x) (I ω₀:ℝ) (hI:0<I) :
    let ν:=spectralDensityMeasure p
    let E:=evenDensityTemporalField I ω₀
    temporalStationary ν E ∧ intensity ν (E 0)=I ∧
    (∀ τ,temporalCorrelation ν E τ=(I:ℂ)*phase (ω₀*τ)*(evenDensityFactor p τ:ℂ)) := by
  dsimp only
  let ν:=spectralDensityMeasure p
  letI:IsProbabilityMeasure ν:=spectral_density_probability p hi hn h1
  have hE:=random_frequency_stationary (μ:=ν) I ω₀ hI.le id (fun _=>0) measurable_id measurable_const
  have hΓ (τ:ℝ):temporalCorrelation ν (evenDensityTemporalField I ω₀) τ=
      (I:ℂ)*phase (ω₀*τ)*(evenDensityFactor p τ:ℂ):=by
    unfold temporalCorrelation evenDensityTemporalField
    have h:=random_frequency_cross (μ:=ν) I ω₀ hI.le id (fun _=>0) measurable_id 0 τ
    rw [zero_add,Measure.map_id,even_density_characteristic p hp hi hn he τ] at h
    exact h
  refine ⟨hE,?_,hΓ⟩
  have h0:=hΓ 0
  rw [temporal_correlation_zero] at h0
  simp [phase,evenDensityFactor,h1] at h0
  exact_mod_cast h0

/-- Math Workspace anchor: h-149c0eb21d2384ad。真实偶概率谱有限二阶矩的小延迟实际极限及真实矩形高斯比较。 -/
theorem even_density_actual_visibility (p:ℝ→ℝ) (hp:Measurable p) (hi:Integrable p volume)
    (hn:∀ x,0≤p x) (h1:(∫ x,p x)=1) (he:∀ x,p (-x)=p x)
    (I ω₀ a b t τ:ℝ) (hI:0<I) (ha:0<a) (hb:0<b) :
    temporalVisibility (spectralDensityMeasure p) (evenDensityTemporalField I ω₀) a b t τ=
      temporalVisibility0 a b*|evenDensityFactor p τ| := by
  obtain ⟨hE,hI',hΓ⟩:=even_density_actual_correlation p hp hi hn h1 he I ω₀ hI
  have hi':0 < intensity (spectralDensityMeasure p) (evenDensityTemporalField I ω₀ 0):=by rw [hI'];exact hI
  rw [temporal_actual_visibility _ hE hi' a b t τ ha.le hb.le (Or.inl ha),temporalNormalized,hΓ,hI',
    norm_div,norm_mul,norm_mul,norm_phase,mul_one]
  repeat' rw [Complex.norm_real]
  simp [Real.norm_eq_abs,abs_of_pos hI,ne_of_gt hI]

/-- Math Workspace anchor: h-149c0eb21d2384ad。真实偶概率谱有限二阶矩的小延迟实际极限及真实矩形高斯比较。 -/
theorem even_density_actual_normalized (p:ℝ→ℝ) (hp:Measurable p) (hi:Integrable p volume)
    (hn:∀ x,0≤p x) (h1:(∫ x,p x)=1) (he:∀ x,p (-x)=p x)
    (I ω₀ a b t τ:ℝ) (hI:0<I) (ha:0<a) (hb:0<b) :
    temporalVisibility (spectralDensityMeasure p) (evenDensityTemporalField I ω₀) a b t τ/
    temporalVisibility (spectralDensityMeasure p) (evenDensityTemporalField I ω₀) a b t 0=
      |evenDensityFactor p τ| := by
  rw [even_density_actual_visibility p hp hi hn h1 he I ω₀ a b t τ hI ha hb,
    even_density_actual_visibility p hp hi hn h1 he I ω₀ a b t 0 hI ha hb]
  have hF0:evenDensityFactor p 0=1:=by simp [evenDensityFactor,h1]
  rw [hF0,abs_one,mul_one]
  have hv:temporalVisibility0 a b≠0:=ne_of_gt (by unfold temporalVisibility0;positivity)
  field_simp

/-- Math Workspace anchor: h-149c0eb21d2384ad。真实偶概率谱有限二阶矩的小延迟实际极限及真实矩形高斯比较。 -/
theorem even_density_actual_quadratic_limit (p:ℝ→ℝ) (hp:Measurable p) (hi:Integrable p volume)
    (hn:∀ x,0≤p x) (h1:(∫ x,p x)=1) (he:∀ x,p (-x)=p x)
    (hm:Integrable (fun x=>x^2*p x) volume) (I ω₀ a b t:ℝ) (hI:0<I) (ha:0<a) (hb:0<b) :
    let V:=temporalVisibility (spectralDensityMeasure p) (evenDensityTemporalField I ω₀) a b t
    Tendsto (fun τ=>(1-V τ/V 0)/τ^2) (𝓝[({0}:Set ℝ)ᶜ] 0)
      (𝓝 ((∫ x,x^2*p x)/2)) := by
  dsimp only
  have hlim: Tendsto (fun τ=>∫ x,evenDensityQuotientIntegrand p τ x) (𝓝[({0}:Set ℝ)ᶜ] 0)
      (𝓝 ((∫ x,x^2*p x)/2)):=
    (even_density_quotient_integral_limit p hp hn hm).mono_left nhdsWithin_le_nhds
  apply hlim.congr'
  filter_upwards [(even_density_factor_eventually_positive p hp hi hn h1 hm).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with τ hpos hτ
  have hne:τ≠0:=by simpa using hτ
  rw [even_density_actual_normalized p hp hi hn h1 he I ω₀ a b t τ hI ha hb,abs_of_pos hpos,
    even_density_factor_difference p hp hi hn h1 τ]
  field_simp


/-- Math Workspace anchor: h-149c0eb21d2384ad。真实偶概率谱有限二阶矩的小延迟实际极限及真实矩形高斯比较。 -/
theorem rectangular_even_density_hypotheses (B:ℝ) (hB:0<B) :
    let p:=rectangularSpectralDensity B
    Measurable p ∧ Integrable p volume ∧ (∀ x,0≤p x) ∧ (∫ x,p x)=1 ∧
      (∀ x,p (-x)=p x) ∧ Integrable (fun x=>x^2*p x) volume ∧ (∫ x,x^2*p x)=B^2/12 := by
  dsimp only
  let A:Set ℝ:=Icc (-B/2) (B/2)
  have hA:MeasurableSet A:=measurableSet_Icc
  have hB0:0≤1/B:=by positivity
  have hp:rectangularSpectralDensity B=A.indicator (fun _=>1/B):=rfl
  have hmFun:(fun x:ℝ=>x^2*rectangularSpectralDensity B x)=A.indicator (fun x:ℝ=>x^2*(1/B)):=by
    funext x
    rw [hp]
    by_cases hx:x∈A <;> simp [Set.indicator_of_mem,Set.indicator_of_notMem,hx]
  rw [hmFun]
  have hi:IntegrableOn (fun _:ℝ=>1/B) A volume:=(continuous_const.integrableOn_Icc)
  have hm:IntegrableOn (fun x:ℝ=>x^2*(1/B)) A volume:=by
    exact (show Continuous (fun x:ℝ=>x^2*(1/B)) from by fun_prop).integrableOn_Icc
  have hlen:(volume A).toReal=B:=by
    simp [A,Real.volume_Icc,show B/2-(-B/2)=B from by ring,hB.le]
  refine ⟨measurable_const.indicator hA,(integrable_indicator_iff hA).2 hi,?_,?_,?_,(integrable_indicator_iff hA).2 hm,?_⟩
  · intro x
    rw [hp]
    exact Set.indicator_nonneg (fun _ _=>hB0) _
  · rw [hp,integral_indicator hA,integral_const]
    rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,smul_eq_mul]
    change (volume A).toReal*(1/B)=1
    rw [hlen]
    field_simp
  · intro x
    rw [hp]
    have hx:(-x)∈A ↔ x∈A:=by
      change -B/2≤ -x ∧ -x≤B/2 ↔ -B/2≤x ∧ x≤B/2
      constructor <;> intro h <;> exact ⟨by linarith [h.2],by linarith [h.1]⟩
    by_cases hx':x∈A
    · simp [Set.indicator_of_mem hx',Set.indicator_of_mem (hx.mpr hx')]
    · simp [Set.indicator_of_notMem hx',Set.indicator_of_notMem (fun h=>hx' (hx.mp h))]
  · rw [integral_indicator hA,integral_mul_const]
    change (∫ x in Icc (-B/2) (B/2),x^2)*(1/B)=_
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -B/2≤B/2),integral_pow]
    field_simp
    ring

/-- Math Workspace anchor: h-149c0eb21d2384ad。真实偶概率谱有限二阶矩的小延迟实际极限及真实矩形高斯比较。 -/
theorem gaussian_even_density_hypotheses (σ:ℝ) (hσ:0<σ) :
    let p:=gaussianSpectralDensity σ
    Measurable p ∧ Integrable p volume ∧ (∀ x,0≤p x) ∧ (∫ x,p x)=1 ∧
      (∀ x,p (-x)=p x) ∧ Integrable (fun x=>x^2*p x) volume ∧ (∫ x,x^2*p x)=σ^2 := by
  dsimp only
  have hp:Measurable (gaussianSpectralDensity σ):=by
    rw [gaussian_spectral_density_exact σ hσ]
    exact measurable_gaussianPDFReal _ _
  have hn:∀ x,0≤gaussianSpectralDensity σ x:=by
    rw [gaussian_spectral_density_exact σ hσ]
    exact gaussianPDFReal_nonneg _ _
  obtain ⟨hi,h1⟩:=gaussian_spectral_density_normalized σ hσ
  refine ⟨hp,hi,hn,h1,?_,?_,(gaussian_spectral_density_moments σ hσ).2⟩
  · intro x
    simp [gaussianSpectralDensity]
  · have hmem:MemLp (id:ℝ→ℝ) 2 (gaussianSpectralMeasure σ):=memLp_id_gaussianReal 2
    have hsq:Integrable (fun x:ℝ=>x^2) (spectralDensityMeasure (gaussianSpectralDensity σ)):=by
      rw [gaussian_spectral_measure_density σ hσ]
      exact hmem.integrable_sq
    unfold spectralDensityMeasure at hsq
    have hh:Integrable (fun x:ℝ=>x^2*(ENNReal.ofReal (gaussianSpectralDensity σ x)).toReal) volume:=
      (integrable_withDensity_iff hp.ennreal_ofReal (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))).mp hsq
    simpa only [ENNReal.toReal_ofReal (hn _)] using hh

/-- Math Workspace anchor: h-149c0eb21d2384ad。真实偶概率谱有限二阶矩的小延迟实际极限及真实矩形高斯比较。 -/
theorem rectangular_gaussian_quadratic_limits (B σ I ω₀ a b t:ℝ) (hB:0<B) (hσ:0<σ)
    (hI:0<I) (ha:0<a) (hb:0<b) :
    let VR:=temporalVisibility (rectangularSpectralMeasure B) (rectangularTemporalField B I ω₀) a b t
    let VG:=temporalVisibility (gaussianSpectralMeasure σ) (gaussianTemporalField I ω₀) a b t
    Tendsto (fun τ=>(1-VR τ/VR 0)/τ^2) (𝓝[({0}:Set ℝ)ᶜ] 0) (𝓝 (B^2/24)) ∧
    Tendsto (fun τ=>(1-VG τ/VG 0)/τ^2) (𝓝[({0}:Set ℝ)ᶜ] 0) (𝓝 (σ^2/2)) := by
  dsimp only
  obtain ⟨hpr,hir,hnr,h1r,her,hmr,hmrval⟩:=rectangular_even_density_hypotheses B hB
  obtain ⟨hpg,hig,hng,h1g,heg,hmg,hmgval⟩:=gaussian_even_density_hypotheses σ hσ
  have hr:=even_density_actual_quadratic_limit _ hpr hir hnr h1r her hmr I ω₀ a b t hI ha hb
  have hg:=even_density_actual_quadratic_limit _ hpg hig hng h1g heg hmg I ω₀ a b t hI ha hb
  dsimp only at hr hg
  rw [rectangular_spectral_density_measure B,hmrval,show B^2/12/2=B^2/24 by ring] at hr
  rw [gaussian_spectral_measure_density σ hσ,hmgval] at hg
  exact ⟨hr,hg⟩

/-- Math Workspace anchor: h-149c0eb21d2384ad。真实偶概率谱有限二阶矩的小延迟实际极限及真实矩形高斯比较。 -/
theorem rectangular_gaussian_quadratic_coefficient_eq_iff (B σ:ℝ) (hB:0<B) (hσ:0<σ) :
    B^2/24=σ^2/2 ↔ B=Real.sqrt 12*σ := by
  have hsq:Real.sqrt 12^2=12:=Real.sq_sqrt (by norm_num)
  have hs:0<Real.sqrt 12:=Real.sqrt_pos.2 (by norm_num)
  constructor
  · intro h
    have he:B^2=(Real.sqrt 12*σ)^2:=by rw [mul_pow,hsq];linarith
    have hab:=sq_eq_sq_iff_eq_or_eq_neg.mp he
    rcases hab with h'|h'
    · exact h'
    · linarith [mul_pos hs hσ]
  · intro h
    rw [h,mul_pow,hsq]
    ring

/-- Math Workspace anchor: h-149c0eb21d2384ad。真实偶概率谱有限二阶矩的小延迟实际极限及真实矩形高斯比较。 -/
theorem rectangular_gaussian_distinct_zeros (B σ I ω₀ a b t:ℝ) (hB:0<B)
    (hI:0<I) (ha:0<a) (hb:0<b) :
    let VR:=temporalVisibility (rectangularSpectralMeasure B) (rectangularTemporalField B I ω₀) a b t
    let VG:=temporalVisibility (gaussianSpectralMeasure σ) (gaussianTemporalField I ω₀) a b t
    IsLeast {τ:ℝ|0<τ ∧ VR τ=0} (2*Real.pi/B) ∧ ∀ τ,0<VG τ := by
  dsimp only
  refine ⟨?_,fun τ=>gaussian_actual_visibility_positive σ I ω₀ a b t τ hI ha hb⟩
  have hs:=rectangular_sinc_first_positive_zero B hB
  have hset:{τ:ℝ|0<τ ∧ temporalVisibility (rectangularSpectralMeasure B) (rectangularTemporalField B I ω₀) a b t τ=0}=
      {τ:ℝ|0<τ ∧ Real.sinc (B*τ/2)=0}:=by
    ext τ
    simp only [mem_setOf_eq,rectangular_actual_visibility B I ω₀ a b t τ hB hI ha.le hb.le (Or.inl ha),
      mul_eq_zero,abs_eq_zero]
    have hv:temporalVisibility0 a b≠0:=ne_of_gt (by unfold temporalVisibility0;positivity)
    simp only [hv,false_or]
  rw [hset]
  exact hs

end MathLibrary.OpticalCoherence
