import MathLibrary.OpticalCoherence.TemporalUniformSpectralMeasures
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal ComplexConjugate ProbabilityTheory
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-eb32a7b2462aa20b。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
def gaussianSpectralDensity (σ:ℝ) (x:ℝ) :=
  (1/(Real.sqrt (2*Real.pi)*σ))*Real.exp (-x^2/(2*σ^2))

/-- Math Workspace anchor: h-eb32a7b2462aa20b。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
def gaussianSpectralVariance (σ:ℝ) : ℝ≥0 := ⟨σ^2,sq_nonneg σ⟩
/-- Math Workspace anchor: h-eb32a7b2462aa20b。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
def gaussianSpectralMeasure (σ:ℝ) : Measure ℝ := gaussianReal 0 (gaussianSpectralVariance σ)

/-- Math Workspace anchor: h-eb32a7b2462aa20b。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem gaussian_spectral_density_exact (σ:ℝ) (hσ:0<σ) :
    gaussianSpectralDensity σ=gaussianPDFReal 0 (gaussianSpectralVariance σ) := by
  funext x
  unfold gaussianSpectralDensity gaussianPDFReal gaussianSpectralVariance
  simp only [NNReal.coe_mk,sub_zero,one_div]
  rw [Real.sqrt_mul (by positivity : 0≤2*Real.pi),Real.sqrt_sq_eq_abs,abs_of_pos hσ]

/-- Math Workspace anchor: h-eb32a7b2462aa20b。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem gaussian_spectral_measure_density (σ:ℝ) (hσ:0<σ) :
    spectralDensityMeasure (gaussianSpectralDensity σ)=gaussianSpectralMeasure σ := by
  rw [gaussian_spectral_density_exact σ hσ]
  have h:gaussianSpectralVariance σ≠0:=by
    intro hh
    have hh':σ^2=0:=congrArg (fun v:ℝ≥0=>(v:ℝ)) hh
    nlinarith
  simp [spectralDensityMeasure,gaussianSpectralMeasure,gaussianReal,h]
  rfl

/-- Math Workspace anchor: h-eb32a7b2462aa20b。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem gaussian_spectral_probability (σ:ℝ) : IsProbabilityMeasure (gaussianSpectralMeasure σ) := by
  unfold gaussianSpectralMeasure
  infer_instance

/-- Math Workspace anchor: h-eb32a7b2462aa20b。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem gaussian_spectral_mean_variance (σ:ℝ) (hσ:0<σ) :
    let ν:=gaussianSpectralMeasure σ
    (∫ x,x ∂ν)=0 ∧ Var[id;ν]=σ^2 ∧ Real.sqrt (Var[id;ν])=σ := by
  dsimp only
  refine ⟨integral_id_gaussianReal,?_⟩
  rw [gaussianSpectralMeasure,variance_id_gaussianReal]
  change σ^2=σ^2 ∧ Real.sqrt (σ^2)=σ
  rw [Real.sqrt_sq_eq_abs,abs_of_pos hσ]
  exact ⟨rfl,rfl⟩

/-- Math Workspace anchor: h-eb32a7b2462aa20b。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem gaussian_spectral_density_normalized (σ:ℝ) (hσ:0<σ) :
    Integrable (gaussianSpectralDensity σ) volume ∧ (∫ x,gaussianSpectralDensity σ x)=1 := by
  rw [gaussian_spectral_density_exact σ hσ]
  have hv:gaussianSpectralVariance σ≠0:=by
    intro h
    have h':σ^2=0:=congrArg (fun v:ℝ≥0=>(v:ℝ)) h
    nlinarith
  exact ⟨integrable_gaussianPDFReal _ _,integral_gaussianPDFReal_eq_one _ hv⟩

/-- Math Workspace anchor: h-eb32a7b2462aa20b。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem gaussian_spectral_density_moments (σ:ℝ) (hσ:0<σ) :
    (∫ x,x*gaussianSpectralDensity σ x)=0 ∧ (∫ x,x^2*gaussianSpectralDensity σ x)=σ^2 := by
  rw [gaussian_spectral_density_exact σ hσ]
  have hv:gaussianSpectralVariance σ≠0:=by
    intro h
    have h':σ^2=0:=congrArg (fun v:ℝ≥0=>(v:ℝ)) h
    nlinarith
  have hmean:=integral_id_gaussianReal (μ:=0) (v:=gaussianSpectralVariance σ)
  have hvar:=variance_fun_id_gaussianReal (μ:=0) (v:=gaussianSpectralVariance σ)
  rw [variance_eq_integral (X:=fun x:ℝ=>x) (μ:=gaussianReal 0 (gaussianSpectralVariance σ)) (by fun_prop)] at hvar
  change (∫ x,(x-(∫ y,y ∂gaussianReal 0 (gaussianSpectralVariance σ)))^2 ∂gaussianReal 0 (gaussianSpectralVariance σ))=_ at hvar
  rw [hmean] at hvar
  simp only [sub_zero] at hvar
  rw [integral_gaussianReal_eq_integral_smul hv] at hmean hvar
  exact ⟨by simpa [smul_eq_mul,mul_comm] using hmean,by simpa [smul_eq_mul,mul_comm] using hvar⟩

/-- Math Workspace anchor: h-eb32a7b2462aa20b。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem spectral_characteristic_eq_charFun (ν:Measure ℝ) (τ:ℝ) :
    spectralCharacteristic ν τ=charFun ν τ := by
  rw [charFun_apply_real,spectralCharacteristic]
  unfold phase
  apply integral_congr_ae
  filter_upwards [] with x
  simp [Complex.ofReal_mul,mul_comm]

/-- Math Workspace anchor: h-eb32a7b2462aa20b。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem gaussian_spectral_characteristic (σ τ:ℝ) :
    spectralCharacteristic (gaussianSpectralMeasure σ) τ=(Real.exp (-σ^2*τ^2/2):ℂ) := by
  rw [spectral_characteristic_eq_charFun,gaussianSpectralMeasure,charFun_gaussianReal,gaussianSpectralVariance]
  simp only [NNReal.coe_mk,Complex.ofReal_zero,mul_zero]
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- Math Workspace anchor: h-eb32a7b2462aa20b。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
def gaussianTemporalField (I ω₀:ℝ) : ℝ→ℝ→ℂ :=
  randomFrequencyField I ω₀ id (fun _=>0)

/-- Math Workspace anchor: h-eb32a7b2462aa20b。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem gaussian_actual_correlation (σ I ω₀:ℝ) (hI:0<I) :
    let ν:=gaussianSpectralMeasure σ
    let E:=gaussianTemporalField I ω₀
    temporalStationary ν E ∧ intensity ν (E 0)=I ∧
    (∀ τ,temporalCorrelation ν E τ=(I:ℂ)*phase (ω₀*τ)*(Real.exp (-σ^2*τ^2/2):ℂ)) := by
  dsimp only
  let ν:=gaussianSpectralMeasure σ
  letI:IsProbabilityMeasure ν:=gaussian_spectral_probability σ
  have hE:=random_frequency_stationary (μ:=ν) I ω₀ hI.le id (fun _=>0) measurable_id measurable_const
  have hΓ (τ:ℝ):temporalCorrelation ν (gaussianTemporalField I ω₀) τ=(I:ℂ)*phase (ω₀*τ)*(Real.exp (-σ^2*τ^2/2):ℂ):=by
    unfold temporalCorrelation gaussianTemporalField
    have h:=random_frequency_cross (μ:=ν) I ω₀ hI.le id (fun _=>0) measurable_id 0 τ
    rw [zero_add,Measure.map_id,gaussian_spectral_characteristic σ τ] at h
    exact h
  refine ⟨hE,?_,hΓ⟩
  have h0:=hΓ 0
  rw [temporal_correlation_zero] at h0
  simp [phase] at h0
  exact_mod_cast h0

/-- Math Workspace anchor: h-eb32a7b2462aa20b。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem gaussian_actual_visibility (σ I ω₀ a b t τ:ℝ) (hI:0<I)
    (ha:0≤a) (hb:0≤b) (hab:0<a∨0<b) :
    temporalVisibility (gaussianSpectralMeasure σ) (gaussianTemporalField I ω₀) a b t τ=
      temporalVisibility0 a b*Real.exp (-σ^2*τ^2/2) := by
  obtain ⟨hE,hI',hΓ⟩:=gaussian_actual_correlation σ I ω₀ hI
  have hi:0 < intensity (gaussianSpectralMeasure σ) ((gaussianTemporalField I ω₀) 0):=by rw [hI'];exact hI
  rw [temporal_actual_visibility _ hE hi a b t τ ha hb hab,temporalNormalized,hΓ,hI',
    norm_div,norm_mul,norm_mul,norm_phase,mul_one]
  repeat' rw [Complex.norm_real]
  simp [Real.norm_eq_abs,abs_of_pos hI,abs_of_pos (Real.exp_pos _),ne_of_gt hI]

/-- Math Workspace anchor: h-eb32a7b2462aa20b。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem gaussian_actual_visibility_positive (σ I ω₀ a b t τ:ℝ) (hI:0<I) (ha:0<a) (hb:0<b) :
    0 < temporalVisibility (gaussianSpectralMeasure σ) (gaussianTemporalField I ω₀) a b t τ := by
  rw [gaussian_actual_visibility σ I ω₀ a b t τ hI ha.le hb.le (Or.inl ha),temporalVisibility0]
  positivity

/-- Math Workspace anchor: h-eb32a7b2462aa20b。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem gaussian_actual_visibility_strict_decrease (σ I ω₀ a b t τ₁ τ₂:ℝ) (hσ:0<σ)
    (hI:0<I) (ha:0<a) (hb:0<b) (hτ₁:0≤τ₁) (hτ:τ₁<τ₂) :
    temporalVisibility (gaussianSpectralMeasure σ) (gaussianTemporalField I ω₀) a b t τ₂ <
      temporalVisibility (gaussianSpectralMeasure σ) (gaussianTemporalField I ω₀) a b t τ₁ := by
  rw [gaussian_actual_visibility σ I ω₀ a b t τ₂ hI ha.le hb.le (Or.inl ha),
    gaussian_actual_visibility σ I ω₀ a b t τ₁ hI ha.le hb.le (Or.inl ha)]
  apply mul_lt_mul_of_pos_left _ (by unfold temporalVisibility0;positivity)
  apply Real.exp_lt_exp.mpr
  have hτsq:τ₁^2<τ₂^2:=by nlinarith
  have hσsq:0<σ^2:=sq_pos_of_pos hσ
  nlinarith [mul_pos hσsq (sub_pos.mpr hτsq)]

/-- Math Workspace anchor: h-db9fed60e11ca709。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem gaussian_exp_neg_log_two : Real.exp (-Real.log 2)=1/2 := by
  rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2),one_div]

/-- Math Workspace anchor: h-db9fed60e11ca709。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
def gaussianHalfRadius : ℝ := Real.sqrt (2*Real.log 2)

/-- Math Workspace anchor: h-db9fed60e11ca709。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem gaussian_half_radius_pos : 0<gaussianHalfRadius := by
  unfold gaussianHalfRadius
  exact Real.sqrt_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

/-- Math Workspace anchor: h-db9fed60e11ca709。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem gaussian_half_radius_sq : gaussianHalfRadius^2=2*Real.log 2 := by
  unfold gaussianHalfRadius
  exact Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_pos (by norm_num)).le)

/-- Math Workspace anchor: h-db9fed60e11ca709。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem gaussian_standard_exp_half_iff (x:ℝ) :
    1/2≤Real.exp (-x^2/2) ↔ |x|≤gaussianHalfRadius := by
  rw [←gaussian_exp_neg_log_two,Real.exp_le_exp,←abs_of_pos gaussian_half_radius_pos,←sq_le_sq]
  -- Reduce the squared bound using the exact square of the positive radius.
  rw [gaussian_half_radius_sq]
  constructor <;> intro h <;> linarith


/-- Math Workspace anchor: h-db9fed60e11ca709。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
def spectralHalfWidth (p:ℝ→ℝ) : ℝ := volume.real {x:ℝ|p 0/2≤p x}

/-- Math Workspace anchor: h-db9fed60e11ca709。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem rectangular_spectral_half_set (B:ℝ) (hB:0<B) :
    {x:ℝ|rectangularSpectralDensity B 0/2≤rectangularSpectralDensity B x}=Set.Icc (-B/2) (B/2) := by
  ext x
  have h0:(0:ℝ)∈Set.Icc (-B/2) (B/2):=⟨by linarith,by linarith⟩
  by_cases hx:x∈Set.Icc (-B/2) (B/2)
  · simp [rectangularSpectralDensity,Set.indicator_of_mem h0,hx]
    positivity
  · simp [rectangularSpectralDensity,Set.indicator_of_mem h0,hx]
    have hp:0<1/B/2:=by positivity
    linarith

/-- Math Workspace anchor: h-db9fed60e11ca709。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem rectangular_spectral_half_width (B:ℝ) (hB:0<B) :
    spectralHalfWidth (rectangularSpectralDensity B)=B := by
  rw [spectralHalfWidth,rectangular_spectral_half_set B hB,Measure.real,Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith : 0≤B/2-(-B/2))]
  ring

/-- Math Workspace anchor: h-db9fed60e11ca709。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem gaussian_spectral_half_set (σ:ℝ) (hσ:0<σ) :
    {x:ℝ|gaussianSpectralDensity σ 0/2≤gaussianSpectralDensity σ x}=
      Set.Icc (-(gaussianHalfRadius*σ)) (gaussianHalfRadius*σ) := by
  ext x
  let c:ℝ:=1/(Real.sqrt (2*Real.pi)*σ)
  have hc:0<c:=by positivity
  change c*Real.exp (-(0:ℝ)^2/(2*σ^2))/2≤c*Real.exp (-x^2/(2*σ^2)) ↔ _
  rw [show -(0:ℝ)^2/(2*σ^2)=0 by simp,Real.exp_zero,mul_one,show c/2=c*(1/2) by ring,
    mul_le_mul_iff_of_pos_left hc,show -x^2/(2*σ^2)= -(x/σ)^2/2 by field_simp,
    gaussian_standard_exp_half_iff,abs_div,abs_of_pos hσ,div_le_iff₀ hσ,abs_le]
  rfl

/-- Math Workspace anchor: h-db9fed60e11ca709。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem gaussian_spectral_half_width (σ:ℝ) (hσ:0<σ) :
    spectralHalfWidth (gaussianSpectralDensity σ)=2*gaussianHalfRadius*σ := by
  rw [spectralHalfWidth,gaussian_spectral_half_set σ hσ,Measure.real,Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith [mul_pos gaussian_half_radius_pos hσ] :
      0≤gaussianHalfRadius*σ- -(gaussianHalfRadius*σ))]
  ring

/-- Math Workspace anchor: h-464a262b95ea5777。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
def gaussianTemporalHalfWidth (σ I ω₀ a b t:ℝ) : ℝ :=
  volume.real {τ:ℝ|temporalVisibility (gaussianSpectralMeasure σ) (gaussianTemporalField I ω₀) a b t 0/2≤
                  temporalVisibility (gaussianSpectralMeasure σ) (gaussianTemporalField I ω₀) a b t τ}

/-- Math Workspace anchor: h-464a262b95ea5777。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem gaussian_temporal_half_set (σ I ω₀ a b t:ℝ) (hσ:0<σ) (hI:0<I) (ha:0<a) (hb:0<b) :
    {τ:ℝ|temporalVisibility (gaussianSpectralMeasure σ) (gaussianTemporalField I ω₀) a b t 0/2≤
                  temporalVisibility (gaussianSpectralMeasure σ) (gaussianTemporalField I ω₀) a b t τ}=
      Set.Icc (-(gaussianHalfRadius/σ)) (gaussianHalfRadius/σ) := by
  ext τ
  change temporalVisibility (gaussianSpectralMeasure σ) (gaussianTemporalField I ω₀) a b t 0/2≤
    temporalVisibility (gaussianSpectralMeasure σ) (gaussianTemporalField I ω₀) a b t τ ↔ _
  rw [gaussian_actual_visibility σ I ω₀ a b t 0 hI ha.le hb.le (Or.inl ha),
    gaussian_actual_visibility σ I ω₀ a b t τ hI ha.le hb.le (Or.inl ha)]
  rw [show -σ^2*(0:ℝ)^2/2=0 by ring,Real.exp_zero,mul_one]
  have hv:0<temporalVisibility0 a b:=by unfold temporalVisibility0;positivity
  rw [show temporalVisibility0 a b/2=temporalVisibility0 a b*(1/2) by ring,
    mul_le_mul_iff_of_pos_left hv,show -σ^2*τ^2/2= -(σ*τ)^2/2 by ring,gaussian_standard_exp_half_iff,abs_mul,abs_of_pos hσ,
    mul_comm σ |τ|,←le_div_iff₀ hσ,abs_le]
  rfl

/-- Math Workspace anchor: h-464a262b95ea5777。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem gaussian_temporal_half_width (σ I ω₀ a b t:ℝ) (hσ:0<σ) (hI:0<I) (ha:0<a) (hb:0<b) :
    gaussianTemporalHalfWidth σ I ω₀ a b t=2*gaussianHalfRadius/σ := by
  rw [gaussianTemporalHalfWidth,gaussian_temporal_half_set σ I ω₀ a b t hσ hI ha hb,Measure.real,Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith [div_pos gaussian_half_radius_pos hσ] : 0≤gaussianHalfRadius/σ- -(gaussianHalfRadius/σ))]
  ring

/-- Math Workspace anchor: h-464a262b95ea5777。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem gaussian_half_width_product (σ I ω₀ a b t:ℝ) (hσ:0<σ) (hI:0<I) (ha:0<a) (hb:0<b) :
    spectralHalfWidth (gaussianSpectralDensity σ)*gaussianTemporalHalfWidth σ I ω₀ a b t=8*Real.log 2 := by
  rw [gaussian_spectral_half_width σ hσ,gaussian_temporal_half_width σ I ω₀ a b t hσ hI ha hb]
  calc
    _=4*gaussianHalfRadius^2:=by field_simp;ring
    _=_:=by rw [gaussian_half_radius_sq];ring

/-- Math Workspace anchor: h-464a262b95ea5777。真实高斯概率谱、原密度与实际随机时间场及精确数学半高宽度。 -/
theorem gaussian_doubled_delay_visibility (σ I ω₀ a b t τ:ℝ) (hI:0<I) (ha:0<a) (hb:0<b)
    (h0:temporalVisibility (gaussianSpectralMeasure σ) (gaussianTemporalField I ω₀) a b t 0=4/5)
    (hhalf:temporalVisibility (gaussianSpectralMeasure σ) (gaussianTemporalField I ω₀) a b t τ=
      temporalVisibility (gaussianSpectralMeasure σ) (gaussianTemporalField I ω₀) a b t 0/2) :
    temporalVisibility (gaussianSpectralMeasure σ) (gaussianTemporalField I ω₀) a b t (2*τ)=1/20 := by
  rw [gaussian_actual_visibility σ I ω₀ a b t 0 hI ha.le hb.le (Or.inl ha)] at h0
  norm_num at h0
  rw [gaussian_actual_visibility σ I ω₀ a b t τ hI ha.le hb.le (Or.inl ha),
    gaussian_actual_visibility σ I ω₀ a b t 0 hI ha.le hb.le (Or.inl ha)] at hhalf
  norm_num [h0] at hhalf
  have hf:Real.exp (-σ^2*τ^2/2)=1/2:=by
    rw [show -σ^2*τ^2/2= -(σ^2*τ^2)/2 by ring]
    linarith
  rw [gaussian_actual_visibility σ I ω₀ a b t (2*τ) hI ha.le hb.le (Or.inl ha),h0,
    show -σ^2*(2*τ)^2/2=(4:ℕ)*(-σ^2*τ^2/2) by push_cast;ring,
    Real.exp_nat_mul,hf]
  norm_num

end MathLibrary.OpticalCoherence
