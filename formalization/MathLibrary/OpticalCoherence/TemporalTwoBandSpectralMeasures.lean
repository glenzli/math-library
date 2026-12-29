import MathLibrary.OpticalCoherence.TemporalGaussianSpectralWidths

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal ComplexConjugate ProbabilityTheory Topology
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-6f03c81b214ba74c。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem symmetric_phase_average (x:ℝ) : ((phase (-x)+phase x)/2:ℂ)=(Real.cos x:ℂ) := by
  rw [phase,phase,Complex.exp_mul_I,Complex.exp_mul_I]
  push_cast
  simp [Complex.cos_neg,Complex.sin_neg]
  ring

section TwoLines
variable [MeasurableSpace (Fin 2)] [DiscreteMeasurableSpace (Fin 2)]

/-- Math Workspace anchor: h-6f03c81b214ba74c。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
def twoLineFrequency (d:ℝ) : Fin 2→ℝ := ![-d,d]
/-- Math Workspace anchor: h-6f03c81b214ba74c。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
def twoLineCoefficient (I:ℝ) (j:Fin 2) : Fin 2→ℂ :=
  fun ω=>if ω=j then (Real.sqrt I:ℂ) else 0

/-- Math Workspace anchor: h-6f03c81b214ba74c。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
def twoLineField (I ω₀ d:ℝ) : ℝ→Fin 2→ℂ :=
  finiteSpectralField (twoLineCoefficient I) ω₀ (twoLineFrequency d)

/-- Math Workspace anchor: h-6f03c81b214ba74c。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem two_line_frequency_moments (d:ℝ) (hd:0<d) :
    let ν:=twoPointMomentMeasure (1/2)
    (∫ x,twoLineFrequency d x ∂ν)=0 ∧
      Var[twoLineFrequency d;ν]=d^2 ∧ Real.sqrt (Var[twoLineFrequency d;ν])=d := by
  dsimp only
  have hmean:(∫ x,twoLineFrequency d x ∂twoPointMomentMeasure (1/2))=0:=by
    rw [two_point_moment_integral (1/2) (by norm_num) (by norm_num)]
    simp [twoLineFrequency]
    ring
  have hv:Var[twoLineFrequency d;twoPointMomentMeasure (1/2)]=d^2:=by
    rw [variance_eq_integral (measurable_of_finite _).aemeasurable]
    change (∫ x,(twoLineFrequency d x-(∫ y,twoLineFrequency d y ∂twoPointMomentMeasure (1/2)))^2 ∂twoPointMomentMeasure (1/2))=d^2
    rw [hmean]
    simp only [sub_zero]
    rw [two_point_moment_integral (1/2) (by norm_num) (by norm_num)]
    simp [twoLineFrequency]
    ring
  exact ⟨hmean,hv,by rw [hv,Real.sqrt_sq_eq_abs,abs_of_pos hd]⟩

/-- Math Workspace anchor: h-6f03c81b214ba74c。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem two_line_coefficient_intensity (I:ℝ) (hI:0<I) (j:Fin 2) :
    intensity (twoPointMomentMeasure (1/2)) (twoLineCoefficient I j)=I/2 := by
  unfold intensity
  rw [two_point_moment_integral (1/2) (by norm_num) (by norm_num)]
  fin_cases j <;> simp [twoLineCoefficient,Real.sq_sqrt hI.le,abs_of_nonneg (Real.sqrt_nonneg I)] <;> ring

omit [DiscreteMeasurableSpace (Fin 2)] in
/-- Math Workspace anchor: h-6f03c81b214ba74c。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem two_line_coefficient_uncorrelated (I:ℝ) (j k:Fin 2) (h:j≠k) :
    cross (twoPointMomentMeasure (1/2)) (twoLineCoefficient I j) (twoLineCoefficient I k)=0 := by
  unfold cross
  have he:(fun ω=>conj (twoLineCoefficient I j ω)*twoLineCoefficient I k ω)=(fun _=>0):=by
    funext ω
    by_cases hj:ω=j
    · subst j
      simp [twoLineCoefficient,h]
    · simp [twoLineCoefficient,hj]
  rw [he,integral_zero]

/-- Math Workspace anchor: h-6f03c81b214ba74c。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem two_line_actual_correlation (I ω₀ d:ℝ) (hI:0<I) :
    let ν:=twoPointMomentMeasure (1/2)
    let E:=twoLineField I ω₀ d
    temporalStationary ν E ∧ intensity ν (E 0)=I ∧
      ∀ τ,temporalCorrelation ν E τ=(I:ℂ)*phase (ω₀*τ)*(Real.cos (d*τ):ℂ) := by
  dsimp only
  let ν:=twoPointMomentMeasure (1/2)
  letI:IsProbabilityMeasure ν:=two_point_moment_probability _ (by norm_num) (by norm_num)
  have hX(j:Fin 2):MemLp (twoLineCoefficient I j) 2 ν:=MemLp.of_discrete
  have hunc(j k:Fin 2)(h:j≠k):cross ν (twoLineCoefficient I j) (twoLineCoefficient I k)=0:=
    two_line_coefficient_uncorrelated I j k h
  have hPower:(∑ j:Fin 2,intensity ν (twoLineCoefficient I j))=I:=by
    dsimp [ν]
    rw [Fin.sum_univ_two,two_line_coefficient_intensity I hI 0,two_line_coefficient_intensity I hI 1]
    ring
  have hΓ(τ:ℝ):temporalCorrelation ν (twoLineField I ω₀ d) τ=(I:ℂ)*phase (ω₀*τ)*(Real.cos (d*τ):ℂ):=by
    have h:= (finite_spectral_normalized_formula (μ:=ν) _ hX hunc I ω₀ hI hPower (twoLineFrequency d) τ).2.2.2
    dsimp only at h
    rw [twoLineField,h]
    rw [Fin.sum_univ_two,two_line_coefficient_intensity I hI,two_line_coefficient_intensity I hI,
      show I/2/I=1/2 by field_simp]
    simp only [twoLineFrequency,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,neg_mul]
    have he:=symmetric_phase_average (d*τ)
    rw [←he]
    push_cast
    ring
  refine ⟨finite_spectral_stationary _ hX hunc _ _,?_,hΓ⟩
  have hh:=hΓ 0
  rw [temporal_correlation_zero] at hh
  simp [phase] at hh
  exact_mod_cast hh

/-- Math Workspace anchor: h-6f03c81b214ba74c。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem two_line_actual_visibility (I ω₀ d a b t τ:ℝ) (hI:0<I) (ha:0<a) (hb:0<b) :
    temporalVisibility (twoPointMomentMeasure (1/2)) (twoLineField I ω₀ d) a b t τ=
      temporalVisibility0 a b * |Real.cos (d*τ)| := by
  obtain ⟨hE,hI',hΓ⟩:=two_line_actual_correlation I ω₀ d hI
  have hi:0 < intensity (twoPointMomentMeasure (1/2)) (twoLineField I ω₀ d 0):=by rw [hI'];exact hI
  rw [temporal_actual_visibility _ hE hi a b t τ ha.le hb.le (Or.inl ha),temporalNormalized,hΓ,hI',
    norm_div,norm_mul,norm_mul,norm_phase,mul_one]
  repeat' rw [Complex.norm_real]
  simp [Real.norm_eq_abs,abs_of_pos hI,ne_of_gt hI]

/-- Math Workspace anchor: h-6f03c81b214ba74c。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem two_line_visibility_recurrence (I ω₀ d a b t:ℝ) (hI:0<I) (hd:0<d) (ha:0<a) (hb:0<b) (k:ℤ) :
    temporalVisibility (twoPointMomentMeasure (1/2)) (twoLineField I ω₀ d) a b t ((k:ℝ)*Real.pi/d)=temporalVisibility0 a b := by
  rw [two_line_actual_visibility I ω₀ d a b t _ hI ha hb,show d*((k:ℝ)*Real.pi/d)=(k:ℝ)*Real.pi by field_simp,
    Real.cos_int_mul_pi]
  simp [abs_zpow]

end TwoLines


/-- Math Workspace anchor: h-6f03c81b214ba74c。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem two_line_spectral_gap (d:ℝ) (hd:0<d) :
    twoLineFrequency d 0≠twoLineFrequency d 1 ∧
      twoLineFrequency d 1-twoLineFrequency d 0=2*d := by
  simp [twoLineFrequency]
  constructor <;> linarith

/-- Math Workspace anchor: h-1a85f592ce9ae5f9。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
def shiftedRectangularMeasure (w d:ℝ) : Measure ℝ :=
  Measure.map (fun x:ℝ=>x+d) (rectangularSpectralMeasure w)

/-- Math Workspace anchor: h-1a85f592ce9ae5f9。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem shifted_rectangular_probability (w d:ℝ) (hw:0<w) :
    IsProbabilityMeasure (shiftedRectangularMeasure w d) := by
  letI:IsProbabilityMeasure (rectangularSpectralMeasure w):=rectangular_spectral_probability w hw
  exact Measure.isProbabilityMeasure_map ((measurable_id.add_const d).aemeasurable)

/-- Math Workspace anchor: h-1a85f592ce9ae5f9。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem shifted_rectangular_measure_exact (w d:ℝ) :
    shiftedRectangularMeasure w d=ENNReal.ofReal (1/w) • volume.restrict (Icc (d-w/2) (d+w/2)) := by
  unfold shiftedRectangularMeasure rectangularSpectralMeasure
  rw [Measure.map_smul]
  congr 1
  ext s hs
  have hf:Measurable (fun x:ℝ=>x+d):=measurable_id.add_const d
  rw [Measure.map_apply hf hs,Measure.restrict_apply (hf hs),Measure.restrict_apply hs]
  have he:(fun x:ℝ=>x+d) ⁻¹' s ∩ Icc (-w/2) (w/2)=
      (fun x:ℝ=>x+d) ⁻¹' (s∩Icc (d-w/2) (d+w/2)):=by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_Icc]
    constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨h1,by linarith,by linarith⟩
  rw [he,←Measure.map_apply hf (hs.inter measurableSet_Icc),map_add_right_eq_self volume d]

/-- Math Workspace anchor: h-1a85f592ce9ae5f9。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
def twoBandMeasure (d w:ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/2) • shiftedRectangularMeasure w d+
  ENNReal.ofReal (1/2) • shiftedRectangularMeasure w (-d)

/-- Math Workspace anchor: h-1a85f592ce9ae5f9。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem two_band_probability (d w:ℝ) (hw:0<w) : IsProbabilityMeasure (twoBandMeasure d w) := by
  letI:IsProbabilityMeasure (shiftedRectangularMeasure w d):=shifted_rectangular_probability w d hw
  letI:IsProbabilityMeasure (shiftedRectangularMeasure w (-d)):=shifted_rectangular_probability w (-d) hw
  constructor
  simp [twoBandMeasure,ENNReal.inv_two_add_inv_two]

/-- Math Workspace anchor: h-1a85f592ce9ae5f9。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem two_band_actual_restrictions (d w:ℝ) :
    twoBandMeasure d w=
      ENNReal.ofReal (1/(2*w)) • volume.restrict (Icc (d-w/2) (d+w/2))+
      ENNReal.ofReal (1/(2*w)) • volume.restrict (Icc (-d-w/2) (-d+w/2)) := by
  rw [twoBandMeasure,shifted_rectangular_measure_exact,shifted_rectangular_measure_exact,smul_smul,smul_smul,
    ←ENNReal.ofReal_mul (by norm_num:0≤(1/2:ℝ)),show (1/2)*(1/w)=1/(2*w) by ring]

/-- Math Workspace anchor: h-1a85f592ce9ae5f9。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem two_band_disjoint (d w:ℝ) (hd:w/2<d) :
    Disjoint (Icc (d-w/2) (d+w/2)) (Icc (-d-w/2) (-d+w/2)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  linarith [hx.1,hy.2]

/-- Math Workspace anchor: h-1a85f592ce9ae5f9。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem shifted_rectangular_characteristic (w d τ:ℝ) (hw:0<w) :
    spectralCharacteristic (shiftedRectangularMeasure w d) τ=
      phase (d*τ)*(Real.sinc (w*τ/2):ℂ) := by
  unfold spectralCharacteristic shiftedRectangularMeasure
  have hm:(∫ x,phase (x*τ) ∂Measure.map (fun x:ℝ=>x+d) (rectangularSpectralMeasure w))=
      ∫ x,phase ((x+d)*τ) ∂rectangularSpectralMeasure w:=
    integral_map (measurable_id.add_const d).aemeasurable
      ((temporal_phase_continuous.comp (continuous_id.mul continuous_const)).aestronglyMeasurable)
  rw [hm]
  have he:(fun x:ℝ=>phase ((x+d)*τ))=fun x=>phase (d*τ)*phase (x*τ):=by
    funext x
    rw [add_mul,temporal_phase_add,mul_comm]
  rw [he]
  calc
    _=phase (d*τ)*(∫ x,phase (x*τ) ∂rectangularSpectralMeasure w):=integral_const_mul _ _
    _=_:=congrArg (phase (d*τ)*·) (rectangular_spectral_characteristic w τ hw)

/-- Math Workspace anchor: h-1a85f592ce9ae5f9。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem two_band_actual_characteristic (d w τ:ℝ) (hw:0<w) :
    spectralCharacteristic (twoBandMeasure d w) τ=(Real.cos (d*τ)*Real.sinc (w*τ/2):ℝ) := by
  letI:IsProbabilityMeasure (shiftedRectangularMeasure w d):=shifted_rectangular_probability w d hw
  letI:IsProbabilityMeasure (shiftedRectangularMeasure w (-d)):=shifted_rectangular_probability w (-d) hw
  have h1:=spectral_characteristic_integrable (shiftedRectangularMeasure w d) τ
  have h2:=spectral_characteristic_integrable (shiftedRectangularMeasure w (-d)) τ
  unfold spectralCharacteristic twoBandMeasure
  rw [integral_add_measure (h1.smul_measure (by simp)) (h2.smul_measure (by simp)),
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal (by norm_num:0≤(1/2:ℝ))]
  change (((1/2:ℝ):ℂ))*spectralCharacteristic (shiftedRectangularMeasure w d) τ+
    (((1/2:ℝ):ℂ))*spectralCharacteristic (shiftedRectangularMeasure w (-d)) τ=_
  rw [shifted_rectangular_characteristic w d τ hw,shifted_rectangular_characteristic w (-d) τ hw,neg_mul]
  have he:=symmetric_phase_average (d*τ)
  rw [Complex.ofReal_mul,←he]
  push_cast
  ring

/-- Math Workspace anchor: h-1a85f592ce9ae5f9。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
def twoBandTemporalField (I ω₀:ℝ) : ℝ→ℝ→ℂ :=
  randomFrequencyField I ω₀ id (fun _=>0)

/-- Math Workspace anchor: h-1a85f592ce9ae5f9。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem two_band_actual_correlation (d w I ω₀:ℝ) (hw:0<w) (hI:0<I) :
    let ν:=twoBandMeasure d w
    let E:=twoBandTemporalField I ω₀
    temporalStationary ν E ∧ intensity ν (E 0)=I ∧
      ∀ τ,temporalCorrelation ν E τ=(I:ℂ)*phase (ω₀*τ)*(↑(Real.cos (d*τ)*Real.sinc (w*τ/2)):ℂ) := by
  dsimp only
  let ν:=twoBandMeasure d w
  letI:IsProbabilityMeasure ν:=two_band_probability d w hw
  have hE:=random_frequency_stationary (μ:=ν) I ω₀ hI.le id (fun _=>0) measurable_id measurable_const
  have hΓ(τ:ℝ):temporalCorrelation ν (twoBandTemporalField I ω₀) τ=(I:ℂ)*phase (ω₀*τ)*(↑(Real.cos (d*τ)*Real.sinc (w*τ/2)):ℂ):=by
    unfold temporalCorrelation twoBandTemporalField
    have h:=random_frequency_cross (μ:=ν) I ω₀ hI.le id (fun _=>0) measurable_id 0 τ
    rw [zero_add,Measure.map_id,two_band_actual_characteristic d w τ hw] at h
    exact h
  refine ⟨hE,?_,hΓ⟩
  have hh:=hΓ 0
  rw [temporal_correlation_zero] at hh
  simp [phase] at hh
  exact_mod_cast hh

/-- Math Workspace anchor: h-1a85f592ce9ae5f9。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem two_band_actual_visibility (d w I ω₀ a b t τ:ℝ) (hw:0<w) (hI:0<I) (ha:0<a) (hb:0<b) :
    temporalVisibility (twoBandMeasure d w) (twoBandTemporalField I ω₀) a b t τ=
      temporalVisibility0 a b * |Real.cos (d*τ)*Real.sinc (w*τ/2)| := by
  obtain ⟨hE,hI',hΓ⟩:=two_band_actual_correlation d w I ω₀ hw hI
  have hi:0 < intensity (twoBandMeasure d w) (twoBandTemporalField I ω₀ 0):=by rw [hI'];exact hI
  rw [temporal_actual_visibility _ hE hi a b t τ ha.le hb.le (Or.inl ha),temporalNormalized,hΓ,hI',
    norm_div,norm_mul,norm_mul,norm_phase,mul_one]
  repeat' rw [Complex.norm_real]
  simp [Real.norm_eq_abs,abs_of_pos hI,ne_of_gt hI]

/-- Math Workspace anchor: h-1a85f592ce9ae5f9。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem two_band_actual_normalized (d w I ω₀ a b t τ:ℝ) (hw:0<w) (hI:0<I) (ha:0<a) (hb:0<b) :
    temporalVisibility (twoBandMeasure d w) (twoBandTemporalField I ω₀) a b t τ/
      temporalVisibility (twoBandMeasure d w) (twoBandTemporalField I ω₀) a b t 0=
      |Real.cos (d*τ)*Real.sinc (w*τ/2)| := by
  rw [two_band_actual_visibility d w I ω₀ a b t τ hw hI ha hb,
    two_band_actual_visibility d w I ω₀ a b t 0 hw hI ha hb]
  simp
  have hv:temporalVisibility0 a b≠0:=ne_of_gt (by unfold temporalVisibility0;positivity)
  field_simp


/-- Math Workspace anchor: h-1a85f592ce9ae5f9。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
def twoBandEnvelope (d w τ:ℝ) : ℝ := |Real.cos (d*τ)*Real.sinc (w*τ/2)|

/-- Math Workspace anchor: h-1a85f592ce9ae5f9。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem two_band_envelope_first_positive_zero (d w:ℝ) (hw:0<w) (hd:w/2<d) :
    IsLeast {τ:ℝ|0 < τ ∧ twoBandEnvelope d w τ=0} (Real.pi/(2*d)) := by
  have hdpos:0<d:=by linarith
  have hpos:0<Real.pi/(2*d):=by positivity
  have hfirst:Real.pi/(2*d)<2*Real.pi/w:=by
    apply (div_lt_div_iff₀ (by positivity : 0<2*d) hw).mpr
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hd)]
  refine ⟨⟨hpos,?_⟩,?_⟩
  · rw [twoBandEnvelope,show d*(Real.pi/(2*d))=Real.pi/2 by field_simp,Real.cos_pi_div_two,zero_mul,abs_zero]
  · intro τ hτ
    obtain ⟨ht,hz⟩:=hτ
    have hzero:Real.cos (d*τ)=0∨Real.sinc (w*τ/2)=0:=by
      simpa [twoBandEnvelope,abs_eq_zero,mul_eq_zero] using hz
    rcases hzero with hcos|hsinc
    · by_contra! hlt
      have hmul:d*τ<Real.pi/2:=by
        have h':= (lt_div_iff₀ (by positivity : 0<2*d)).mp hlt
        nlinarith
      have hcospos:=Real.cos_pos_of_mem_Ioo (x:=d*τ) ⟨by have h:=mul_pos hdpos ht;linarith [Real.pi_pos],hmul⟩
      linarith
    · exact hfirst.le.trans ((rectangular_sinc_first_positive_zero w hw).2 ⟨ht,hsinc⟩)

/-- Math Workspace anchor: h-1a85f592ce9ae5f9。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem two_band_actual_first_positive_zero (d w I ω₀ a b t:ℝ) (hw:0<w) (hd:w/2<d)
    (hI:0<I) (ha:0<a) (hb:0<b) :
    IsLeast {τ:ℝ|0 < τ ∧ temporalVisibility (twoBandMeasure d w) (twoBandTemporalField I ω₀) a b t τ/
      temporalVisibility (twoBandMeasure d w) (twoBandTemporalField I ω₀) a b t 0=0} (Real.pi/(2*d)) := by
  have he:(fun τ=>temporalVisibility (twoBandMeasure d w) (twoBandTemporalField I ω₀) a b t τ/
      temporalVisibility (twoBandMeasure d w) (twoBandTemporalField I ω₀) a b t 0)=twoBandEnvelope d w:=by
    funext τ
    exact two_band_actual_normalized d w I ω₀ a b t τ hw hI ha hb
  have hset:{τ:ℝ|0 < τ ∧ temporalVisibility (twoBandMeasure d w) (twoBandTemporalField I ω₀) a b t τ/
      temporalVisibility (twoBandMeasure d w) (twoBandTemporalField I ω₀) a b t 0=0}=
      {τ:ℝ|0 < τ ∧ twoBandEnvelope d w τ=0}:=by
    ext τ
    exact and_congr_right fun _=> (congrArg (·=0) (congrFun he τ)).to_iff
  rw [hset]
  exact two_band_envelope_first_positive_zero d w hw hd

/-- Math Workspace anchor: h-1a85f592ce9ae5f9。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem two_band_envelope_tail_bound (d w τ:ℝ) (hw:0<w) (ht:τ≠0) :
    twoBandEnvelope d w τ≤2/(w * |τ|) := by
  rw [twoBandEnvelope,abs_mul]
  calc
    _≤1 * |Real.sinc (w*τ/2)|:=mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
    _≤_:=by rw [one_mul];exact rectangular_sinc_tail w τ hw ht

/-- Math Workspace anchor: h-1a85f592ce9ae5f9。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem two_band_envelope_far_limit (d w:ℝ) (hw:0<w) :
    Tendsto (twoBandEnvelope d w) (Filter.comap (fun τ:ℝ=>|τ|) atTop) (nhds 0) := by
  refine tendsto_order.2 ⟨fun x hx=>Eventually.of_forall fun τ=>hx.trans_le (abs_nonneg _),?_⟩
  intro ε hε
  have hr:0<2/(w*ε):=by positivity
  have hLarge:∀ᶠ τ:ℝ in Filter.comap (fun τ:ℝ=>|τ|) atTop, 2/(w*ε) < |τ| :=
    (tendsto_comap (f:=fun τ:ℝ=>|τ|) (x:=atTop)).eventually_gt_atTop _
  filter_upwards [hLarge] with τ ht
  have hτ:τ≠0:=by intro h;rw [h,abs_zero] at ht;linarith
  have hh:2 < |τ| *(w*ε):=(div_lt_iff₀ (by positivity : 0<w*ε)).mp ht
  exact (two_band_envelope_tail_bound d w τ hw hτ).trans_lt
    ((div_lt_iff₀ (mul_pos hw (abs_pos.mpr hτ))).mpr (by nlinarith))

/-- Math Workspace anchor: h-1a85f592ce9ae5f9。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem two_band_envelope_narrow_limit (d τ:ℝ) :
    Tendsto (fun w:ℝ=>twoBandEnvelope d w τ) (nhds 0) (nhds |Real.cos (d*τ)|) := by
  have h:(Continuous (fun w:ℝ=>Real.sinc (w*τ/2))):=
    Real.continuous_sinc.comp ((continuous_id.mul continuous_const).div_const _)
  have hc:Continuous (fun w:ℝ=>|Real.cos (d*τ)*Real.sinc (w*τ/2)|):=(continuous_const.mul h).abs
  have ht:=hc.continuousAt.tendsto (x:=0)
  simpa [twoBandEnvelope] using ht

/-- Math Workspace anchor: h-1a85f592ce9ae5f9。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem two_band_actual_limits (d w I ω₀ a b t:ℝ) (hw:0<w) (hI:0<I) (ha:0<a) (hb:0<b) :
    Tendsto (fun τ=>temporalVisibility (twoBandMeasure d w) (twoBandTemporalField I ω₀) a b t τ/
      temporalVisibility (twoBandMeasure d w) (twoBandTemporalField I ω₀) a b t 0)
      (Filter.comap (fun τ:ℝ=>|τ|) atTop) (nhds 0) ∧
    ∀ τ, Tendsto (fun bwidth:ℝ=>temporalVisibility (twoBandMeasure d bwidth) (twoBandTemporalField I ω₀) a b t τ/
      temporalVisibility (twoBandMeasure d bwidth) (twoBandTemporalField I ω₀) a b t 0)
      (nhdsWithin 0 (Ioi 0)) (nhds |Real.cos (d*τ)|) := by
  refine ⟨?_,?_⟩
  · have he:(fun τ=>temporalVisibility (twoBandMeasure d w) (twoBandTemporalField I ω₀) a b t τ/
        temporalVisibility (twoBandMeasure d w) (twoBandTemporalField I ω₀) a b t 0)=twoBandEnvelope d w:=by
      funext τ
      exact two_band_actual_normalized d w I ω₀ a b t τ hw hI ha hb
    rw [he]
    exact two_band_envelope_far_limit d w hw
  · intro τ
    have h:Tendsto (fun w:ℝ=>twoBandEnvelope d w τ) (nhdsWithin 0 (Ioi (0:ℝ))) (nhds |Real.cos (d*τ)|):=
      (two_band_envelope_narrow_limit d τ).mono_left nhdsWithin_le_nhds
    have he:∀ᶠ w in nhdsWithin 0 (Ioi (0:ℝ)),
      twoBandEnvelope d w τ=temporalVisibility (twoBandMeasure d w) (twoBandTemporalField I ω₀) a b t τ/
      temporalVisibility (twoBandMeasure d w) (twoBandTemporalField I ω₀) a b t 0:=by
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (two_band_actual_normalized d q I ω₀ a b t τ hq hI ha hb).symm
    exact h.congr' he


/-- Math Workspace anchor: h-1a85f592ce9ae5f9。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem two_band_actual_mass (d w:ℝ) (hw:0<w) (hd:w/2<d) :
    twoBandMeasure d w (Icc (d-w/2) (d+w/2))=ENNReal.ofReal (1/2) ∧
    twoBandMeasure d w (Icc (-d-w/2) (-d+w/2))=ENNReal.ofReal (1/2) := by
  let U:=Icc (d-w/2) (d+w/2)
  let V:=Icc (-d-w/2) (-d+w/2)
  have hUV:U∩V=∅:=Set.disjoint_iff_inter_eq_empty.mp (two_band_disjoint d w hd)
  have hVU:V∩U=∅:=Set.disjoint_iff_inter_eq_empty.mp (two_band_disjoint d w hd).symm
  have hU:MeasurableSet U:=measurableSet_Icc
  have hV:MeasurableSet V:=measurableSet_Icc
  have hvolU:volume U=ENNReal.ofReal w:=by
    dsimp [U]
    rw [Real.volume_Icc,show d+w/2-(d-w/2)=w by ring]
  have hvolV:volume V=ENNReal.ofReal w:=by
    dsimp [V]
    rw [Real.volume_Icc,show -d+w/2-(-d-w/2)=w by ring]
  have hc:ENNReal.ofReal (1/(2*w))*ENNReal.ofReal w=ENNReal.ofReal (1/2):=by
    rw [←ENNReal.ofReal_mul (by positivity : 0≤1/(2*w))]
    congr 1
    field_simp
  change twoBandMeasure d w U=_ ∧ twoBandMeasure d w V=_
  have he:twoBandMeasure d w=ENNReal.ofReal (1/(2*w)) • volume.restrict U+
      ENNReal.ofReal (1/(2*w)) • volume.restrict V:=two_band_actual_restrictions d w
  rw [he]
  constructor
  · rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
      Measure.restrict_apply hU,Measure.restrict_apply hU,Set.inter_self,hUV,measure_empty,mul_zero,add_zero,hvolU,hc]
  · rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
      Measure.restrict_apply hV,Measure.restrict_apply hV,hVU,measure_empty,mul_zero,zero_add,Set.inter_self,hvolV,hc]

section TwoLineNonDecay
variable [MeasurableSpace (Fin 2)] [DiscreteMeasurableSpace (Fin 2)]

/-- Math Workspace anchor: h-6f03c81b214ba74c。真实双频偏有限随机场及双移位均匀概率谱的实际积分和极限。 -/
theorem two_line_actual_arbitrarily_large_recurrence (I ω₀ d a b t M:ℝ)
    (hI:0<I) (hd:0<d) (ha:0<a) (hb:0<b) :
    ∃ τ:ℝ,M < τ ∧ temporalVisibility (twoPointMomentMeasure (1/2)) (twoLineField I ω₀ d) a b t τ=temporalVisibility0 a b := by
  obtain ⟨k,hk⟩:=exists_nat_gt (M*d/Real.pi)
  refine ⟨(k:ℤ)*Real.pi/d,?_,two_line_visibility_recurrence I ω₀ d a b t hI hd ha hb (k:ℤ)⟩
  change M < (k:ℝ)*Real.pi/d
  apply (lt_div_iff₀ hd).mpr
  exact (div_lt_iff₀ Real.pi_pos).mp hk

end TwoLineNonDecay

end MathLibrary.OpticalCoherence
