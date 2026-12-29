import MathLibrary.OpticalCoherence.TemporalProbabilitySpectra
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Filter Set
open scoped ENNReal NNReal ComplexConjugate
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

section StationaryVisibility
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}

/-- Math Workspace anchor: h-b7c1089a943f7045。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem temporal_stationary_intensity (E:ℝ→Ω→ℂ) (hE:temporalStationary μ E) (t:ℝ) :
    intensity μ (E t)=intensity μ (E 0) := by
  have h:=hE.2 t 0
  rw [add_zero,cross_self,temporalCorrelation,cross_self] at h
  exact_mod_cast h

/-- Math Workspace anchor: h-b7c1089a943f7045。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem temporal_correlation_zero (E:ℝ→Ω→ℂ) :
    temporalCorrelation μ E 0=(intensity μ (E 0):ℂ) := cross_self _

/-- Math Workspace anchor: h-b7c1089a943f7045。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
def temporalNormalized (μ:Measure Ω) (E:ℝ→Ω→ℂ) (τ:ℝ) : ℂ :=
  temporalCorrelation μ E τ/(intensity μ (E 0):ℂ)

/-- Math Workspace anchor: h-b7c1089a943f7045。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem temporal_normalized_zero (E:ℝ→Ω→ℂ) (hI:0 < intensity μ (E 0)) :
    temporalNormalized μ E 0=1 := by
  rw [temporalNormalized,temporal_correlation_zero]
  exact div_self (by exact_mod_cast ne_of_gt hI)

/-- Math Workspace anchor: h-b7c1089a943f7045。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem temporal_correlation_bound (E:ℝ→Ω→ℂ) (hE:temporalStationary μ E) (τ:ℝ) :
    ‖temporalCorrelation μ E τ‖≤ intensity μ (E 0) := by
  have h:=coherence_bound (hE.1 0) (hE.1 τ)
  rw [temporal_stationary_intensity E hE τ] at h
  change ‖temporalCorrelation μ E τ‖^2≤_ at h
  nlinarith [intensity_nonneg (μ:=μ) (E 0),norm_nonneg (temporalCorrelation μ E τ)]

/-- Math Workspace anchor: h-b7c1089a943f7045。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem temporal_cross_scaled_pair (f g:Ω→ℂ) (a b:ℂ) :
    cross μ (fun ω=>a*f ω) (fun ω=>b*g ω)=conj a*b*cross μ f g := by
  unfold cross
  have he:(fun ω=>conj (a*f ω)*(b*g ω))=fun ω=>(conj a*b)*(conj (f ω)*g ω):=by
    funext ω
    simp only [map_mul]
    ring
  rw [he]
  exact integral_const_mul _ _

/-- Math Workspace anchor: h-b7c1089a943f7045。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem temporal_scaled_intensity (f:Ω→ℂ) (a:ℝ) :
    intensity μ (fun ω=>(a:ℂ)*f ω)=a^2*intensity μ f := by
  have h:=temporal_cross_scaled_pair (μ:=μ) f f (a:ℂ) (a:ℂ)
  rw [cross_self,cross_self,Complex.conj_ofReal] at h
  rw [pow_two]
  exact_mod_cast h

/-- Math Workspace anchor: h-b7c1089a943f7045。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
def delayScaledSum (E:ℝ→Ω→ℂ) (a b t τ φ:ℝ) : Ω→ℂ :=
  combined (fun ω=>(a:ℂ)*E t ω) (fun ω=>(b:ℂ)*E (t+τ) ω) (phase φ)

/-- Math Workspace anchor: h-b7c1089a943f7045。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
def temporalVisibility0 (a b:ℝ) := 2*a*b/(a^2+b^2)

/-- Math Workspace anchor: h-b7c1089a943f7045。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
def temporalVisibility (μ:Measure Ω) (E:ℝ→Ω→ℂ) (a b t τ:ℝ) : ℝ :=
  visibility (intensity μ (fun ω=>(a:ℂ)*E t ω))
    (intensity μ (fun ω=>(b:ℂ)*E (t+τ) ω))
    (cross μ (fun ω=>(a:ℂ)*E t ω) (fun ω=>(b:ℂ)*E (t+τ) ω))

/-- Math Workspace anchor: h-b7c1089a943f7045。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem temporal_scaled_pair_moments (E:ℝ→Ω→ℂ) (hE:temporalStationary μ E) (a b t τ:ℝ) :
    intensity μ (fun ω=>(a:ℂ)*E t ω)=a^2*intensity μ (E 0) ∧
    intensity μ (fun ω=>(b:ℂ)*E (t+τ) ω)=b^2*intensity μ (E 0) ∧
    cross μ (fun ω=>(a:ℂ)*E t ω) (fun ω=>(b:ℂ)*E (t+τ) ω)=(a:ℂ)*(b:ℂ)*temporalCorrelation μ E τ := by
  refine ⟨?_,?_,?_⟩
  · rw [temporal_scaled_intensity,temporal_stationary_intensity E hE t]
  · rw [temporal_scaled_intensity,temporal_stationary_intensity E hE (t+τ)]
  · rw [temporal_cross_scaled_pair,Complex.conj_ofReal,hE.2 t τ]

/-- Math Workspace anchor: h-b7c1089a943f7045。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem temporal_scaled_sum_fringe (E:ℝ→Ω→ℂ) (hE:temporalStationary μ E) (a b t τ φ:ℝ) :
    intensity μ (delayScaledSum E a b t τ φ)=
       intensity μ (E 0)*(a^2+b^2)+2*a*b*(phase φ*temporalCorrelation μ E τ).re := by
  have hA:MemLp (fun ω=>(a:ℂ)*E t ω) 2 μ:=(hE.1 t).const_mul _
  have hB:MemLp (fun ω=>(b:ℂ)*E (t+τ) ω) 2 μ:=(hE.1 (t+τ)).const_mul _
  obtain ⟨h1,h2,h3⟩:=temporal_scaled_pair_moments E hE a b t τ
  rw [delayScaledSum,(mean_fringe hA hB φ).2,h1,h2,h3]
  simp [Complex.mul_re,Complex.mul_im]
  ring

/-- Math Workspace anchor: h-b7c1089a943f7045。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem temporal_scaled_sum_extrema (E:ℝ→Ω→ℂ) (hE:temporalStationary μ E) (a b t τ:ℝ)
    (ha:0≤a) (hb:0≤b) :
    let J:=fun φ=>intensity μ (delayScaledSum E a b t τ φ)
    IsGreatest (Set.range J) (intensity μ (E 0)*(a^2+b^2)+2*a*b*‖temporalCorrelation μ E τ‖) ∧
    IsLeast (Set.range J) (intensity μ (E 0)*(a^2+b^2)-2*a*b*‖temporalCorrelation μ E τ‖) := by
  dsimp only
  have hA:MemLp (fun ω=>(a:ℂ)*E t ω) 2 μ:=(hE.1 t).const_mul _
  have hB:MemLp (fun ω=>(b:ℂ)*E (t+τ) ω) 2 μ:=(hE.1 (t+τ)).const_mul _
  obtain ⟨h1,h2,h3⟩:=temporal_scaled_pair_moments E hE a b t τ
  have h:=mean_fringe_extrema hA hB
  dsimp only at h
  rw [h1,h2,h3,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb] at h
  have he:intensity μ (E 0)*(a^2+b^2)=a^2*intensity μ (E 0)+b^2*intensity μ (E 0):=by ring
  have hf:2*a*b*‖temporalCorrelation μ E τ‖=2*(a*b*‖temporalCorrelation μ E τ‖):=by ring
  rw [he,hf]
  exact ⟨h.1,h.2.1⟩

/-- Math Workspace anchor: h-b7c1089a943f7045。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem temporal_actual_visibility (E:ℝ→Ω→ℂ) (hE:temporalStationary μ E) (hI:0 < intensity μ (E 0))
    (a b t τ:ℝ) (ha:0≤a) (hb:0≤b) (hab:0<a ∨ 0<b) :
    temporalVisibility μ E a b t τ=temporalVisibility0 a b*‖temporalNormalized μ E τ‖ := by
  obtain ⟨h1,h2,h3⟩:=temporal_scaled_pair_moments E hE a b t τ
  have hpos:0<a^2+b^2:=by
    rcases hab with h|h <;> nlinarith [sq_nonneg a,sq_nonneg b]
  rw [temporalVisibility,h1,h2,h3,visibility,min_intensity,max_intensity,temporalVisibility0,temporalNormalized]
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hI.le]
  have hd:0<a^2*intensity μ (E 0)+b^2*intensity μ (E 0)+2*(a*b*‖temporalCorrelation μ E τ‖)+
      (a^2*intensity μ (E 0)+b^2*intensity μ (E 0)-2*(a*b*‖temporalCorrelation μ E τ‖)):=by
    calc
      _=2*(a^2+b^2)*intensity μ (E 0):=by ring
      _>0:=by positivity
  field_simp
  ring

/-- Math Workspace anchor: h-b7c1089a943f7045。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem temporal_actual_visibility_zero_and_equal (E:ℝ→Ω→ℂ) (hE:temporalStationary μ E) (hI:0 < intensity μ (E 0))
    (a b t τ:ℝ) (ha:0≤a) (hb:0≤b) (hab:0<a ∨ 0<b) :
    temporalVisibility μ E a b t 0=temporalVisibility0 a b ∧
    (a=b→temporalVisibility μ E a b t τ=‖temporalNormalized μ E τ‖) ∧
    ((a=0∨b=0)→temporalVisibility μ E a b t τ=0) := by
  refine ⟨?_,?_,?_⟩
  · rw [temporal_actual_visibility E hE hI a b t 0 ha hb hab,temporal_normalized_zero E hI,norm_one,mul_one]
  · intro he
    subst b
    have h:0<a:=hab.elim id id
    rw [temporal_actual_visibility E hE hI a a t τ ha ha hab,temporalVisibility0]
    have hs:(a^2+a^2)≠0:=by positivity
    have hf:2*a*a/(a^2+a^2)=1:=by field_simp;ring
    rw [hf,one_mul]
  · intro h
    rw [temporal_actual_visibility E hE hI a b t τ ha hb hab,temporalVisibility0]
    rcases h with rfl|rfl <;> simp

end StationaryVisibility


/-- Math Workspace anchor: h-30a7ddcc56ee452a。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
def rectangularSpectralDensity (B:ℝ) : ℝ→ℝ :=
  (Set.Icc (-B/2) (B/2)).indicator (fun _=>1/B)

/-- Math Workspace anchor: h-30a7ddcc56ee452a。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
def rectangularSpectralMeasure (B:ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/B) • volume.restrict (Set.Icc (-B/2) (B/2))

/-- Math Workspace anchor: h-30a7ddcc56ee452a。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem rectangular_spectral_density_measure (B:ℝ) :
    spectralDensityMeasure (rectangularSpectralDensity B)=rectangularSpectralMeasure B := by
  unfold spectralDensityMeasure rectangularSpectralDensity rectangularSpectralMeasure
  have he:(fun x=>ENNReal.ofReal ((Set.Icc (-B/2) (B/2)).indicator (fun _=>1/B) x))=
      (Set.Icc (-B/2) (B/2)).indicator (fun _=>ENNReal.ofReal (1/B)):=by
    funext x
    by_cases h:x∈Set.Icc (-B/2) (B/2)
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  rw [he,withDensity_indicator measurableSet_Icc,withDensity_const]

/-- Math Workspace anchor: h-30a7ddcc56ee452a。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem rectangular_spectral_probability (B:ℝ) (hB:0<B) : IsProbabilityMeasure (rectangularSpectralMeasure B) := by
  constructor
  simp only [rectangularSpectralMeasure,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc]
  rw [show B/2-(-B/2)=B from by ring,←ENNReal.ofReal_mul (by positivity : 0≤1/B),
    div_mul_cancel₀ _ (ne_of_gt hB),ENNReal.ofReal_one]

/-- Math Workspace anchor: h-30a7ddcc56ee452a。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem rectangular_phase_exp_sub (x:ℝ) : phase x-phase (-x)=2*Complex.I*(↑(Real.sin x):ℂ) := by
  rw [phase,phase,Complex.exp_mul_I,Complex.exp_mul_I]
  push_cast
  simp [Complex.cos_neg,Complex.sin_neg]
  ring

/-- Math Workspace anchor: h-30a7ddcc56ee452a。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem rectangular_interval_phase_integral (B τ:ℝ) (hB:0<B) :
    (∫ x in (-B/2)..(B/2),phase (x*τ))=(B:ℂ)*(Real.sinc (B*τ/2):ℂ) := by
  by_cases hτ:τ=0
  · subst τ
    simp [phase,intervalIntegral.integral_const,Real.sinc_zero]
    rw [show B/2- -B/2=B by ring]
    change (B:ℂ)*1=(B:ℂ)
    ring
  · have hc:((τ:ℂ)*Complex.I)≠0:=mul_ne_zero (by exact_mod_cast hτ) Complex.I_ne_zero
    have hs:B*τ/2≠0:=div_ne_zero (mul_ne_zero (ne_of_gt hB) hτ) (by norm_num)
    have he:(fun x:ℝ=>phase (x*τ))=fun x:ℝ=>Complex.exp (((τ:ℂ)*Complex.I)*(x:ℂ)):=by
      funext x
      rw [phase]
      congr 1
      push_cast
      ring
    rw [he,integral_exp_mul_complex hc]
    have hpos:Complex.exp (((τ:ℂ)*Complex.I)*(↑(B/2):ℂ))=phase (B*τ/2):=by
      rw [phase]
      congr 1
      push_cast
      ring
    have hneg:Complex.exp (((τ:ℂ)*Complex.I)*(↑(-B/2):ℂ))=phase (-(B*τ/2)):=by
      rw [phase]
      congr 1
      push_cast
      ring
    rw [hpos,hneg,rectangular_phase_exp_sub,Real.sinc_of_ne_zero hs,Complex.ofReal_div]
    push_cast
    have ht:(τ:ℂ)≠0:=by exact_mod_cast hτ
    have hb:(B:ℂ)≠0:=by exact_mod_cast ne_of_gt hB
    field_simp [Complex.I_ne_zero]

/-- Math Workspace anchor: h-30a7ddcc56ee452a。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem rectangular_spectral_characteristic (B τ:ℝ) (hB:0<B) :
    spectralCharacteristic (rectangularSpectralMeasure B) τ=(Real.sinc (B*τ/2):ℂ) := by
  unfold spectralCharacteristic rectangularSpectralMeasure
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity : 0≤1/B),
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (show -B/2≤B/2 by linarith),
    rectangular_interval_phase_integral B τ hB]
  change (((1/B:ℝ):ℂ))*((B:ℂ)*(Real.sinc (B*τ/2):ℂ))=_
  push_cast
  have hb:(B:ℂ)≠0:=by exact_mod_cast ne_of_gt hB
  field_simp

/-- Math Workspace anchor: h-30a7ddcc56ee452a。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem rectangular_sinc_zero_iff (B τ:ℝ) (hB:0<B) :
    Real.sinc (B*τ/2)=0 ↔ ∃ k:ℤ,k≠0 ∧ τ=2*Real.pi*(k:ℝ)/B := by
  by_cases hτ:τ=0
  · subst τ
    simp only [mul_zero,zero_div,Real.sinc_zero,one_ne_zero,false_iff]
    rintro ⟨k,hk,hk'⟩
    have hn:(k:ℝ)≠0:=by exact_mod_cast hk
    have hp:0<Real.pi:=Real.pi_pos
    have h0:=div_ne_zero (mul_ne_zero (mul_ne_zero (show (2:ℝ)≠0 by norm_num) (ne_of_gt hp)) hn) (ne_of_gt hB)
    exact h0 hk'.symm
  · have hx:B*τ/2≠0:=div_ne_zero (mul_ne_zero (ne_of_gt hB) hτ) (by norm_num)
    rw [Real.sinc_of_ne_zero hx,div_eq_zero_iff,or_iff_left hx,Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨k,hk⟩
      have hk0:k≠0:=by
        intro h
        rw [h,Int.cast_zero,zero_mul] at hk
        exact hx hk.symm
      refine ⟨k,hk0,?_⟩
      apply (eq_div_iff (ne_of_gt hB)).mpr
      linarith
    · rintro ⟨k,_,hk⟩
      refine ⟨k,?_⟩
      rw [hk]
      field_simp

/-- Math Workspace anchor: h-30a7ddcc56ee452a。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem rectangular_sinc_tail (B τ:ℝ) (hB:0<B) (hτ:τ≠0) :
    |Real.sinc (B*τ/2)|≤2/(B * |τ|) := by
  have hx:B*τ/2≠0:=div_ne_zero (mul_ne_zero (ne_of_gt hB) hτ) (by norm_num)
  rw [Real.sinc_of_ne_zero hx,abs_div,abs_div,abs_mul,abs_of_pos hB,show |(2:ℝ)|=2 by norm_num]
  calc
    _≤1/(B * |τ|/2):=div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    _=_:=by ring

/-- Math Workspace anchor: h-30a7ddcc56ee452a。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
def rectangularTemporalField (_B I ω₀:ℝ) : ℝ→ℝ→ℂ :=
  randomFrequencyField I ω₀ id (fun _=>0)

/-- Math Workspace anchor: h-30a7ddcc56ee452a。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem rectangular_actual_correlation (B I ω₀:ℝ) (hB:0<B) (hI:0<I) :
    let ν:=rectangularSpectralMeasure B
    let E:=rectangularTemporalField B I ω₀
    temporalStationary ν E ∧ intensity ν (E 0)=I ∧
    (∀ τ,temporalCorrelation ν E τ=(I:ℂ)*phase (ω₀*τ)*(Real.sinc (B*τ/2):ℂ)) := by
  dsimp only
  let ν:=rectangularSpectralMeasure B
  letI:IsProbabilityMeasure ν:=rectangular_spectral_probability B hB
  have hE:=random_frequency_stationary (μ:=ν) I ω₀ hI.le id (fun _=>0) measurable_id measurable_const
  have hΓ (τ:ℝ):temporalCorrelation ν (rectangularTemporalField B I ω₀) τ=(I:ℂ)*phase (ω₀*τ)*(Real.sinc (B*τ/2):ℂ):=by
    unfold temporalCorrelation rectangularTemporalField
    have h:=random_frequency_cross (μ:=ν) I ω₀ hI.le id (fun _=>0) measurable_id 0 τ
    rw [zero_add,Measure.map_id,rectangular_spectral_characteristic B τ hB] at h
    exact h
  refine ⟨hE,?_,hΓ⟩
  have h0:=hΓ 0
  rw [temporal_correlation_zero] at h0
  simp [phase,Real.sinc_zero] at h0
  exact_mod_cast h0

/-- Math Workspace anchor: h-30a7ddcc56ee452a。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem rectangular_actual_visibility (B I ω₀ a b t τ:ℝ) (hB:0<B) (hI:0<I)
    (ha:0≤a) (hb:0≤b) (hab:0<a∨0<b) :
    temporalVisibility (rectangularSpectralMeasure B) (rectangularTemporalField B I ω₀) a b t τ=
      temporalVisibility0 a b * |Real.sinc (B*τ/2)| := by
  obtain ⟨hE,hI',hΓ⟩:=rectangular_actual_correlation B I ω₀ hB hI
  have hi:0 < intensity (rectangularSpectralMeasure B) ((rectangularTemporalField B I ω₀) 0):=by rw [hI'];exact hI
  rw [temporal_actual_visibility _ hE hi a b t τ ha hb hab,temporalNormalized,hΓ,hI',
    norm_div,norm_mul,norm_mul,norm_phase,mul_one]
  repeat' rw [Complex.norm_real]
  simp [Real.norm_eq_abs,abs_of_pos hI,ne_of_gt hI]

/-- Math Workspace anchor: h-30a7ddcc56ee452a。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem rectangular_actual_visibility_zeros (B I ω₀ a b t τ:ℝ) (hB:0<B) (hI:0<I)
    (ha:0<a) (hb:0<b) :
    temporalVisibility (rectangularSpectralMeasure B) (rectangularTemporalField B I ω₀) a b t τ=0 ↔
      ∃ k:ℤ,k≠0 ∧ τ=2*Real.pi*(k:ℝ)/B := by
  rw [rectangular_actual_visibility B I ω₀ a b t τ hB hI ha.le hb.le (Or.inl ha),
    mul_eq_zero,abs_eq_zero,or_iff_right_of_imp (show temporalVisibility0 a b=0 → Real.sinc (B*τ/2)=0 from fun h=>False.elim ?_),
    rectangular_sinc_zero_iff B τ hB]
  have hp:0<temporalVisibility0 a b:=by unfold temporalVisibility0;positivity
  linarith


/-- Math Workspace anchor: h-30a7ddcc56ee452a。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem rectangular_sinc_first_positive_zero (B:ℝ) (hB:0<B) :
    IsLeast {τ:ℝ | 0 < τ ∧ Real.sinc (B*τ/2)=0} (2*Real.pi/B) := by
  have hp:0<2*Real.pi/B:=by positivity
  refine ⟨⟨hp,(rectangular_sinc_zero_iff B _ hB).mpr ⟨1,Int.one_ne_zero,by norm_num⟩⟩,?_⟩
  intro τ hτ
  obtain ⟨hτpos,hzero⟩:=hτ
  obtain ⟨k,hk,he⟩:=(rectangular_sinc_zero_iff B τ hB).mp hzero
  have hkpos:0<(k:ℝ):=by
    have h:= (lt_div_iff₀ hB).mp (show 0<2*Real.pi*(k:ℝ)/B from he ▸ hτpos)
    simp only [zero_mul] at h
    exact (mul_pos_iff_of_pos_left (show 0 < 2*Real.pi by positivity)).mp h
  have hk1:(1:ℝ)≤(k:ℝ):=by
    have hi:(0:ℤ)<k:=by exact_mod_cast hkpos
    exact_mod_cast (show (1:ℤ)≤k by omega)
  rw [he]
  apply (div_le_div_iff_of_pos_right hB).mpr
  nlinarith [mul_nonneg (show 0≤2*Real.pi by positivity) (sub_nonneg.mpr hk1)]

/-- Math Workspace anchor: h-30a7ddcc56ee452a。真实平稳复随机变量相位和的极值比及矩形概率特征积分、精确零点。 -/
theorem rectangular_sinc_tail_equality (B τ:ℝ) (hB:0<B) (hτ:τ≠0) :
    |Real.sinc (B*τ/2)|=2/(B * |τ|) ↔ ∃ k:ℤ, Real.pi/2+(k:ℝ)*Real.pi=B*τ/2 := by
  have hx:B*τ/2≠0:=div_ne_zero (mul_ne_zero (ne_of_gt hB) hτ) (by norm_num)
  have hd:0<B * |τ|:=mul_pos hB (abs_pos.mpr hτ)
  rw [Real.sinc_of_ne_zero hx,abs_div,abs_div,abs_mul,abs_of_pos hB,show |(2:ℝ)|=2 by norm_num,
    ←Real.abs_sin_eq_one_iff]
  rw [show 2/(B * |τ|)=1/(B * |τ|/2) by ring]
  exact div_left_inj' (by positivity)

end MathLibrary.OpticalCoherence
