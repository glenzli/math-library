import MathLibrary.OpticalCoherence.TwoPointPhaseMomentExercises
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open MeasureTheory Filter Set Matrix Finset ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate Matrix Topology
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem temporal_phase_add (x y:ℝ) : phase (x+y)=phase x*phase y := by
  rw [phase,phase,phase,←Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem temporal_phase_conj (x:ℝ) : conj (phase x)=phase (-x) := by
  rw [phase,←Complex.exp_conj,phase]
  congr 1
  simp

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem temporal_phase_difference (x y:ℝ) : conj (phase x)*phase y=phase (y-x) := by
  rw [temporal_phase_conj,←temporal_phase_add]
  congr 1
  ring

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem temporal_phase_continuous : Continuous phase := by
  unfold phase
  fun_prop

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem temporal_phase_lipschitz (x y:ℝ) : ‖phase x-phase y‖≤|x-y| := by
  have he:phase x-phase y=(phase (x-y)-1)*phase y:=by
    rw [sub_mul,one_mul,←temporal_phase_add]
    ring_nf
  rw [he,norm_mul,norm_phase,mul_one,phase,mul_comm (↑(x-y):ℂ)]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

section TemporalField
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
def temporalCorrelation (μ:Measure Ω) (E:ℝ→Ω→ℂ) (τ:ℝ) := cross μ (E 0) (E τ)

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
def temporalStationary (μ:Measure Ω) (E:ℝ→Ω→ℂ) : Prop :=
  (∀ t,MemLp (E t) 2 μ) ∧ ∀ t τ,cross μ (E t) (E (t+τ))=temporalCorrelation μ E τ

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
def finiteSpectralField {n:Type*} [Fintype n] (X:n→Ω→ℂ) (ω₀:ℝ) (ξ:n→ℝ) (t:ℝ) : Ω→ℂ :=
  fun ω=>∑ j,phase ((ω₀+ξ j)*t)*X j ω

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem finite_spectral_memLp {n:Type*} [Fintype n] (X:n→Ω→ℂ)
    (hX:∀ j,MemLp (X j) 2 μ) (ω₀:ℝ) (ξ:n→ℝ) (t:ℝ) :
    MemLp (finiteSpectralField X ω₀ ξ t) 2 μ :=
  memLp_finset_sum Finset.univ (fun j _ =>(hX j).const_mul _)

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem finite_spectral_cross {n:Type*} [Fintype n] (X:n→Ω→ℂ)
    (hX:∀ j,MemLp (X j) 2 μ) (hunc:∀ j k,j≠k→cross μ (X j) (X k)=0)
    (ω₀:ℝ) (ξ:n→ℝ) (t τ:ℝ) :
    cross μ (finiteSpectralField X ω₀ ξ t) (finiteSpectralField X ω₀ ξ (t+τ))=
      ∑ j,(intensity μ (X j):ℂ)*phase ((ω₀+ξ j)*τ) := by
  let N:Matrix n ℝ ℂ:=fun j s=>phase ((ω₀+ξ j)*s)
  have hK:coherence μ X=Matrix.diagonal (fun j=>(intensity μ (X j):ℂ)):=by
    ext j k
    change cross μ (X j) (X k)=_
    by_cases h:j=k
    · subst k
      rw [cross_self,Matrix.diagonal_apply_eq]
    · rw [hunc j k h,Matrix.diagonal_apply_ne _ h]
  have h:=congrArg (fun M:Matrix ℝ ℝ ℂ=>M t (t+τ)) (coherence_linear_outputs hX N)
  change cross μ (finiteSpectralField X ω₀ ξ t) (finiteSpectralField X ω₀ ξ (t+τ))=
    (Nᴴ*coherence μ X*N) t (t+τ) at h
  rw [h,hK,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  change conj (phase ((ω₀+ξ j)*t))*(intensity μ (X j):ℂ)*phase ((ω₀+ξ j)*(t+τ))=_
  rw [mul_comm (conj (phase ((ω₀+ξ j)*t))),mul_assoc,temporal_phase_difference]
  congr 2
  ring

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem finite_spectral_stationary {n:Type*} [Fintype n] (X:n→Ω→ℂ)
    (hX:∀ j,MemLp (X j) 2 μ) (hunc:∀ j k,j≠k→cross μ (X j) (X k)=0)
    (ω₀:ℝ) (ξ:n→ℝ) :
    temporalStationary μ (finiteSpectralField X ω₀ ξ) := by
  refine ⟨finite_spectral_memLp X hX ω₀ ξ,?_⟩
  intro t τ
  rw [temporalCorrelation,finite_spectral_cross X hX hunc ω₀ ξ t τ]
  simpa only [zero_add] using (finite_spectral_cross X hX hunc ω₀ ξ 0 τ).symm

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem finite_spectral_normalized_formula {n:Type*} [Fintype n] (X:n→Ω→ℂ)
    (hX:∀ j,MemLp (X j) 2 μ) (hunc:∀ j k,j≠k→cross μ (X j) (X k)=0)
    (I ω₀:ℝ) (hI:0<I) (hPower:∑ j,intensity μ (X j)=I) (ξ:n→ℝ) (τ:ℝ) :
    let E:=finiteSpectralField X ω₀ ξ
    let w:=fun j=>intensity μ (X j)/I
    temporalCorrelation μ E 0=(I:ℂ) ∧ (∀ j,0≤w j) ∧ (∑ j,w j)=1 ∧
    temporalCorrelation μ E τ=(I:ℂ)*phase (ω₀*τ)*∑ j,(w j:ℂ)*phase (ξ j*τ) := by
  dsimp only
  refine ⟨?_,fun j=>div_nonneg (intensity_nonneg _) hI.le,?_,?_⟩
  · unfold temporalCorrelation
    have h:=finite_spectral_cross X hX hunc ω₀ ξ 0 0
    simp [phase,←Complex.ofReal_sum,hPower] at h
    exact h
  · rw [←Finset.sum_div,hPower,div_self (ne_of_gt hI)]
  · unfold temporalCorrelation
    have h:=finite_spectral_cross X hX hunc ω₀ ξ 0 τ
    rw [zero_add] at h
    rw [h,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _=>?_
    rw [add_mul,temporal_phase_add,Complex.ofReal_div]
    have hn:(I:ℂ)≠0:=by exact_mod_cast ne_of_gt hI
    field_simp

end TemporalField


/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
def spectralCharacteristic (ν:Measure ℝ) (τ:ℝ) : ℂ := ∫ x,phase (x*τ) ∂ν

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem spectral_characteristic_integrable (ν:Measure ℝ) [IsFiniteMeasure ν] (τ:ℝ) :
    Integrable (fun x:ℝ=>phase (x*τ)) ν :=
  Integrable.of_bound ((temporal_phase_continuous.comp (continuous_id.mul continuous_const)).aestronglyMeasurable) 1
    (Eventually.of_forall fun x=>by rw [norm_phase])

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem spectral_characteristic_bound (ν:Measure ℝ) [IsProbabilityMeasure ν] (τ:ℝ) :
    ‖spectralCharacteristic ν τ‖≤1 := by
  unfold spectralCharacteristic
  calc
    _≤∫ x,‖phase (x*τ)‖ ∂ν:=norm_integral_le_integral_norm _
    _=_:=by simp [norm_phase]

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
def spectralDensityMeasure (p:ℝ→ℝ) : Measure ℝ :=
  volume.withDensity (fun x=>ENNReal.ofReal (p x))

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem spectral_density_probability (p:ℝ→ℝ) (hp:Integrable p volume)
    (hn:∀ x,0≤p x) (hm:(∫ x,p x)=1) : IsProbabilityMeasure (spectralDensityMeasure p) := by
  constructor
  rw [spectralDensityMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal hp (Eventually.of_forall hn),hm,ENNReal.ofReal_one]

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem spectral_characteristic_density (p:ℝ→ℝ) (hp:Measurable p) (hn:∀ x,0≤p x) (τ:ℝ) :
    spectralCharacteristic (spectralDensityMeasure p) τ=∫ x,(p x:ℂ)*phase (x*τ) := by
  unfold spectralCharacteristic spectralDensityMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (hp.ennreal_ofReal)
    (Eventually.of_forall fun x=>ENNReal.ofReal_lt_top) (fun x=>phase (x*τ))]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (hn x)]
  rfl

section RandomFrequency
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
def randomFrequencyField (I ω₀:ℝ) (D Θ:Ω→ℝ) (t:ℝ) : Ω→ℂ :=
  fun ω=>(Real.sqrt I:ℂ)*phase ((ω₀+D ω)*t+Θ ω)

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem random_frequency_memLp (I ω₀:ℝ) (D Θ:Ω→ℝ) (hD:Measurable D) (hΘ:Measurable Θ) (t:ℝ) :
    MemLp (randomFrequencyField I ω₀ D Θ t) 2 μ := by
  refine MemLp.of_bound ?_ (Real.sqrt I) ?_
  · exact (measurable_const.mul (temporal_phase_continuous.measurable.comp ((measurable_const.add hD).mul_const t |>.add hΘ))).aestronglyMeasurable
  · filter_upwards [] with x
    simp [randomFrequencyField,norm_phase,abs_of_nonneg (Real.sqrt_nonneg _)]

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem random_frequency_cross (I ω₀:ℝ) (hI:0≤I) (D Θ:Ω→ℝ) (hD:Measurable D) (t τ:ℝ) :
    cross μ (randomFrequencyField I ω₀ D Θ t) (randomFrequencyField I ω₀ D Θ (t+τ))=
      (I:ℂ)*phase (ω₀*τ)*spectralCharacteristic (Measure.map D μ) τ := by
  unfold cross spectralCharacteristic
  have hpoint (ω:Ω) : conj (randomFrequencyField I ω₀ D Θ t ω)*randomFrequencyField I ω₀ D Θ (t+τ) ω=
      ((I:ℂ)*phase (ω₀*τ))*phase (D ω*τ):=by
    unfold randomFrequencyField
    rw [map_mul,Complex.conj_ofReal]
    calc
      _=(↑(Real.sqrt I):ℂ)^2*(conj (phase ((ω₀+D ω)*t+Θ ω))*phase ((ω₀+D ω)*(t+τ)+Θ ω)):=by ring
      _=(I:ℂ)*phase ((ω₀+D ω)*τ):=by
        rw [temporal_phase_difference,←Complex.ofReal_pow,Real.sq_sqrt hI]
        congr 2
        ring
      _=_:=by rw [add_mul,temporal_phase_add,mul_assoc]
  rw [show (fun ω=>_)=(fun ω=>((I:ℂ)*phase (ω₀*τ))*phase (D ω*τ)) from funext hpoint]
  calc
    _=((I:ℂ)*phase (ω₀*τ))*(∫ ω,phase (D ω*τ) ∂μ):=integral_const_mul _ _
    _=_:=congrArg (((I:ℂ)*phase (ω₀*τ))*·) (integral_map hD.aemeasurable
      ((temporal_phase_continuous.comp (continuous_id.mul continuous_const)).aestronglyMeasurable)).symm

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem random_frequency_stationary (I ω₀:ℝ) (hI:0≤I) (D Θ:Ω→ℝ) (hD:Measurable D) (hΘ:Measurable Θ) :
    temporalStationary μ (randomFrequencyField I ω₀ D Θ) := by
  refine ⟨random_frequency_memLp I ω₀ D Θ hD hΘ,?_⟩
  intro t τ
  unfold temporalCorrelation
  rw [random_frequency_cross I ω₀ hI D Θ hD t τ]
  simpa only [zero_add] using (random_frequency_cross (μ:=μ) I ω₀ hI D Θ hD 0 τ).symm

end RandomFrequency

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
def uniformPhaseProbability : Measure ℝ :=
  (ENNReal.ofReal (1/(2*Real.pi))) • volume.restrict (Set.Icc 0 (2*Real.pi))

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem uniform_phase_probability : IsProbabilityMeasure uniformPhaseProbability := by
  constructor
  have hp:0<2*Real.pi:=by positivity
  simp only [uniformPhaseProbability,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc,sub_zero,smul_eq_mul]
  rw [←ENNReal.ofReal_mul (by positivity : 0≤1/(2*Real.pi)),div_mul_cancel₀ _ (ne_of_gt hp),ENNReal.ofReal_one]

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem spectral_density_actual_random_field (p:ℝ→ℝ) (hp:Measurable p) (hi:Integrable p volume)
    (hn:∀ x,0≤p x) (hm:(∫ x,p x)=1) (I ω₀:ℝ) (hI:0<I) :
    let ν:=spectralDensityMeasure p
    let μ:=ν.prod uniformPhaseProbability
    let E:=randomFrequencyField I ω₀ (Prod.fst:ℝ×ℝ→ℝ) Prod.snd
    IsProbabilityMeasure μ ∧ temporalStationary μ E ∧
    Measure.map Prod.fst μ=ν ∧ Measure.map Prod.snd μ=uniformPhaseProbability ∧
    (∀ τ,temporalCorrelation μ E τ=(I:ℂ)*phase (ω₀*τ)*∫ x,(p x:ℂ)*phase (x*τ)) := by
  dsimp only
  let ν:=spectralDensityMeasure p
  letI:IsProbabilityMeasure ν:=spectral_density_probability p hi hn hm
  letI:IsProbabilityMeasure uniformPhaseProbability:=uniform_phase_probability
  let μ:=ν.prod uniformPhaseProbability
  have hfst:Measure.map Prod.fst μ=ν:=by simp [μ]
  have hsnd:Measure.map Prod.snd μ=uniformPhaseProbability:=by simp [μ]
  refine ⟨inferInstance,random_frequency_stationary I ω₀ hI.le _ _ measurable_fst measurable_snd,hfst,hsnd,?_⟩
  intro τ
  rw [temporalCorrelation]
  have h:=random_frequency_cross (μ:=μ) I ω₀ hI.le (Prod.fst:ℝ×ℝ→ℝ) Prod.snd measurable_fst 0 τ
  rw [zero_add,hfst,spectral_characteristic_density p hp hn τ] at h
  exact h


/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
structure SpectralGrid (L h:ℝ) where
  assign : ℝ→ℝ
  measurable_assign : Measurable assign
  finite_range : (Set.range assign).Finite
  near : ∀ x,|x|≤L → |assign x-x|≤h
  outside : ∀ x,L < |x| → assign x=0

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
def gridSpectralMeasure {L h:ℝ} (G:SpectralGrid L h) (ν:Measure ℝ) : Measure ℝ :=
  Measure.map G.assign ν

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem grid_spectral_measure_prob {L h:ℝ} (G:SpectralGrid L h) (ν:Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (gridSpectralMeasure G ν) := by
  constructor
  rw [gridSpectralMeasure,Measure.map_apply G.measurable_assign MeasurableSet.univ,Set.preimage_univ,measure_univ]

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem grid_spectral_characteristic {L h:ℝ} (G:SpectralGrid L h) (ν:Measure ℝ) (τ:ℝ) :
    spectralCharacteristic (gridSpectralMeasure G ν) τ=∫ x,phase (G.assign x*τ) ∂ν := by
  unfold spectralCharacteristic gridSpectralMeasure
  exact integral_map G.measurable_assign.aemeasurable
    ((temporal_phase_continuous.comp (continuous_id.mul continuous_const)).aestronglyMeasurable)

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem grid_spectral_actual_finite_sum {L h:ℝ} (G:SpectralGrid L h) (ν:Measure ℝ) [IsProbabilityMeasure ν] (τ:ℝ) :
    let s:=G.finite_range.toFinset
    spectralCharacteristic (gridSpectralMeasure G ν) τ=
      ∑ j∈s,(ν.real (G.assign ⁻¹' {j}):ℂ)*phase (j*τ) := by
  dsimp only
  let s:=G.finite_range.toFinset
  have hmeas(j:ℝ):MeasurableSet (G.assign ⁻¹' {j}):=G.measurable_assign (measurableSet_singleton j)
  let F(j:ℝ):ℝ→ℂ:=(G.assign ⁻¹' {j}).indicator (fun _=>phase (j*τ))
  have hi(j:ℝ):Integrable (F j) ν:=(integrable_const _).indicator (hmeas j)
  have he:(fun x=>phase (G.assign x*τ))=fun x=>∑ j∈s,F j x:=by
    funext x
    have hm:G.assign x∈s:=G.finite_range.mem_toFinset.mpr ⟨x,rfl⟩
    rw [Finset.sum_eq_single_of_mem (G.assign x) hm]
    · simp [F]
    · intro j _ hj
      simp [F,Set.indicator_of_notMem (show x∉G.assign ⁻¹' {j} from Ne.symm hj)]
  rw [grid_spectral_characteristic,he,integral_finset_sum _ (fun j _=>hi j)]
  refine Finset.sum_congr rfl fun j _=>?_
  dsimp [F]
  rw [integral_indicator (hmeas j),integral_const]
  change (ν.restrict (G.assign ⁻¹' {j})).real Set.univ • phase (j*τ)=_
  rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
  rfl

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem grid_phase_pointwise_error {L h:ℝ} (G:SpectralGrid L h) (hh:0≤h) (x τ:ℝ) :
    ‖phase (G.assign x*τ)-phase (x*τ)‖≤
    |τ| * h+({x:ℝ | L < |x|}).indicator (fun _=>2) x := by
  by_cases hx:|x|≤L
  · have hn:x∉{x:ℝ|L < |x|}:=not_lt_of_ge hx
    rw [Set.indicator_of_notMem hn,add_zero]
    calc
      _≤|G.assign x*τ-x*τ|:=temporal_phase_lipschitz _ _
      _=|τ| * |G.assign x-x|:=by rw [←sub_mul,abs_mul,mul_comm]
      _≤_:=mul_le_mul_of_nonneg_left (G.near x hx) (abs_nonneg τ)
  · rw [Set.indicator_of_mem (show x∈{x:ℝ | L < |x|} from lt_of_not_ge hx)]
    have hd:‖phase (G.assign x*τ)-phase (x*τ)‖≤2:=by
      have hd:=norm_sub_le (phase (G.assign x*τ)) (phase (x*τ))
      rw [norm_phase,norm_phase] at hd
      norm_num at hd
      exact hd
    linarith [mul_nonneg (abs_nonneg τ) hh]

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem grid_spectral_error {L h:ℝ} (G:SpectralGrid L h) (hh:0≤h)
    (ν:Measure ℝ) [IsProbabilityMeasure ν] (τ:ℝ) :
    ‖spectralCharacteristic (gridSpectralMeasure G ν) τ-spectralCharacteristic ν τ‖≤
      |τ| * h+2*ν.real {x:ℝ | L < |x|} := by
  let S: Set ℝ := {x:ℝ|L < |x|}
  have hS:MeasurableSet S:=measurableSet_lt measurable_const measurable_id.abs
  have hi:Integrable (fun x=>phase (G.assign x*τ)) ν:=Integrable.of_bound
    ((temporal_phase_continuous.measurable.comp (G.measurable_assign.mul_const τ)).aestronglyMeasurable) 1
    (Eventually.of_forall fun x=>by rw [norm_phase])
  have hj:=spectral_characteristic_integrable ν τ
  let B:ℝ→ℝ:=fun x=>|τ| * h+S.indicator (fun _=>2) x
  have hB:Integrable B ν:=(integrable_const _).add ((integrable_const _).indicator hS)
  rw [grid_spectral_characteristic,spectralCharacteristic,←integral_sub hi hj]
  calc
    _≤∫ x,‖phase (G.assign x*τ)-phase (x*τ)‖ ∂ν:=norm_integral_le_integral_norm _
    _≤∫ x,B x ∂ν:=integral_mono (hi.sub hj).norm hB (fun x=>grid_phase_pointwise_error G hh x τ)
    _=_:=by
      unfold B
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hS),
        integral_const,probReal_univ,one_smul,integral_indicator hS,integral_const,
        Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
      change _=|τ| * h+2*ν.real S
      simp only [smul_eq_mul,Measure.real]
      ring

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem grid_spectral_convergence (ν:Measure ℝ) [IsProbabilityMeasure ν] (τ:ℝ)
    (L h:ℕ→ℝ) (G:∀ n,SpectralGrid (L n) (h n))
    (hL:Tendsto L atTop atTop) (hh:Tendsto h atTop (nhds 0)) :
    Tendsto (fun n=>spectralCharacteristic (gridSpectralMeasure (G n) ν) τ) atTop
      (nhds (spectralCharacteristic ν τ)) := by
  simp only [grid_spectral_characteristic]
  unfold spectralCharacteristic
  refine tendsto_integral_of_dominated_convergence (fun _=>1)
    (fun n=>(temporal_phase_continuous.measurable.comp ((G n).measurable_assign.mul_const τ)).aestronglyMeasurable)
    (integrable_const _) (fun n=>Eventually.of_forall fun x=>by simp [norm_phase]) ?_
  filter_upwards [] with x
  have hQ:Tendsto (fun n=>(G n).assign x) atTop (nhds x):=by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N,hN⟩:=eventually_atTop.mp (hL.eventually_ge_atTop |x|)
    obtain ⟨M,hM⟩:=Metric.tendsto_atTop.mp hh ε hε
    refine ⟨max N M,fun n hn=>?_⟩
    have hq:|((G n).assign x)-x|≤h n:=(G n).near x (hN n ((le_max_left _ _).trans hn))
    rw [Real.dist_eq]
    have hsmall:=hM n ((le_max_right _ _).trans hn)
    rw [Real.dist_eq,sub_zero] at hsmall
    exact hq.trans_lt ((le_abs_self _).trans_lt hsmall)
  exact ((temporal_phase_continuous.comp (continuous_id.mul continuous_const)).continuousAt.tendsto).comp hQ


/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
def floorSpectralAssign (L h:ℝ) (x:ℝ) : ℝ :=
  if |x|≤L then (⌊(x+L)/h⌋:ℤ)*h-L else 0

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem floor_spectral_assign_measurable (L h:ℝ) : Measurable (floorSpectralAssign L h) := by
  unfold floorSpectralAssign
  apply Measurable.ite (measurableSet_le measurable_id.abs measurable_const)
  · exact (((measurable_of_countable (fun z:ℤ=>(z:ℝ))).comp (Int.measurable_floor.comp ((measurable_id.add_const L).div_const h))).mul_const h).sub_const L
  · exact measurable_const

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem floor_spectral_assign_finite (L h:ℝ) (hh:0<h) :
    (Set.range (floorSpectralAssign L h)).Finite := by
  let K:Set ℤ:=Set.Icc 0 ⌊(2*L)/h⌋
  have hK:K.Finite:=Set.finite_Icc _ _
  let F:ℤ→ℝ:=fun z=>(z:ℝ)*h-L
  apply ((hK.image F).union (Set.finite_singleton 0)).subset
  rintro y ⟨x,rfl⟩
  by_cases hx:|x|≤L
  · left
    rw [floorSpectralAssign,if_pos hx]
    refine ⟨⌊(x+L)/h⌋,?_,rfl⟩
    obtain ⟨hl,hu⟩:=abs_le.mp hx
    exact ⟨Int.floor_nonneg.mpr (div_nonneg (by linarith) hh.le),
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hh.le)⟩
  · right
    simp [floorSpectralAssign,hx]

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem floor_spectral_assign_cell (L h:ℝ) (hh:0<h) (x:ℝ) (hx:|x|≤L) :
    -L≤floorSpectralAssign L h x ∧ floorSpectralAssign L h x≤x ∧
      x < floorSpectralAssign L h x+h := by
  rw [floorSpectralAssign,if_pos hx]
  have h1:= (le_div_iff₀ hh).mp (Int.floor_le ((x+L)/h))
  have h2:= (div_lt_iff₀ hh).mp (Int.lt_floor_add_one ((x+L)/h))
  have h0:0≤(⌊(x+L)/h⌋:ℤ):=Int.floor_nonneg.mpr (div_nonneg (by linarith [(abs_le.mp hx).1]) hh.le)
  have h0':(0:ℝ)≤(⌊(x+L)/h⌋:ℤ):=by exact_mod_cast h0
  exact ⟨by nlinarith [mul_nonneg h0' hh.le],by linarith,by nlinarith⟩

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
def floorSpectralGrid (L h:ℝ) (hh:0<h) : SpectralGrid L h where
  assign:=floorSpectralAssign L h
  measurable_assign:=floor_spectral_assign_measurable L h
  finite_range:=floor_spectral_assign_finite L h hh
  near:=fun x hx=>by
    obtain ⟨_,hl,hu⟩:=floor_spectral_assign_cell L h hh x hx
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  outside:=fun x hx=>by simp [floorSpectralAssign,not_le_of_gt hx]

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem spectral_density_tail_mass (p:ℝ→ℝ) (hi:Integrable p volume)
    (hn:∀ x,0≤p x) (L:ℝ) :
    (spectralDensityMeasure p).real {x:ℝ|L < |x|}=∫ x in {x:ℝ|L < |x|},p x := by
  let S:Set ℝ:={x:ℝ|L < |x|}
  have hS:MeasurableSet S:=measurableSet_lt measurable_const measurable_id.abs
  have hInt:Integrable p (volume.restrict S):=hi.restrict
  rw [Measure.real,spectralDensityMeasure,withDensity_apply _ hS,
    ←ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hn),
    ENNReal.toReal_ofReal (integral_nonneg hn)]

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem spectral_density_grid_error (p:ℝ→ℝ) (hp:Integrable p volume)
    (hn:∀ x,0≤p x) (hm:(∫ x,p x)=1) (L h:ℝ) (hh:0≤h) (G:SpectralGrid L h) (τ:ℝ) :
    ‖spectralCharacteristic (gridSpectralMeasure G (spectralDensityMeasure p)) τ-
      spectralCharacteristic (spectralDensityMeasure p) τ‖≤|τ| * h+2*(∫ x in {x:ℝ|L < |x|},p x) := by
  letI:IsProbabilityMeasure (spectralDensityMeasure p):=spectral_density_probability p hp hn hm
  simpa only [spectral_density_tail_mass p hp hn L] using grid_spectral_error G hh (spectralDensityMeasure p) τ

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem spectral_density_grid_convergence (p:ℝ→ℝ) (hpm:Measurable p) (hp:Integrable p volume)
    (hn:∀ x,0≤p x) (hm:(∫ x,p x)=1) (L h:ℕ→ℝ) (G:∀ n,SpectralGrid (L n) (h n))
    (hL:Tendsto L atTop atTop) (hh:Tendsto h atTop (nhds 0)) (τ:ℝ) :
    Tendsto (fun n=>spectralCharacteristic (gridSpectralMeasure (G n) (spectralDensityMeasure p)) τ) atTop
      (nhds (∫ x,(p x:ℂ)*phase (x*τ))) := by
  letI:IsProbabilityMeasure (spectralDensityMeasure p):=spectral_density_probability p hp hn hm
  rw [←spectral_characteristic_density p hpm hn τ]
  exact grid_spectral_convergence (spectralDensityMeasure p) τ L h G hL hh


/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem spectral_characteristic_zero (ν:Measure ℝ) [IsProbabilityMeasure ν] :
    spectralCharacteristic ν 0=1 := by
  simp [spectralCharacteristic,phase]

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem grid_spectral_actual_weights {L h:ℝ} (G:SpectralGrid L h) (ν:Measure ℝ) [IsProbabilityMeasure ν] :
    let s:=G.finite_range.toFinset
    (∀ j∈s,0≤ν.real (G.assign ⁻¹' {j})) ∧ (∑ j∈s,ν.real (G.assign ⁻¹' {j}))=1 := by
  letI:IsProbabilityMeasure (gridSpectralMeasure G ν):=grid_spectral_measure_prob G ν
  dsimp only
  refine ⟨fun j _=>ENNReal.toReal_nonneg,?_⟩
  have h:=grid_spectral_actual_finite_sum G ν 0
  dsimp only at h
  rw [spectral_characteristic_zero] at h
  simp [phase,←Complex.ofReal_sum] at h
  exact_mod_cast h.symm

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem spectral_density_random_phase_independent (p:ℝ→ℝ) (hp:Integrable p volume)
    (hn:∀ x,0≤p x) (hm:(∫ x,p x)=1) :
    IndepFun (Prod.fst:ℝ×ℝ→ℝ) Prod.snd ((spectralDensityMeasure p).prod uniformPhaseProbability) := by
  let ν:=spectralDensityMeasure p
  letI:IsProbabilityMeasure ν:=spectral_density_probability p hp hn hm
  letI:IsProbabilityMeasure uniformPhaseProbability:=uniform_phase_probability
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
  change Measure.map id (ν.prod uniformPhaseProbability)=_
  simp [ν]

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem spectral_density_tail_tendsto_zero (p:ℝ→ℝ) (hp:Measurable p) (hi:Integrable p volume)
    (L:ℕ→ℝ) (hL:Tendsto L atTop atTop) :
    Tendsto (fun n=>∫ x in {x:ℝ|L n < |x|},p x) atTop (nhds 0) := by
  let S(n:ℕ):Set ℝ:={x:ℝ|L n < |x|}
  have hS(n:ℕ):MeasurableSet (S n):=measurableSet_lt measurable_const measurable_id.abs
  have he (n:ℕ):(∫ x in S n,p x)=∫ x,(S n).indicator p x:= (integral_indicator (hS n)).symm
  change Tendsto (fun n=>∫ x in S n,p x) atTop (nhds 0)
  simp only [he]
  have h:=tendsto_integral_of_dominated_convergence (μ:=volume)
    (F:=fun n=>(S n).indicator p) (f:=fun _=>0) (fun x=>‖p x‖)
    (fun n=>(hp.indicator (hS n)).aestronglyMeasurable) hi.norm
    (fun n=>Eventually.of_forall fun x=>by
      change ‖(S n).indicator p x‖≤‖p x‖
      by_cases hx:x∈S n
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx,norm_zero];exact norm_nonneg _)
    (Eventually.of_forall fun x=>by
      have hh:∀ᶠ n in atTop, (S n).indicator p x=0:=(hL.eventually_ge_atTop |x|).mono
        fun n hn=>Set.indicator_of_notMem (show x∉S n from not_lt_of_ge hn) _
      have heq:(fun _ : ℕ => (0:ℝ)) =ᶠ[atTop] (fun n=>(S n).indicator p x):=hh.mono fun n h=>h.symm
      exact tendsto_const_nhds.congr' heq)
  simpa using h

/-- Math Workspace anchor: h-2f165f9e6803b208。真实有限/连续时间随机谱、概率推前、离散格误差与实际积分收敛。 -/
theorem spectral_density_carrier_limit (p:ℝ→ℝ) (hpm:Measurable p) (hp:Integrable p volume)
    (hn:∀ x,0≤p x) (hm:(∫ x,p x)=1) (L h:ℕ→ℝ) (G:∀ n,SpectralGrid (L n) (h n))
    (hL:Tendsto L atTop atTop) (hh:Tendsto h atTop (nhds 0)) (I ω₀ τ:ℝ) :
    Tendsto (fun n=>(I:ℂ)*phase (ω₀*τ)*spectralCharacteristic (gridSpectralMeasure (G n) (spectralDensityMeasure p)) τ)
      atTop (nhds ((I:ℂ)*phase (ω₀*τ)*∫ x,(p x:ℂ)*phase (x*τ))) :=
  tendsto_const_nhds.mul (spectral_density_grid_convergence p hpm hp hn hm L h G hL hh τ)

end MathLibrary.OpticalCoherence
