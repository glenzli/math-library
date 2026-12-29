import MathLibrary.OpticalCoherence.BinomialCenterStirlingCorrection
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory ProbabilityTheory Filter Set unitInterval
open scoped ENNReal NNReal Topology ProbabilityTheory unitInterval
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

section Actual
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-7dbabb95619a6bdf。真实Bernoulli高阶标准化累积量与两标准差中心窗。 -/
theorem bernoulli_actual_standardized_cumulant_bounds (hp:Summable p)
    (hD:0<(∑' j,bernoulliSpectralVariance p j)) :
    let D:=∑' j,bernoulliSpectralVariance p j
    |iteratedDeriv 3 (bernoulliActualCumulant μ X) 0 / (D*Real.sqrt D)|≤1/Real.sqrt D ∧
    |iteratedDeriv 4 (bernoulliActualCumulant μ X) 0 / D^2|≤1/D := by
  dsimp only
  let D:=∑' j,bernoulliSpectralVariance p j
  have hs:0<Real.sqrt D:=Real.sqrt_pos_of_pos hD
  rw [bernoulli_actual_cumulant_eq_series h hp]
  obtain ⟨h3,h4⟩:=bernoulli_cumulant_series_zero_bounds p hp h.p_nonneg h.p_le_one
  have h3':|iteratedDeriv 3 (bernoulliCumulantSeries p) 0|≤D:=h3
  have h4':|iteratedDeriv 4 (bernoulliCumulantSeries p) 0|≤D:=h4
  rw [abs_div,abs_of_pos (mul_pos hD hs),abs_div,abs_of_pos (sq_pos_of_pos hD)]
  constructor
  · calc
      _≤D/(D*Real.sqrt D):=div_le_div_of_nonneg_right h3' (by positivity)
      _=_:=by change D/(D*Real.sqrt D)=1/Real.sqrt D;field_simp [ne_of_gt (show 0<D from hD)]
  · calc
      _≤D/D^2:=div_le_div_of_nonneg_right h4' (by positivity)
      _=_:=by change D/D^2=1/D;field_simp

end Actual

section Family
variable {Ω:Type*} [MeasurableSpace Ω] (μ:ℝ→Measure Ω) [∀ c,IsProbabilityMeasure (μ c)]
variable (X:ℝ→ℕ→Ω→ℝ) (p:ℝ→ℕ→ℝ)
variable (h:∀ c,IndependentBernoulliSpectrum (μ c) (X c) (p c)) (hp:∀ c,Summable (p c))
include h hp

/-- Math Workspace anchor: h-7dbabb95619a6bdf。真实Bernoulli高阶标准化累积量与两标准差中心窗。 -/
theorem bernoulli_log_variance_standardized_rates (C:ℝ)
    (hb:∀ᶠ c:ℝ in atTop,|(∑' j,bernoulliSpectralVariance (p c) j)-(Real.pi⁻¹)^2*Real.log (2*c)|≤C) :
    let D:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
    let K:=fun c=>bernoulliActualCumulant (μ c) (X c)
    (∀ᶠ c:ℝ in atTop, |iteratedDeriv 3 (K c) 0 / (D c*Real.sqrt (D c))|≤2*Real.pi/Real.sqrt (Real.log c) ∧
      |iteratedDeriv 4 (K c) 0 / (D c)^2|≤4*Real.pi^2/Real.log c) ∧
    Tendsto (fun c=>iteratedDeriv 3 (K c) 0 / (D c*Real.sqrt (D c))) atTop (𝓝 0) ∧
    Tendsto (fun c=>iteratedDeriv 4 (K c) 0 / (D c)^2) atTop (𝓝 0) := by
  dsimp only
  let D:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
  let K:=fun c=>bernoulliActualCumulant (μ c) (X c)
  obtain ⟨hD,hR⟩:=sinc_variance_asymptotic_consequences D C hb
  have hL:∀ᶠ c:ℝ in atTop, (1/2:ℝ)<Real.sqrt (D c)/(Real.pi⁻¹*Real.sqrt (Real.log (2*c))) :=
    (tendsto_order.mp hR).1 _ (by norm_num)
  have hbd:∀ᶠ c:ℝ in atTop, 0<D c ∧ 0<Real.log c ∧ Real.sqrt (Real.log c)≤2*Real.pi*Real.sqrt (D c) :=by
    filter_upwards [hL,hD.eventually_ge_atTop 1,eventually_ge_atTop 2] with c hL hD hc
    have hlog:0<Real.log c:=Real.log_pos (by linarith)
    have hlog2:Real.log c≤Real.log (2*c):=Real.log_le_log (by linarith) (by linarith)
    have hden:0<Real.pi⁻¹*Real.sqrt (Real.log (2*c)):=mul_pos (inv_pos.mpr Real.pi_pos) (Real.sqrt_pos_of_pos (hlog.trans_le hlog2))
    have hR':(1/2:ℝ)*(Real.pi⁻¹*Real.sqrt (Real.log (2*c)))<Real.sqrt (D c):=(lt_div_iff₀ hden).mp hL
    have hR'':Real.sqrt (Real.log (2*c))≤2*Real.pi*Real.sqrt (D c):=by
      have hh:=mul_le_mul_of_nonneg_left hR'.le (show 0≤2*Real.pi by positivity)
      have he:2*Real.pi*(1/2*(Real.pi⁻¹*Real.sqrt (Real.log (2*c))))=Real.sqrt (Real.log (2*c)) :=by field_simp
      exact he ▸ hh
    exact ⟨by linarith,hlog,(Real.sqrt_le_sqrt hlog2).trans hR''⟩
  have hrates:∀ᶠ c:ℝ in atTop, |iteratedDeriv 3 (K c) 0 / (D c*Real.sqrt (D c))|≤2*Real.pi/Real.sqrt (Real.log c) ∧
      |iteratedDeriv 4 (K c) 0 / (D c)^2|≤4*Real.pi^2/Real.log c :=by
    filter_upwards [hbd] with c hc
    obtain ⟨h3,h4⟩:=bernoulli_actual_standardized_cumulant_bounds (h c) (hp c) hc.1
    have hs:0<Real.sqrt (D c):=Real.sqrt_pos_of_pos hc.1
    have hl:0<Real.sqrt (Real.log c):=Real.sqrt_pos_of_pos hc.2.1
    have hratio:1/Real.sqrt (D c)≤2*Real.pi/Real.sqrt (Real.log c):=by
      apply (div_le_div_iff₀ hs hl).mpr
      simpa using hc.2.2
    have hsq:1/D c≤4*Real.pi^2/Real.log c:=by
      have hh:=pow_le_pow_left₀ (by positivity : 0≤1/Real.sqrt (D c)) hratio 2
      rw [div_pow,div_pow,Real.sq_sqrt hc.1.le,Real.sq_sqrt hc.2.1.le] at hh
      convert hh using 1 <;> ring_nf
    exact ⟨h3.trans hratio,h4.trans hsq⟩
  have hlog:Tendsto (fun c:ℝ=>Real.log c) atTop atTop:=Real.tendsto_log_atTop
  have hz3:Tendsto (fun c:ℝ=>2*Real.pi/Real.sqrt (Real.log c)) atTop (𝓝 0):=by
    have hh:=tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hlog)
    simpa [div_eq_mul_inv] using hh.const_mul (2*Real.pi)
  have hz4:Tendsto (fun c:ℝ=>4*Real.pi^2/Real.log c) atTop (𝓝 0):=by
    have hh:=tendsto_inv_atTop_zero.comp hlog
    simpa [div_eq_mul_inv] using hh.const_mul (4*Real.pi^2)
  refine ⟨hrates,?_,?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) (hrates.mono fun c hc=>hc.1) hz3
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) (hrates.mono fun c hc=>hc.2) hz4

end Family


/-- Math Workspace anchor: h-7dbabb95619a6bdf。真实Bernoulli高阶标准化累积量与两标准差中心窗。 -/
theorem standardGaussian_raw_moments_1_to_4 :
    (∫ x:ℝ,x ∂gaussianReal 0 1)=0 ∧ (∫ x:ℝ,x^2 ∂gaussianReal 0 1)=1 ∧
    (∫ x:ℝ,x^3 ∂gaussianReal 0 1)=0 ∧ (∫ x:ℝ,x^4 ∂gaussianReal 0 1)=3 := by
  let f:=fun t:ℝ=>Real.exp (t^2/2)
  let f1:=fun t:ℝ=>t*f t
  let f2:=fun t:ℝ=>(1+t^2)*f t
  let f3:=fun t:ℝ=>(3*t+t^3)*f t
  let f4:=fun t:ℝ=>(3+6*t^2+t^4)*f t
  have hF(t:ℝ):HasDerivAt f (f1 t) t:=by
    unfold f f1
    have h1:=((hasDerivAt_id t).pow 2).div_const (2:ℝ)
    convert h1.exp using 1
    simp only [id_eq,Pi.pow_apply]
    unfold f
    ring_nf
  have hF1(t:ℝ):HasDerivAt f1 (f2 t) t:=by
    convert (hasDerivAt_id t).mul (hF t) using 1
    unfold f1 f2
    simp only [id_eq]
    ring
  have hF2(t:ℝ):HasDerivAt f2 (f3 t) t:=by
    convert (((hasDerivAt_id t).pow 2).const_add 1).mul (hF t) using 1
    unfold f1 f3
    simp only [id_eq,Pi.pow_apply]
    ring
  have hF3(t:ℝ):HasDerivAt f3 (f4 t) t:=by
    convert (((hasDerivAt_id t).const_mul 3).add ((hasDerivAt_id t).pow 3)).mul (hF t) using 1
    unfold f1 f4
    simp only [id_eq,Pi.pow_apply,Pi.add_apply]
    ring
  have hd1:iteratedDeriv 1 f=f1:=by
    rw [show (1:ℕ)=0+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero]
    funext t;exact (hF t).deriv
  have hd2:iteratedDeriv 2 f=f2:=by
    rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,hd1]
    funext t;exact (hF1 t).deriv
  have hd3:iteratedDeriv 3 f=f3:=by
    rw [show (3:ℕ)=2+1 by decide,iteratedDeriv_succ,hd2]
    funext t;exact (hF2 t).deriv
  have hd4:iteratedDeriv 4 f=f4:=by
    rw [show (4:ℕ)=3+1 by decide,iteratedDeriv_succ,hd3]
    funext t;exact (hF3 t).deriv
  have hmgf:mgf (fun x:ℝ=>x) (gaussianReal 0 1)=f:=by
    rw [mgf_fun_id_gaussianReal]
    funext t
    simp [f]
  have hm(k:ℕ):iteratedDeriv k f 0=∫ x:ℝ,x^k ∂gaussianReal 0 1:=by
    rw [←hmgf,iteratedDeriv_mgf_zero (by simp)]
    rfl
  have h2:=hm 2
  have h3:=hm 3
  have h4:=hm 4
  rw [hd2] at h2
  rw [hd3] at h3
  rw [hd4] at h4
  norm_num [f,f2,f3,f4] at h2 h3 h4
  exact ⟨integral_id_gaussianReal,h2.symm,h3.symm,h4.symm⟩

/-- Math Workspace anchor: h-7dbabb95619a6bdf。真实Bernoulli高阶标准化累积量与两标准差中心窗。 -/
def gaussianFourMomentAtomic : Measure ℝ :=
    ((1/6:ℝ≥0):ℝ≥0∞) • Measure.dirac (-Real.sqrt 3) + ((2/3:ℝ≥0):ℝ≥0∞) • Measure.dirac 0 + ((1/6:ℝ≥0):ℝ≥0∞) • Measure.dirac (Real.sqrt 3)

/-- Math Workspace anchor: h-7dbabb95619a6bdf。真实Bernoulli高阶标准化累积量与两标准差中心窗。 -/
instance gaussian_four_moment_atomic_prob : IsProbabilityMeasure gaussianFourMomentAtomic := by
  constructor
  unfold gaussianFourMomentAtomic
  simp only [Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem,Set.mem_univ,smul_eq_mul,mul_one]
  rw [←ENNReal.coe_add,←ENNReal.coe_add]
  norm_num

/-- Math Workspace anchor: h-7dbabb95619a6bdf。真实Bernoulli高阶标准化累积量与两标准差中心窗。 -/
theorem gaussianFourMomentAtomic_integral (k:ℕ) :
    (∫ x:ℝ,x^k ∂gaussianFourMomentAtomic)=(1/6:ℝ)*(-Real.sqrt 3)^k+(2/3:ℝ)*(0:ℝ)^k+(1/6:ℝ)*(Real.sqrt 3)^k := by
  unfold gaussianFourMomentAtomic
  have hi(x:ℝ):Integrable (fun y:ℝ=>y^k) (Measure.dirac x):=integrable_dirac (by simp)
  rw [integral_add_measure,integral_add_measure]
  · rw [integral_smul_measure,integral_smul_measure,integral_smul_measure,integral_dirac,integral_dirac,integral_dirac]
    norm_num
  · exact (hi _).smul_measure ENNReal.coe_ne_top
  · exact (hi _).smul_measure ENNReal.coe_ne_top
  · exact ((hi _).smul_measure ENNReal.coe_ne_top).add_measure ((hi _).smul_measure ENNReal.coe_ne_top)
  · exact (hi _).smul_measure ENNReal.coe_ne_top

/-- Math Workspace anchor: h-7dbabb95619a6bdf。真实Bernoulli高阶标准化累积量与两标准差中心窗。 -/
theorem gaussianFourMomentAtomic_first_four_and_ne :
    (∫ x:ℝ,x ∂gaussianFourMomentAtomic)=(∫ x:ℝ,x ∂gaussianReal 0 1) ∧
    (∫ x:ℝ,x^2 ∂gaussianFourMomentAtomic)=(∫ x:ℝ,x^2 ∂gaussianReal 0 1) ∧
    (∫ x:ℝ,x^3 ∂gaussianFourMomentAtomic)=(∫ x:ℝ,x^3 ∂gaussianReal 0 1) ∧
    (∫ x:ℝ,x^4 ∂gaussianFourMomentAtomic)=(∫ x:ℝ,x^4 ∂gaussianReal 0 1) ∧
    gaussianFourMomentAtomic≠gaussianReal 0 1 := by
  obtain ⟨h1,h2,h3,h4⟩:=standardGaussian_raw_moments_1_to_4
  have hs:Real.sqrt 3 ^ 2=3:=Real.sq_sqrt (by norm_num)
  have hpos:0<Real.sqrt 3:=by positivity
  constructor
  · rw [h1]
    have hh:=gaussianFourMomentAtomic_integral 1
    simp only [pow_one] at hh
    rw [hh]
    ring
  constructor
  · rw [gaussianFourMomentAtomic_integral,h2,neg_pow,hs]
    norm_num
  constructor
  · rw [gaussianFourMomentAtomic_integral,h3]
    ring
  constructor
  · have hs4:Real.sqrt 3 ^ 4=9:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,hs];norm_num
    rw [gaussianFourMomentAtomic_integral,h4,neg_pow,hs4]
    norm_num
  · intro he
    haveI:NoAtoms (gaussianReal 0 1):=noAtoms_gaussianReal (by norm_num)
    have hz:(gaussianReal 0 1) {0}=0:=measure_singleton 0
    rw [←he] at hz
    have hz':gaussianFourMomentAtomic {0}=((2/3:ℝ≥0):ℝ≥0∞):=by
      unfold gaussianFourMomentAtomic
      simp [Measure.dirac_apply' _ (measurableSet_singleton _),hpos.ne',neg_ne_zero.mpr hpos.ne']
    rw [hz'] at hz
    norm_num at hz


/-- Math Workspace anchor: h-4963772a3a9c4152。真实Bernoulli高阶标准化累积量与两标准差中心窗。 -/
theorem standardGaussian_window_probability :
    (gaussianReal 0 1).real (Icc (-2:ℝ) 2)=cdf (gaussianReal 0 1) 2-cdf (gaussianReal 0 1) (-2) ∧
    (gaussianReal 0 1).real (Icc (-2:ℝ) 2)=2*cdf (gaussianReal 0 1) 2-1 := by
  let ν:=gaussianReal 0 1
  haveI : NoAtoms ν:=noAtoms_gaussianReal (by norm_num)
  have ha(x:ℝ):∀ᵐ y ∂ν,y≠x:=by
    rw [ae_iff]
    simp
  have hcc:ν.real (Icc (-2:ℝ) 2)=ν.real (Ioc (-2:ℝ) 2):=by
    apply measureReal_congr
    filter_upwards [ha (-2)] with x hx
    change ((-2:ℝ)≤x ∧ x≤2)=((-2:ℝ)<x ∧ x≤2)
    exact propext (and_congr_left (fun _=>le_iff_lt_or_eq.trans (or_iff_left (Ne.symm hx))))
  have hcd:ν.real (Ioc (-2:ℝ) 2)=cdf ν 2-cdf ν (-2):=by
    have he:ν (Ioc (-2:ℝ) 2)=ENNReal.ofReal (cdf ν 2-cdf ν (-2)):=
      (congrArg (fun η:Measure ℝ=>η (Ioc (-2:ℝ) 2)) (measure_cdf ν).symm).trans ((cdf ν).measure_Ioc _ _)
    rw [measureReal_def,he,ENNReal.toReal_ofReal (sub_nonneg.mpr ((monotone_cdf ν) (show (-2:ℝ)≤2 by norm_num)))]
  have hsym:ν.map (fun x:ℝ=> -x)=ν:=by unfold ν;rw [gaussianReal_map_neg,neg_zero]
  have hs:ν.real (Iic (-2:ℝ))=ν.real (Ici (2:ℝ)):=by
    unfold Measure.real
    have hmap:ν (Iic (-2:ℝ))=(ν.map (fun x:ℝ=>-x)) (Iic (-2:ℝ)):=by rw [hsym]
    have hpre:(fun x:ℝ=> -x) ⁻¹' Iic (-2:ℝ)=Ici (2:ℝ):=by
      ext x
      simp only [mem_preimage,mem_Iic,mem_Ici]
      constructor <;> intro hh <;> linarith
    rw [hmap,Measure.map_apply (by fun_prop) measurableSet_Iic,hpre]
  have hio:ν.real (Iio (2:ℝ))=ν.real (Iic (2:ℝ)):=by
    apply measureReal_congr
    filter_upwards [ha 2] with x hx
    change (x<(2:ℝ))=(x≤(2:ℝ))
    exact propext (le_iff_lt_or_eq.trans (or_iff_left hx)).symm
  have hc:=measureReal_add_measureReal_compl (μ:=ν) (s:=Iio (2:ℝ)) measurableSet_Iio
  rw [compl_Iio,hio,probReal_univ] at hc
  have hPhi:cdf ν (-2)=1-cdf ν 2:=by rw [ProbabilityTheory.cdf_eq_real,ProbabilityTheory.cdf_eq_real,hs];linarith
  change ν.real (Icc (-2:ℝ) 2)=_ ∧ _
  refine ⟨hcc.trans hcd,?_⟩
  rw [hcc,hcd,hPhi]
  ring

section WindowActual
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-4963772a3a9c4152。真实Bernoulli高阶标准化累积量与两标准差中心窗。 -/
theorem bernoulli_center_window_chebyshev (hp:Summable p) :
    let D:=∑' j,bernoulliSpectralVariance p j
    μ.real {ω| |bernoulliCenteredCount X p ω|≤2*Real.sqrt D}≥3/4 := by
  dsimp only
  let D:=∑' j,bernoulliSpectralVariance p j
  let S:=∑' j,p j
  let N:=bernoulliSpectralTotal X
  let E: Set Ω:={ω| |N ω-S|≤2*Real.sqrt D}
  have hAe:∀ᵐ ω ∂μ, (bernoulliSpectralTotalNat X ω:ℝ)=N ω:=by
    filter_upwards [bernoulli_total_nat_eq_ncard_ae h hp,bernoulli_spectral_total_ncard_ae h hp] with ω hn ht
    change (bernoulliSpectralTotalNat X ω:ℝ)=bernoulliSpectralTotal X ω
    rw [hn.2,ht.2]
  have hEq:μ.real {ω| |bernoulliCenteredCount X p ω|≤2*Real.sqrt D}=μ.real E:=by
    apply measureReal_congr
    filter_upwards [hAe] with ω he
    change (|bernoulliCenteredCount X p ω|≤2*Real.sqrt D)=(|N ω-S|≤2*Real.sqrt D)
    rw [bernoulliCenteredCount,he]
  change μ.real {ω| |bernoulliCenteredCount X p ω|≤2*Real.sqrt D}≥3/4
  rw [hEq]
  have hv:Var[N;μ]=D:=bernoulli_spectral_total_variance h hp
  have hm:(∫ ω,N ω ∂μ)=S:=bernoulli_spectral_total_mean h hp
  have hLp:=bernoulli_spectral_total_memLp h hp
  have hD:0≤D:=tsum_nonneg (bernoulli_spectral_variance_nonneg h)
  have hE:NullMeasurableSet E μ:=by
    have hk:AEMeasurable (fun ω=>|N ω-S|) μ:=((bernoulli_spectral_total_aemeasurable h hp).sub_const _).abs
    exact hk.nullMeasurableSet_preimage measurableSet_Iic
  rcases hD.eq_or_lt with hD0|hD0
  · have hz:eVar[N;μ]=0:=by rw [←hLp.ofReal_variance_eq,hv,←hD0,ENNReal.ofReal_zero]
    have hae: N=ᵐ[μ] fun _=>S:=by
      have hh: N=ᵐ[μ] fun _=>(∫ ω,N ω ∂μ):=(evariance_eq_zero_iff (bernoulli_spectral_total_aemeasurable h hp)).mp hz
      rw [hm] at hh
      exact hh
    have hA:∀ᵐ ω ∂μ,ω∈E:=by
      filter_upwards [hae] with ω he
      change |N ω-S|≤2*Real.sqrt D
      rw [he,sub_self,abs_zero,←hD0,Real.sqrt_zero,mul_zero]
    have hP:= (ae_iff_measure_eq hE).mp hA
    change μ.real E≥3/4
    rw [measureReal_def,hP,measure_univ,ENNReal.toReal_one]
    norm_num
  · have ht:0<2*Real.sqrt D:=by positivity
    have hCh:=meas_ge_le_variance_div_sq hLp ht
    rw [hv,hm,mul_pow,Real.sq_sqrt hD] at hCh
    have he:D/(2^2*D)=1/4:=by field_simp;norm_num
    rw [he] at hCh
    have hBound:μ.real {ω|2*Real.sqrt D≤|N ω-S|}≤1/4:=by
      unfold Measure.real
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hCh).trans_eq (ENNReal.toReal_ofReal (by norm_num))
    have hsub:Eᶜ⊆{ω|2*Real.sqrt D≤|N ω-S|}:=by
      intro ω hω
      change ¬ |N ω-S|≤2*Real.sqrt D at hω
      exact (lt_of_not_ge hω).le
    have hC:μ.real Eᶜ≤1/4:=(measureReal_mono hsub).trans hBound
    have htot:=measureReal_add_measureReal_compl₀ hE
    rw [probReal_univ] at htot
    change μ.real E≥3/4
    linarith

end WindowActual

section WindowFamily
variable {Ω:Type*} [MeasurableSpace Ω] (μ:ℝ→Measure Ω) [∀ c,IsProbabilityMeasure (μ c)]
variable (X:ℝ→ℕ→Ω→ℝ) (p:ℝ→ℕ→ℝ)
variable (h:∀ c,IndependentBernoulliSpectrum (μ c) (X c) (p c)) (hp:∀ c,Summable (p c))
include h hp

/-- Math Workspace anchor: h-4963772a3a9c4152。真实Bernoulli高阶标准化累积量与两标准差中心窗。 -/
theorem bernoulli_source_ex335 (C:ℝ)
    (hb:∀ᶠ c:ℝ in atTop,|(∑' j,bernoulliSpectralVariance (p c) j)-(Real.pi⁻¹)^2*Real.log (2*c)|≤C) :
    let D:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
    let P:=fun c=>(μ c).real {ω| |bernoulliCenteredCount (X c) (p c) ω|≤2*Real.sqrt (D c)}
    Tendsto P atTop (𝓝 (2*cdf (gaussianReal 0 1) 2-1)) ∧ ∀ c,3/4≤P c := by
  dsimp only
  let D:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
  let Z:=fun c=>bernoulliNormalizedCount (X c) (p c)
  let ν:=gaussianReal 0 1
  have hD: Tendsto D atTop atTop:=(sinc_variance_asymptotic_consequences D C hb).1
  have hCLT:=bernoulli_spectral_count_clt μ X p h hp hD
  let U:Set ℝ:=Icc (-2:ℝ) 2
  haveI:NoAtoms ν:=noAtoms_gaussianReal (by norm_num)
  have hFront:ν (frontier U)=0:=by
    unfold U
    rw [frontier_Icc (by norm_num : (-2:ℝ)≤2)]
    exact measure_union_null (measure_singleton _) (measure_singleton _)
  have hWeak:=hCLT.tendsto
  have hFrontMap:((gaussianReal 0 1).map id) (frontier U)=0:=by rw [Measure.map_id];exact hFront
  have hProb:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hWeak hFrontMap
  change Tendsto (fun c=>((μ c).map (Z c)) U) atTop (𝓝 (((gaussianReal 0 1).map id) U)) at hProb
  rw [Measure.map_id] at hProb
  have hReal: Tendsto (fun c=>(((μ c).map (Z c)) U).toReal) atTop (𝓝 (ν.real U)):=
    (ENNReal.tendsto_toReal (measure_ne_top ν U)).comp hProb
  have he:ν.real U=2*cdf ν 2-1:=standardGaussian_window_probability.2
  rw [he] at hReal
  refine ⟨?_,fun c=>bernoulli_center_window_chebyshev (h c) (hp c)⟩
  apply hReal.congr'
  filter_upwards [hD.eventually_ge_atTop 1] with c hc
  have hs:0<Real.sqrt (D c):=Real.sqrt_pos_of_pos (by linarith)
  have hpre:(Z c) ⁻¹' U={ω| |bernoulliCenteredCount (X c) (p c) ω|≤2*Real.sqrt (D c)}:=by
    ext ω
    change ((-2:ℝ)≤bernoulliCenteredCount (X c) (p c) ω/Real.sqrt (D c) ∧
      bernoulliCenteredCount (X c) (p c) ω/Real.sqrt (D c)≤(2:ℝ)) ↔
      |bernoulliCenteredCount (X c) (p c) ω|≤2*Real.sqrt (D c)
    rw [le_div_iff₀ hs,div_le_iff₀ hs,abs_le]
    ring_nf
  rw [Measure.map_apply_of_aemeasurable (hCLT.forall_aemeasurable c) measurableSet_Icc,hpre]
  rfl

end WindowFamily


/-- Math Workspace anchor: h-4963772a3a9c4152。真实Bernoulli高阶标准化累积量与两标准差中心窗。 -/
def gaussianWindowPolynomial (x:ℝ) : ℝ := ∑ k∈Finset.range 16, ((-1/2:ℝ)^k/(k.factorial:ℝ))*x^(2*k)

/-- Math Workspace anchor: h-4963772a3a9c4152。真实Bernoulli高阶标准化累积量与两标准差中心窗。 -/
theorem gaussianWindowPolynomial_uniform (x:ℝ) (hx:x∈Icc (-2:ℝ) 2) :
    |Real.exp (-(x^2)/2)-gaussianWindowPolynomial x|≤(1/100000000:ℝ) := by
  let t:= -(x^2)/2
  have ht:|t|≤2:=by
    have hh:|x|≤2:=abs_le.mpr hx
    have hsq:x^2≤4:=by rw [←sq_abs x];exact (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans_eq (by norm_num)
    unfold t
    rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    linarith
  have hc:‖(t:ℂ)‖/((16:ℕ).succ:ℝ)≤1/2:=by
    rw [Complex.norm_real,Real.norm_eq_abs]
    norm_num
    linarith
  have hb:=Complex.exp_bound' (x:=(t:ℂ)) (n:=16) hc
  have hcast:Complex.exp (t:ℂ)-(∑ k∈Finset.range 16,(t:ℂ)^k/(k.factorial:ℂ))=
      ((Real.exp t-(∑ k∈Finset.range 16,t^k/(k.factorial:ℝ)):ℝ):ℂ):=by push_cast; rfl
  rw [hcast,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hb
  have hpoly:(∑ k∈Finset.range 16,t^k/(k.factorial:ℝ))=gaussianWindowPolynomial x:=by
    unfold gaussianWindowPolynomial
    apply Finset.sum_congr rfl
    intro k hk
    unfold t
    rw [show -(x^2)/2=(-1/2:ℝ)*x^2 by ring,mul_pow,←pow_mul]
    ring
  rw [hpoly] at hb
  exact hb.trans (by
    calc
      _≤(2:ℝ)^16/(Nat.factorial 16:ℝ)*2:=by gcongr
      _≤_:=by norm_num)

/-- Math Workspace anchor: h-4963772a3a9c4152。真实Bernoulli高阶标准化累积量与两标准差中心窗。 -/
theorem gaussianWindowPolynomial_integral :
    (∫ x in (-2:ℝ)..2,gaussianWindowPolynomial x)=(459132429985523972/191898783962510625:ℝ) := by
  unfold gaussianWindowPolynomial
  rw [intervalIntegral.integral_finset_sum (fun k hk=>(by fun_prop : Continuous (fun x:ℝ=>((-1/2:ℝ)^k/(k.factorial:ℝ))*x^(2*k))).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul,integral_pow]
  norm_num [Finset.sum_range_succ]

/-- Math Workspace anchor: h-4963772a3a9c4152。真实Bernoulli高阶标准化累积量与两标准差中心窗。 -/
theorem gaussianWindow_integral_bounds :
    (239257/100000:ℝ)<(∫ x in (-2:ℝ)..2,Real.exp (-(x^2)/2)) ∧
    (∫ x in (-2:ℝ)..2,Real.exp (-(x^2)/2))<(239259/100000:ℝ) := by
  let E:=fun x:ℝ=>Real.exp (-(x^2)/2)
  let T:=gaussianWindowPolynomial
  let ε:ℝ:=1/100000000
  have hE:Continuous E:=by unfold E;fun_prop
  have hT:Continuous T:=by unfold T gaussianWindowPolynomial;fun_prop
  have hl:=intervalIntegral.integral_mono_on (f:=fun x:ℝ=>T x-ε) (g:=E) (μ:=volume) (a:=(-2:ℝ)) (b:=2)
    (by norm_num) ((hT.sub continuous_const).intervalIntegrable _ _) (hE.intervalIntegrable _ _) (fun x hx=>by
      have hh:|E x-T x|≤ε:=gaussianWindowPolynomial_uniform x hx
      linarith [(abs_le.mp hh).1])
  have hu:=intervalIntegral.integral_mono_on (f:=E) (g:=fun x:ℝ=>T x+ε) (μ:=volume) (a:=(-2:ℝ)) (b:=2)
    (by norm_num) (hE.intervalIntegrable _ _) ((hT.add continuous_const).intervalIntegrable _ _) (fun x hx=>by
      have hh:|E x-T x|≤ε:=gaussianWindowPolynomial_uniform x hx
      linarith [(abs_le.mp hh).2])
  rw [intervalIntegral.integral_sub (hT.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const,gaussianWindowPolynomial_integral] at hl
  rw [intervalIntegral.integral_add (hT.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const,gaussianWindowPolynomial_integral] at hu
  norm_num [ε,smul_eq_mul] at hl hu
  exact ⟨(by norm_num : (239257/100000:ℝ)<_).trans_le hl,hu.trans_lt (by norm_num)⟩

/-- Math Workspace anchor: h-4963772a3a9c4152。真实Bernoulli高阶标准化累积量与两标准差中心窗。 -/
theorem standardGaussian_window_rounds_09545 :
    (95445/100000:ℝ)<2*cdf (gaussianReal 0 1) 2-1 ∧ 2*cdf (gaussianReal 0 1) 2-1<(95455/100000:ℝ) := by
  let Ival:=∫ x in (-2:ℝ)..2,Real.exp (-(x^2)/2)
  let d:=Real.sqrt (2*Real.pi)
  have hp:0<d:=by unfold d;positivity
  have hd:d^2=2*Real.pi:=Real.sq_sqrt (by positivity)
  have hdlo:(250662/100000:ℝ)<d:=by nlinarith [Real.pi_gt_d6]
  have hdhi:d<(250664/100000:ℝ):=by nlinarith [Real.pi_lt_d6]
  have hG:(gaussianReal 0 1).real (Icc (-2:ℝ) 2)=Ival/d:=by
    rw [measureReal_def,gaussianReal_apply_eq_integral 0 (by norm_num)]
    have hn:0≤∫ x in Icc (-2:ℝ) 2,gaussianPDFReal 0 1 x:=integral_nonneg (fun _=>gaussianPDFReal_nonneg _ _ _)
    rw [ENNReal.toReal_ofReal hn,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (-2:ℝ)≤2)]
    simp only [gaussianPDFReal_def,sub_zero,NNReal.coe_one,mul_one]
    rw [intervalIntegral.integral_const_mul]
    change d⁻¹*Ival=Ival/d
    ring
  rw [←standardGaussian_window_probability.2,hG]
  obtain ⟨hlo,hhi⟩:=gaussianWindow_integral_bounds
  change (239257/100000:ℝ)<Ival at hlo
  change Ival<(239259/100000:ℝ) at hhi
  constructor
  · apply (lt_div_iff₀ hp).mpr
    exact ((mul_lt_mul_of_pos_left hdhi (by norm_num : (0:ℝ)<95445/100000)).trans (by norm_num : (95445/100000:ℝ)*(250664/100000)<239257/100000)).trans hlo
  · apply (div_lt_iff₀ hp).mpr
    exact hhi.trans ((by norm_num : (239259/100000:ℝ)<(95455/100000)*(250662/100000)).trans (mul_lt_mul_of_pos_left hdlo (by norm_num)))


section PositiveWindow
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-4963772a3a9c4152。真实Bernoulli高阶标准化累积量与两标准差中心窗。 -/
theorem bernoulli_source_ex335_positive_tail (hp:Summable p) (hs:∃j,0<p j ∧ p j<1) :
    let D:=∑' j,bernoulliSpectralVariance p j
    0<D ∧ μ.real {ω|2*Real.sqrt D≤|bernoulliCenteredCount X p ω|}≤1/4 := by
  dsimp only
  let D:=∑' j,bernoulliSpectralVariance p j
  let S:=∑' j,p j
  let N:=bernoulliSpectralTotal X
  obtain ⟨j,hpos,hlt⟩:=hs
  have hD:0<D:= (mul_pos hpos (sub_pos.mpr hlt)).trans_le ((bernoulli_spectral_variance_summable h hp).le_tsum j (fun i _=>bernoulli_spectral_variance_nonneg h i))
  have ht:0<2*Real.sqrt D:=by positivity
  have hv:Var[N;μ]=D:=bernoulli_spectral_total_variance h hp
  have hm:(∫ ω,N ω ∂μ)=S:=bernoulli_spectral_total_mean h hp
  have hCh:=meas_ge_le_variance_div_sq (bernoulli_spectral_total_memLp h hp) ht
  rw [hv,hm,mul_pow,Real.sq_sqrt hD.le] at hCh
  rw [show D/(2^2*D)=1/4 by field_simp;norm_num] at hCh
  have hBound:μ.real {ω|2*Real.sqrt D≤|N ω-S|}≤1/4:=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hCh).trans_eq (ENNReal.toReal_ofReal (by norm_num))
  refine ⟨hD,?_⟩
  have hEq:μ.real {ω|2*Real.sqrt D≤|bernoulliCenteredCount X p ω|}=μ.real {ω|2*Real.sqrt D≤|N ω-S|}:=by
    apply measureReal_congr
    filter_upwards [bernoulli_total_nat_eq_ncard_ae h hp,bernoulli_spectral_total_ncard_ae h hp] with ω hn ht
    change (2*Real.sqrt D≤|bernoulliCenteredCount X p ω|)=(2*Real.sqrt D≤|N ω-S|)
    unfold bernoulliCenteredCount N S
    rw [hn.2,ht.2]
  exact hEq.trans_le hBound

end PositiveWindow

end MathLibrary.OpticalCoherence
