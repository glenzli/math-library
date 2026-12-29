import MathLibrary.OpticalCoherence.CountableBernoulliCharacteristic

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-5de120972345cba4。真实 Bernoulli 特征函数及相对倾斜方差。 -/
def bernoulliTiltVarianceRatio (l s:ℝ) : ℝ :=
  Real.exp s/(bernoulliCumulantFactor l s)^2

/-- Math Workspace anchor: h-5de120972345cba4。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem bernoulli_tilt_variance_identity (l s:ℝ) (hl:0≤l) (hu:l≤1) :
    bernoulliTiltVariance l s=l*(1-l)*bernoulliTiltVarianceRatio l s := by
  unfold bernoulliTiltVariance bernoulliTiltProb bernoulliTiltVarianceRatio
  have hn:(bernoulliCumulantFactor l s)≠0:=(bernoulli_cumulant_factor_pos l s hl hu).ne'
  field_simp [hn]
  unfold bernoulliCumulantFactor
  ring_nf

/-- Math Workspace anchor: h-5de120972345cba4。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem bernoulli_tilt_single_ratio (l s:ℝ) (hl:0<l) (hu:l<1) :
    bernoulliTiltVariance l s/(l*(1-l))=bernoulliTiltVarianceRatio l s := by
  rw [bernoulli_tilt_variance_identity l s hl.le hu.le,mul_comm,
    mul_div_cancel_right₀ _ (mul_pos hl (sub_pos.mpr hu)).ne']

/-- Math Workspace anchor: h-5de120972345cba4。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem bernoulli_factor_convex_bounds (l s:ℝ) (hl:0≤l) (hu:l≤1) :
    min 1 (Real.exp s)≤bernoulliCumulantFactor l s ∧
      bernoulliCumulantFactor l s≤max 1 (Real.exp s) := by
  constructor
  · unfold bernoulliCumulantFactor
    have h1:=min_le_left (1:ℝ) (Real.exp s)
    have h2:=min_le_right (1:ℝ) (Real.exp s)
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h1),
      mul_nonneg hl (sub_nonneg.mpr h2)]
  · unfold bernoulliCumulantFactor
    have h1:=le_max_left (1:ℝ) (Real.exp s)
    have h2:=le_max_right (1:ℝ) (Real.exp s)
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h1),
      mul_nonneg hl (sub_nonneg.mpr h2)]

/-- Math Workspace anchor: h-5de120972345cba4。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem bernoulli_tilt_ratio_bounds (l s:ℝ) (hl:0≤l) (hu:l≤1) :
    Real.exp (-|s|)≤bernoulliTiltVarianceRatio l s ∧
      bernoulliTiltVarianceRatio l s≤Real.exp |s| := by
  let F:=bernoulliCumulantFactor l s
  have hF:0<F:=bernoulli_cumulant_factor_pos l s hl hu
  obtain ⟨hlo,hhi⟩:=bernoulli_factor_convex_bounds l s hl hu
  change Real.exp (-|s|)≤Real.exp s/F^2 ∧ Real.exp s/F^2≤Real.exp |s|
  by_cases hsign:0≤s
  · have he:1≤Real.exp s:=by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr hsign
    have h1:1≤F:=by simpa [min_eq_left he] using hlo
    have h2:F≤Real.exp s:=by simpa [max_eq_right he] using hhi
    rw [abs_of_nonneg hsign]
    constructor
    · apply (le_div_iff₀ (sq_pos_of_pos hF)).mpr
      calc
        _≤Real.exp (-s)*(Real.exp s)^2:=mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hF.le h2 _) (Real.exp_nonneg _)
        _=_:=by rw [←Real.exp_nat_mul,←Real.exp_add];congr 1;norm_num;ring_nf
    · apply (div_le_iff₀ (sq_pos_of_pos hF)).mpr
      have hsq:(1:ℝ)≤F^2:=by simpa using pow_le_pow_left₀ zero_le_one h1 2
      exact (mul_one (Real.exp s)).symm.le.trans (mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg _))
  · have hs:s≤0:=le_of_not_ge hsign
    have he:Real.exp s≤1:=by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr hs
    have h1:Real.exp s≤F:=by simpa [min_eq_right he] using hlo
    have h2:F≤1:=by simpa [max_eq_left he] using hhi
    rw [abs_of_nonpos hs,neg_neg]
    constructor
    · apply (le_div_iff₀ (sq_pos_of_pos hF)).mpr
      have hsq:F^2≤(1:ℝ):=by simpa using pow_le_pow_left₀ hF.le h2 2
      exact (mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg _)).trans_eq (mul_one _)
    · apply (div_le_iff₀ (sq_pos_of_pos hF)).mpr
      calc
        _=Real.exp (-s)*(Real.exp s)^2:=by rw [←Real.exp_nat_mul,←Real.exp_add];congr 1;norm_num;ring_nf
        _≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_nonneg _) h1 _) (Real.exp_nonneg _)

/-- Math Workspace anchor: h-5de120972345cba4。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem bernoulli_tilt_variance_scaled_bounds (l s:ℝ) (hl:0≤l) (hu:l≤1) :
    Real.exp (-|s|)*(l*(1-l))≤bernoulliTiltVariance l s ∧
      bernoulliTiltVariance l s≤Real.exp |s| *(l*(1-l)) := by
  obtain ⟨ha,hb⟩:=bernoulli_tilt_ratio_bounds l s hl hu
  have hv:0≤l*(1-l):=mul_nonneg hl (sub_nonneg.mpr hu)
  rw [bernoulli_tilt_variance_identity l s hl hu,mul_comm (l*(1-l))]
  exact ⟨mul_le_mul_of_nonneg_right ha hv,mul_le_mul_of_nonneg_right hb hv⟩

/-- Math Workspace anchor: h-5de120972345cba4。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem bernoulli_tilt_series_variance_bounds (p:ℕ→ℝ) (hp:Summable p)
    (hl:∀ j,0≤p j) (hu:∀ j,p j≤1) (s:ℝ) :
    Real.exp (-|s|)*(∑' j,bernoulliSpectralVariance p j)≤bernoulliTiltSeries2 p s ∧
      bernoulliTiltSeries2 p s≤Real.exp |s| *(∑' j,bernoulliSpectralVariance p j) := by
  have hv:Summable (bernoulliSpectralVariance p):=by
    apply Summable.of_nonneg_of_le (fun j=>mul_nonneg (hl j) (sub_nonneg.mpr (hu j))) _ hp
    intro j
    change p j*(1-p j)≤p j
    nlinarith [sq_nonneg (p j)]
  have hts:Summable (fun j=>bernoulliTiltVariance (p j) s):=
    Summable.of_nonneg_of_le (fun j=>bernoulli_tilt_variance_nonneg _ _ (hl j) (hu j))
      (fun j=>(bernoulli_tilt_variance_scaled_bounds _ _ (hl j) (hu j)).2)
      (hv.mul_left (Real.exp |s|))
  unfold bernoulliTiltSeries2
  constructor
  · rw [←hv.tsum_mul_left (Real.exp (-|s|))]
    exact (hv.mul_left _).tsum_le_tsum
      (fun j=>(bernoulli_tilt_variance_scaled_bounds _ _ (hl j) (hu j)).1) hts
  · rw [←hv.tsum_mul_left (Real.exp |s|)]
    exact hts.tsum_le_tsum
      (fun j=>(bernoulli_tilt_variance_scaled_bounds _ _ (hl j) (hu j)).2) (hv.mul_left _)

/-- Math Workspace anchor: h-5de120972345cba4。真实 Bernoulli 特征函数及相对倾斜方差。 -/
def bernoulliActualCenteredCumulant {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (X:ℕ→Ω→ℝ)
    (p:ℕ→ℝ) (s:ℝ) : ℝ :=
  Real.log (∫ ω,Real.exp (s*((bernoulliSpectralTotalNat X ω:ℝ)-(∑' j,p j))) ∂μ)

/-- Math Workspace anchor: h-5de120972345cba4。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem bernoulli_actual_centered_cumulant_eq {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
    [IsProbabilityMeasure μ] {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
    (hp:Summable p) :
    bernoulliActualCenteredCumulant μ X p=fun s=>bernoulliCumulantSeries p s-s*(∑' j,p j) := by
  funext s
  unfold bernoulliActualCenteredCumulant
  have he:(fun ω=>Real.exp (s*((bernoulliSpectralTotalNat X ω:ℝ)-(∑' j,p j))))=
    fun ω=>Real.exp (-s*(∑' j,p j))*Real.exp (s*(bernoulliSpectralTotalNat X ω:ℝ)):=by
    funext ω
    rw [←Real.exp_add]
    congr 1
    ring_nf
  rw [he,integral_const_mul,bernoulli_actual_mgf_eq_exp_series h hp s]
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp]
  ring_nf

/-- Math Workspace anchor: h-5de120972345cba4。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem bernoulli_actual_centered_cumulant_second {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
    [IsProbabilityMeasure μ] {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
    (hp:Summable p) :
    iteratedDeriv 2 (bernoulliActualCenteredCumulant μ X p)=bernoulliTiltSeries2 p := by
  have he:deriv (bernoulliActualCenteredCumulant μ X p)=fun s=>bernoulliTiltSeries1 p s-(∑' j,p j):=by
    rw [bernoulli_actual_centered_cumulant_eq h hp]
    funext s
    simpa only [id_eq,one_mul] using ((bernoulli_cumulant_series_hasDerivAt1 p hp h.p_nonneg h.p_le_one s).sub
      ((hasDerivAt_id s).mul_const (∑' j,p j))).deriv
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,show (1:ℕ)=0+1 by decide,iteratedDeriv_succ,
    iteratedDeriv_zero,he]
  funext s
  exact ((bernoulli_cumulant_series_hasDerivAt2 p hp h.p_nonneg h.p_le_one s).sub_const _).deriv

/-- Math Workspace anchor: h-5de120972345cba4。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem bernoulli_actual_centered_tilt_variance_bounds {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
    [IsProbabilityMeasure μ] {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
    (hp:Summable p) (s:ℝ) :
    Real.exp (-|s|)*(∑' j,bernoulliSpectralVariance p j)≤
      iteratedDeriv 2 (bernoulliActualCenteredCumulant μ X p) s ∧
    iteratedDeriv 2 (bernoulliActualCenteredCumulant μ X p) s≤
      Real.exp |s| *(∑' j,bernoulliSpectralVariance p j) := by
  rw [bernoulli_actual_centered_cumulant_second h hp]
  exact bernoulli_tilt_series_variance_bounds p hp h.p_nonneg h.p_le_one s

/-- Math Workspace anchor: h-5de120972345cba4。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem bernoulli_tilt_source_ex344 (l s:ℝ) (hl:0<l) (hu:l<1) :
    bernoulliTiltVariance l s/(l*(1-l))=Real.exp s/(1-l+l*Real.exp s)^2 ∧
    Real.exp (-|s|)≤bernoulliTiltVariance l s/(l*(1-l)) ∧
      bernoulliTiltVariance l s/(l*(1-l))≤Real.exp |s| := by
  rw [bernoulli_tilt_single_ratio l s hl hu]
  exact ⟨rfl,(bernoulli_tilt_ratio_bounds l s hl.le hu.le).1,(bernoulli_tilt_ratio_bounds l s hl.le hu.le).2⟩

end MathLibrary.OpticalCoherence
