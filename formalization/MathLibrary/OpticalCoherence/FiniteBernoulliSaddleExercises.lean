import MathLibrary.OpticalCoherence.CountableBernoulliModerateScaleExercises
import MathLibrary.OpticalCoherence.BinomialCountVariance
import Mathlib.Analysis.SpecialFunctions.Stirling

open MeasureTheory ProbabilityTheory Filter Set unitInterval
open scoped ENNReal NNReal Topology ProbabilityTheory unitInterval
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-52261f001fdb1fd9。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
def homogeneousFiniteSpectrum (n:ℕ) (p:I) (j:ℕ) : ℝ := if j<n then (p:ℝ) else 0

/-- Math Workspace anchor: h-52261f001fdb1fd9。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
def homogeneousFiniteParameter (n:ℕ) (p:I) (j:ℕ) : I :=
  ⟨homogeneousFiniteSpectrum n p j,by unfold homogeneousFiniteSpectrum;split;exact p.property;norm_num⟩

/-- Math Workspace anchor: h-52261f001fdb1fd9。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
theorem homogeneousFinite_summable (n:ℕ) (p:I) : Summable (homogeneousFiniteSpectrum n p) := by
  apply summable_of_ne_finset_zero (s:=Finset.range n)
  intro j hj
  simp [homogeneousFiniteSpectrum,Finset.mem_range.not.mp hj]

/-- Math Workspace anchor: h-52261f001fdb1fd9。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
theorem homogeneousFinite_family (n:ℕ) (p:I) :
    IndependentBernoulliSpectrum (spectralBernoulliProduct (homogeneousFiniteParameter n p))
      spectralBernoulliCoordinate (homogeneousFiniteSpectrum n p) := spectral_bernoulli_actual_family _

/-- Math Workspace anchor: h-52261f001fdb1fd9。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
theorem homogeneousFinite_sum (n:ℕ) (p:I) (f:ℝ→ℝ) (h0:f 0=0) :
    (∑' j,f (homogeneousFiniteSpectrum n p j))=(n:ℝ)*f (p:ℝ) := by
  rw [tsum_eq_sum (s:=Finset.range n) (fun j hj=>by simp [homogeneousFiniteSpectrum,Finset.mem_range.not.mp hj,h0])]
  calc
    _=∑ j∈Finset.range n,f (p:ℝ):=Finset.sum_congr rfl (fun j hj=>by simp [homogeneousFiniteSpectrum,Finset.mem_range.mp hj])
    _=_:=by simp

/-- Math Workspace anchor: h-52261f001fdb1fd9。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
theorem homogeneousFinite_tilt_mean (n:ℕ) (p:I) (s:ℝ) :
    bernoulliTiltSeries1 (homogeneousFiniteSpectrum n p) s=(n:ℝ)*bernoulliTiltProb p s := by
  exact homogeneousFinite_sum n p (fun x=>bernoulliTiltProb x s) (by simp [bernoulliTiltProb])

/-- Math Workspace anchor: h-52261f001fdb1fd9。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
theorem homogeneousFinite_tilt_variance (n:ℕ) (p:I) (s:ℝ) :
    bernoulliTiltSeries2 (homogeneousFiniteSpectrum n p) s=(n:ℝ)*bernoulliTiltVariance p s := by
  exact homogeneousFinite_sum n p (fun x=>bernoulliTiltVariance x s) (by simp [bernoulliTiltVariance,bernoulliTiltProb])

/-- Math Workspace anchor: h-52261f001fdb1fd9。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
def homogeneousMatch (p r:ℝ) : ℝ := Real.log (r*(1-p)/(p*(1-r)))

/-- Math Workspace anchor: h-52261f001fdb1fd9。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
theorem homogeneous_match_factor (p r:ℝ) (hp:0<p) (hp1:p<1) (hr:0<r) (hr1:r<1) :
    bernoulliCumulantFactor p (homogeneousMatch p r)=(1-p)/(1-r) := by
  have hp1p:0<1-p:=sub_pos.mpr hp1
  have hr1p:0<1-r:=sub_pos.mpr hr1
  have harg:0<r*(1-p)/(p*(1-r)):=by positivity
  rw [homogeneousMatch,bernoulliCumulantFactor,Real.exp_log harg]
  field_simp [hp.ne',hp1p.ne',hr1p.ne']
  ring

/-- Math Workspace anchor: h-52261f001fdb1fd9。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
theorem homogeneous_match_prob (p r:ℝ) (hp:0<p) (hp1:p<1) (hr:0<r) (hr1:r<1) :
    bernoulliTiltProb p (homogeneousMatch p r)=r := by
  have hp1p:0<1-p:=sub_pos.mpr hp1
  have hr1p:0<1-r:=sub_pos.mpr hr1
  have harg:0<r*(1-p)/(p*(1-r)):=by positivity
  rw [bernoulliTiltProb,homogeneous_match_factor p r hp hp1 hr hr1,homogeneousMatch,Real.exp_log harg]
  field_simp [hp.ne',hp1p.ne',hr1p.ne']

/-- Math Workspace anchor: h-52261f001fdb1fd9。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
theorem homogeneous_match_parameter_sign (p r:ℝ) (hp:0<p) (hp1:p<1) (_hr:0<r) (hr1:r<1) :
    (r=p→homogeneousMatch p r=0) ∧ (p<r→0<homogeneousMatch p r) := by
  have hden:0<p*(1-r):=mul_pos hp (sub_pos.mpr hr1)
  constructor
  · rintro rfl
    rw [homogeneousMatch,div_self hden.ne',Real.log_one]
  · intro hs
    apply Real.log_pos
    apply (lt_div_iff₀ hden).mpr
    nlinarith

/-- Math Workspace anchor: h-52261f001fdb1fd9。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
def homogeneousRatio (n m:ℕ) (hm:0<m) (hn:m<n) : I :=
  ⟨(m:ℝ)/n,by
    constructor
    · positivity
    · apply (div_le_iff₀ (by exact_mod_cast (show 0<n by omega): (0:ℝ)<n)).mpr
      simpa using (show (m:ℝ)≤n by exact_mod_cast hn.le)⟩

/-- Math Workspace anchor: h-52261f001fdb1fd9。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
theorem homogeneousRatio_bounds (n m:ℕ) (hm:0<m) (hn:m<n) :
    0<(homogeneousRatio n m hm hn:ℝ) ∧ (homogeneousRatio n m hm hn:ℝ)<1 := by
  have hn0: (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  change 0<(m:ℝ)/n ∧ (m:ℝ)/n<1
  constructor
  · positivity
  · apply (div_lt_iff₀ hn0).mpr
    simpa using (show (m:ℝ)<n by exact_mod_cast hn)

/-- Math Workspace anchor: h-52261f001fdb1fd9。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
theorem homogeneousMatched_parameter (n m:ℕ) (p:I) (hp:0<(p:ℝ)) (hp1:(p:ℝ)<1)
    (hm:0<m) (hn:m<n) :
    let r:=homogeneousRatio n m hm hn
    let s:=homogeneousMatch p r
    let P:=homogeneousFiniteSpectrum n p
    let μ:=spectralBernoulliProduct (homogeneousFiniteParameter n p)
    (∀ t,deriv (bernoulliActualCenteredCumulant μ spectralBernoulliCoordinate P) t=
      (m:ℝ)-(∑' j,P j) ↔ t=s) ∧
    bernoulliTiltSeries2 P s=(n:ℝ)*(r:ℝ)*(1-r) ∧
    bernoulliActualCountTilt μ spectralBernoulliCoordinate P s=
      bernoulliSpectralLaw (spectralBernoulliProduct (homogeneousFiniteParameter n r)) spectralBernoulliCoordinate := by
  dsimp only
  let r:=homogeneousRatio n m hm hn
  let s:=homogeneousMatch p r
  let P:=homogeneousFiniteSpectrum n p
  let μ:=spectralBernoulliProduct (homogeneousFiniteParameter n p)
  let X:=spectralBernoulliCoordinate
  have hr0:0<(r:ℝ):=(homogeneousRatio_bounds n m hm hn).1
  have hr1:(r:ℝ)<1:=(homogeneousRatio_bounds n m hm hn).2
  have hq:=homogeneous_match_prob (p:ℝ) (r:ℝ) hp hp1 hr0 hr1
  have hn0: (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have hnm:(n:ℝ)*(r:ℝ)=m:=by
    change (n:ℝ)*((m:ℝ)/n)=m
    field_simp
  have h:=homogeneousFinite_family n p
  have hsu:=homogeneousFinite_summable n p
  have hmatch:deriv (bernoulliActualCenteredCumulant μ X P) s=(m:ℝ)-(∑' j,P j):=by
    rw [(bernoulli_centered_cumulant_hasDerivAt h hsu s).deriv,homogeneousFinite_tilt_mean,hq,hnm]
  have hD:0<(∑' j,bernoulliSpectralVariance P j):=by
    change 0<(∑' j,(P j)*(1-P j))
    rw [homogeneousFinite_sum n p (fun x=>x*(1-x)) (by norm_num)]
    exact mul_pos hn0 (mul_pos hp (sub_pos.mpr hp1))
  refine ⟨fun t=>⟨fun ht=>bernoulli_saddle_matching_unique h hsu (m:ℤ) hD t s (by simpa using ht) (by simpa using hmatch),
    fun ht=>ht ▸ hmatch⟩,?_,?_⟩
  · rw [homogeneousFinite_tilt_variance,bernoulliTiltVariance,hq]
    ring
  · rw [bernoulli_actual_count_tilt_law h hsu]
    congr 1
    congr 1
    funext j
    apply Subtype.ext
    change bernoulliTiltProb (P j) s=homogeneousFiniteSpectrum n r j
    by_cases hj:j<n
    · simpa [P,homogeneousFiniteSpectrum,hj] using hq
    · simp [P,homogeneousFiniteSpectrum,hj,bernoulliTiltProb]


/-- Math Workspace anchor: h-52261f001fdb1fd9。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
theorem homogeneousFinite_binomial_product (n:ℕ) (p:I) :
    spectralBernoulliProduct (homogeneousFiniteParameter n p)=actualBinomialProduct n p := by
  unfold spectralBernoulliProduct actualBinomialProduct
  congr 1
  funext j
  by_cases hj:j<n
  · have he:homogeneousFiniteParameter n p j=p:=Subtype.ext (by simp [homogeneousFiniteParameter,homogeneousFiniteSpectrum,hj])
    rw [he]
    unfold actualBinomialMarginal
    simp [Set.mem_Iio,hj]
  · have he:homogeneousFiniteParameter n p j=0:=Subtype.ext (by simp [homogeneousFiniteParameter,homogeneousFiniteSpectrum,hj])
    rw [he]
    unfold actualBinomialMarginal
    simp only [unitInterval.toNNReal_zero,unitInterval.symm_zero,unitInterval.toNNReal_one,Set.mem_Iio,hj]
    have hh:toNNReal p+toNNReal (σ p)=1:=by apply NNReal.eq; simp [unitInterval.coe_toNNReal,unitInterval.symm]
    change (0:ℝ≥0∞) • Measure.dirac (0<1) + (1:ℝ≥0∞) • Measure.dirac False =
      (toNNReal p:ℝ≥0∞) • Measure.dirac False + (toNNReal (σ p):ℝ≥0∞) • Measure.dirac False
    rw [zero_smul,zero_add,one_smul,←add_smul,←ENNReal.coe_add,hh,ENNReal.coe_one,one_smul]

/-- Math Workspace anchor: h-52261f001fdb1fd9。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
theorem homogeneousFinite_binomial_law (n:ℕ) (p:I) :
    bernoulliSpectralLaw (spectralBernoulliProduct (homogeneousFiniteParameter n p)) spectralBernoulliCoordinate=
      ProbabilityTheory.binomial n p := by
  rw [actual_binomial_source_map,bernoulliSpectralLaw,←homogeneousFinite_binomial_product]
  apply Measure.map_congr
  filter_upwards [bernoulli_total_nat_eq_ncard_ae (homogeneousFinite_family n p) (homogeneousFinite_summable n p)] with ω hω
  rw [hω.2]
  congr 1
  ext j
  simp [spectralBernoulliCoordinate,bernoulliPropValue]

/-- Math Workspace anchor: h-ed09dab65f8c18be。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
theorem homogeneousFinite_binomial_pgf (n:ℕ) (p:I) (z:ℂ) :
    bernoulliFredholmProduct (homogeneousFiniteSpectrum n p) z=(1+(z-1)*((p:ℝ):ℂ))^n := by
  unfold bernoulliFredholmProduct
  rw [tprod_eq_prod (s:=Finset.range n) (fun j hj=>by
    simp [homogeneousFiniteSpectrum,Finset.mem_range.not.mp hj])]
  have he:(∏ j∈Finset.range n, (1+(z-1)*(homogeneousFiniteSpectrum n p j:ℂ)))=
      ∏ _j∈Finset.range n,(1+(z-1)*((p:ℝ):ℂ)):=Finset.prod_congr rfl (fun j hj=>by
        simp [homogeneousFiniteSpectrum,Finset.mem_range.mp hj])
  rw [he,Finset.prod_const,Finset.card_range]

/-- Math Workspace anchor: h-ed09dab65f8c18be。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
theorem homogeneousFinite_binomial_mass (n m:ℕ) (p:I) :
    (ProbabilityTheory.binomial n p).real {m}=(n.choose m:ℝ)*(p:ℝ)^m*(1-(p:ℝ))^(n-m) := by
  let c:ℕ→ℂ:=fun m=>((n.choose m:ℕ):ℂ)*((p:ℝ):ℂ)^m*(1-((p:ℝ):ℂ))^(n-m)
  let F:=bernoulliFredholmProduct (homogeneousFiniteSpectrum n p)
  have hS:∀z,HasSum (fun m=>c m*z^m) (F z):=by
    intro z
    have hs:HasSum (fun m=>c m*z^m) (∑ m∈Finset.range (n+1),c m*z^m):=hasSum_sum_of_ne_finset_zero (s:=Finset.range (n+1)) (f:=fun m=>c m*z^m)
      (fun m hm=>by
        have hmn:n<m:=by simp only [Finset.mem_range,not_lt] at hm;omega
        simp [c,Nat.choose_eq_zero_of_lt hmn])
    have he:∑ m∈Finset.range (n+1),c m*z^m=F z:=by
      unfold F
      rw [homogeneousFinite_binomial_pgf]
      have hbase:1+((z-1)*((p:ℝ):ℂ))=((p:ℝ):ℂ)*z+(1-((p:ℝ):ℂ)):=by ring
      rw [hbase,add_pow]
      apply Finset.sum_congr rfl
      intro m hm
      rw [mul_pow]
      dsimp only [c]
      ring
    exact he ▸ hs
  have h1:=bernoulli_fredholm_powerSeries (homogeneousFinite_family n p) (homogeneousFinite_summable n p)
  have h2:=complex_power_series_of_hasSum c F hS
  have he:=h1.hasFPowerSeriesAt.eq_formalMultilinearSeries h2.hasFPowerSeriesAt
  have hv:=congrArg (fun S:FormalMultilinearSeries ℂ ℂ ℂ=>S m (fun _=>(1:ℂ))) he
  have hv':(bernoulliSpectralMass (spectralBernoulliProduct (homogeneousFiniteParameter n p)) spectralBernoulliCoordinate m:ℂ)=c m:=by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq] using hv
  have hv'':(bernoulliSpectralMass (spectralBernoulliProduct (homogeneousFiniteParameter n p)) spectralBernoulliCoordinate m:ℝ)=
      (n.choose m:ℝ)*(p:ℝ)^m*(1-(p:ℝ))^(n-m):=by
    apply Complex.ofReal_injective
    push_cast
    exact hv'
  unfold bernoulliSpectralMass at hv''
  rw [homogeneousFinite_binomial_law] at hv''
  exact hv''

/-- Math Workspace anchor: h-ed09dab65f8c18be。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
def binaryRelativeEntropy (r p:ℝ) : ℝ := r*Real.log (r/p)+(1-r)*Real.log ((1-r)/(1-p))

/-- Math Workspace anchor: h-ed09dab65f8c18be。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
theorem homogeneousFinite_saddle_rate (n m:ℕ) (p:I) (hp:0<(p:ℝ)) (hp1:(p:ℝ)<1)
    (hm:0<m) (hn:m<n) :
    let r:=homogeneousRatio n m hm hn
    let s:=homogeneousMatch p r
    let P:=homogeneousFiniteSpectrum n p
    let μ:=spectralBernoulliProduct (homogeneousFiniteParameter n p)
    let G:=bernoulliActualCenteredCumulant μ spectralBernoulliCoordinate P
    (∀ t,G t=(n:ℝ)*(Real.log (1-(p:ℝ)+(p:ℝ)*Real.exp t)-t*(p:ℝ))) ∧
    bernoulliSaddleRate μ spectralBernoulliCoordinate P s (m:ℤ)=(n:ℝ)*binaryRelativeEntropy r p ∧
    sSup (Set.range (fun t=>t*((m:ℝ)-(∑' j,P j))-G t))=(n:ℝ)*binaryRelativeEntropy r p := by
  dsimp only
  let r:=homogeneousRatio n m hm hn
  let s:=homogeneousMatch p r
  let P:=homogeneousFiniteSpectrum n p
  let μ:=spectralBernoulliProduct (homogeneousFiniteParameter n p)
  let X:=spectralBernoulliCoordinate
  have hr0:0<(r:ℝ):=(homogeneousRatio_bounds n m hm hn).1
  have hr1:(r:ℝ)<1:=(homogeneousRatio_bounds n m hm hn).2
  have hr1p:0<1-(r:ℝ):=sub_pos.mpr hr1
  have hp1p:0<1-(p:ℝ):=sub_pos.mpr hp1
  have hl(t:ℝ):bernoulliCumulantSeries P t=(n:ℝ)*Real.log (bernoulliCumulantFactor p t):=
    homogeneousFinite_sum n p (fun x=>bernoulliCumulantTerm x t) (by simp [bernoulliCumulantTerm,bernoulliCumulantFactor])
  have hn0: (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have hnm:(n:ℝ)*(r:ℝ)=m:=by change (n:ℝ)*((m:ℝ)/n)=m;field_simp
  have h:=homogeneousFinite_family n p
  have hsu:=homogeneousFinite_summable n p
  have hmatch:deriv (bernoulliActualCenteredCumulant μ X P) s=(m:ℝ)-(∑' j,P j):=
    (homogeneousMatched_parameter n m p hp hp1 hm hn).1 s |>.mpr rfl
  have hrate:bernoulliSaddleRate μ X P s (m:ℤ)=(n:ℝ)*binaryRelativeEntropy r p:=by
    rw [bernoulli_saddle_rate_eq h hsu,hl,homogeneous_match_factor (p:ℝ) (r:ℝ) hp hp1 hr0 hr1]
    simp only [Int.cast_natCast]
    rw [←hnm]
    unfold s homogeneousMatch binaryRelativeEntropy
    rw [Real.log_div (mul_ne_zero hr0.ne' hp1p.ne') (mul_ne_zero hp.ne' hr1p.ne'),
      Real.log_mul hr0.ne' hp1p.ne',Real.log_mul hp.ne' hr1p.ne',
      Real.log_div hp1p.ne' hr1p.ne',Real.log_div hr0.ne' hp.ne',Real.log_div hr1p.ne' hp1p.ne']
    ring
  refine ⟨fun t=>?_,hrate,?_⟩
  · rw [bernoulli_actual_centered_cumulant_eq h hsu]
    change bernoulliCumulantSeries P t-t*(∑' j,P j)=_
    have hm':(∑' j,P j)=(n:ℝ)*(p:ℝ):=homogeneousFinite_sum n p id rfl
    rw [hl,hm']
    unfold bernoulliCumulantFactor
    ring
  · exact (bernoulli_saddle_rate_legendre h hsu (m:ℤ) s (by simpa using hmatch)).trans hrate


/-- Math Workspace anchor: h-ed09dab65f8c18be。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
theorem binary_entropy_exp_cancel (m k:ℕ) (hm:0<m) (hk:0<k) (p:ℝ) (hp:0<p) (hp1:p<1) :
    let n:ℝ:=((m+k:ℕ):ℝ)
    let r:ℝ:=(m:ℝ)/n
    Real.exp (n*binaryRelativeEntropy r p)*p^m*(1-p)^k=r^m*(1-r)^k := by
  dsimp only
  let n:ℝ:=((m+k:ℕ):ℝ)
  let r:ℝ:=(m:ℝ)/n
  have hn:0<n:=by unfold n;positivity
  have hmr:0<(m:ℝ):=by exact_mod_cast hm
  have hkr:0<(k:ℝ):=by exact_mod_cast hk
  have hnmk:n=(m:ℝ)+(k:ℝ):=by simp [n]
  have hr:0<r:=div_pos hmr hn
  have hr1:1-r=(k:ℝ)/n:=by unfold r;field_simp;linarith
  have hr1p:0<1-r:=hr1.symm ▸ div_pos hkr hn
  have hp1p:0<1-p:=sub_pos.mpr hp1
  have hnm:n*r=(m:ℝ):=by unfold r;field_simp
  have hnk:n*(1-r)=(k:ℝ):=by rw [hr1];field_simp
  have he:n*binaryRelativeEntropy r p=(m:ℝ)*Real.log (r/p)+(k:ℝ)*Real.log ((1-r)/(1-p)):=by
    unfold binaryRelativeEntropy
    rw [mul_add,←mul_assoc,hnm,←mul_assoc,hnk]
  change Real.exp (n*binaryRelativeEntropy r p)*p^m*(1-p)^k=r^m*(1-r)^k
  rw [he,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (div_pos hr hp),Real.exp_log (div_pos hr1p hp1p)]
  calc
    _=((r/p)*p)^m*(((1-r)/(1-p))*(1-p))^k:=by rw [mul_pow,mul_pow];ring
    _=_:=by rw [div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp1p.ne']

/-- Math Workspace anchor: h-ed09dab65f8c18be。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
theorem binomial_stirling_normalization (m k:ℕ) (hm:0<m) (hk:0<k) (p:I) (hp:0<(p:ℝ)) (hp1:(p:ℝ)<1) :
    let N:=m+k
    let n:ℝ:=(N:ℝ)
    let r:ℝ:=(m:ℝ)/n
    let Ival:=n*binaryRelativeEntropy r p
    (ProbabilityTheory.binomial N p).real {m} /
      (Real.exp (-Ival)/Real.sqrt (2*Real.pi*n*r*(1-r))) =
      Real.sqrt Real.pi*Stirling.stirlingSeq N/(Stirling.stirlingSeq m*Stirling.stirlingSeq k) := by
  dsimp only
  let N:=m+k
  let n:ℝ:=(N:ℝ)
  let r:ℝ:=(m:ℝ)/n
  let Ival:=n*binaryRelativeEntropy r p
  have hn:0<n:=by unfold n N;positivity
  have hmr:0<(m:ℝ):=by exact_mod_cast hm
  have hkr:0<(k:ℝ):=by exact_mod_cast hk
  have hnmk:n=(m:ℝ)+(k:ℝ):=by simp [n,N]
  have hr:0<r:=div_pos hmr hn
  have hr1:1-r=(k:ℝ)/n:=by unfold r;field_simp;linarith
  have hr1p:0<1-r:=hr1.symm ▸ div_pos hkr hn
  have hSqrt:Real.sqrt (2*Real.pi*n*r*(1-r))*Real.sqrt (2*n)=
      Real.sqrt Real.pi*Real.sqrt (2*(m:ℝ))*Real.sqrt (2*(k:ℝ)):=by
    rw [←Real.sqrt_mul (by positivity),←Real.sqrt_mul Real.pi_pos.le,←Real.sqrt_mul (by positivity)]
    congr 1
    rw [hr1]
    unfold r
    field_simp
  have hPower:(n/Real.exp 1)^N*(r^m*(1-r)^k)=
      ((m:ℝ)/Real.exp 1)^m*((k:ℝ)/Real.exp 1)^k:=by
    have he1:(n/Real.exp 1)*r=(m:ℝ)/Real.exp 1:=by unfold r;field_simp
    have he2:(n/Real.exp 1)*(1-r)=(k:ℝ)/Real.exp 1:=by rw [hr1];field_simp
    rw [show N=m+k from rfl,pow_add]
    calc
      _=((n/Real.exp 1)*r)^m*((n/Real.exp 1)*(1-r))^k:=by rw [mul_pow,mul_pow];ring
      _=_:=by rw [he1,he2]
  have hChoose:(N.choose m:ℝ)*(m.factorial:ℝ)*(k.factorial:ℝ)=(N.factorial:ℝ):=by
    have hh:=Nat.choose_mul_factorial_mul_factorial (n:=N) (k:=m) (by unfold N;omega)
    rw [show N-m=k by unfold N;omega] at hh
    exact_mod_cast hh
  have hFactorial:(N.choose m:ℝ)=(N.factorial:ℝ)/((m.factorial:ℝ)*(k.factorial:ℝ)):=by
    apply (eq_div_iff (by positivity)).mpr
    simpa only [mul_assoc] using hChoose
  have hSqrtPos:0<Real.sqrt (2*Real.pi*n*r*(1-r)):=by positivity
  have hP:0<(n/Real.exp 1)^N:=by positivity
  have hNm:0<Real.sqrt (2*n):=by positivity
  have hMass:(ProbabilityTheory.binomial N p).real {m} / (Real.exp (-Ival)/Real.sqrt (2*Real.pi*n*r*(1-r)))=
      (N.choose m:ℝ)*(r^m*(1-r)^k)*Real.sqrt (2*Real.pi*n*r*(1-r)):=by
    rw [homogeneousFinite_binomial_mass,show N-m=k by unfold N;omega,Real.exp_neg]
    have he:=binary_entropy_exp_cancel m k hm hk p hp hp1
    change Real.exp Ival*(p:ℝ)^m*(1-(p:ℝ))^k=r^m*(1-r)^k at he
    rw [div_div_eq_mul_div,div_inv_eq_mul]
    calc
      _=(N.choose m:ℝ)*(Real.exp Ival*(p:ℝ)^m*(1-(p:ℝ))^k)*Real.sqrt (2*Real.pi*n*r*(1-r)):=by ring
      _=_:=by rw [he]
  rw [hMass,hFactorial]
  have hpower' : r^m*(1-r)^k=(((m:ℝ)/Real.exp 1)^m*((k:ℝ)/Real.exp 1)^k)/(n/Real.exp 1)^N:=
    (eq_div_iff hP.ne').mpr (by rw [mul_comm];exact hPower)
  have hsqrt':Real.sqrt (2*Real.pi*n*r*(1-r))=
      Real.sqrt Real.pi*Real.sqrt (2*(m:ℝ))*Real.sqrt (2*(k:ℝ))/Real.sqrt (2*n):=
    (eq_div_iff hNm.ne').mpr hSqrt
  rw [hpower',hsqrt']
  unfold Stirling.stirlingSeq
  change (N.factorial:ℝ)/((m.factorial:ℝ)*(k.factorial:ℝ))*
      (((m:ℝ)/Real.exp 1)^m*((k:ℝ)/Real.exp 1)^k/(n/Real.exp 1)^N)*
      (Real.sqrt Real.pi*Real.sqrt (2*(m:ℝ))*Real.sqrt (2*(k:ℝ))/Real.sqrt (2*n))=_
  have hMp:0<Real.sqrt (2*(m:ℝ))*((m:ℝ)/Real.exp 1)^m:=by positivity
  have hKp:0<Real.sqrt (2*(k:ℝ))*((k:ℝ)/Real.exp 1)^k:=by positivity
  field_simp [hMp.ne',hKp.ne',hP.ne',hNm.ne']
  dsimp only [n,N]
  rw [pow_add,show (2:ℝ)*((m+k:ℕ):ℝ)=((m+k:ℕ):ℝ)*2 by ring]
  ring

/-- Math Workspace anchor: h-ed09dab65f8c18be。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
theorem binomial_saddle_stirling_limit {ι:Type*} {l:Filter ι} (m k:ι→ℕ) (p:ι→I)
    (hm:Tendsto m l atTop) (hk:Tendsto k l atTop)
    (hp:∀ᶠ i in l,0<(p i:ℝ) ∧ (p i:ℝ)<1) :
    Tendsto (fun i=>let N:=m i+k i; let n:ℝ:=(N:ℝ); let r:ℝ:=(m i:ℝ)/n
      (ProbabilityTheory.binomial N (p i)).real {m i}/
        (Real.exp (-(n*binaryRelativeEntropy r (p i)))/Real.sqrt (2*Real.pi*n*r*(1-r)))) l (𝓝 1) := by
  have hN:Tendsto (fun i=>m i+k i) l atTop:=tendsto_atTop_mono (fun i=>Nat.le_add_right _ _) hm
  have hSt:=Stirling.tendsto_stirlingSeq_sqrt_pi
  have hlim:=((hSt.comp hN).const_mul (Real.sqrt Real.pi)).div ((hSt.comp hm).mul (hSt.comp hk)) (by positivity)
  rw [div_self (by positivity : Real.sqrt Real.pi*Real.sqrt Real.pi≠0)] at hlim
  apply hlim.congr'
  filter_upwards [hm.eventually_ge_atTop 1,hk.eventually_ge_atTop 1,hp] with i hmi hki hpi
  exact (binomial_stirling_normalization (m i) (k i) (by omega) (by omega) (p i) hpi.1 hpi.2).symm


/-- Math Workspace anchor: h-52261f001fdb1fd9。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
theorem homogeneous_source_ex361 (n m:ℕ) (p:I) (hp:0<(p:ℝ)) (hp1:(p:ℝ)<1) (hm:0<m) (hn:m<n) :
    let r:=homogeneousRatio n m hm hn
    let s:=homogeneousMatch p r
    let P:=homogeneousFiniteSpectrum n p
    let μ:=spectralBernoulliProduct (homogeneousFiniteParameter n p)
    (∀ t,deriv (bernoulliActualCenteredCumulant μ spectralBernoulliCoordinate P) t=(m:ℝ)-(∑' j,P j) ↔ t=s) ∧
    bernoulliActualCountTilt μ spectralBernoulliCoordinate P s=ProbabilityTheory.binomial n r ∧
    Real.exp s=(r:ℝ)*(1-(p:ℝ))/((p:ℝ)*(1-(r:ℝ))) ∧
    (r=p→s=0) ∧ ((p:ℝ)<r→0<s) ∧
    bernoulliTiltSeries2 P s=(n:ℝ)*(r:ℝ)*(1-r) ∧
    (∫ j:ℕ,(j:ℝ) ∂ProbabilityTheory.binomial n r)=(m:ℝ) ∧
    Var[fun j:ℕ=>(j:ℝ);ProbabilityTheory.binomial n r]=(n:ℝ)*(r:ℝ)*(1-r) := by
  dsimp only
  let r:=homogeneousRatio n m hm hn
  let s:=homogeneousMatch p r
  have hr:=homogeneousRatio_bounds n m hm hn
  have harg:0<(r:ℝ)*(1-(p:ℝ))/((p:ℝ)*(1-(r:ℝ))):=
    div_pos (mul_pos hr.1 (sub_pos.mpr hp1)) (mul_pos hp (sub_pos.mpr hr.2))
  obtain ⟨hmch,hv,hl⟩:=homogeneousMatched_parameter n m p hp hp1 hm hn
  have hsign:=homogeneous_match_parameter_sign (p:ℝ) (r:ℝ) hp hp1 hr.1 hr.2
  refine ⟨hmch,hl.trans (homogeneousFinite_binomial_law n r),Real.exp_log harg,
    fun he=>hsign.1 (congrArg Subtype.val he),hsign.2,hv,?_,actual_binomial_count_variance n r⟩
  rw [actual_binomial_count_mean]
  change (n:ℝ)*((m:ℝ)/n)=m
  have hn0:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  field_simp

/-- Math Workspace anchor: h-ed09dab65f8c18be。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
theorem homogeneous_saddle_divergent_parts {ι:Type*} {l:Filter ι} (m k:ι→ℕ) (p:ι→I) (s:ι→ℝ) (B:ℝ)
    (hB:∀ᶠ i in l,|s i|≤B)
    (hD:Tendsto (fun i=>(m i+k i:ℕ)*(p i:ℝ)*(1-(p i:ℝ))) l atTop)
    (hmatch:∀ᶠ i in l,(m i+k i:ℕ)*bernoulliTiltProb (p i:ℝ) (s i)=m i) :
    let Ds:=fun i=>(m i+k i:ℕ)*bernoulliTiltVariance (p i:ℝ) (s i)
    Tendsto Ds l atTop ∧ Tendsto m l atTop ∧ Tendsto k l atTop := by
  dsimp only
  let Ds:=fun i=>(m i+k i:ℕ)*bernoulliTiltVariance (p i:ℝ) (s i)
  have hDiv:Tendsto Ds l atTop:=by
    apply tendsto_atTop_mono' l _ (hD.const_mul_atTop (Real.exp_pos (-B)))
    filter_upwards [hB] with i hi
    have hp0:(0:ℝ)≤p i:=(p i).property.1
    have hp1:(p i:ℝ)≤1:=(p i).property.2
    have hv:= (bernoulli_tilt_variance_scaled_bounds (p i:ℝ) (s i) hp0 hp1).1
    have hb:Real.exp (-B)≤Real.exp (-|s i|):=Real.exp_le_exp.mpr (by linarith)
    have hv':Real.exp (-B)*((p i:ℝ)*(1-(p i:ℝ)))≤bernoulliTiltVariance (p i:ℝ) (s i):=
      (mul_le_mul_of_nonneg_right hb (mul_nonneg hp0 (sub_nonneg.mpr hp1))).trans hv
    simpa only [mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg (m i+k i): (0:ℝ)≤_)
  refine ⟨hDiv,?_,?_⟩
  · apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
    apply tendsto_atTop_mono' l _ hDiv
    filter_upwards [hmatch] with i hm
    have hh:=bernoulli_tilt_prob_le_one (p i:ℝ) (s i) (p i).property.1 (p i).property.2
    have hv:=bernoulli_tilt_variance_le_prob (p i:ℝ) (s i)
    exact (mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ)≤(m i+k i:ℕ))).trans hm.le
  · apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
    apply tendsto_atTop_mono' l _ hDiv
    filter_upwards [hmatch] with i hm
    have hp0:=bernoulli_tilt_prob_nonneg (p i:ℝ) (s i) (p i).property.1 (p i).property.2
    have hp1:=bernoulli_tilt_prob_le_one (p i:ℝ) (s i) (p i).property.1 (p i).property.2
    have hv:bernoulliTiltVariance (p i:ℝ) (s i)≤1-bernoulliTiltProb (p i:ℝ) (s i):=by
      unfold bernoulliTiltVariance
      exact mul_le_of_le_one_left (sub_nonneg.mpr hp1) hp1
    refine (mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ)≤(m i+k i:ℕ))).trans ?_
    push_cast at hm ⊢
    nlinarith


/-- Math Workspace anchor: h-ed09dab65f8c18be。真实有限Bernoulli格点匹配与二项Stirling首项。 -/
theorem homogeneous_source_ex362_stirling {ι:Type*} {l:Filter ι} (m k:ι→ℕ) (p:ι→I) (s:ι→ℝ) (B:ℝ)
    (hB:∀ᶠ i in l,|s i|≤B)
    (hD:Tendsto (fun i=>(m i+k i:ℕ)*(p i:ℝ)*(1-(p i:ℝ))) l atTop)
    (hmatch:∀ᶠ i in l,(m i+k i:ℕ)*bernoulliTiltProb (p i:ℝ) (s i)=m i)
    (hp:∀ᶠ i in l,0<(p i:ℝ) ∧ (p i:ℝ)<1) :
    let Ds:=fun i=>(m i+k i:ℕ)*bernoulliTiltVariance (p i:ℝ) (s i)
    Tendsto Ds l atTop ∧ Tendsto m l atTop ∧ Tendsto k l atTop ∧
    Tendsto (fun i=>let N:=m i+k i; let n:ℝ:=(N:ℝ); let r:ℝ:=(m i:ℝ)/n
      (ProbabilityTheory.binomial N (p i)).real {m i}/
        (Real.exp (-(n*binaryRelativeEntropy r (p i)))/Real.sqrt (2*Real.pi*n*r*(1-r)))) l (𝓝 1) := by
  dsimp only
  obtain ⟨hd,hm,hk⟩:=homogeneous_saddle_divergent_parts m k p s B hB hD hmatch
  exact ⟨hd,hm,hk,binomial_saddle_stirling_limit m k p hm hk hp⟩

end MathLibrary.OpticalCoherence
