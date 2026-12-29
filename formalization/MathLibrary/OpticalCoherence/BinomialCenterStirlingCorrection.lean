import MathLibrary.OpticalCoherence.FiniteBernoulliSaddleExercises

open MeasureTheory ProbabilityTheory Filter Set unitInterval
open scoped ENNReal NNReal Topology ProbabilityTheory unitInterval
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-b56712addd280d3a。真实对称二项中心Stirling首修正。 -/
theorem stirling_log_step_lower (n:ℕ) (hn:0<n) :
    (1:ℝ)/(3*(2*(n:ℝ)+1)^2)≤Real.log (Stirling.stirlingSeq n)-Real.log (Stirling.stirlingSeq (n+1)) := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hs:=Stirling.log_stirlingSeq_diff_hasSum j
  have hl:=hs.summable.le_tsum 0 (fun k hk=>by positivity)
  rw [hs.tsum_eq] at hl
  push_cast at hl ⊢
  convert hl using 1; simp; ring_nf

/-- Math Workspace anchor: h-b56712addd280d3a。真实对称二项中心Stirling首修正。 -/
theorem stirling_log_step_error (n:ℕ) (hn:0<n) :
    let x:ℝ:=(n:ℝ)
    let δ:=1/(12*x)-1/(12*(x+1))-(Real.log (Stirling.stirlingSeq n)-Real.log (Stirling.stirlingSeq (n+1)))
    0≤δ ∧ δ≤1/x^3-1/(x+1)^3 := by
  dsimp only
  let x:ℝ:=(n:ℝ)
  have hx:0<x:=by unfold x;exact_mod_cast hn
  have hx1:0<x+1:=by positivity
  have hd:1/(12*x)-1/(12*(x+1))=1/(12*x*(x+1)):=by field_simp;ring
  have hu:=Stirling.log_stirlingSeq_diff_le n
  change Real.log (Stirling.stirlingSeq n)-Real.log (Stirling.stirlingSeq (n+1))≤1/(12*x*(x+1)) at hu
  have hl:=stirling_log_step_lower n hn
  change 1/(3*(2*x+1)^2)≤_ at hl
  change 0≤1/(12*x)-1/(12*(x+1))-(Real.log (Stirling.stirlingSeq n)-Real.log (Stirling.stirlingSeq (n+1))) ∧
    1/(12*x)-1/(12*(x+1))-(Real.log (Stirling.stirlingSeq n)-Real.log (Stirling.stirlingSeq (n+1)))≤1/x^3-1/(x+1)^3
  rw [hd]
  refine ⟨sub_nonneg.mpr hu,?_⟩
  have he:1/(12*x*(x+1))-1/(3*(2*x+1)^2)=1/(12*x*(x+1)*(2*x+1)^2):=by
    field_simp
    ring
  apply (sub_le_sub_left hl _).trans
  rw [he]
  calc
    _≤1/(x^3*(x+1)):=by
      apply one_div_le_one_div_of_le (by positivity)
      have hb:x^2≤12*(2*x+1)^2:=by nlinarith [sq_nonneg x]
      have hb':x^3*(x+1)=(x*(x+1))*x^2:=by ring
      rw [hb',show 12*x*(x+1)*(2*x+1)^2=(x*(x+1))*(12*(2*x+1)^2) by ring]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    _≤1/x^3-1/(x+1)^3:=by
      field_simp
      nlinarith [sq_nonneg x]

/-- Math Workspace anchor: h-b56712addd280d3a。真实对称二项中心Stirling首修正。 -/
theorem stirling_log_first_correction (n:ℕ) (hn:0<n) :
    |Real.log (Stirling.stirlingSeq n)-Real.log (Real.sqrt Real.pi)-1/(12*(n:ℝ))|≤1/(n:ℝ)^3 := by
  let f:=fun j:ℕ=>Real.log (Stirling.stirlingSeq (j+1))-1/(12*((j+1:ℕ):ℝ))
  let g:=fun j:ℕ=>f j+1/((j+1:ℕ):ℝ)^3
  have hf:Monotone f:=by
    apply monotone_nat_of_le_succ
    intro j
    have hh:=(stirling_log_step_error (j+1) (by omega)).1
    unfold f
    push_cast at hh ⊢
    linarith
  have hg:Antitone g:=by
    apply antitone_nat_of_succ_le
    intro j
    have hh:=(stirling_log_step_error (j+1) (by omega)).2
    unfold g f
    push_cast at hh ⊢
    linarith
  have hlim:= (Real.continuousAt_log (Real.sqrt_pos_of_pos Real.pi_pos).ne').tendsto.comp
    (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1))
  have h1:Tendsto (fun j:ℕ=>1/(12*((j+1:ℕ):ℝ))) atTop (𝓝 0):=by
    have hh:=(tendsto_const_div_atTop_nhds_zero_nat (1/12:ℝ)).comp (tendsto_add_atTop_nat 1)
    convert hh using 1
    funext j
    dsimp only [Function.comp_def]
    push_cast
    have hj:0<(1+(j:ℝ)):=by positivity
    field_simp
  have hF:Tendsto f atTop (𝓝 (Real.log (Real.sqrt Real.pi))):=by
    simpa [f] using hlim.sub h1
  have h3:Tendsto (fun j:ℕ=>1/((j+1:ℕ):ℝ)^3) atTop (𝓝 0):=by
    have hh:=(tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)
    have ht:=hh.pow 3
    simpa [Function.comp_def,div_pow] using ht
  have hG:Tendsto g atTop (𝓝 (Real.log (Real.sqrt Real.pi))):=by simpa [g] using hF.add h3
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hl:=hf.ge_of_tendsto hF j
  have hu:=hg.le_of_tendsto hG (b:=j)
  unfold f at hl
  unfold g f at hu
  rw [abs_le]
  constructor <;> linarith


/-- Math Workspace anchor: h-b56712addd280d3a。真实对称二项中心Stirling首修正。 -/
theorem stirling_log_factorial_first_correction (n:ℕ) (hn:0<n) :
    |Real.log (n.factorial:ℝ)-(((n:ℝ)+1/2)*Real.log n-n+Real.log (2*Real.pi)/2+1/(12*(n:ℝ)))|≤1/(n:ℝ)^3 := by
  have hn':0<(n:ℝ):=by exact_mod_cast hn
  have hh:=stirling_log_first_correction n hn
  rw [Stirling.log_stirlingSeq_formula,Real.log_sqrt Real.pi_pos.le,
    Real.log_mul (by norm_num : (2:ℝ)≠0) hn'.ne',Real.log_div hn'.ne' (Real.exp_pos 1).ne',Real.log_exp] at hh
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) Real.pi_pos.ne']
  convert hh using 2; ring

/-- Math Workspace anchor: h-b56712addd280d3a。真实对称二项中心Stirling首修正。 -/
def halfBinomialParameter : I := ⟨1/2,by norm_num⟩

/-- Math Workspace anchor: h-b56712addd280d3a。真实对称二项中心Stirling首修正。 -/
def evenBinomialCenterMass (l:ℕ) : ℝ := (ProbabilityTheory.binomial (l+l) halfBinomialParameter).real {l}

/-- Math Workspace anchor: h-b56712addd280d3a。真实对称二项中心Stirling首修正。 -/
def evenBinomialCenterNormalized (l:ℕ) : ℝ := Real.sqrt (Real.pi*(l:ℝ))*evenBinomialCenterMass l

/-- Math Workspace anchor: h-b56712addd280d3a。真实对称二项中心Stirling首修正。 -/
theorem halfBinomialCenter_normalization (l:ℕ) (hl:0<l) :
    evenBinomialCenterNormalized l=Real.sqrt Real.pi*Stirling.stirlingSeq (l+l)/(Stirling.stirlingSeq l*Stirling.stirlingSeq l) := by
  have hl':0<(l:ℝ):=by exact_mod_cast hl
  have hh:=binomial_stirling_normalization l l hl hl halfBinomialParameter (by norm_num [halfBinomialParameter]) (by norm_num [halfBinomialParameter])
  dsimp only at hh
  have hr:(l:ℝ)/((l+l:ℕ):ℝ)=1/2:=by push_cast;field_simp;ring
  rw [hr] at hh
  have he:binaryRelativeEntropy (1/2) halfBinomialParameter=0:=by norm_num [binaryRelativeEntropy,halfBinomialParameter]
  rw [he,mul_zero,neg_zero,Real.exp_zero,div_div_eq_mul_div,div_one] at hh
  have hden:2*Real.pi*((l+l:ℕ):ℝ)*(1/2)*(1-1/2)=Real.pi*(l:ℝ):=by push_cast;ring
  rw [hden] at hh
  exact (by simpa [evenBinomialCenterNormalized,evenBinomialCenterMass,mul_comm] using hh)

/-- Math Workspace anchor: h-b56712addd280d3a。真实对称二项中心Stirling首修正。 -/
theorem evenBinomialCenter_normalized_pos (l:ℕ) (hl:0<l) : 0<evenBinomialCenterNormalized l := by
  rw [halfBinomialCenter_normalization l hl]
  have hs(n:ℕ) (hn:0<n):0<Stirling.stirlingSeq n:=lt_of_lt_of_le (Real.sqrt_pos_of_pos Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq hn.ne')
  exact div_pos (mul_pos (Real.sqrt_pos_of_pos Real.pi_pos) (hs (l+l) (by omega))) (mul_pos (hs l hl) (hs l hl))

/-- Math Workspace anchor: h-b56712addd280d3a。真实对称二项中心Stirling首修正。 -/
theorem evenBinomialCenter_mass_pos (l:ℕ) (hl:0<l) : 0<evenBinomialCenterMass l := by
  have hh:=evenBinomialCenter_normalized_pos l hl
  unfold evenBinomialCenterNormalized at hh
  exact (pos_of_mul_pos_right hh (Real.sqrt_nonneg _))

/-- Math Workspace anchor: h-b56712addd280d3a。真实对称二项中心Stirling首修正。 -/
theorem evenBinomialCenter_log_normalized (l:ℕ) (hl:0<l) :
    |Real.log (evenBinomialCenterNormalized l)+1/(8*(l:ℝ))|≤3/(l:ℝ)^3 := by
  have hl':0<(l:ℝ):=by exact_mod_cast hl
  have hs(n:ℕ) (hn:0<n):0<Stirling.stirlingSeq n:=lt_of_lt_of_le (Real.sqrt_pos_of_pos Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq hn.ne')
  have hlog:Real.log (evenBinomialCenterNormalized l)=Real.log (Real.sqrt Real.pi)+
      Real.log (Stirling.stirlingSeq (l+l))-2*Real.log (Stirling.stirlingSeq l):=by
    rw [halfBinomialCenter_normalization l hl,Real.log_div (mul_ne_zero (Real.sqrt_pos_of_pos Real.pi_pos).ne' (hs (l+l) (by omega)).ne')
      (mul_ne_zero (hs l hl).ne' (hs l hl).ne'),Real.log_mul (Real.sqrt_pos_of_pos Real.pi_pos).ne' (hs (l+l) (by omega)).ne',
      Real.log_mul (hs l hl).ne' (hs l hl).ne']
    ring
  let a:=Real.log (Stirling.stirlingSeq (l+l))-Real.log (Real.sqrt Real.pi)-1/(12*((l+l:ℕ):ℝ))
  let b:=Real.log (Stirling.stirlingSeq l)-Real.log (Real.sqrt Real.pi)-1/(12*(l:ℝ))
  have ha:|a|≤1/((l+l:ℕ):ℝ)^3:=stirling_log_first_correction (l+l) (by omega)
  have hb:|b|≤1/(l:ℝ)^3:=stirling_log_first_correction l hl
  have hh:Real.log (evenBinomialCenterNormalized l)+1/(8*(l:ℝ))=a-2*b:=by
    rw [hlog]
    unfold a b
    push_cast
    field_simp
    ring
  rw [hh]
  calc
    _≤|a|+|2*b|:=abs_sub _ _
    _=|a|+2*|b|:=by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    _≤1/((l+l:ℕ):ℝ)^3+2*(1/(l:ℝ)^3):=by linarith
    _≤3/(l:ℝ)^3:=by
      have hc:1/((l+l:ℕ):ℝ)^3≤1/(l:ℝ)^3:=by
        apply one_div_le_one_div_of_le (by positivity)
        apply pow_le_pow_left₀ hl'.le
        push_cast
        linarith
      calc
        _≤1/(l:ℝ)^3+2*(1/(l:ℝ)^3):=add_le_add hc le_rfl
        _=_:=by ring

/-- Math Workspace anchor: h-b56712addd280d3a。真实对称二项中心Stirling首修正。 -/
theorem evenBinomialCenter_log_mass (l:ℕ) (hl:0<l) :
    |Real.log (evenBinomialCenterMass l)+Real.log (Real.pi*(l:ℝ))/2+1/(8*(l:ℝ))|≤3/(l:ℝ)^3 := by
  have hh:=evenBinomialCenter_log_normalized l hl
  have hp:0<Real.pi*(l:ℝ):=by positivity
  rw [evenBinomialCenterNormalized,Real.log_mul (Real.sqrt_pos_of_pos hp).ne' (evenBinomialCenter_mass_pos l hl).ne',Real.log_sqrt hp.le] at hh
  convert hh using 2; ring

/-- Math Workspace anchor: h-b56712addd280d3a。真实对称二项中心Stirling首修正。 -/
theorem evenBinomialCenter_first_relative_correction (l:ℕ) (hl:4≤l) :
    |evenBinomialCenterNormalized l-(1-1/(8*(l:ℝ)))|≤19/(l:ℝ)^2 := by
  have hl0:0<l:=by omega
  let x:ℝ:=(l:ℝ)
  have hx:0<x:=by unfold x;positivity
  have hx4:4≤x:=by unfold x;exact_mod_cast hl
  have hx1:1≤x:=by linarith
  let a:=Real.log (evenBinomialCenterNormalized l)
  have he:|a+1/(8*x)|≤3/x^3:=evenBinomialCenter_log_normalized l hl0
  have hb:|a|≤4/x:=by
    have hh:1/(x^3)≤1/x:=one_div_le_one_div_of_le hx (by nlinarith [sq_nonneg x])
    calc
      _=|(a+1/(8*x))-1/(8*x)|:=by ring_nf
      _≤|a+1/(8*x)|+|1/(8*x)|:=abs_sub _ _
      _≤3/x^3+1/(8*x):=by rw [abs_of_nonneg (show 0≤1/(8*x) by positivity)];exact add_le_add he le_rfl
      _≤4/x:=by
        rw [show 1/(8*x)=(1:ℝ)/8*(1/x) by ring]
        calc
          _=3*(1/x^3)+(1:ℝ)/8*(1/x):=by ring
          _≤3*(1/x)+(1:ℝ)/8*(1/x):=add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤3)) le_rfl
          _=(3+1/8)*(1/x):=by ring
          _≤4*(1/x):=mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _=_:=by ring
  have hb1:|a|≤1:=hb.trans ((div_le_iff₀ hx).mpr (by linarith))
  have hex:=Real.abs_exp_sub_one_sub_id_le hb1
  have heq:Real.exp a=evenBinomialCenterNormalized l:=Real.exp_log (evenBinomialCenter_normalized_pos l hl0)
  have hsq:a^2≤(4/x)^2:=by rw [←sq_abs a];exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hx3:1/x^3≤1/x^2:=one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg x])
  rw [heq] at hex
  change |evenBinomialCenterNormalized l-(1-1/(8*x))|≤19/x^2
  calc
    _=|(evenBinomialCenterNormalized l-1-a)+(a+1/(8*x))|:=by ring_nf
    _≤|evenBinomialCenterNormalized l-1-a|+|a+1/(8*x)|:=abs_add_le _ _
    _≤a^2+3/x^3:=by linarith
    _≤19/x^2:=by
      rw [div_pow] at hsq
      norm_num at hsq
      calc
        _≤16/x^2+3*(1/x^2):=by rw [show 3/x^3=3*(1/x^3) by ring];exact add_le_add hsq (mul_le_mul_of_nonneg_left hx3 (by norm_num))
        _=_:=by ring


/-- Math Workspace anchor: h-b56712addd280d3a。真实对称二项中心Stirling首修正。 -/
theorem evenBinomialCenter_mass_factorial (l:ℕ) :
    evenBinomialCenterMass l=(1/2:ℝ)^(l+l)*((l+l).factorial:ℝ)/((l.factorial:ℝ)^2) := by
  unfold evenBinomialCenterMass
  rw [homogeneousFinite_binomial_mass]
  have hh:((l+l).choose l:ℝ)*(l.factorial:ℝ)*(l.factorial:ℝ)=((l+l).factorial:ℝ):=by
    have h:=Nat.choose_mul_factorial_mul_factorial (n:=l+l) (k:=l) (by omega)
    rw [show l+l-l=l by omega] at h
    exact_mod_cast h
  have he:((l+l).choose l:ℝ)=((l+l).factorial:ℝ)/((l.factorial:ℝ)^2):=by
    apply (eq_div_iff (by positivity)).mpr
    rw [pow_two,←mul_assoc]
    exact hh
  rw [he,show l+l-l=l by omega,pow_add]
  norm_num [halfBinomialParameter]
  ring

/-- Math Workspace anchor: h-b56712addd280d3a。真实对称二项中心Stirling首修正。 -/
theorem evenBinomialCenter_relative_nonzero_limit :
    Tendsto (fun l:ℕ=>((l+l:ℕ):ℝ)*(evenBinomialCenterNormalized l-1)) atTop (𝓝 (-(1/4):ℝ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) _ (tendsto_const_div_atTop_nhds_zero_nat (38:ℝ))
  filter_upwards [eventually_ge_atTop 4] with l hl
  have hx:0<(l:ℝ):=by exact_mod_cast (show 0<l by omega)
  have hh:=evenBinomialCenter_first_relative_correction l hl
  have he:((l+l:ℕ):ℝ)*(evenBinomialCenterNormalized l-1)- (-(1/4):ℝ)=
      (2*(l:ℝ))*(evenBinomialCenterNormalized l-(1-1/(8*(l:ℝ)))):=by
    push_cast
    field_simp
    ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0≤2*(l:ℝ))]
  calc
    _≤2*(l:ℝ)*(19/(l:ℝ)^2):=mul_le_mul_of_nonneg_left hh (by positivity)
    _=_:=by field_simp;ring

/-- Math Workspace anchor: h-b56712addd280d3a。真实对称二项中心Stirling首修正。 -/
theorem evenBinomialCenter_scaled_relation (l:ℕ) (hl:0<l) :
    Real.sqrt (((l+l:ℕ):ℝ)/4)*evenBinomialCenterMass l=evenBinomialCenterNormalized l/Real.sqrt (2*Real.pi) := by
  have hs:0<Real.sqrt (2*Real.pi):=by positivity
  apply (eq_div_iff hs.ne').mpr
  have he:Real.sqrt (((l+l:ℕ):ℝ)/4)*Real.sqrt (2*Real.pi)=Real.sqrt (Real.pi*(l:ℝ)):=by
    rw [←Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [evenBinomialCenterNormalized,←he]
  ring

/-- Math Workspace anchor: h-b56712addd280d3a。真实对称二项中心Stirling首修正。 -/
theorem evenBinomialCenter_scaled_nonzero_limit :
    Tendsto (fun l:ℕ=>((l+l:ℕ):ℝ)*(Real.sqrt (((l+l:ℕ):ℝ)/4)*evenBinomialCenterMass l-1/Real.sqrt (2*Real.pi)))
      atTop (𝓝 (-(1/4)/Real.sqrt (2*Real.pi))) ∧ (-(1/4)/Real.sqrt (2*Real.pi):ℝ)≠0 := by
  have hp:0<Real.sqrt (2*Real.pi):=by positivity
  refine ⟨?_,div_ne_zero (by norm_num) hp.ne'⟩
  apply (evenBinomialCenter_relative_nonzero_limit.div_const (Real.sqrt (2*Real.pi))).congr'
  filter_upwards [eventually_ge_atTop 1] with l hl
  rw [evenBinomialCenter_scaled_relation l (by omega)]
  ring

/-- Math Workspace anchor: h-b56712addd280d3a。真实对称二项中心Stirling首修正。 -/
theorem evenBinomialCenter_actual_moments (l:ℕ) :
    Var[fun j:ℕ=>(j:ℝ);ProbabilityTheory.binomial (l+l) halfBinomialParameter]=((l+l:ℕ):ℝ)/4 ∧
    (∫ j:ℕ,((j:ℝ)-(l:ℝ))^3 ∂ProbabilityTheory.binomial (l+l) halfBinomialParameter)=0 := by
  constructor
  · rw [actual_binomial_count_variance]
    norm_num [halfBinomialParameter]
    ring
  · let n:=l+l
    let P:=halfFiniteBernoulliReal n
    let μ:=spectralBernoulliProduct (halfFiniteBernoulliProb n)
    let X:=spectralBernoulliCoordinate
    have h:=half_finite_bernoulli_family n
    have hsu:=half_finite_bernoulli_summable n
    have hT:halfFiniteBernoulliProb n=homogeneousFiniteParameter n halfBinomialParameter:=by
      funext j
      apply Subtype.ext
      rfl
    have hLaw:bernoulliSpectralLaw μ X=ProbabilityTheory.binomial n halfBinomialParameter:=by
      unfold μ X
      rw [hT,homogeneousFinite_binomial_law]
    rw [←hLaw,bernoulliSpectralLaw,integral_map (bernoulli_total_nat_aemeasurable h hsu) (measurable_of_countable _).aestronglyMeasurable]
    have hmean:(∑' j,P j)=(l:ℝ):=by rw [half_finite_bernoulli_mean_sum];unfold n;push_cast;ring
    have hae:∀ᵐ ω ∂μ, (bernoulliSpectralTotalNat X ω:ℝ)=bernoulliSpectralTotal X ω:=by
      filter_upwards [bernoulli_total_nat_eq_ncard_ae h hsu,bernoulli_spectral_total_ncard_ae h hsu] with ω hn ht
      rw [hn.2,ht.2]
    have hc: (fun ω=>(↑(bernoulliSpectralTotalNat X ω)-(l:ℝ))^3)=ᵐ[μ]
        (fun ω=>(bernoulliCenteredCount X P ω)^3):=by
      filter_upwards [hae] with ω hh
      unfold bernoulliCenteredCount
      rw [hh,hmean]
    exact (integral_congr_ae hc).trans (half_finite_bernoulli_actual_moments n).2.2


/-- Math Workspace anchor: h-b56712addd280d3a。真实对称二项中心Stirling首修正。 -/
theorem even_binomial_source_ex354 (l:ℕ) (hl:4≤l) :
    let n:ℝ:=((l+l:ℕ):ℝ)
    ∃ E:ℝ, |E|≤76/n^2 ∧ evenBinomialCenterMass l=Real.sqrt (2/(Real.pi*n))*(1-1/(4*n)+E) := by
  dsimp only
  let n:ℝ:=((l+l:ℕ):ℝ)
  let E:=evenBinomialCenterNormalized l-(1-1/(4*n))
  have hl0:0<(l:ℝ):=by exact_mod_cast (show 0<l by omega)
  have hn:0<n:=by unfold n;positivity
  have he:n=2*(l:ℝ):=by unfold n;push_cast;ring
  have hE:1/(4*n)=1/(8*(l:ℝ)):=by rw [he];ring_nf
  have hh:=evenBinomialCenter_first_relative_correction l hl
  have hnorm:|E|≤76/n^2:=by
    unfold E
    rw [hE,he]
    exact hh.trans_eq (by field_simp;ring)
  have hs:Real.sqrt (2/(Real.pi*n))=1/Real.sqrt (Real.pi*(l:ℝ)):=by
    rw [he,show 2/(Real.pi*(2*(l:ℝ)))=(Real.pi*(l:ℝ))⁻¹ by field_simp,Real.sqrt_inv,one_div]
  refine ⟨E,hnorm,?_⟩
  change evenBinomialCenterMass l=Real.sqrt (2/(Real.pi*n))*(1-1/(4*n)+E)
  rw [hs]
  unfold E evenBinomialCenterNormalized
  have hpos:0<Real.sqrt (Real.pi*(l:ℝ)):=by positivity
  field_simp
  ring

end MathLibrary.OpticalCoherence
