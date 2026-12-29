import MathLibrary.OpticalCoherence.CountableBernoulliCumulants
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open MeasureTheory ProbabilityTheory Filter Set unitInterval
open scoped ENNReal NNReal Topology ProbabilityTheory unitInterval
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-53a9375a417697e9。真实 Bernoulli 特征函数及相对倾斜方差。 -/
def bernoulliCharFactor (l s:ℝ) : ℂ :=
  1+(Complex.exp ((s:ℂ)*Complex.I)-1)*(l:ℂ)

/-- Math Workspace anchor: h-53a9375a417697e9。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem bernoulli_char_factor_norm_sq (l s:ℝ) :
    ‖bernoulliCharFactor l s‖^2=1-4*l*(1-l)*(Real.sin (s/2))^2 := by
  unfold bernoulliCharFactor
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.add_im,Complex.sub_im,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im]
  have he:Real.cos s=1-2*(Real.sin (s/2))^2:=by
    have hc:=Real.cos_two_mul' (s/2)
    rw [show 2*(s/2)=s by ring_nf] at hc
    nlinarith [Real.sin_sq_add_cos_sq (s/2)]
  linear_combination l^2*(Real.sin_sq_add_cos_sq s)+2*l*(1-l)*he

/-- Math Workspace anchor: h-53a9375a417697e9。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem bernoulli_char_factor_bound (l s:ℝ) :
    ‖bernoulliCharFactor l s‖≤Real.exp (-2*l*(1-l)*(Real.sin (s/2))^2) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp
  rw [bernoulli_char_factor_norm_sq,←Real.exp_nat_mul]
  have he:=Real.add_one_le_exp (-4*l*(1-l)*(Real.sin (s/2))^2)
  convert he using 1 <;> ring_nf

/-- Math Workspace anchor: h-53a9375a417697e9。真实 Bernoulli 特征函数及相对倾斜方差。 -/
def bernoulliCenteredCharacteristic {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (X:ℕ→Ω→ℝ) (p:ℕ→ℝ) (s:ℝ) : ℂ :=
  ∫ ω,Complex.exp ((s:ℂ)*((bernoulliSpectralTotalNat X ω:ℂ)-(∑' j,p j:ℝ))*Complex.I) ∂μ

/-- Math Workspace anchor: h-53a9375a417697e9。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem bernoulli_centered_char_eq_pgf {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (X:ℕ→Ω→ℝ) (p:ℕ→ℝ) (s:ℝ) :
    bernoulliCenteredCharacteristic μ X p s=
      Complex.exp ((-(s*(∑' j,p j)):ℝ)*Complex.I)*bernoulliSpectralPGF μ X (Complex.exp ((s:ℂ)*Complex.I)) := by
  unfold bernoulliCenteredCharacteristic bernoulliSpectralPGF
  have he:(fun ω=>Complex.exp ((s:ℂ)*((bernoulliSpectralTotalNat X ω:ℂ)-(∑' j,p j:ℝ))*Complex.I))=
      fun ω=>Complex.exp ((-(s*(∑' j,p j)):ℝ)*Complex.I)*
        (Complex.exp ((s:ℂ)*Complex.I))^bernoulliSpectralTotalNat X ω:=by
    funext ω
    rw [←Complex.exp_nat_mul,←Complex.exp_add]
    congr 1
    push_cast
    ring_nf
  rw [he]
  exact integral_const_mul (μ:=μ) _ _

/-- Math Workspace anchor: h-53a9375a417697e9。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem bernoulli_centered_char_norm_eq_pgf {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (X:ℕ→Ω→ℝ) (p:ℕ→ℝ) (s:ℝ) :
    ‖bernoulliCenteredCharacteristic μ X p s‖=
      ‖bernoulliSpectralPGF μ X (Complex.exp ((s:ℂ)*Complex.I))‖ := by
  rw [bernoulli_centered_char_eq_pgf,norm_mul,Complex.norm_exp]
  simp

/-- Math Workspace anchor: h-53a9375a417697e9。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem bernoulli_partial_char_bound (p:ℕ→ℝ) (J:ℕ) (s:ℝ) :
    ‖∏ j∈Finset.range J,bernoulliCharFactor (p j) s‖≤
      Real.exp (-2*(∑ j∈Finset.range J,bernoulliSpectralVariance p j)*(Real.sin (s/2))^2) := by
  rw [Complex.norm_prod]
  have he:-2*(∑ j∈Finset.range J,bernoulliSpectralVariance p j)*(Real.sin (s/2))^2=
    ∑ j∈Finset.range J,(-2*p j*(1-p j)*(Real.sin (s/2))^2):=by
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold bernoulliSpectralVariance
    ring_nf
  rw [he,Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun j _=>bernoulli_char_factor_bound _ _)

section Actual
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-53a9375a417697e9。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem bernoulli_centered_source_prop341 (hp:Summable p) (s:ℝ) :
    ‖bernoulliCenteredCharacteristic μ X p s‖≤
      Real.exp (-2*(∑' j,bernoulliSpectralVariance p j)*(Real.sin (s/2))^2) := by
  have ht:=bernoulli_partial_pgf_tendsto h hp (Complex.exp ((s:ℂ)*Complex.I))
  simp_rw [bernoulli_partial_pgf h] at ht
  have hn:Tendsto (fun J=>‖∏ j∈Finset.range J,bernoulliCharFactor (p j) s‖) atTop
     (𝓝 ‖bernoulliSpectralPGF μ X (Complex.exp ((s:ℂ)*Complex.I))‖):=
    (continuous_norm.tendsto _).comp ht
  have hv:Summable (bernoulliSpectralVariance p):=bernoulli_spectral_variance_summable h hp
  have hlim:Tendsto (fun J=>Real.exp (-2*(∑ j∈Finset.range J,bernoulliSpectralVariance p j)*(Real.sin (s/2))^2))
    atTop (𝓝 (Real.exp (-2*(∑' j,bernoulliSpectralVariance p j)*(Real.sin (s/2))^2))):=
    (Real.continuous_exp.tendsto _).comp
      ((tendsto_const_nhds.mul hv.hasSum.tendsto_sum_nat).mul tendsto_const_nhds)
  rw [bernoulli_centered_char_norm_eq_pgf]
  exact le_of_tendsto_of_tendsto hn hlim (Eventually.of_forall fun J=>bernoulli_partial_char_bound p J s)

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] h in
/-- Math Workspace anchor: h-53a9375a417697e9。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem bernoulli_sin_half_period_bound (s:ℝ) (hs:|s|≤Real.pi) :
    |s|/Real.pi≤|Real.sin (s/2)| := by
  have hpi:=Real.pi_pos
  by_cases hsign:0≤s
  · rw [abs_of_nonneg hsign] at hs ⊢
    have he:=Real.mul_le_sin (show 0≤s/2 by linarith) (show s/2≤Real.pi/2 by linarith)
    have hh:s/Real.pi=2/Real.pi*(s/2):=by ring_nf
    rw [hh]
    exact he.trans (le_abs_self _)
  · have hsneg:s≤0:=le_of_not_ge hsign
    rw [abs_of_nonpos hsneg] at hs ⊢
    have he:=Real.mul_le_sin (show 0≤(-s)/2 by linarith) (show (-s)/2≤Real.pi/2 by linarith)
    have hh:(-s)/Real.pi=2/Real.pi*((-s)/2):=by ring_nf
    rw [hh]
    have ht:Real.sin ((-s)/2)=-Real.sin (s/2):=by rw [neg_div,Real.sin_neg]
    rw [ht] at he
    exact he.trans (neg_le_abs _)

/-- Math Workspace anchor: h-53a9375a417697e9。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem bernoulli_centered_char_period_bound (hp:Summable p) (s:ℝ) (hs:|s|≤Real.pi) :
    ‖bernoulliCenteredCharacteristic μ X p s‖≤
      Real.exp (-2*(∑' j,bernoulliSpectralVariance p j)*s^2/Real.pi^2) := by
  apply (bernoulli_centered_source_prop341 h hp s).trans
  apply Real.exp_le_exp.mpr
  have hh:=pow_le_pow_left₀ (div_nonneg (abs_nonneg s) Real.pi_pos.le) (bernoulli_sin_half_period_bound s hs) 2
  rw [div_pow,sq_abs,sq_abs] at hh
  have hv:0≤∑' j,bernoulliSpectralVariance p j:=tsum_nonneg (bernoulli_spectral_variance_nonneg h)
  calc
    _≤(-2*(∑' j,bernoulliSpectralVariance p j))*(s^2/Real.pi^2):=
      mul_le_mul_of_nonpos_left hh (by linarith)
    _=_:=by ring_nf

end Actual

/-- Math Workspace anchor: h-e8b16b08d3dc1439。真实 Bernoulli 特征函数及相对倾斜方差。 -/
def halfBernoulliProbReal (j:ℕ) : ℝ := if j=0 then 1/2 else 0
/-- Math Workspace anchor: h-e8b16b08d3dc1439。真实 Bernoulli 特征函数及相对倾斜方差。 -/
def halfBernoulliProb (j:ℕ) : I :=
  ⟨halfBernoulliProbReal j,by unfold halfBernoulliProbReal;split <;> norm_num⟩

/-- Math Workspace anchor: h-e8b16b08d3dc1439。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem half_bernoulli_family :
    IndependentBernoulliSpectrum (spectralBernoulliProduct halfBernoulliProb)
      spectralBernoulliCoordinate halfBernoulliProbReal :=
  spectral_bernoulli_actual_family halfBernoulliProb

/-- Math Workspace anchor: h-e8b16b08d3dc1439。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem half_bernoulli_prob_summable : Summable halfBernoulliProbReal :=
  summable_of_ne_finset_zero (s:={0}) (fun j hj=>by
    have hz:j≠0:=by simpa using hj
    simp [halfBernoulliProbReal,hz])

/-- Math Workspace anchor: h-e8b16b08d3dc1439。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem half_bernoulli_prob_tsum : (∑' j,halfBernoulliProbReal j)=1/2 := by
  rw [tsum_eq_sum (s:={0}) (fun j hj=>by
    have hne:j≠0:=by simpa using hj
    simp [halfBernoulliProbReal,hne])]
  norm_num [halfBernoulliProbReal]

/-- Math Workspace anchor: h-e8b16b08d3dc1439。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem half_bernoulli_var_tsum : (∑' j,bernoulliSpectralVariance halfBernoulliProbReal j)=1/4 := by
  rw [tsum_eq_sum (s:={0}) (fun j hj=>by
    have hne:j≠0:=by simpa using hj
    simp [halfBernoulliProbReal,hne,bernoulliSpectralVariance])]
  norm_num [halfBernoulliProbReal,bernoulliSpectralVariance]

/-- Math Workspace anchor: h-e8b16b08d3dc1439。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem half_bernoulli_pgf (z:ℂ) :
    bernoulliSpectralPGF (spectralBernoulliProduct halfBernoulliProb) spectralBernoulliCoordinate z=(1+z)/2 := by
  rw [bernoulli_pgf_fredholm half_bernoulli_family half_bernoulli_prob_summable]
  unfold bernoulliFredholmProduct
  rw [tprod_eq_prod (s:={0}) (fun j hj=>by
    have hne:j≠0:=by simpa using hj
    simp [halfBernoulliProbReal,hne])]
  norm_num [halfBernoulliProbReal]
  ring_nf

/-- Math Workspace anchor: h-e8b16b08d3dc1439。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem half_bernoulli_centered_char (s:ℝ) :
    bernoulliCenteredCharacteristic (spectralBernoulliProduct halfBernoulliProb)
      spectralBernoulliCoordinate halfBernoulliProbReal s=(Real.cos (s/2):ℂ) := by
  rw [bernoulli_centered_char_eq_pgf,half_bernoulli_prob_tsum,half_bernoulli_pgf]
  have hphase:((-(s*(1/2)):ℝ):ℂ)*Complex.I=((-(s/2):ℝ):ℂ)*Complex.I:=by push_cast;ring_nf
  rw [hphase]
  calc
    _=(Complex.exp (((-(s/2):ℝ):ℂ)*Complex.I)+
       Complex.exp (((-(s/2):ℝ):ℂ)*Complex.I)*Complex.exp ((s:ℂ)*Complex.I))/2:=by ring_nf
    _=(Complex.exp (((-(s/2):ℝ):ℂ)*Complex.I)+Complex.exp (((s/2:ℝ):ℂ)*Complex.I))/2:=by
      rw [←Complex.exp_add]
      have he:((-(s/2):ℝ):ℂ)*Complex.I+(s:ℂ)*Complex.I=((s/2:ℝ):ℂ)*Complex.I:=by push_cast;ring_nf
      rw [he]
    _=_:=by
      rw [Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg]
      push_cast
      ring_nf

/-- Math Workspace anchor: h-e8b16b08d3dc1439。真实 Bernoulli 特征函数及相对倾斜方差。 -/
theorem half_bernoulli_source_ex341 (s:ℝ) :
    ‖bernoulliCenteredCharacteristic (spectralBernoulliProduct halfBernoulliProb)
      spectralBernoulliCoordinate halfBernoulliProbReal s‖=|Real.cos (s/2)| ∧
    ‖bernoulliCenteredCharacteristic (spectralBernoulliProduct halfBernoulliProb)
      spectralBernoulliCoordinate halfBernoulliProbReal s‖≤Real.exp (-(Real.sin (s/2))^2/2) ∧
    ‖bernoulliCenteredCharacteristic (spectralBernoulliProduct halfBernoulliProb)
      spectralBernoulliCoordinate halfBernoulliProbReal Real.pi‖=0 ∧
    0<Real.exp (-1/2) := by
  refine ⟨?_,?_,?_,Real.exp_pos _⟩
  · rw [half_bernoulli_centered_char,Complex.norm_real,Real.norm_eq_abs]
  · have hb:=bernoulli_centered_source_prop341 half_bernoulli_family half_bernoulli_prob_summable s
    rw [half_bernoulli_var_tsum] at hb
    convert hb using 1
    ring_nf
  · rw [half_bernoulli_centered_char,Real.cos_pi_div_two,Complex.ofReal_zero,norm_zero]

end MathLibrary.OpticalCoherence
