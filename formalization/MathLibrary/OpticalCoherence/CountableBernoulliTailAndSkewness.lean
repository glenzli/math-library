import MathLibrary.OpticalCoherence.CountableBernoulliModerateDeviations

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-62564f39cf1d69f5。真实谱计数中偏差明确规模和实际三阶中心矩。 -/
theorem quarter_root_moderate_scale (D:ℝ) (hD:0<D) :
    D^(1/4:ℝ)/Real.sqrt D=D^(-1/4:ℝ) ∧
    D^(1/4:ℝ)*Real.sqrt D=D^(3/4:ℝ) ∧
    (D^(1/4:ℝ))^2=Real.sqrt D := by
  rw [Real.sqrt_eq_rpow]
  refine ⟨?_,?_,?_⟩
  · rw [←Real.rpow_sub hD]
    congr 1
    norm_num
  · rw [←Real.rpow_add hD]
    congr 1
    norm_num
  · rw [←Real.rpow_natCast,←Real.rpow_mul hD.le]
    congr 1
    norm_num

section Quarter
variable {Ω:Type*} [MeasurableSpace Ω] (μ:ℝ→Measure Ω) [∀ c,IsProbabilityMeasure (μ c)]
variable (X:ℝ→ℕ→Ω→ℝ) (p:ℝ→ℕ→ℝ)
variable (h:∀ c,IndependentBernoulliSpectrum (μ c) (X c) (p c)) (hp:∀ c,Summable (p c))
variable (hD:Tendsto (fun c=>∑' j,bernoulliSpectralVariance (p c) j) atTop atTop)
include h hp hD

/-- Math Workspace anchor: h-62564f39cf1d69f5。真实谱计数中偏差明确规模和实际三阶中心矩。 -/
theorem bernoulli_quarter_log_rate :
    Tendsto (fun c=>Real.log ((μ c).real {ω|
      (∑' j,bernoulliSpectralVariance (p c) j)^(3/4:ℝ)≤
        bernoulliCenteredCount (X c) (p c) ω})/Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j)) atTop (𝓝 (-1/2)) := by
  let D:ℝ→ℝ:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
  let a:ℝ→ℝ:=fun c=>(D c)^(1/4:ℝ)
  have ha:Tendsto a atTop atTop:=(tendsto_rpow_atTop (show (0:ℝ)<1/4 by norm_num)).comp hD
  have hs:Tendsto (fun c=>a c/Real.sqrt (D c)) atTop (𝓝 0):=by
    have ht:=(tendsto_rpow_neg_atTop (show (0:ℝ)<1/4 by norm_num)).comp hD
    apply ht.congr'
    filter_upwards [hD.eventually_ge_atTop 1] with c hc
    have hc':0<D c:=by linarith
    change (D c)^(-(1/4:ℝ))=a c/Real.sqrt (D c)
    simpa only [a,neg_div] using (quarter_root_moderate_scale (D c) hc').1.symm
  have ht:=(bernoulli_source_thm344 μ X p h hp hD a ha hs).1
  apply ht.congr'
  filter_upwards [hD.eventually_ge_atTop 1] with c hc
  have hc':0<D c:=by linarith
  have he:=quarter_root_moderate_scale (D c) hc'
  change Real.log ((μ c).real {ω|a c*Real.sqrt (D c)≤bernoulliCenteredCount (X c) (p c) ω})/(a c)^2=
      Real.log ((μ c).real {ω|D c^(3/4:ℝ)≤bernoulliCenteredCount (X c) (p c) ω})/Real.sqrt (D c)
  unfold a
  rw [he.2.1,he.2.2]

omit hD in
/-- Math Workspace anchor: h-62564f39cf1d69f5。真实谱计数中偏差明确规模和实际三阶中心矩。 -/
theorem sinc_bernoulli_source_ex345 (C:ℝ) (hb:∀ᶠ c:ℝ in atTop,
      |(∑' j,bernoulliSpectralVariance (p c) j)-(Real.pi⁻¹)^2*Real.log (2*c)|≤C) :
    Tendsto (fun c=>Real.log ((μ c).real {ω|
      (∑' j,bernoulliSpectralVariance (p c) j)^(3/4:ℝ)≤
        bernoulliCenteredCount (X c) (p c) ω})/Real.sqrt (Real.log (2*c))) atTop (𝓝 (-1/(2*Real.pi))) := by
  let D:ℝ→ℝ:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
  let L:ℝ→ℝ:=fun c=>Real.sqrt (Real.log (2*c))
  let P:ℝ→ℝ:=fun c=>(μ c).real {ω|D c^(3/4:ℝ)≤bernoulliCenteredCount (X c) (p c) ω}
  have hscale:=sinc_variance_asymptotic_consequences D C hb
  have hq:=bernoulli_quarter_log_rate μ X p h hp hscale.1
  have hscale':Tendsto (fun c=>Real.sqrt (D c)/L c) atTop (𝓝 Real.pi⁻¹):=by
    have hh:=hscale.2.const_mul Real.pi⁻¹
    rw [mul_one] at hh
    apply hh.congr'
    apply Eventually.of_forall
    intro c
    change Real.pi⁻¹*(Real.sqrt (D c)/(Real.pi⁻¹*L c))=Real.sqrt (D c)/L c
    rw [←mul_div_assoc,mul_div_mul_left _ _ (by positivity:Real.pi⁻¹≠0)]
  have ht:=hq.mul hscale'
  have hc:(-1/2:ℝ)*Real.pi⁻¹= -1/(2*Real.pi):=by field_simp
  rw [hc] at ht
  change Tendsto (fun c=>Real.log (P c)/L c) atTop _
  apply ht.congr'
  filter_upwards [hscale.1.eventually_ge_atTop 1] with c hD'
  have hd:Real.sqrt (D c)≠0:=ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  change Real.log (P c)/Real.sqrt (D c)*(Real.sqrt (D c)/L c)=Real.log (P c)/L c
  rw [div_mul_div_comm,mul_comm (Real.sqrt (D c)) (L c),mul_div_mul_right _ _ hd]

end Quarter

/-- Math Workspace anchor: h-62564f39cf1d69f5。真实谱计数中偏差明确规模和实际三阶中心矩。 -/
theorem log_rate_does_not_imply_relative_probability :
    Tendsto (fun D:ℝ=>Real.log (Real.exp (-Real.sqrt D/2))/Real.sqrt D) atTop (𝓝 (-1/2)) ∧
    Tendsto (fun D:ℝ=>Real.log (Real.exp (-Real.sqrt D/2-D^(1/4:ℝ)))/Real.sqrt D) atTop (𝓝 (-1/2)) ∧
    Tendsto (fun D:ℝ=>Real.exp (-Real.sqrt D/2-D^(1/4:ℝ))/Real.exp (-Real.sqrt D/2)) atTop (𝓝 0) := by
  have hconst:Tendsto (fun _:ℝ=>(-1/2:ℝ)) atTop (𝓝 (-1/2)):=tendsto_const_nhds
  constructor
  · apply hconst.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with D hD
    rw [Real.log_exp]
    symm
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by linarith:0<D))]
  constructor
  · have ht:=tendsto_rpow_neg_atTop (show (0:ℝ)<1/4 by norm_num)
    have hlim:=hconst.sub ht
    rw [sub_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with D hD
    rw [Real.log_exp,sub_div]
    have he:=quarter_root_moderate_scale D (by linarith)
    rw [he.1,show (-(1/4):ℝ)= -1/4 by ring_nf]
    have hd:Real.sqrt D≠0:=ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    field_simp
  · have ht:=tendsto_rpow_atTop (show (0:ℝ)<1/4 by norm_num)
    have ht':Tendsto (fun D:ℝ=> -(D^(1/4:ℝ))) atTop atBot:=tendsto_neg_atTop_atBot.comp ht
    apply (Real.tendsto_exp_atBot.comp ht').congr'
    apply Eventually.of_forall
    intro D
    change Real.exp (-(D^(1/4:ℝ)))=_
    dsimp only
    rw [←Real.exp_sub]
    congr 1
    ring_nf

/-- Math Workspace anchor: h-7985c6df42bddb38。真实谱计数中偏差明确规模和实际三阶中心矩。 -/
def bernoulliThirdCumulant (p:ℕ→ℝ) : ℝ :=
    ∑' j,bernoulliSpectralVariance p j*(1-2*p j)

section Skewness
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-7985c6df42bddb38。真实谱计数中偏差明确规模和实际三阶中心矩。 -/
theorem bernoulli_coordinate_centered_third (j:ℕ) :
    (∫ ω,(X j ω-p j)^3 ∂μ)=p j*(1-p j)*(1-2*p j) := by
  let l:=p j
  have hX:Integrable (X j) μ:=(bernoulli_spectral_coordinate_memLp h j).integrable (by norm_num)
  have he:(fun ω=>(X j ω-l)^3)=fun ω=>(((1-l)^3+l^3)*X j ω)-l^3:=by
    funext ω
    rcases h.binary j ω with h0|h1
    · rw [h0];ring_nf
    · rw [h1];ring_nf
  change (∫ ω,(X j ω-l)^3 ∂μ)=_
  rw [he,integral_sub (hX.const_mul _) (integrable_const _),integral_const_mul,h.mean,integral_const,probReal_univ,one_smul]
  change ((1-l)^3+l^3)*l-l^3=l*(1-l)*(1-2*l)
  ring_nf

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-7985c6df42bddb38。真实谱计数中偏差明确规模和实际三阶中心矩。 -/
theorem bernoulli_third_cumulant_abs_summable (hp:Summable p) :
    Summable (fun j=>|bernoulliSpectralVariance p j*(1-2*p j)|) := by
  apply Summable.of_nonneg_of_le (fun j=>abs_nonneg _) _ (bernoulli_spectral_variance_summable h hp)
  intro j
  rw [abs_mul,abs_of_nonneg (bernoulli_spectral_variance_nonneg h j)]
  have he:|1-2*p j|≤1:=abs_le.mpr ⟨by linarith [h.p_le_one j],by linarith [h.p_nonneg j]⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left he (bernoulli_spectral_variance_nonneg h j)

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-7985c6df42bddb38。真实谱计数中偏差明确规模和实际三阶中心矩。 -/
theorem bernoulli_third_cumulant_abs_bound (hp:Summable p) :
    |bernoulliThirdCumulant p|≤∑' j,bernoulliSpectralVariance p j := by
  obtain ⟨_,_,he,_⟩:=bernoulli_cumulant_series_zero_derivatives p hp h.p_nonneg h.p_le_one
  unfold bernoulliThirdCumulant
  rw [←he]
  exact (bernoulli_cumulant_series_zero_bounds p hp h.p_nonneg h.p_le_one).1

/-- Math Workspace anchor: h-7985c6df42bddb38。真实谱计数中偏差明确规模和实际三阶中心矩。 -/
theorem bernoulli_centered_mgf_eq (hp:Summable p) :
    mgf (bernoulliCenteredCount X p) μ=
      fun s=>Real.exp (bernoulliActualCenteredCumulant μ X p s) := by
  funext s
  exact bernoulli_centered_exp_integral h hp s

/-- Math Workspace anchor: h-7985c6df42bddb38。真实谱计数中偏差明确规模和实际三阶中心矩。 -/
theorem bernoulli_centered_exp_set (hp:Summable p) :
    integrableExpSet (bernoulliCenteredCount X p) μ=univ := by
  ext s
  simp only [mem_univ,iff_true,integrableExpSet,mem_setOf_eq]
  exact bernoulli_centered_exp_integrable h hp s

/-- Math Workspace anchor: h-7985c6df42bddb38。真实谱计数中偏差明确规模和实际三阶中心矩。 -/
theorem bernoulli_centered_mgf_third_zero (hp:Summable p) :
    iteratedDeriv 3 (mgf (bernoulliCenteredCount X p) μ) 0=bernoulliThirdCumulant p := by
  let G:=bernoulliActualCenteredCumulant μ X p
  let A:=fun s:ℝ=>bernoulliTiltSeries1 p s-(∑' j,p j)
  let B:=bernoulliTiltSeries2 p
  let C:=bernoulliTiltSeries3 p
  have hG(s:ℝ):HasDerivAt G (A s) s:=bernoulli_centered_cumulant_hasDerivAt h hp s
  have hA(s:ℝ):HasDerivAt A (B s) s:=bernoulli_centered_cumulant_first_hasDerivAt h hp s
  have hB(s:ℝ):HasDerivAt B (C s) s:=bernoulli_cumulant_series_hasDerivAt3 p hp h.p_nonneg h.p_le_one s
  have hz:G 0=0:=bernoulli_centered_cumulant_zero h hp
  have hAz:A 0=0:=bernoulli_centered_cumulant_first_zero (p:=p)
  have hm1:deriv (mgf (bernoulliCenteredCount X p) μ)=fun s=>Real.exp (G s)*A s:=by
    rw [bernoulli_centered_mgf_eq h hp]
    funext s
    rw [((hG s).exp).deriv,mul_comm]
  have hm2:deriv (fun s=>Real.exp (G s)*A s)=fun s=>Real.exp (G s)*((A s)^2+B s):=by
    funext s
    have he:=(((hG s).exp).mul (hA s)).deriv
    change deriv (fun s=>Real.exp (G s)*A s) s=_ at he
    rw [he]
    ring_nf
  have hm3:HasDerivAt (fun s=>Real.exp (G s)*((A s)^2+B s))
    ((Real.exp (G 0)*A 0)*(A 0^2+B 0)+Real.exp (G 0)*(2*A 0*B 0+C 0)) 0:=by
    convert ((hG 0).exp).mul (((hA 0).pow 2).add (hB 0)) using 1
    simp only [Pi.add_apply,Pi.pow_apply]
    ring_nf
  rw [hz,hAz] at hm3
  simp only [Real.exp_zero,zero_mul,mul_zero,one_mul,zero_add] at hm3
  rw [show (3:ℕ)=2+1 by decide,iteratedDeriv_succ,show (2:ℕ)=1+1 by decide,
    iteratedDeriv_succ,show (1:ℕ)=0+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero,hm1,hm2,hm3.deriv]
  unfold C bernoulliThirdCumulant bernoulliTiltSeries3 bernoulliSpectralVariance
  simp_rw [(bernoulli_tilt_at_zero _).2.2.2.1]

/-- Math Workspace anchor: h-7985c6df42bddb38。真实谱计数中偏差明确规模和实际三阶中心矩。 -/
theorem bernoulli_actual_centered_third_moment (hp:Summable p) :
    (∫ ω,(bernoulliCenteredCount X p ω)^3 ∂μ)=bernoulliThirdCumulant p := by
  have hi:(0:ℝ)∈interior (integrableExpSet (bernoulliCenteredCount X p) μ):=by
    rw [bernoulli_centered_exp_set h hp,interior_univ]
    trivial
  have ht:=iteratedDeriv_mgf hi 3
  rw [bernoulli_centered_mgf_third_zero h hp] at ht
  simpa only [zero_mul,Real.exp_zero,mul_one,Pi.pow_apply] using ht.symm

/-- Math Workspace anchor: h-7985c6df42bddb38。真实谱计数中偏差明确规模和实际三阶中心矩。 -/
theorem bernoulli_source_ex351 (hp:Summable p) :
    (∀ j,(∫ ω,(X j ω-p j)^3 ∂μ)=p j*(1-p j)*(1-2*p j)) ∧
      Summable (fun j=>|bernoulliSpectralVariance p j*(1-2*p j)|) ∧
      (∫ ω,(bernoulliCenteredCount X p ω)^3 ∂μ)=bernoulliThirdCumulant p ∧
      |bernoulliThirdCumulant p|≤∑' j,bernoulliSpectralVariance p j :=
  ⟨bernoulli_coordinate_centered_third h,bernoulli_third_cumulant_abs_summable h hp,
   bernoulli_actual_centered_third_moment h hp,bernoulli_third_cumulant_abs_bound h hp⟩
end Skewness

end MathLibrary.OpticalCoherence
