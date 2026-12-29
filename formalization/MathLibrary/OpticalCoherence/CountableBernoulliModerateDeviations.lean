import MathLibrary.OpticalCoherence.CountableBernoulliAsymptoticExercises
import Mathlib.Probability.Moments.Tilted

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
def bernoulliSignedCount {Ω:Type*} (X:ℕ→Ω→ℝ) (p:ℕ→ℝ) (e:ℝ) (ω:Ω) : ℝ :=
  e*bernoulliCenteredCount X p ω

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
def bernoulliSignedLaw {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (X:ℕ→Ω→ℝ)
    (p:ℕ→ℝ) (e:ℝ) : Measure ℝ := μ.map (bernoulliSignedCount X p e)

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
def bernoulliSignedCumulant {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (X:ℕ→Ω→ℝ)
    (p:ℕ→ℝ) (e s:ℝ) : ℝ := bernoulliActualCenteredCumulant μ X p (s*e)

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
def bernoulliSignedCumulantFirst (p:ℕ→ℝ) (e s:ℝ) : ℝ :=
  e*(bernoulliTiltSeries1 p (s*e)-(∑' j,p j))

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
def bernoulliSignedCumulantSecond (p:ℕ→ℝ) (e s:ℝ) : ℝ :=
  bernoulliTiltSeries2 p (s*e)

section Actual
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem bernoulli_signed_count_aemeasurable (hp:Summable p) (e:ℝ) :
    AEMeasurable (bernoulliSignedCount X p e) μ := by
  unfold bernoulliSignedCount bernoulliCenteredCount
  exact aemeasurable_const.mul (((measurable_of_countable (fun n:ℕ=>(n:ℝ))).comp_aemeasurable
    (bernoulli_total_nat_aemeasurable h hp)).sub_const _)

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem bernoulli_signed_law_probability (hp:Summable p) (e:ℝ) :
    IsProbabilityMeasure (bernoulliSignedLaw μ X p e) :=
  μ.isProbabilityMeasure_map (bernoulli_signed_count_aemeasurable h hp e)

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem bernoulli_signed_law_tail (hp:Summable p) (e z:ℝ) :
    (bernoulliSignedLaw μ X p e).real (Ici z)=
      μ.real {ω|z≤e*bernoulliCenteredCount X p ω} := by
  unfold bernoulliSignedLaw Measure.real
  rw [Measure.map_apply_of_aemeasurable (bernoulli_signed_count_aemeasurable h hp e) measurableSet_Ici]
  rfl

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem bernoulli_signed_law_exp_integrable (hp:Summable p) (e s:ℝ) :
    Integrable (fun x:ℝ=>Real.exp (s*x)) (bernoulliSignedLaw μ X p e) := by
  unfold bernoulliSignedLaw
  apply (integrable_map_measure (show AEStronglyMeasurable (fun x:ℝ=>Real.exp (s*x))
    (μ.map (bernoulliSignedCount X p e)) by fun_prop) (bernoulli_signed_count_aemeasurable h hp e)).mpr
  have he:(fun x:Ω=>Real.exp (s*bernoulliSignedCount X p e x))=
      (fun ω=>Real.exp ((s*e)*bernoulliCenteredCount X p ω)):=by
    funext ω
    unfold bernoulliSignedCount
    rw [mul_assoc]
  rw [Function.comp_def,he]
  exact bernoulli_centered_exp_integrable h hp (s*e)

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem bernoulli_signed_law_integrable_exp_set (hp:Summable p) (e:ℝ) :
    integrableExpSet (id:ℝ→ℝ) (bernoulliSignedLaw μ X p e)=univ := by
  ext t
  simp only [mem_univ,iff_true,integrableExpSet,mem_setOf_eq,id_eq]
  exact bernoulli_signed_law_exp_integrable h hp e t

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem bernoulli_signed_law_cgf (hp:Summable p) (e:ℝ) :
    cgf (id:ℝ→ℝ) (bernoulliSignedLaw μ X p e)=bernoulliSignedCumulant μ X p e := by
  funext s
  unfold cgf bernoulliSignedLaw bernoulliSignedCumulant
  rw [mgf_id_map (bernoulli_signed_count_aemeasurable h hp e)]
  unfold mgf bernoulliSignedCount bernoulliActualCenteredCumulant bernoulliCenteredCount
  simp_rw [mul_assoc]

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem bernoulli_signed_cumulant_deriv (hp:Summable p) (e s:ℝ) :
    HasDerivAt (bernoulliSignedCumulant μ X p e) (bernoulliSignedCumulantFirst p e s) s := by
  unfold bernoulliSignedCumulant bernoulliSignedCumulantFirst
  convert (bernoulli_centered_cumulant_hasDerivAt h hp (s*e)).comp s
    ((hasDerivAt_id s).mul_const e) using 1
  simp only [one_mul]
  ring_nf

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem bernoulli_signed_cumulant_first_deriv (hp:Summable p) (e s:ℝ) (he:e^2=1) :
    HasDerivAt (bernoulliSignedCumulantFirst p e) (bernoulliSignedCumulantSecond p e s) s := by
  unfold bernoulliSignedCumulantFirst bernoulliSignedCumulantSecond
  convert ((bernoulli_centered_cumulant_first_hasDerivAt h hp (s*e)).comp s
    ((hasDerivAt_id s).mul_const e)).const_mul e using 1
  simp only [one_mul]
  calc
    _=(e*e)*bernoulliTiltSeries2 p (s*e):=by rw [←pow_two,he,one_mul]
    _=_:=by ring_nf

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem bernoulli_signed_cumulant_zero (hp:Summable p) (e:ℝ) :
    bernoulliSignedCumulant μ X p e 0=0 := by
  unfold bernoulliSignedCumulant
  rw [zero_mul,bernoulli_centered_cumulant_zero h hp]

omit h [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem bernoulli_signed_cumulant_first_zero (e:ℝ) : bernoulliSignedCumulantFirst p e 0=0 := by
  unfold bernoulliSignedCumulantFirst
  rw [zero_mul,bernoulli_centered_cumulant_first_zero,mul_zero]

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem bernoulli_signed_cumulant_second_bounds (hp:Summable p) (e s:ℝ) (he:|e|=1) (hs:0≤s) :
    Real.exp (-s)*(∑' j,bernoulliSpectralVariance p j)≤bernoulliSignedCumulantSecond p e s ∧
      bernoulliSignedCumulantSecond p e s≤Real.exp s*(∑' j,bernoulliSpectralVariance p j) := by
  have hb:=bernoulli_tilt_series_variance_bounds p hp h.p_nonneg h.p_le_one (s*e)
  rw [abs_mul,he,mul_one,abs_of_nonneg hs] at hb
  exact hb

end Actual

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem nonnegative_from_zero_on_interval (F F1:ℝ→ℝ) (s:ℝ) (hs:0≤s)
    (hF:∀ t∈Icc 0 s,HasDerivAt F (F1 t) t) (hz:F 0=0)
    (hn:∀ t∈Icc 0 s,0≤F1 t) : 0≤F s := by
  have hd:DifferentiableOn ℝ F (Icc 0 s):=fun t ht=>(hF t ht).differentiableAt.differentiableWithinAt
  have hm:MonotoneOn F (Icc 0 s):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hd.continuousOn (hd.mono interior_subset)
    intro t ht
    rw [(hF t (interior_subset ht)).deriv]
    exact hn t (interior_subset ht)
  rw [←hz]
  exact hm ⟨le_rfl,hs⟩ ⟨hs,le_rfl⟩ hs

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem nonnegative_second_from_zero_on_interval (F F1 F2:ℝ→ℝ) (s:ℝ) (hs:0≤s)
    (hF:∀ t∈Icc 0 s,HasDerivAt F (F1 t) t)
    (hF1:∀ t∈Icc 0 s,HasDerivAt F1 (F2 t) t)
    (hz:F 0=0) (hz1:F1 0=0) (hn:∀ t∈Icc 0 s,0≤F2 t) : 0≤F s := by
  apply nonnegative_from_zero_on_interval F F1 s hs hF hz
  intro t ht
  exact nonnegative_from_zero_on_interval F1 F2 t ht.1
    (fun u hu=>hF1 u ⟨hu.1,hu.2.trans ht.2⟩) hz1
    (fun u hu=>hn u ⟨hu.1,hu.2.trans ht.2⟩)

section ActualBounds
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem bernoulli_signed_cumulant_small_bounds (hp:Summable p) (e s:ℝ) (he:|e|=1)
    (he2:e^2=1) (hs:0≤s) :
    let D:=∑' j,bernoulliSpectralVariance p j
    Real.exp (-s)*D*s≤bernoulliSignedCumulantFirst p e s ∧
    bernoulliSignedCumulantFirst p e s≤Real.exp s*D*s ∧
    Real.exp (-s)*D*s^2/2≤bernoulliSignedCumulant μ X p e s ∧
    bernoulliSignedCumulant μ X p e s≤Real.exp s*D*s^2/2 := by
  let D:=∑' j,bernoulliSpectralVariance p j
  let L:=Real.exp (-s)*D
  let U:=Real.exp s*D
  let F:=bernoulliSignedCumulant μ X p e
  let F1:=bernoulliSignedCumulantFirst p e
  let F2:=bernoulliSignedCumulantSecond p e
  have hD:0≤D:=tsum_nonneg (bernoulli_spectral_variance_nonneg h)
  have hb:∀ t∈Icc 0 s,L≤F2 t ∧ F2 t≤U:=by
    intro t ht
    have hh:=bernoulli_signed_cumulant_second_bounds h hp e t he ht.1
    exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [ht.2])) hD).trans hh.1,
      hh.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) hD)⟩
  have hF(t:ℝ):HasDerivAt F (F1 t) t:=bernoulli_signed_cumulant_deriv h hp e t
  have hF1(t:ℝ):HasDerivAt F1 (F2 t) t:=bernoulli_signed_cumulant_first_deriv h hp e t he2
  have hFz:F 0=0:=bernoulli_signed_cumulant_zero h hp e
  have hF1z:F1 0=0:=bernoulli_signed_cumulant_first_zero (p:=p) e
  have hlin(K:ℝ)(t:ℝ):HasDerivAt (fun t:ℝ=>K*t) K t:=by
    simpa using (hasDerivAt_id t).const_mul K
  have hquad(K:ℝ)(t:ℝ):HasDerivAt (fun t:ℝ=>K*t^2/2) (K*t) t:=by
    convert (((hasDerivAt_id t).pow 2).const_mul K).div_const 2 using 1
    simp only [id_eq]
    ring_nf
  have hl:0≤F1 s-L*s:=nonnegative_from_zero_on_interval (fun t=>F1 t-L*t) (fun t=>F2 t-L) s hs
    (fun t _=>(hF1 t).sub (hlin L t)) (by simp [hF1z]) (fun t ht=>sub_nonneg.mpr (hb t ht).1)
  have hu:0≤U*s-F1 s:=nonnegative_from_zero_on_interval (fun t=>U*t-F1 t) (fun t=>U-F2 t) s hs
    (fun t _=>(hlin U t).sub (hF1 t)) (by simp [hF1z]) (fun t ht=>sub_nonneg.mpr (hb t ht).2)
  have hll:0≤F s-L*s^2/2:=nonnegative_second_from_zero_on_interval
    (fun t=>F t-L*t^2/2) (fun t=>F1 t-L*t) (fun t=>F2 t-L) s hs
    (fun t _=>(hF t).sub (hquad L t)) (fun t _=>(hF1 t).sub (hlin L t))
    (by simp [hFz]) (by simp [hF1z]) (fun t ht=>sub_nonneg.mpr (hb t ht).1)
  have huu:0≤U*s^2/2-F s:=nonnegative_second_from_zero_on_interval
    (fun t=>U*t^2/2-F t) (fun t=>U*t-F1 t) (fun t=>U-F2 t) s hs
    (fun t _=>(hquad U t).sub (hF t)) (fun t _=>(hlin U t).sub (hF1 t))
    (by simp [hFz]) (by simp [hF1z]) (fun t ht=>sub_nonneg.mpr (hb t ht).2)
  exact ⟨sub_nonneg.mp hl,sub_nonneg.mp hu,sub_nonneg.mp hll,sub_nonneg.mp huu⟩

end ActualBounds

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
def bernoulliSignedTilt {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (X:ℕ→Ω→ℝ)
    (p:ℕ→ℝ) (e s:ℝ) : Measure ℝ := (bernoulliSignedLaw μ X p e).tilted (fun x=>s*x)

section Tilt
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem bernoulli_signed_tilt_probability (hp:Summable p) (e s:ℝ) :
    IsProbabilityMeasure (bernoulliSignedTilt μ X p e s) := by
  haveI:=bernoulli_signed_law_probability h hp e
  exact isProbabilityMeasure_tilted (bernoulli_signed_law_exp_integrable h hp e s)

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem bernoulli_signed_tilt_moments (hp:Summable p) (e s:ℝ) (he:e^2=1) :
    (∫ x:ℝ,x ∂(bernoulliSignedTilt μ X p e s))=bernoulliSignedCumulantFirst p e s ∧
    Var[(id:ℝ→ℝ);bernoulliSignedTilt μ X p e s]=bernoulliSignedCumulantSecond p e s ∧
    MemLp (id:ℝ→ℝ) 2 (bernoulliSignedTilt μ X p e s) := by
  let ν:=bernoulliSignedLaw μ X p e
  have ht:s∈interior (integrableExpSet (id:ℝ→ℝ) ν):=by
    rw [bernoulli_signed_law_integrable_exp_set h hp e,interior_univ]
    trivial
  have hm:=integral_tilted_mul_self ht
  have hv:=variance_tilted_mul ht
  have heq:=bernoulli_signed_law_cgf h hp e
  rw [heq] at hm hv
  refine ⟨hm.trans (bernoulli_signed_cumulant_deriv h hp e s).deriv,?_,?_⟩
  · have hd:deriv (bernoulliSignedCumulant μ X p e)=bernoulliSignedCumulantFirst p e:=by
      funext t
      exact (bernoulli_signed_cumulant_deriv h hp e t).deriv
    rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,show (1:ℕ)=0+1 by decide,
      iteratedDeriv_succ,iteratedDeriv_zero,hd] at hv
    exact hv.trans (bernoulli_signed_cumulant_first_deriv h hp e s he).deriv
  · simpa using memLp_tilted_mul ht (2:ℝ≥0)

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem bernoulli_signed_tilt_band_transfer (hp:Summable p) (e s z b:ℝ) (hs:0≤s) :
    (bernoulliSignedTilt μ X p e s).real (Icc z b)≤
      Real.exp (s*b-bernoulliSignedCumulant μ X p e s)*
        μ.real {ω|z≤e*bernoulliCenteredCount X p ω} := by
  let ν:=bernoulliSignedLaw μ X p e
  let G:=bernoulliSignedCumulant μ X p e s
  haveI:=bernoulli_signed_law_probability h hp e
  have hi:=bernoulli_signed_law_exp_integrable h hp e s
  have hte:=tilted_mul_apply_eq_ofReal_integral_cgf' (X:=(id:ℝ→ℝ)) (t:=s)
    (μ:=ν) (s:=Icc z b) measurableSet_Icc hi
  rw [bernoulli_signed_law_cgf h hp e] at hte
  have hnon:0≤∫ x in Icc z b,Real.exp (s*x-G) ∂ν:=
    setIntegral_nonneg measurableSet_Icc (fun _ _=>Real.exp_nonneg _)
  have hreal:(bernoulliSignedTilt μ X p e s).real (Icc z b)=
    ∫ x in Icc z b,Real.exp (s*x-G) ∂ν:=by
    change ((ν.tilted (fun x=>s*id x)) (Icc z b)).toReal=_
    rw [hte]
    exact ENNReal.toReal_ofReal hnon
  have hF:IntegrableOn (fun x:ℝ=>Real.exp (s*x-G)) (Icc z b) ν:=by
    simp_rw [Real.exp_sub,div_eq_mul_inv]
    exact (hi.mul_const _).integrableOn
  rw [hreal]
  calc
    _≤∫ x:ℝ in Icc z b,Real.exp (s*b-G) ∂ν:=setIntegral_mono_on hF (integrableOn_const) measurableSet_Icc
      (fun x hx=>Real.exp_le_exp.mpr (sub_le_sub_right (mul_le_mul_of_nonneg_left hx.2 hs) G))
    _=Real.exp (s*b-G)*ν.real (Icc z b):=by rw [setIntegral_const,smul_eq_mul,mul_comm]
    _≤Real.exp (s*b-G)*ν.real (Ici z):=
      mul_le_mul_of_nonneg_left (measureReal_mono (fun x hx=>hx.1)) (Real.exp_nonneg _)
    _=_:=by rw [bernoulli_signed_law_tail h hp e z]

end Tilt

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem real_chebyshev_band_lower {ν:Measure ℝ} [IsProbabilityMeasure ν] (hν:MemLp (id:ℝ→ℝ) 2 ν)
    (z b r:ℝ) (hr:0<r) (hl:z+r≤∫ x:ℝ,x ∂ν) (hu:(∫ x:ℝ,x ∂ν)+r≤b) :
    1-Var[(id:ℝ→ℝ);ν]/r^2≤ν.real (Icc z b) := by
  let m:=∫ x:ℝ,x ∂ν
  have he:(Icc z b)ᶜ⊆{x:ℝ|r≤|x-m|}:=by
    intro x hx
    simp only [mem_compl_iff,mem_Icc,not_and_or,not_le] at hx
    rcases hx with hl'|hu'
    · exact (show r≤-(x-m) by linarith).trans (neg_le_abs _)
    · exact (show r≤x-m by linarith).trans (le_abs_self _)
  have hle:=measureReal_mono (μ:=ν) he
  have hcheby:=meas_ge_le_variance_div_sq hν hr
  have hreal:ν.real {x:ℝ|r≤|x-m|}≤Var[(id:ℝ→ℝ);ν]/r^2:=by
    unfold Measure.real
    have hc:0≤Var[(id:ℝ→ℝ);ν]/r^2:=div_nonneg (variance_nonneg _ _) (sq_nonneg _)
    rw [←ENNReal.toReal_ofReal hc]
    exact (ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top).mpr hcheby
  rw [measureReal_compl measurableSet_Icc,probReal_univ] at hle
  linarith

section Lower
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem bernoulli_moderate_lower_finite (hp:Summable p) (e a ε:ℝ) (he:|e|=1) (he2:e^2=1)
    (ha:0<a) (hε:0<ε) (hD:0<(∑' j,bernoulliSpectralVariance p j))
    (hslo:Real.exp (-(1+ε)*a/Real.sqrt (∑' j,bernoulliSpectralVariance p j))*(1+ε)≥1+ε/2)
    (hshi:Real.exp ((1+ε)*a/Real.sqrt (∑' j,bernoulliSpectralVariance p j))*(1+ε)≤1+3*ε/2)
    (hq:4*Real.exp ((1+ε)*a/Real.sqrt (∑' j,bernoulliSpectralVariance p j))/(ε^2*a^2)≤1/2) :
    let D:=∑' j,bernoulliSpectralVariance p j
    let z:=a*Real.sqrt D
    let s:=(1+ε)*a/Real.sqrt D
    (1/2)*Real.exp (bernoulliSignedCumulant μ X p e s-s*(1+2*ε)*z)≤
      μ.real {ω|z≤e*bernoulliCenteredCount X p ω} := by
  let D:=∑' j,bernoulliSpectralVariance p j
  let d:=Real.sqrt D
  let z:=a*d
  let s:=(1+ε)*a/d
  let ν:=bernoulliSignedTilt μ X p e s
  let m:=bernoulliSignedCumulantFirst p e s
  let v:=bernoulliSignedCumulantSecond p e s
  let r:=ε*z/2
  let b:=(1+2*ε)*z
  have hd:0<d:=Real.sqrt_pos.mpr hD
  have hd2:d^2=D:=Real.sq_sqrt hD.le
  have hz:0<z:=mul_pos ha hd
  have hs:0<s:=by unfold s;positivity
  have hr:0<r:=by unfold r;positivity
  have hsD:D*s=(1+ε)*z:=by
    unfold s z
    rw [←hd2]
    field_simp [ne_of_gt hd]
  have hlo:Real.exp (-s)*(1+ε)≥1+ε/2:=by
    change Real.exp (-(1+ε)*a/d)*(1+ε)≥_ at hslo
    unfold s
    rw [show -((1+ε)*a/d)=-(1+ε)*a/d by ring_nf]
    exact hslo
  have hhi:Real.exp s*(1+ε)≤1+3*ε/2:=hshi
  have hb:=bernoulli_signed_cumulant_small_bounds h hp e s he he2 hs.le
  dsimp only at hb
  have hml:Real.exp (-s)*D*s≤m:=hb.1
  have hmu:m≤Real.exp s*D*s:=hb.2.1
  rw [mul_assoc,hsD,←mul_assoc] at hml hmu
  have hml':(1+ε/2)*z≤m:=(mul_le_mul_of_nonneg_right hlo hz.le).trans hml
  have hmu':m≤(1+3*ε/2)*z:=hmu.trans (mul_le_mul_of_nonneg_right hhi hz.le)
  have hmlo:z+r≤m:=by unfold r;linarith
  have hmhi:m+r≤b:=by unfold r b;linarith
  have hvar:v≤Real.exp s*D:=(bernoulli_signed_cumulant_second_bounds h hp e s he hs.le).2
  have hrat:Real.exp s*D/r^2=4*Real.exp s/(ε^2*a^2):=by
    unfold r z
    rw [←hd2]
    field_simp [ne_of_gt ha,ne_of_gt hd,ne_of_gt hε]
    ring_nf
  have hvar':v/r^2≤1/2:= (div_le_div_of_nonneg_right hvar (sq_nonneg _)).trans (by rw [hrat];exact hq)
  haveI:=bernoulli_signed_tilt_probability h hp e s
  obtain ⟨hme,hve,hmem⟩:=bernoulli_signed_tilt_moments h hp e s he2
  change (∫ x:ℝ,x ∂ν)=m at hme
  change Var[(id:ℝ→ℝ);ν]=v at hve
  have hband:=real_chebyshev_band_lower hmem z b r hr (by rw [hme];exact hmlo) (by rw [hme];exact hmhi)
  rw [hve] at hband
  have hhalf:1/2≤ν.real (Icc z b):=by linarith
  have htr:=bernoulli_signed_tilt_band_transfer h hp e s z b hs.le
  have hl:=hhalf.trans htr
  have hepos:0<Real.exp (s*b-bernoulliSignedCumulant μ X p e s):=Real.exp_pos _
  have hl':(1/2)/Real.exp (s*b-bernoulliSignedCumulant μ X p e s)≤
      μ.real {ω|z≤e*bernoulliCenteredCount X p ω}:=
    (div_le_iff₀ hepos).mpr (by simpa only [mul_comm] using hl)
  change (1/2)*Real.exp (bernoulliSignedCumulant μ X p e s-s*(1+2*ε)*z)≤_
  rw [show bernoulliSignedCumulant μ X p e s-s*(1+2*ε)*z=
    -(s*b-bernoulliSignedCumulant μ X p e s) by unfold b;ring_nf,Real.exp_neg,←div_eq_mul_inv]
  exact hl'

end Lower

section FiniteLog
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem bernoulli_moderate_log_upper (hp:Summable p) (e a:ℝ) (he:|e|=1) (he2:e^2=1)
    (ha:0<a) (hD:0<(∑' j,bernoulliSpectralVariance p j))
    (hP:0<μ.real {ω|a*Real.sqrt (∑' j,bernoulliSpectralVariance p j)≤e*bernoulliCenteredCount X p ω}) :
    Real.log (μ.real {ω|a*Real.sqrt (∑' j,bernoulliSpectralVariance p j)≤e*bernoulliCenteredCount X p ω})/a^2≤
      Real.exp (a/Real.sqrt (∑' j,bernoulliSpectralVariance p j))/2-1 := by
  let D:=∑' j,bernoulliSpectralVariance p j
  let d:=Real.sqrt D
  let z:=a*d
  let s:=a/d
  have hd:0<d:=Real.sqrt_pos.mpr hD
  have hd2:d^2=D:=Real.sq_sqrt hD.le
  have hs:0<s:=div_pos ha hd
  have hsz:s*z=a^2:=by unfold s z;field_simp
  have hsD:D*s^2=a^2:=by unfold s;rw [←hd2];field_simp
  have hb:=bernoulli_signed_cumulant_small_bounds h hp e s he he2 hs.le
  dsimp only at hb
  have hG:bernoulliSignedCumulant μ X p e s≤Real.exp s*D*s^2/2:=hb.2.2.2
  rw [mul_assoc,hsD] at hG
  have hm:=bernoulli_centered_tail_markov h hp e s z hs
  have hlog:=Real.log_le_log hP hm
  rw [Real.log_exp,hsz] at hlog
  change Real.log (μ.real {ω|z≤e*bernoulliCenteredCount X p ω})≤
    bernoulliSignedCumulant μ X p e s-a^2 at hlog
  change Real.log (μ.real {ω|z≤e*bernoulliCenteredCount X p ω})/a^2≤Real.exp s/2-1
  apply (div_le_iff₀ (sq_pos_of_pos ha)).mpr
  linarith

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem bernoulli_moderate_log_lower (hp:Summable p) (e a ε:ℝ) (he:|e|=1) (he2:e^2=1)
    (ha:0<a) (hε:0<ε) (hD:0<(∑' j,bernoulliSpectralVariance p j))
    (hslo:Real.exp (-(1+ε)*a/Real.sqrt (∑' j,bernoulliSpectralVariance p j))*(1+ε)≥1+ε/2)
    (hshi:Real.exp ((1+ε)*a/Real.sqrt (∑' j,bernoulliSpectralVariance p j))*(1+ε)≤1+3*ε/2)
    (hq:4*Real.exp ((1+ε)*a/Real.sqrt (∑' j,bernoulliSpectralVariance p j))/(ε^2*a^2)≤1/2) :
    let D:=∑' j,bernoulliSpectralVariance p j
    let z:=a*Real.sqrt D
    let s:=(1+ε)*a/Real.sqrt D
    0<μ.real {ω|z≤e*bernoulliCenteredCount X p ω} ∧
    Real.log (1/2)/a^2+Real.exp (-s)*(1+ε)^2/2-(1+ε)*(1+2*ε)≤
      Real.log (μ.real {ω|z≤e*bernoulliCenteredCount X p ω})/a^2 := by
  let D:=∑' j,bernoulliSpectralVariance p j
  let d:=Real.sqrt D
  let z:=a*d
  let s:=(1+ε)*a/d
  have hd:0<d:=Real.sqrt_pos.mpr hD
  have hd2:d^2=D:=Real.sq_sqrt hD.le
  have hs:0<s:=by unfold s;positivity
  have hsz:s*z=(1+ε)*a^2:=by unfold s z;field_simp
  have hsD:D*s^2=(1+ε)^2*a^2:=by unfold s;rw [←hd2];field_simp
  have hl:=bernoulli_moderate_lower_finite h hp e a ε he he2 ha hε hD hslo hshi hq
  dsimp only at hl
  change (1/2)*Real.exp (bernoulliSignedCumulant μ X p e s-s*(1+2*ε)*z)≤
    μ.real {ω|z≤e*bernoulliCenteredCount X p ω} at hl
  have hlpos:0<(1/2)*Real.exp (bernoulliSignedCumulant μ X p e s-s*(1+2*ε)*z):=by positivity
  have hP:=hlpos.trans_le hl
  refine ⟨hP,?_⟩
  have hlog:=Real.log_le_log hlpos hl
  rw [Real.log_mul (by norm_num: (1/2:ℝ)≠0) (Real.exp_ne_zero _),Real.log_exp] at hlog
  have hb:=bernoulli_signed_cumulant_small_bounds h hp e s he he2 hs.le
  dsimp only at hb
  have hG:Real.exp (-s)*D*s^2/2≤bernoulliSignedCumulant μ X p e s:=hb.2.2.1
  rw [mul_assoc,hsD] at hG
  have hsz':s*(1+2*ε)*z=(1+ε)*(1+2*ε)*a^2:=by
    calc _=(1+2*ε)*(s*z):=by ring_nf
         _=_:=by rw [hsz];ring_nf
  rw [hsz'] at hlog
  change Real.log (1/2)/a^2+Real.exp (-s)*(1+ε)^2/2-(1+ε)*(1+2*ε)≤
      Real.log (μ.real {ω|z≤e*bernoulliCenteredCount X p ω})/a^2
  apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
  rw [sub_mul,add_mul,div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos ha))]
  linarith

end FiniteLog

section Family
variable {Ω:Type*} [MeasurableSpace Ω] (μ:ℝ→Measure Ω) [∀ c,IsProbabilityMeasure (μ c)]
variable (X:ℝ→ℕ→Ω→ℝ) (p:ℝ→ℕ→ℝ)
variable (h:∀ c,IndependentBernoulliSpectrum (μ c) (X c) (p c)) (hp:∀ c,Summable (p c))
variable (hD:Tendsto (fun c=>∑' j,bernoulliSpectralVariance (p c) j) atTop atTop)
variable (a:ℝ→ℝ) (ha:Tendsto a atTop atTop)
variable (hsmall:Tendsto (fun c=>a c/Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j)) atTop (𝓝 0))
include h hp hD ha hsmall

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem bernoulli_moderate_eventual_log_lower (e ε:ℝ) (he:|e|=1) (he2:e^2=1) (hε:0<ε) :
    ∀ᶠ c in atTop,let D:=∑' j,bernoulliSpectralVariance (p c) j
      let z:=a c*Real.sqrt D
      let s:=(1+ε)*a c/Real.sqrt D
      0<(μ c).real {ω|z≤e*bernoulliCenteredCount (X c) (p c) ω} ∧
      Real.log (1/2)/(a c)^2+Real.exp (-s)*(1+ε)^2/2-(1+ε)*(1+2*ε)≤
        Real.log ((μ c).real {ω|z≤e*bernoulliCenteredCount (X c) (p c) ω})/(a c)^2 := by
  let D:ℝ→ℝ:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
  let d:ℝ→ℝ:=fun c=>Real.sqrt (D c)
  let s:ℝ→ℝ:=fun c=>(1+ε)*a c/d c
  have hs:Tendsto s atTop (𝓝 0):=by
    simpa only [s,d,D,mul_div_assoc,mul_zero] using hsmall.const_mul (1+ε)
  have hexp:Tendsto (fun c=>Real.exp (s c)) atTop (𝓝 1):=by
    simpa only [Function.comp_def,Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hs
  have hexpn:Tendsto (fun c=>Real.exp (-s c)) atTop (𝓝 1):=by
    simpa only [Function.comp_def,Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp
      (show Tendsto (fun c=>-s c) atTop (𝓝 0) by simpa using hs.neg)
  have hloT:Tendsto (fun c=>Real.exp (-s c)*(1+ε)) atTop (𝓝 (1+ε)):=by
    simpa only [one_mul] using hexpn.mul_const (1+ε)
  have hhiT:Tendsto (fun c=>Real.exp (s c)*(1+ε)) atTop (𝓝 (1+ε)):=by
    simpa only [one_mul] using hexp.mul_const (1+ε)
  have hA2:Tendsto (fun c=>(a c)^2) atTop atTop:=by
    have hh:=(tendsto_rpow_atTop (show (0:ℝ)<2 by norm_num)).comp ha
    simpa only [Function.comp_def,Real.rpow_two] using hh
  have hden:Tendsto (fun c=>ε^2*(a c)^2) atTop atTop:=
    (tendsto_const_mul_atTop_of_pos (sq_pos_of_pos hε)).mpr hA2
  have hnum:Tendsto (fun c=>4*Real.exp (s c)) atTop (𝓝 4):=by
    simpa only [mul_one] using hexp.const_mul 4
  have hqT:=hnum.div_atTop hden
  filter_upwards [ha.eventually_ge_atTop 1,hD.eventually_ge_atTop 1,
    hloT.eventually_const_lt (show 1+ε/2<1+ε by linarith),
    hhiT.eventually_lt_const (show 1+ε<1+3*ε/2 by linarith),
    hqT.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with c ha' hD' hlo hhi hq
  have hlo':1+ε/2≤Real.exp (-(1+ε)*a c/d c)*(1+ε):=by
    have hh:=le_of_lt hlo
    unfold s at hh
    rwa [show -((1+ε)*a c/d c)=-(1+ε)*a c/d c by ring_nf] at hh
  exact bernoulli_moderate_log_lower (h c) (hp c) e (a c) ε he he2 (by linarith) hε (by linarith)
    hlo' (le_of_lt hhi) hq

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem bernoulli_moderate_rate_signed (e:ℝ) (he:|e|=1) (he2:e^2=1) :
    Tendsto (fun c=>Real.log ((μ c).real {ω|
      a c*Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j)≤
      e*bernoulliCenteredCount (X c) (p c) ω})/(a c)^2) atTop (𝓝 (-1/2)) := by
  let D:ℝ→ℝ:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
  let d:ℝ→ℝ:=fun c=>Real.sqrt (D c)
  let P:ℝ→ℝ:=fun c=>(μ c).real {ω|a c*d c≤e*bernoulliCenteredCount (X c) (p c) ω}
  let L:ℝ→ℝ:=fun c=>Real.log (P c)/(a c)^2
  have hP:∀ᶠ c in atTop,0<P c:=by
    filter_upwards [bernoulli_moderate_eventual_log_lower μ X p h hp hD a ha hsmall e 1 he he2 zero_lt_one] with c hc
    exact hc.1
  have hU:∀ᶠ c in atTop,L c≤Real.exp (a c/d c)/2-1:=by
    filter_upwards [ha.eventually_ge_atTop 1,hD.eventually_ge_atTop 1,hP] with c hc hd hp'
    exact bernoulli_moderate_log_upper (h c) (hp c) e (a c) he he2 (by linarith) (by linarith) hp'
  have hUlim:Tendsto (fun c=>Real.exp (a c/d c)/2-1) atTop (𝓝 (-1/2)):=by
    have heT:Tendsto (fun c=>Real.exp (a c/d c)) atTop (𝓝 1):=by
      simpa only [Function.comp_def,Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hsmall
    convert (heT.div_const 2).sub_const 1 using 1
    norm_num
  have hA2:Tendsto (fun c=>(a c)^2) atTop atTop:=by
    have hh:=(tendsto_rpow_atTop (show (0:ℝ)<2 by norm_num)).comp ha
    simpa only [Function.comp_def,Real.rpow_two] using hh
  change Tendsto L atTop _
  rw [tendsto_order]
  constructor
  · intro b hb
    let ε:=min ((-1/2-b)/4) (1/2:ℝ)
    have hε:0<ε:=lt_min (by linarith) (by norm_num)
    have hε1:ε≤1:= (min_le_right _ _).trans (by norm_num)
    have hεb:ε≤(-1/2-b)/4:=min_le_left _ _
    have hB:b<(1+ε)^2/2-(1+ε)*(1+2*ε):=by
      have hε2:ε^2≤ε:=by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε1)]
      nlinarith
    let s:ℝ→ℝ:=fun c=>(1+ε)*a c/d c
    have hs:Tendsto s atTop (𝓝 0):=by
      simpa only [s,d,D,mul_div_assoc,mul_zero] using hsmall.const_mul (1+ε)
    have hexpn:Tendsto (fun c=>Real.exp (-s c)) atTop (𝓝 1):=by
      simpa only [Function.comp_def,Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp
        (show Tendsto (fun c=>-s c) atTop (𝓝 0) by simpa using hs.neg)
    have hll:Tendsto (fun c=>Real.log (1/2)/(a c)^2+Real.exp (-s c)*(1+ε)^2/2-(1+ε)*(1+2*ε)) atTop
      (𝓝 ((1+ε)^2/2-(1+ε)*(1+2*ε))) :=by
      simpa only [one_mul,zero_add] using
        ((hA2.const_div_atTop (Real.log (1/2))).add ((hexpn.mul_const ((1+ε)^2)).div_const 2)).sub_const ((1+ε)*(1+2*ε))
    filter_upwards [hll.eventually_const_lt hB,
      bernoulli_moderate_eventual_log_lower μ X p h hp hD a ha hsmall e ε he he2 hε] with c hc hd
    exact hc.trans_le hd.2
  · intro b hb
    filter_upwards [hU,hUlim.eventually_lt_const hb] with c hu hv
    exact hu.trans_lt hv

/-- Math Workspace anchor: h-c9d3dffaa8c10325。实际可数 Bernoulli 谱计数双侧中偏差精确率。 -/
theorem bernoulli_source_thm344 :
    Tendsto (fun c=>Real.log ((μ c).real {ω|
      a c*Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j)≤
      bernoulliCenteredCount (X c) (p c) ω})/(a c)^2) atTop (𝓝 (-1/2)) ∧
    Tendsto (fun c=>Real.log ((μ c).real {ω|
      bernoulliCenteredCount (X c) (p c) ω≤
      -(a c*Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j))})/(a c)^2) atTop (𝓝 (-1/2)) := by
  constructor
  · simpa only [one_mul] using bernoulli_moderate_rate_signed μ X p h hp hD a ha hsmall 1 (by norm_num) (by norm_num)
  · have ht:=bernoulli_moderate_rate_signed μ X p h hp hD a ha hsmall (-1) (by norm_num) (by norm_num)
    apply ht.congr'
    apply Eventually.of_forall
    intro c
    have heq:{ω|a c*Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j)≤
      (-1:ℝ)*bernoulliCenteredCount (X c) (p c) ω}=
      {ω|bernoulliCenteredCount (X c) (p c) ω≤-(a c*Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j))}:=by
      ext ω
      simp only [mem_setOf_eq,neg_one_mul]
      constructor <;> intro hh <;> linarith
    dsimp only
    rw [heq]
end Family

end MathLibrary.OpticalCoherence
