import MathLibrary.OpticalCoherence.CountableBernoulliTiltPreciseTail

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-554560fd2c7ec096。真实中偏差匹配倾斜与精确乘法格点尾概率。 -/
def signedModerateOffset (p:ℕ→ℝ) (m e:ℤ) : ℝ :=
  (e:ℝ)*((m:ℝ)-(∑' j,p j))

/-- Math Workspace anchor: h-554560fd2c7ec096。真实中偏差匹配倾斜与精确乘法格点尾概率。 -/
theorem real_side_abs_square (e:ℤ) (he:e=1∨e= -1) :
    |(e:ℝ)|=1 ∧ (e:ℝ)^2=1 := by
  rcases he with rfl|rfl <;> norm_num

section Actual
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-554560fd2c7ec096。真实中偏差匹配倾斜与精确乘法格点尾概率。 -/
theorem bernoulli_moderate_matching_exists (hp:Summable p) (e:ℤ) (he:e=1∨e= -1)
    (m:ℤ) (hz:0<signedModerateOffset p m e)
    (hsmall:signedModerateOffset p m e≤Real.exp (-1)*(∑' j,bernoulliSpectralVariance p j)) :
    ∃ r:ℝ,0<r ∧ r≤1 ∧ bernoulliSignedCumulantFirst p (e:ℝ) r=signedModerateOffset p m e := by
  let F:=bernoulliSignedCumulantFirst p (e:ℝ)
  let z:=signedModerateOffset p m e
  have hF1:=bernoulli_signed_cumulant_small_bounds h hp (e:ℝ) 1
    (real_side_abs_square e he).1 (real_side_abs_square e he).2 (by norm_num)
  have hF0:F 0=0:=bernoulli_signed_cumulant_first_zero _
  have hFdiff:Differentiable ℝ F:=fun t=>
    (bernoulli_signed_cumulant_first_deriv h hp (e:ℝ) t (real_side_abs_square e he).2).differentiableAt
  have hmem:z∈Icc (F 0) (F 1):=by
    rw [hF0]
    exact ⟨hz.le,hsmall.trans (by simpa only [mul_one] using hF1.1)⟩
  have hIV:=intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) hFdiff.continuous.continuousOn hmem
  obtain ⟨r,hr,hrz⟩:=hIV
  have hrp:0<r:=by
    by_contra! h0
    have hzero:r=0:=le_antisymm h0 hr.1
    rw [hzero,hF0] at hrz
    linarith
  exact ⟨r,hrp,hr.2,hrz⟩

/-- Math Workspace anchor: h-554560fd2c7ec096。真实中偏差匹配倾斜与精确乘法格点尾概率。 -/
theorem bernoulli_moderate_matching_actual (hp:Summable p) (e:ℤ) (he:e=1∨e= -1)
    (m:ℤ) (r:ℝ)
    (hm:bernoulliSignedCumulantFirst p (e:ℝ) r=signedModerateOffset p m e) :
    deriv (bernoulliActualCenteredCumulant μ X p) ((e:ℝ)*r)=(m:ℝ)-(∑' j,p j) := by
  unfold bernoulliSignedCumulantFirst signedModerateOffset at hm
  rw [mul_comm r (e:ℝ)] at hm
  have he0:(e:ℝ)≠0:=by rcases he with rfl|rfl <;> norm_num
  exact (bernoulli_centered_cumulant_hasDerivAt h hp ((e:ℝ)*r)).deriv.trans
    (mul_left_cancel₀ he0 hm)

end Actual

/-- Math Workspace anchor: h-554560fd2c7ec096。真实中偏差匹配倾斜与精确乘法格点尾概率。 -/
def moderateMatchingRadius (p:ℕ→ℝ) (m e:ℤ) : ℝ :=
  if hh:∃ r:ℝ,0<r ∧ r≤1 ∧ bernoulliSignedCumulantFirst p (e:ℝ) r=signedModerateOffset p m e
    then Classical.choose hh else 1

/-- Math Workspace anchor: h-554560fd2c7ec096。真实中偏差匹配倾斜与精确乘法格点尾概率。 -/
theorem moderate_matching_radius_pos_le_one (p:ℕ→ℝ) (m e:ℤ) :
    0<moderateMatchingRadius p m e ∧ moderateMatchingRadius p m e≤1 := by
  unfold moderateMatchingRadius
  split
  · rename_i hh
    exact ⟨(Classical.choose_spec hh).1,(Classical.choose_spec hh).2.1⟩
  · norm_num

/-- Math Workspace anchor: h-554560fd2c7ec096。真实中偏差匹配倾斜与精确乘法格点尾概率。 -/
theorem moderate_matching_radius_match (p:ℕ→ℝ) (m e:ℤ)
    (hh:∃ r:ℝ,0<r ∧ r≤1 ∧ bernoulliSignedCumulantFirst p (e:ℝ) r=signedModerateOffset p m e) :
    bernoulliSignedCumulantFirst p (e:ℝ) (moderateMatchingRadius p m e)=signedModerateOffset p m e := by
  unfold moderateMatchingRadius
  rw [dif_pos hh]
  exact (Classical.choose_spec hh).2.2

/-- Math Workspace anchor: h-554560fd2c7ec096。真实中偏差匹配倾斜与精确乘法格点尾概率。 -/
theorem moderate_geometric_factor_limit {r:ℝ→ℝ}
    (hr:∀ c,0<r c) (hr0:Tendsto r atTop (𝓝 0)) :
    Tendsto (fun c=>(1-Real.exp (-r c))/r c) atTop (𝓝 1) := by
  have hExp:Tendsto (fun c=>Real.exp (-r c)) atTop (𝓝 1):=by
    simpa only [Real.exp_zero,neg_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hr0.neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hExp tendsto_const_nhds
  · apply Eventually.of_forall
    intro c
    apply (le_div_iff₀ (hr c)).mpr
    have hh:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp (r c)) (Real.exp_nonneg (-r c))
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero] at hh
    nlinarith
  · apply Eventually.of_forall
    intro c
    apply (div_le_iff₀ (hr c)).mpr
    linarith [Real.add_one_le_exp (-r c)]


section Actual2
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-554560fd2c7ec096。真实中偏差匹配倾斜与精确乘法格点尾概率。 -/
theorem moderate_matching_normalized_bounds (hp:Summable p) (e:ℤ) (he:e=1∨e= -1)
    (m:ℤ) (r:ℝ) (hr:0<r) (hr1:r≤1)
    (hD:0<(∑' j,bernoulliSpectralVariance p j)) (hz:0<signedModerateOffset p m e)
    (hm:bernoulliSignedCumulantFirst p (e:ℝ) r=signedModerateOffset p m e) :
    let D:=∑' j,bernoulliSpectralVariance p j
    let z:=signedModerateOffset p m e
    let Dq:=bernoulliTiltSeries2 p ((e:ℝ)*r)
    r≤Real.exp 1*(z/D) ∧
    Real.exp (-r)≤r/(z/D) ∧ r/(z/D)≤Real.exp r ∧
    Real.exp (-r)≤Dq/D ∧ Dq/D≤Real.exp r := by
  dsimp only
  let D:=∑' j,bernoulliSpectralVariance p j
  let z:=signedModerateOffset p m e
  let Dq:=bernoulliTiltSeries2 p ((e:ℝ)*r)
  have hB:=bernoulli_signed_cumulant_small_bounds h hp (e:ℝ) r
    (real_side_abs_square e he).1 (real_side_abs_square e he).2 hr.le
  rw [hm] at hB
  have hl:Real.exp (-r)*r≤z/D:=by
    apply (le_div_iff₀ hD).mpr
    change _≤z
    calc
      _=Real.exp (-r)*D*r:=by unfold D;ring_nf
      _≤z:=hB.1
  have hu:z/D≤Real.exp r*r:=by
    apply (div_le_iff₀ hD).mpr
    calc
      _≤Real.exp r*D*r:=hB.2.1
      _=_:=by unfold D;ring_nf
  have hq:0<z/D:=div_pos hz hD
  have hq1:r/(z/D)≤Real.exp r:=by
    apply (div_le_iff₀ hq).mpr
    have hb:=mul_le_mul_of_nonneg_left hl (Real.exp_nonneg r)
    rw [←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at hb
    exact hb
  have hq0:Real.exp (-r)≤r/(z/D):=by
    apply (le_div_iff₀ hq).mpr
    have hb:=mul_le_mul_of_nonneg_left hu (Real.exp_nonneg (-r))
    rw [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at hb
    exact hb
  have hrb:r≤Real.exp 1*(z/D):=
    ((div_le_iff₀ hq).mp hq1).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hr1) hq.le)
  have hv:=bernoulli_tilt_series_variance_bounds p hp h.p_nonneg h.p_le_one ((e:ℝ)*r)
  rw [abs_mul,(real_side_abs_square e he).1,one_mul,abs_of_pos hr] at hv
  exact ⟨hrb,hq0,hq1,(le_div_iff₀ hD).mpr hv.1,(div_le_iff₀ hD).mpr hv.2⟩

end Actual2

section Family
variable {Ω:Type*} [MeasurableSpace Ω] (μ:ℝ→Measure Ω) [∀ c,IsProbabilityMeasure (μ c)]
variable (X:ℝ→ℕ→Ω→ℝ) (p:ℝ→ℕ→ℝ)
variable (h:∀c,IndependentBernoulliSpectrum (μ c) (X c) (p c)) (hp:∀c,Summable (p c))
include h hp

/-- Math Workspace anchor: h-554560fd2c7ec096。真实中偏差匹配倾斜与精确乘法格点尾概率。 -/
theorem bernoulli_moderate_radius_eventual_match (e:ℤ) (he:e=1∨e= -1) (m:ℝ→ℤ)
    (hD:Tendsto (fun c=>∑' j,bernoulliSpectralVariance (p c) j) atTop atTop)
    (hzsmall:Tendsto (fun c=>signedModerateOffset (p c) (m c) e/(∑' j,bernoulliSpectralVariance (p c) j)) atTop (𝓝 0))
    (hzlarge:Tendsto (fun c=>signedModerateOffset (p c) (m c) e/
      Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j)) atTop atTop) :
    ∀ᶠ c in atTop,
      0<(∑' j,bernoulliSpectralVariance (p c) j) ∧
      0<signedModerateOffset (p c) (m c) e ∧
      bernoulliSignedCumulantFirst (p c) (e:ℝ) (moderateMatchingRadius (p c) (m c) e)=
        signedModerateOffset (p c) (m c) e := by
  filter_upwards [hD.eventually_ge_atTop 1,hzlarge.eventually_ge_atTop 1,
    hzsmall.eventually_lt_const (Real.exp_pos (-1))] with c hcD hcz hcs
  have hDp:0<(∑' j,bernoulliSpectralVariance (p c) j):=by linarith
  have hd:0<Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j):=Real.sqrt_pos.mpr hDp
  have hz:0<signedModerateOffset (p c) (m c) e:=by
    have hh:1*Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j)≤_ :=
      (le_div_iff₀ hd).mp hcz
    linarith
  have hsmall:signedModerateOffset (p c) (m c) e≤
    Real.exp (-1)*(∑' j,bernoulliSpectralVariance (p c) j):=
    ((div_lt_iff₀ hDp).mp hcs).le
  exact ⟨hDp,hz,moderate_matching_radius_match _ _ _
    (bernoulli_moderate_matching_exists (h c) (hp c) e he (m c) hz hsmall)⟩


/-- Math Workspace anchor: h-554560fd2c7ec096。真实中偏差匹配倾斜与精确乘法格点尾概率。 -/
theorem bernoulli_moderate_radius_asymptotics (e:ℤ) (he:e=1∨e= -1) (m:ℝ→ℤ)
    (hD:Tendsto (fun c=>∑' j,bernoulliSpectralVariance (p c) j) atTop atTop)
    (hzsmall:Tendsto (fun c=>signedModerateOffset (p c) (m c) e/(∑' j,bernoulliSpectralVariance (p c) j)) atTop (𝓝 0))
    (hzlarge:Tendsto (fun c=>signedModerateOffset (p c) (m c) e/
      Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j)) atTop atTop) :
    let D:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
    let z:=fun c=>signedModerateOffset (p c) (m c) e
    let r:=fun c=>moderateMatchingRadius (p c) (m c) e
    let s:=fun c=>(e:ℝ)*r c
    let Dq:=fun c=>bernoulliTiltSeries2 (p c) (s c)
    (∀ᶠ c in atTop,deriv (bernoulliActualCenteredCumulant (μ c) (X c) (p c)) (s c)=
      (m c:ℝ)-(∑' j,p c j)) ∧
    Tendsto r atTop (𝓝 0) ∧
    Tendsto (fun c=>Dq c/D c) atTop (𝓝 1) ∧
    Tendsto (fun c=>r c/(z c/D c)) atTop (𝓝 1) ∧
    Tendsto Dq atTop atTop ∧
    Tendsto (fun c=>r c*Real.sqrt (Dq c)) atTop atTop ∧
    Tendsto (fun c=>(1-Real.exp (-r c))*Real.sqrt (Dq c)/(z c/Real.sqrt (D c))) atTop (𝓝 1) := by
  dsimp only
  let D:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
  let z:=fun c=>signedModerateOffset (p c) (m c) e
  let r:=fun c=>moderateMatchingRadius (p c) (m c) e
  let s:=fun c=>(e:ℝ)*r c
  let Dq:=fun c=>bernoulliTiltSeries2 (p c) (s c)
  let A:=fun c=>z c/D c
  have hr(c:ℝ):0<r c:=(moderate_matching_radius_pos_le_one (p c) (m c) e).1
  have hr1(c:ℝ):r c≤1:=(moderate_matching_radius_pos_le_one (p c) (m c) e).2
  have hmatch:=bernoulli_moderate_radius_eventual_match μ X p h hp e he m hD hzsmall hzlarge
  have hm:∀ᶠ c in atTop,deriv (bernoulliActualCenteredCumulant (μ c) (X c) (p c)) (s c)=
      (m c:ℝ)-(∑' j,p c j):=by
    filter_upwards [hmatch] with c hc
    exact bernoulli_moderate_matching_actual (h c) (hp c) e he (m c) (r c) hc.2.2
  have hb:∀ᶠ c in atTop,r c≤Real.exp 1*A c ∧
      Real.exp (-r c)≤r c/A c ∧ r c/A c≤Real.exp (r c) ∧
      Real.exp (-r c)≤Dq c/D c ∧ Dq c/D c≤Real.exp (r c):=by
    filter_upwards [hmatch] with c hc
    exact moderate_matching_normalized_bounds (h c) (hp c) e he (m c) (r c) (hr c) (hr1 c) hc.1 hc.2.1 hc.2.2
  have hr0:Tendsto r atTop (𝓝 0):=by
    have hu:Tendsto (fun c=>Real.exp 1*A c) atTop (𝓝 0):=by simpa using hzsmall.const_mul (Real.exp 1)
    exact squeeze_zero' (Eventually.of_forall fun c=>(hr c).le) (hb.mono fun _ hc=>hc.1) hu
  have hel:Tendsto (fun c=>Real.exp (-r c)) atTop (𝓝 1):=by
    simpa only [Real.exp_zero,neg_zero] using Real.continuous_exp.continuousAt.tendsto.comp hr0.neg
  have heu:Tendsto (fun c=>Real.exp (r c)) atTop (𝓝 1):=by
    simpa only [Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hr0
  have hDqRatio:Tendsto (fun c=>Dq c/D c) atTop (𝓝 1):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hel heu (hb.mono fun _ hc=>hc.2.2.2.1) (hb.mono fun _ hc=>hc.2.2.2.2)
  have hrRatio:Tendsto (fun c=>r c/A c) atTop (𝓝 1):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hel heu (hb.mono fun _ hc=>hc.2.1) (hb.mono fun _ hc=>hc.2.2.1)
  have hDqInf:Tendsto Dq atTop atTop:=by
    have ht:=Filter.Tendsto.atTop_mul_pos (show 0<(1:ℝ) by norm_num) hD hDqRatio
    apply ht.congr'
    filter_upwards [hmatch] with c hc
    change D c*(Dq c/D c)=Dq c
    field_simp [ne_of_gt (show 0<D c from hc.1)]
  have hDqNon(c:ℝ):0≤Dq c:=by
    exact (mul_nonneg (Real.exp_nonneg _) (tsum_nonneg (bernoulli_spectral_variance_nonneg (h c)))).trans
      (bernoulli_tilt_series_variance_bounds (p c) (hp c) (h c).p_nonneg (h c).p_le_one (s c)).1
  have hSqrtRatio:Tendsto (fun c=>Real.sqrt (Dq c)/Real.sqrt (D c)) atTop (𝓝 1):=by
    have hh:=Real.continuous_sqrt.continuousAt.tendsto.comp hDqRatio
    simp only [Real.sqrt_one] at hh
    apply hh.congr
    intro c
    exact Real.sqrt_div (hDqNon c) (D c)
  have hProd:Tendsto (fun c=>r c*Real.sqrt (Dq c)/(z c/Real.sqrt (D c))) atTop (𝓝 1):=by
    have ht:=hrRatio.mul hSqrtRatio
    rw [mul_one] at ht
    apply ht.congr'
    filter_upwards [hmatch] with c hc
    change r c/(z c/D c)*(Real.sqrt (Dq c)/Real.sqrt (D c))=
      r c*Real.sqrt (Dq c)/(z c/Real.sqrt (D c))
    have hd:0<Real.sqrt (D c):=Real.sqrt_pos.mpr hc.1
    have hd2:Real.sqrt (D c)^2=D c:=Real.sq_sqrt hc.1.le
    field_simp [ne_of_gt (show 0<D c from hc.1),ne_of_gt (show 0<z c from hc.2.1),ne_of_gt hd]
    rw [hd2]
    ring_nf
  have hsep:Tendsto (fun c=>r c*Real.sqrt (Dq c)) atTop atTop:=by
    have ht:=Filter.Tendsto.atTop_mul_pos (show 0<(1:ℝ) by norm_num) hzlarge hProd
    apply ht.congr'
    filter_upwards [hmatch] with c hc
    change z c/Real.sqrt (D c)*(r c*Real.sqrt (Dq c)/(z c/Real.sqrt (D c)))=_
    have hd:0<Real.sqrt (D c):=Real.sqrt_pos.mpr hc.1
    field_simp [ne_of_gt (show 0<z c from hc.2.1),ne_of_gt hd]
  have hgeom:=moderate_geometric_factor_limit hr hr0
  have hfactor:Tendsto (fun c=>(1-Real.exp (-r c))*Real.sqrt (Dq c)/(z c/Real.sqrt (D c))) atTop (𝓝 1):=by
    have ht:=hgeom.mul hProd
    rw [mul_one] at ht
    apply ht.congr
    intro c
    field_simp [ne_of_gt (hr c)]
  exact ⟨hm,hr0,hDqRatio,hrRatio,hDqInf,hsep,hfactor⟩


/-- Math Workspace anchor: h-554560fd2c7ec096。真实中偏差匹配倾斜与精确乘法格点尾概率。 -/
theorem bernoulli_precise_side_tail_eventual_matching (e:ℤ) (he:e=1∨e= -1) (B:ℝ)
    (r:ℝ→ℝ) (m:ℝ→ℤ)
    (hr:∀ c,0<r c) (hB:∀ c,r c≤B)
    (hm:∀ᶠ c in atTop,deriv (bernoulliActualCenteredCumulant (μ c) (X c) (p c)) ((e:ℝ)*r c)=
      (m c:ℝ)-(∑' j,p c j))
    (hD:Tendsto (fun c=>∑' j,bernoulliSpectralVariance (p c) j) atTop atTop)
    (hsep:Tendsto (fun c=>r c*Real.sqrt (bernoulliTiltSeries2 (p c) ((e:ℝ)*r c))) atTop atTop) :
    Tendsto (fun c=>(1-Real.exp (-r c))*
      Real.sqrt (2*Real.pi*bernoulliTiltSeries2 (p c) ((e:ℝ)*r c))*
      Real.exp (bernoulliSaddleRate (μ c) (X c) (p c) ((e:ℝ)*r c) (m c))*
      bernoulliSideTail (μ c) (X c) (m c) e) atTop (𝓝 1) := by
  obtain ⟨C,hC⟩:=eventually_atTop.mp hm
  let T:=fun c:ℝ=>max c C
  have hT:Tendsto T atTop atTop:=tendsto_atTop_mono (fun c=>le_max_left c C) tendsto_id
  let μ':=fun c=>μ (T c)
  let X':=fun c=>X (T c)
  let p':=fun c=>p (T c)
  let r':=fun c=>r (T c)
  let m':=fun c=>m (T c)
  haveI hμ':∀ c,IsProbabilityMeasure (μ' c):=fun c=>by unfold μ';infer_instance
  have hh:=bernoulli_source_precise_side_tail μ' X' p' (fun c=>h (T c)) (fun c=>hp (T c))
    e he B r' m' (fun c=>hr (T c)) (fun c=>hB (T c)) (fun c=>hC (T c) (le_max_right c C))
    (hD.comp hT) (hsep.comp hT)
  apply hh.congr'
  filter_upwards [eventually_ge_atTop C] with c hc
  unfold μ' X' p' r' m' T
  rw [max_eq_left hc]

/-- Math Workspace anchor: h-554560fd2c7ec096。真实中偏差匹配倾斜与精确乘法格点尾概率。 -/
theorem bernoulli_source_moderate_multiplicative_tail (e:ℤ) (he:e=1∨e= -1) (m:ℝ→ℤ)
    (hD:Tendsto (fun c=>∑' j,bernoulliSpectralVariance (p c) j) atTop atTop)
    (hzsmall:Tendsto (fun c=>signedModerateOffset (p c) (m c) e/(∑' j,bernoulliSpectralVariance (p c) j)) atTop (𝓝 0))
    (hzlarge:Tendsto (fun c=>signedModerateOffset (p c) (m c) e/
      Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j)) atTop atTop) :
    let D:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
    let z:=fun c=>signedModerateOffset (p c) (m c) e
    let s:=fun c=>(e:ℝ)*moderateMatchingRadius (p c) (m c) e
    Tendsto (fun c=>bernoulliSideTail (μ c) (X c) (m c) e /
      (Real.sqrt (D c)/(z c*Real.sqrt (2*Real.pi))*
        Real.exp (-bernoulliSaddleRate (μ c) (X c) (p c) (s c) (m c)))) atTop (𝓝 1) := by
  dsimp only
  let D:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
  let z:=fun c=>signedModerateOffset (p c) (m c) e
  let r:=fun c=>moderateMatchingRadius (p c) (m c) e
  let s:=fun c=>(e:ℝ)*r c
  let Dq:=fun c=>bernoulliTiltSeries2 (p c) (s c)
  let a:=fun c=>bernoulliSaddleRate (μ c) (X c) (p c) (s c) (m c)
  let P:=fun c=>bernoulliSideTail (μ c) (X c) (m c) e
  let K:=Real.sqrt (2*Real.pi)
  have hr(c:ℝ):0<r c:=(moderate_matching_radius_pos_le_one (p c) (m c) e).1
  have hr1(c:ℝ):r c≤1:=(moderate_matching_radius_pos_le_one (p c) (m c) e).2
  obtain ⟨hm,hr0,hDqr,hrRatio,hDqInf,hsep,hfactor⟩:=
    bernoulli_moderate_radius_asymptotics μ X p h hp e he m hD hzsmall hzlarge
  have hnorm:=bernoulli_precise_side_tail_eventual_matching μ X p h hp e he 1 r m hr hr1 hm hD hsep
  have hlim:=hnorm.div hfactor (by norm_num : (1:ℝ)≠0)
  simp only [div_one] at hlim
  apply hlim.congr'
  filter_upwards [bernoulli_moderate_radius_eventual_match μ X p h hp e he m hD hzsmall hzlarge,
    hDqInf.eventually_ge_atTop 1] with c hc hq
  let d:=Real.sqrt (D c)
  let dq:=Real.sqrt (Dq c)
  let b:=1-Real.exp (-r c)
  have hd:0<d:=Real.sqrt_pos.mpr hc.1
  have hdq:0<dq:=Real.sqrt_pos.mpr (by change 1≤Dq c at hq;linarith)
  have hz:0<z c:=hc.2.1
  have hK:0<K:=by unfold K;positivity
  have hb:0<b:=by
    unfold b;rw [sub_pos,←Real.exp_zero];exact Real.exp_lt_exp.mpr (by linarith [hr c])
  change (b*Real.sqrt (2*Real.pi*Dq c)*Real.exp (a c)*P c)/(b*dq/(z c/d))=
    P c/(d/(z c*K)*Real.exp (-a c))
  rw [Real.sqrt_mul (by positivity)]
  change b*(K*dq)*Real.exp (a c)*P c/(b*dq/(z c/d))=_
  rw [Real.exp_neg]
  field_simp [ne_of_gt hd,ne_of_gt hdq,ne_of_gt hz,ne_of_gt hK,ne_of_gt hb,ne_of_gt (Real.exp_pos (a c))]


/-- Math Workspace anchor: h-554560fd2c7ec096。真实中偏差匹配倾斜与精确乘法格点尾概率。 -/
theorem bernoulli_moderate_matching_eventual_unique (e:ℤ) (he:e=1∨e= -1) (m:ℝ→ℤ)
    (hD:Tendsto (fun c=>∑' j,bernoulliSpectralVariance (p c) j) atTop atTop)
    (hzsmall:Tendsto (fun c=>signedModerateOffset (p c) (m c) e/(∑' j,bernoulliSpectralVariance (p c) j)) atTop (𝓝 0))
    (hzlarge:Tendsto (fun c=>signedModerateOffset (p c) (m c) e/
      Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j)) atTop atTop) :
    ∀ᶠ c in atTop,
      (∃! s:ℝ,deriv (bernoulliActualCenteredCumulant (μ c) (X c) (p c)) s=(m c:ℝ)-(∑' j,p c j)) ∧
      sSup (Set.range (fun t=>t*((m c:ℝ)-(∑' j,p c j))-bernoulliActualCenteredCumulant (μ c) (X c) (p c) t))=
        bernoulliSaddleRate (μ c) (X c) (p c) ((e:ℝ)*moderateMatchingRadius (p c) (m c) e) (m c) := by
  filter_upwards [bernoulli_moderate_radius_eventual_match μ X p h hp e he m hD hzsmall hzlarge] with c hc
  let s:ℝ:=(e:ℝ)*moderateMatchingRadius (p c) (m c) e
  have hs:=bernoulli_moderate_matching_actual (h c) (hp c) e he (m c) (moderateMatchingRadius (p c) (m c) e) hc.2.2
  exact ⟨⟨s,hs,fun t ht=>bernoulli_saddle_matching_unique (h c) (hp c) (m c) hc.1 t s ht hs⟩,
    bernoulli_saddle_rate_legendre (h c) (hp c) (m c) s hs⟩

end Family
end MathLibrary.OpticalCoherence
