import MathLibrary.OpticalCoherence.BernoulliHermiteFourierExercises
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
def bernoulliComplexRemainder (l:ℝ) (z:ℂ) : ℂ :=
  complexBernoulliCumulant l z-(l*(1-l):ℝ)*z^2/2-(l*(1-l)*(1-2*l):ℝ)*z^3/6

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
def bernoulliComplexRemainderSum (p:ℕ→ℝ) (z:ℂ) : ℂ :=
  ∑' j,bernoulliComplexRemainder (p j) z

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
def bernoulliComplexCumulantSum (p:ℕ→ℝ) (z:ℂ) : ℂ :=
  ∑' j,complexBernoulliCumulant (p j) z

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem complex_bernoulli_factor_imag (l u:ℝ) (hl:0≤l) (hu:l≤1) (hz:|u|≤1/4) :
    Complex.exp (complexBernoulliCumulant l ((u:ℂ)*Complex.I))=bernoulliCenteredFactor l u := by
  rw [complex_bernoulli_cumulant_exp l _ hl hu (by simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs] using hz)]
  unfold bernoulliCenteredFactor bernoulliCharFactor complexBernoulliDen
  push_cast
  congr 1
  · congr 1
    ring_nf
  · ring_nf

section Actual
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem bernoulli_complex_series (hp:Summable p) (z:ℂ) (hz:‖z‖≤1/4) :
    Summable (fun j=>complexBernoulliCumulant (p j) z) ∧
    bernoulliComplexCumulantSum p z=
      ((∑' j,bernoulliSpectralVariance p j):ℝ)*z^2/2+
      (bernoulliThirdCumulant p:ℂ)*z^3/6+bernoulliComplexRemainderSum p z ∧
    ‖bernoulliComplexRemainderSum p z‖≤500*(∑' j,bernoulliSpectralVariance p j)*‖z‖^4 := by
  let v:=bernoulliSpectralVariance p
  let k:=fun j=>v j*(1-2*p j)
  let R:=fun j=>bernoulliComplexRemainder (p j) z
  have hv:Summable v:=bernoulli_spectral_variance_summable h hp
  have hk:Summable k:=(bernoulli_third_cumulant_abs_summable h hp).of_abs
  have hb:∀j,‖R j‖≤(500*‖z‖^4)*v j:=by
    intro j
    unfold R bernoulliComplexRemainder
    have he:=complex_bernoulli_fourth_taylor_bound (p j) z (h.p_nonneg j) (h.p_le_one j) hz
    convert he using 1
    unfold v bernoulliSpectralVariance
    ring_nf
  have hr:Summable R:=(hv.mul_left _).of_norm_bounded hb
  have hvc:=Complex.summable_ofReal.mpr hv
  have hkc:=Complex.summable_ofReal.mpr hk
  have hq:Summable (fun j=>(v j:ℂ)*(z^2/2)):=hvc.mul_right _
  have ht:Summable (fun j=>(k j:ℂ)*(z^3/6)):=hkc.mul_right _
  have hf:(fun j=>complexBernoulliCumulant (p j) z)=fun j=>(v j:ℂ)*(z^2/2)+(k j:ℂ)*(z^3/6)+R j:=by
    funext j
    unfold R bernoulliComplexRemainder k v bernoulliSpectralVariance
    push_cast
    ring_nf
  refine ⟨hf ▸ (hq.add ht).add hr,?_,?_⟩
  · unfold bernoulliComplexCumulantSum
    rw [hf,(hq.add ht).tsum_add hr,hq.tsum_add ht,hvc.tsum_mul_right,hkc.tsum_mul_right,
      ←Complex.ofReal_tsum,←Complex.ofReal_tsum]
    change (↑(∑' j, v j):ℂ)*(z^2/2)+↑(∑' j,k j)*(z^3/6)+(∑' j,R j)=_
    unfold bernoulliComplexRemainderSum bernoulliThirdCumulant
    unfold k v R
    ring_nf
  · calc
      ‖bernoulliComplexRemainderSum p z‖≤∑' j,‖R j‖:=norm_tsum_le_tsum_norm hr.norm
      _≤∑' j,(500*‖z‖^4)*v j:=hr.norm.tsum_le_tsum hb (hv.mul_left _)
      _=_:=by rw [hv.tsum_mul_left];unfold v;ring_nf

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem bernoulli_complex_series_char (hp:Summable p) (u:ℝ) (hu:|u|≤1/4) :
    bernoulliCenteredCharacteristic μ X p u=Complex.exp (bernoulliComplexCumulantSum p ((u:ℂ)*Complex.I)) := by
  let z:ℂ:=(u:ℂ)*Complex.I
  have hz:‖z‖≤1/4:=by simpa [z,norm_mul,Complex.norm_real,Real.norm_eq_abs] using hu
  have hs:Summable (fun j=>complexBernoulliCumulant (p j) z):=(bernoulli_complex_series h hp z hz).1
  have he:=Complex.continuous_exp.continuousAt.tendsto.comp hs.hasSum.tendsto_sum_nat
  have hc:=bernoulli_centered_factor_product_tendsto h hp u
  apply tendsto_nhds_unique hc
  apply he.congr
  intro J
  change Complex.exp (∑ j∈Finset.range J,complexBernoulliCumulant (p j) z)=_
  rw [Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  exact complex_bernoulli_factor_imag (p j) u (h.p_nonneg j) (h.p_le_one j) hu


omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem bernoulli_edgeworth_coefficient_bound (hp:Summable p)
    (hD:0<(∑' j,bernoulliSpectralVariance p j)) :
    |bernoulliEdgeworthCoefficient p|≤1/(6*Real.sqrt (∑' j,bernoulliSpectralVariance p j)) := by
  let D:=∑' j,bernoulliSpectralVariance p j
  let d:=Real.sqrt D
  have hd:0<d:=Real.sqrt_pos.mpr hD
  unfold bernoulliEdgeworthCoefficient
  rw [real_pow_three_halves _ hD,abs_div,abs_of_pos (by positivity : 0<6*(D*d))]
  calc
    _≤D/(6*(D*d)):=div_le_div_of_nonneg_right (bernoulli_third_cumulant_abs_bound h hp) (by positivity)
    _=_:=by change D/(6*(D*d))=1/(6*d);field_simp [ne_of_gt (show 0<D from hD),ne_of_gt hd]

end Actual

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
def edgeworthRadius (D:ℝ) : ℝ := Real.sqrt (Real.sqrt (Real.sqrt D))

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem edgeworth_radius_powers (D:ℝ) (hD:0≤D) :
    edgeworthRadius D^4=Real.sqrt D ∧ edgeworthRadius D^8=D := by
  have h1:edgeworthRadius D^2=Real.sqrt (Real.sqrt D):=by
    unfold edgeworthRadius; exact Real.sq_sqrt (by positivity)
  have h2:edgeworthRadius D^4=Real.sqrt D:=by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,h1,Real.sq_sqrt (by positivity)]
  exact ⟨h2,by rw [show (8:ℕ)=4*2 by decide,pow_mul,h2,Real.sq_sqrt hD]⟩

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem edgeworth_radius_ge (D:ℝ) (hD:(1000:ℝ)^8≤D) :
    1000≤edgeworthRadius D := by
  have hD0:0≤D:=(by positivity : 0≤(1000:ℝ)^8).trans hD
  rw [←(edgeworth_radius_powers D hD0).2] at hD
  exact (pow_le_pow_iff_left₀ (by positivity) (by unfold edgeworthRadius;positivity) (by decide : (8:ℕ)≠0)).mp hD

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
def edgeworthCubic (a t:ℝ) : ℂ := (a:ℂ)*((t:ℂ)*Complex.I)^3

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
def edgeworthProxy (a t:ℝ) : ℂ := gaussianFourierFactor t*(1+edgeworthCubic a t)

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem edgeworth_cubic_norm (a t:ℝ) : ‖edgeworthCubic a t‖=|a| * |t|^3 := by
  unfold edgeworthCubic
  simp [norm_pow,Complex.norm_real,Real.norm_eq_abs]

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem edgeworth_cubic_re (a t:ℝ) : (edgeworthCubic a t).re=0 := by
  unfold edgeworthCubic
  rw [mul_pow,Complex.I_pow_three]
  simp [Complex.mul_re,Complex.mul_im,pow_succ]

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem edgeworth_complex_exp_error (A R:ℂ) (hA:‖A‖≤1) (hR:‖R‖≤1)
    (hRe:A.re=0) :
    ‖Complex.exp (A+R)-1-A‖≤2*‖R‖+‖A‖^2 := by
  have he:Complex.exp (A+R)-1-A=Complex.exp A*(Complex.exp R-1)+(Complex.exp A-1-A):=by
    rw [Complex.exp_add];ring_nf
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_exp,hRe,Real.exp_zero,one_mul]
  exact add_le_add (Complex.norm_exp_sub_one_le hR) (Complex.norm_exp_sub_one_sub_id_le hA)

section Actual2
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem bernoulli_edgeworth_low (hp:Summable p) (t:ℝ)
    (hD:(1000:ℝ)^8≤(∑' j,bernoulliSpectralVariance p j))
    (ht:|t|≤edgeworthRadius (∑' j,bernoulliSpectralVariance p j)) :
    ‖bernoulliCutoffChar μ X p t-edgeworthProxy (bernoulliEdgeworthCoefficient p) t‖≤
    (1001/(∑' j,bernoulliSpectralVariance p j))*Real.exp (-(t^2)/2)*(|t|^4+|t|^6) := by
  let D:=∑' j,bernoulliSpectralVariance p j
  let d:=Real.sqrt D
  let r:=edgeworthRadius D
  let a:=bernoulliEdgeworthCoefficient p
  let z:ℂ:=((t/d:ℝ):ℂ)*Complex.I
  let R:=bernoulliComplexRemainderSum p z
  let A:=edgeworthCubic a t
  have hDp:0<D:=(by positivity : 0<(1000:ℝ)^8).trans_le hD
  have hd:0<d:=Real.sqrt_pos.mpr hDp
  have hr:0≤r:=by unfold r edgeworthRadius;positivity
  have hrge:1000≤r:=edgeworth_radius_ge D hD
  have hd2:d^2=D:=Real.sq_sqrt hDp.le
  have hrd:r^4=d:=(edgeworth_radius_powers D hDp.le).1
  have hrD:r^8=D:=(edgeworth_radius_powers D hDp.le).2
  have hrdmargin:4*r≤d:=by
    rw [←hrd]
    have h3:4≤r^3:=(by norm_num : (4:ℝ)≤1000^3).trans (pow_le_pow_left₀ (by positivity) hrge 3)
    calc
      4*r≤r^3*r:=mul_le_mul_of_nonneg_right h3 hr
      _=_:=by ring_nf
  have hzabs:|t/d|≤1/4:=by
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    linarith
  have hzn:‖z‖=|t|/d:=by simp [z,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  have hz:‖z‖≤1/4:=by rw [hzn]; simpa [abs_div,abs_of_pos hd] using hzabs
  have hAeq:‖A‖=|a| * |t|^3:=edgeworth_cubic_norm _ _
  have ha:|a|≤1/(6*d):=bernoulli_edgeworth_coefficient_bound h hp hDp
  have hAb:‖A‖≤|t|^3/(6*d):=by
    rw [hAeq]
    calc
      _≤(1/(6*d)) * |t|^3:=mul_le_mul_of_nonneg_right ha (by positivity)
      _=_:=by ring_nf
  have hA1:‖A‖≤1:=by
    refine hAb.trans ((div_le_iff₀ (by positivity : 0<6*d)).mpr ?_)
    calc
      |t|^3≤r^3:=pow_le_pow_left₀ (abs_nonneg _) ht 3
      _≤r^4:=pow_le_pow_right₀ (by linarith) (by decide)
      _≤1*(6*d):=by rw [hrd];linarith
  have hR0:‖R‖≤500*D*‖z‖^4:=(bernoulli_complex_series h hp z hz).2.2
  have hRb:‖R‖≤500 * |t|^4/D:=by
    refine hR0.trans_eq ?_
    rw [hzn,div_pow,show d^4=D^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,hd2]]
    field_simp
  have hR1:‖R‖≤1:=by
    refine hRb.trans ((div_le_iff₀ hDp).mpr ?_)
    calc
      500 * |t|^4≤500*r^4:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht 4) (by norm_num)
      _≤1*D:=by
        rw [one_mul,hrD.symm]
        have h4:500≤r^4:=(by norm_num : (500:ℝ)≤1000^4).trans (pow_le_pow_left₀ (by positivity) hrge 4)
        calc
          500*r^4≤r^4*r^4:=mul_le_mul_of_nonneg_right h4 (by positivity)
          _=_:=by ring_nf
  have hcut:t∈Ioc (-Real.pi*d) (Real.pi*d):=by
    have htd:|t|≤d/4:=by linarith
    have hp:1<Real.pi:=(by linarith [Real.pi_gt_three])
    have hpd:d<Real.pi*d:=by nlinarith [mul_pos (sub_pos.mpr hp) hd]
    have hab:=abs_le.mp htd
    exact ⟨by linarith,by linarith⟩
  have hq:(D:ℂ)*z^2/2=((-t^2/2:ℝ):ℂ):=by
    unfold z
    push_cast
    rw [mul_pow,Complex.I_sq,div_pow]
    simp only [←Complex.ofReal_pow,hd2]
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hDp)]
  have hc:(bernoulliThirdCumulant p:ℂ)*z^3/6=A:=by
    unfold A edgeworthCubic a bernoulliEdgeworthCoefficient z
    rw [real_pow_three_halves _ hDp]
    have hd3:d^3=D*d:=by rw [show (3:ℕ)=2+1 by decide,pow_succ,hd2]
    push_cast
    rw [mul_pow,mul_pow,div_pow]
    simp only [←Complex.ofReal_pow,hd3]
    push_cast
    change _=↑(bernoulliThirdCumulant p)/(6*((D:ℂ)*(d:ℂ)))*((t:ℂ)^3*Complex.I^3)
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hDp),Complex.ofReal_ne_zero.mpr (ne_of_gt hd)]
  have hF:bernoulliCutoffChar μ X p t=gaussianFourierFactor t*Complex.exp (A+R):=by
    unfold bernoulliCutoffChar
    change (Ioc (-Real.pi*d) (Real.pi*d)).indicator _ t=_
    rw [indicator_of_mem hcut]
    change bernoulliCenteredCharacteristic μ X p (t/d)=_
    rw [bernoulli_complex_series_char h hp _ hzabs]
    change Complex.exp (bernoulliComplexCumulantSum p z)=_
    rw [(bernoulli_complex_series h hp z hz).2.1,hq,hc]
    change Complex.exp (((-t^2/2:ℝ):ℂ)+A+R)=_
    rw [add_assoc,Complex.exp_add,←Complex.ofReal_exp]
    rfl
  have hE:=edgeworth_complex_exp_error A R hA1 hR1 (edgeworth_cubic_re _ _)
  have hAs:‖A‖^2≤|t|^6/(36*D):=by
    refine (pow_le_pow_left₀ (norm_nonneg _) hAb 2).trans_eq ?_
    rw [div_pow,mul_pow,hd2]
    ring_nf
  have hB:2*‖R‖+‖A‖^2≤1001/D*(|t|^4 + |t|^6):=by
    calc
      _≤2*(500 * |t|^4/D)+|t|^6/(36*D):=add_le_add (mul_le_mul_of_nonneg_left hRb (by norm_num)) hAs
      _≤_:=by
        apply (le_of_mul_le_mul_right _ hDp)
        field_simp
        nlinarith [pow_nonneg (abs_nonneg t : 0≤|t|) 4,pow_nonneg (abs_nonneg t : 0≤|t|) 6]
  rw [hF]
  change ‖gaussianFourierFactor t*Complex.exp (A+R)-gaussianFourierFactor t*(1+A)‖≤_
  rw [←mul_sub,norm_mul,gaussian_fourier_factor_norm,show Complex.exp (A+R)-(1+A)=Complex.exp (A+R)-1-A by ring_nf]
  calc
    _≤Real.exp (-(t^2)/2)*(1001/D*(|t|^4 + |t|^6)):=mul_le_mul_of_nonneg_left (hE.trans hB) (Real.exp_nonneg _)
    _=_:=by unfold D;ring_nf

end Actual2

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
def edgeworthErrorMajorant (t:ℝ) : ℝ :=
  1001*Real.exp (-(t^2)/2)*(|t|^4 + |t|^6)+
    |t|^8*(Real.exp (-(2/Real.pi^2)*t^2)+Real.exp (-(t^2)/2)*(1+|t|^3))

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem edgeworth_error_majorant_nonneg (t:ℝ) : 0≤edgeworthErrorMajorant t := by
  unfold edgeworthErrorMajorant;positivity

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem abs_pow_gaussian_integrable (b:ℝ) (hb:0<b) (n:ℕ) :
    Integrable (fun t:ℝ=>|t|^n*Real.exp (-b*t^2)) := by
  have hi:=integrable_rpow_mul_exp_neg_mul_sq hb (s:=(n:ℝ)) (by linarith [show 0≤(n:ℝ) by positivity])
  simp only [Real.rpow_natCast] at hi
  convert hi.abs using 1
  funext t
  rw [abs_mul,abs_pow,abs_of_pos (Real.exp_pos _)]

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem edgeworth_error_majorant_integrable : Integrable edgeworthErrorMajorant := by
  let b:ℝ:=2/Real.pi^2
  have hb:0<b:=by unfold b;positivity
  have hi4:=abs_pow_gaussian_integrable (1/2) (by norm_num) 4
  have hi6:=abs_pow_gaussian_integrable (1/2) (by norm_num) 6
  have hi8:=abs_pow_gaussian_integrable (1/2) (by norm_num) 8
  have hi11:=abs_pow_gaussian_integrable (1/2) (by norm_num) 11
  have hi8b:=abs_pow_gaussian_integrable b hb 8
  convert (((hi4.add hi6).const_mul 1001).add ((hi8b.add hi8).add hi11)) using 1
  funext t
  unfold edgeworthErrorMajorant b
  dsimp only [Pi.add_apply]
  ring_nf

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem edgeworth_proxy_bound (a t:ℝ) (ha:|a|≤1) :
    ‖edgeworthProxy a t‖≤Real.exp (-(t^2)/2)*(1+|t|^3) := by
  unfold edgeworthProxy
  rw [norm_mul,gaussian_fourier_factor_norm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  calc
    _≤‖(1:ℂ)‖+‖edgeworthCubic a t‖:=norm_add_le _ _
    _≤_:=by
      rw [norm_one,edgeworth_cubic_norm]
      have hb:|a| * |t|^3≤|t|^3:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (pow_nonneg (abs_nonneg t) 3)
      linarith

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem edgeworth_proxy_continuous (a:ℝ) : Continuous (edgeworthProxy a) := by
  unfold edgeworthProxy edgeworthCubic gaussianFourierFactor
  fun_prop

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem gaussian_cubic_integrable :
    Integrable (fun t:ℝ=>((t:ℂ)*Complex.I)^3*gaussianFourierFactor t) := by
  apply (abs_pow_gaussian_integrable (1/2) (by norm_num) 3).mono'
  · exact (show Continuous (fun t:ℝ=>((t:ℂ)*Complex.I)^3*gaussianFourierFactor t) by
      unfold gaussianFourierFactor;fun_prop).measurable.aestronglyMeasurable
  · apply Eventually.of_forall
    intro t
    rw [norm_mul,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
      gaussian_fourier_factor_norm]
    apply le_of_eq
    ring_nf

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem edgeworth_proxy_integrable (a:ℝ) : Integrable (edgeworthProxy a) := by
  have h:=gaussian_fourier_factor_integrable.add (gaussian_cubic_integrable.const_mul (a:ℂ))
  convert h using 1
  funext t
  unfold edgeworthProxy edgeworthCubic
  dsimp only [Pi.add_apply]
  ring_nf

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem edgeworth_proxy_fourier (a x:ℝ) :
    (∫ t:ℝ,centeredFourierPhase x t*edgeworthProxy a t)=
      ((2*Real.pi*(standardGaussianDensity x*(1+a*hermiteThree x)):ℝ):ℂ) := by
  let F:=fun t:ℝ=>centeredFourierPhase x t*gaussianFourierFactor t
  let G:=fun t:ℝ=>centeredFourierPhase x t*(((t:ℂ)*Complex.I)^3*gaussianFourierFactor t)
  have hF:Integrable F:=fourier_phase_mul_integrable x gaussian_fourier_factor_integrable
    (show Continuous gaussianFourierFactor by unfold gaussianFourierFactor;fun_prop).measurable
  have hG:Integrable G:=fourier_phase_mul_integrable x gaussian_cubic_integrable
    (show Continuous (fun t:ℝ=>((t:ℂ)*Complex.I)^3*gaussianFourierFactor t) by
      unfold gaussianFourierFactor;fun_prop).measurable
  have he:(fun t:ℝ=>centeredFourierPhase x t*edgeworthProxy a t)=fun t=>F t+(a:ℂ)*G t:=by
    funext t;unfold F G edgeworthProxy edgeworthCubic;ring_nf
  rw [he,integral_add hF (hG.const_mul _)]
  have hmul:(∫ t:ℝ,(a:ℂ)*G t)=(a:ℂ)*(∫ t:ℝ,G t):=integral_const_mul _ _
  rw [hmul]
  have hI:(∫ t,G t)=((2*Real.pi*hermiteThree x*standardGaussianDensity x:ℝ):ℂ):=by
    unfold G
    simp_rw [←mul_assoc]
    exact gaussian_hermite_fourier x
  rw [hI]
  unfold F
  rw [gaussian_fourier_density]
  push_cast
  ring_nf

section Actual3
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem bernoulli_edgeworth_global_bound (hp:Summable p) (t:ℝ)
    (hD:(1000:ℝ)^8≤(∑' j,bernoulliSpectralVariance p j)) :
    ‖bernoulliCutoffChar μ X p t-edgeworthProxy (bernoulliEdgeworthCoefficient p) t‖≤
        edgeworthErrorMajorant t/(∑' j,bernoulliSpectralVariance p j) := by
  let D:=∑' j,bernoulliSpectralVariance p j
  let d:=Real.sqrt D
  let r:=edgeworthRadius D
  let a:=bernoulliEdgeworthCoefficient p
  have hDp:0<D:=(by positivity : 0<(1000:ℝ)^8).trans_le hD
  have hd:0<d:=Real.sqrt_pos.mpr hDp
  have hD1:1≤D:=(by norm_num : (1:ℝ)≤1000^8).trans hD
  have hd1:1≤d:=by
    have ht:=Real.sqrt_le_sqrt hD1
    rw [Real.sqrt_one] at ht
    exact ht
  have ha:|a|≤1:=by
    refine (bernoulli_edgeworth_coefficient_bound h hp hDp).trans ?_
    apply (div_le_iff₀ (by positivity : 0<6*d)).mpr
    linarith
  change ‖bernoulliCutoffChar μ X p t-edgeworthProxy a t‖≤edgeworthErrorMajorant t/D
  by_cases ht:|t|≤r
  · refine (bernoulli_edgeworth_low h hp t hD ht).trans ?_
    change (1001/D)*Real.exp (-(t^2)/2)*(|t|^4 + |t|^6)≤_
    apply (le_div_iff₀ hDp).mpr
    unfold edgeworthErrorMajorant
    have he:1001/D*Real.exp (-(t^2)/2)*(|t|^4 + |t|^6)*D=
      1001*Real.exp (-(t^2)/2)*(|t|^4 + |t|^6):=by field_simp
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  · have hrD:r^8=D:=(edgeworth_radius_powers D hDp.le).2
    have hr:0≤r:=by unfold r edgeworthRadius;positivity
    have htf:D≤|t|^8:=by
      rw [←hrD];exact pow_le_pow_left₀ hr (le_of_lt (lt_of_not_ge ht)) 8
    have hQ:=edgeworth_proxy_bound a t ha
    have hF:=bernoulli_cutoff_char_bound h hp t
    have hB:‖bernoulliCutoffChar μ X p t-edgeworthProxy a t‖≤
      Real.exp (-(2/Real.pi^2)*t^2)+Real.exp (-(t^2)/2)*(1+|t|^3):=
      (norm_sub_le _ _).trans (add_le_add hF hQ)
    refine hB.trans ((le_div_iff₀ hDp).mpr ?_)
    unfold edgeworthErrorMajorant
    have hnon:0≤Real.exp (-(2/Real.pi^2)*t^2)+Real.exp (-(t^2)/2)*(1+|t|^3):=by positivity
    calc
      _≤|t|^8*(Real.exp (-(2/Real.pi^2)*t^2)+Real.exp (-(t^2)/2)*(1+|t|^3)):=by
        exact (mul_le_mul_of_nonneg_left htf hnon).trans_eq (mul_comm _ _)
      _≤_:=le_add_of_nonneg_left (by positivity)

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem bernoulli_edgeworth_uniform_pointwise (hp:Summable p) (m:ℤ)
    (hD:(1000:ℝ)^8≤(∑' j,bernoulliSpectralVariance p j)) :
    |Real.sqrt (∑' j,bernoulliSpectralVariance p j)*bernoulliIntegerMass μ X m-
    standardGaussianDensity (((m:ℝ)-(∑' j,p j))/Real.sqrt (∑' j,bernoulliSpectralVariance p j))*
      (1+bernoulliEdgeworthCoefficient p*
        hermiteThree (((m:ℝ)-(∑' j,p j))/Real.sqrt (∑' j,bernoulliSpectralVariance p j)))|
      ≤(∫ t:ℝ,edgeworthErrorMajorant t)/(2*Real.pi*(∑' j,bernoulliSpectralVariance p j)) := by
  let D:=∑' j,bernoulliSpectralVariance p j
  let d:=Real.sqrt D
  let x:=((m:ℝ)-(∑' j,p j))/d
  let a:=bernoulliEdgeworthCoefficient p
  let F:=bernoulliCutoffChar μ X p
  let Q:=edgeworthProxy a
  have hpD:0<D:=(by positivity : 0<(1000:ℝ)^8).trans_le hD
  have hF:=bernoulli_cutoff_char_integrable h hp
  have hQ:=edgeworth_proxy_integrable a
  have hiF:=fourier_phase_mul_integrable x hF (bernoulli_cutoff_char_measurable h hp)
  have hiQ:=fourier_phase_mul_integrable x hQ (edgeworth_proxy_continuous a).measurable
  have hb:=norm_integral_le_integral_norm (μ:=volume) (fun t:ℝ=>centeredFourierPhase x t*(F t-Q t))
  simp_rw [norm_mul,centered_fourier_phase_norm,one_mul,mul_sub] at hb
  rw [integral_sub hiF hiQ] at hb
  unfold F Q a x d D at hb
  rw [bernoulli_cutoff_fourier_inversion h hp m hpD,edgeworth_proxy_fourier] at hb
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hb
  change |2*Real.pi*d*bernoulliIntegerMass μ X m-
    2*Real.pi*(standardGaussianDensity x*(1+a*hermiteThree x))|≤_ at hb
  have he:2*Real.pi*d*bernoulliIntegerMass μ X m-2*Real.pi*(standardGaussianDensity x*(1+a*hermiteThree x))=
      (2*Real.pi)*(d*bernoulliIntegerMass μ X m-standardGaussianDensity x*(1+a*hermiteThree x)):=by ring_nf
  rw [he,abs_mul,abs_of_pos (show 0<2*Real.pi by positivity)] at hb
  have hdiff:Integrable (fun t:ℝ=>‖F t-Q t‖):=(hF.sub hQ).norm
  have hmajor:Integrable (fun t=>edgeworthErrorMajorant t/D):=edgeworth_error_majorant_integrable.div_const _
  have hI:=integral_mono_ae hdiff hmajor (Eventually.of_forall (fun t=>bernoulli_edgeworth_global_bound h hp t hD))
  rw [integral_div] at hI
  have hh:=hb.trans hI
  change |d*bernoulliIntegerMass μ X m-standardGaussianDensity x*(1+a*hermiteThree x)|≤_
  apply (le_div_iff₀ (by positivity : 0<2*Real.pi*D)).mpr
  have hf:=mul_le_mul_of_nonneg_right hh hpD.le
  have hf2:(∫ t:ℝ,edgeworthErrorMajorant t)/D*D=∫ t:ℝ,edgeworthErrorMajorant t:=by
    field_simp [ne_of_gt hpD]
  rw [hf2] at hf
  convert hf using 1
  ring_nf


end Actual3

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
def edgeworthAbsoluteConstant : ℝ := (∫ t:ℝ,edgeworthErrorMajorant t)/(2*Real.pi)+1

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem edgeworth_absolute_constant_pos : 0<edgeworthAbsoluteConstant := by
  unfold edgeworthAbsoluteConstant
  exact add_pos_of_nonneg_of_pos (div_nonneg (integral_nonneg edgeworth_error_majorant_nonneg)
    (by positivity)) zero_lt_one

section Actual4
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
def bernoulliEdgeworthError (μ:Measure Ω) (X:ℕ→Ω→ℝ) (p:ℕ→ℝ) (m:ℤ) : ℝ :=
  |Real.sqrt (∑' j,bernoulliSpectralVariance p j)*bernoulliIntegerMass μ X m-
    standardGaussianDensity (((m:ℝ)-(∑' j,p j))/Real.sqrt (∑' j,bernoulliSpectralVariance p j))*
      (1+bernoulliEdgeworthCoefficient p*
        hermiteThree (((m:ℝ)-(∑' j,p j))/Real.sqrt (∑' j,bernoulliSpectralVariance p j)))|

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem bernoulli_edgeworth_uniform_supremum (hp:Summable p)
    (hD:(1000:ℝ)^8≤(∑' j,bernoulliSpectralVariance p j)) :
    sSup (Set.range (bernoulliEdgeworthError μ X p))≤
      edgeworthAbsoluteConstant/(∑' j,bernoulliSpectralVariance p j) := by
  apply csSup_le (Set.range_nonempty _)
  rintro e ⟨m,rfl⟩
  unfold bernoulliEdgeworthError edgeworthAbsoluteConstant
  refine (bernoulli_edgeworth_uniform_pointwise h hp m hD).trans ?_
  rw [div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    ((by positivity : 0≤(1000:ℝ)^8).trans hD)

end Actual4

/-- Math Workspace anchor: h-7244a87ae03b19c5。实际可数独立 Bernoulli 谱计数统一局部 Edgeworth。 -/
theorem bernoulli_source_theorem352 :
    ∃ D0 C:ℝ,0<D0 ∧ 0<C ∧ ∀ (Ω:Type*) [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
      (X:ℕ→Ω→ℝ) (p:ℕ→ℝ), IndependentBernoulliSpectrum μ X p → Summable p →
      D0≤(∑' j,bernoulliSpectralVariance p j) →
      sSup (Set.range (bernoulliEdgeworthError μ X p))≤C/(∑' j,bernoulliSpectralVariance p j) := by
  refine ⟨1000^8,edgeworthAbsoluteConstant,by positivity,edgeworth_absolute_constant_pos,?_⟩
  intro Ω _ μ _ X p h hp hD
  exact bernoulli_edgeworth_uniform_supremum h hp hD

end MathLibrary.OpticalCoherence
