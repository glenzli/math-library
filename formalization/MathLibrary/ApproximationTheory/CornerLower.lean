import MathLibrary.ApproximationTheory.NewmanRational
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace MathLibrary.ApproximationTheory.CornerLower
open Polynomial Set Filter MeasureTheory intervalIntegral
open scoped Polynomial BigOperators Topology ENNReal
open NewmanRational
noncomputable section

-- The real polynomials used in the actual two-sided transformation.
def cMinus (P Q:ℝ[X]):ℝ[X]:=P-X*Q
def cPlus (P Q:ℝ[X]):ℝ[X]:=P+X*Q
def cR (P Q:ℝ[X])(x:ℝ):ℝ:=P.eval x/Q.eval x
def cS (P Q:ℝ[X])(x:ℝ):ℝ:=(cMinus P Q).eval x/(cPlus P Q).eval x

theorem c_degrees (P Q:ℝ[X])(p q:ℕ)(hp:P.natDegree≤p)(hq:Q.natDegree≤q):
    (cMinus P Q).natDegree≤max p (q+1) ∧ (cPlus P Q).natDegree≤max p (q+1):=by
  have hx:(X*Q).natDegree≤q+1:=by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X]
    omega
  exact ⟨(natDegree_sub_le _ _).trans (max_le_max hp hx),(natDegree_add_le _ _).trans (max_le_max hp hx)⟩

theorem c_eval_minus (P Q:ℝ[X])(x:ℝ):(cMinus P Q).eval x=P.eval x-x*Q.eval x:=by simp [cMinus]
theorem c_eval_plus (P Q:ℝ[X])(x:ℝ):(cPlus P Q).eval x=P.eval x+x*Q.eval x:=by simp [cPlus]

theorem c_S_eval (P Q:ℝ[X])(x:ℝ)(hq:Q.eval x≠0):
    cS P Q x=(cR P Q x-x)/(cR P Q x+x):=by
  unfold cS cR
  rw [c_eval_minus,c_eval_plus]
  rw [show P.eval x/Q.eval x-x=(P.eval x-x*Q.eval x)/Q.eval x by field_simp [hq],
      show P.eval x/Q.eval x+x=(P.eval x+x*Q.eval x)/Q.eval x by field_simp [hq],
      div_div_div_cancel_right₀ hq]

theorem c_nonzero_polys (P Q:ℝ[X])(ε:ℝ)(hε:ε<1)
    (hq:∀ x∈Icc (-1:ℝ) 1,Q.eval x≠0)
    (herr:∀ x∈Icc (-1:ℝ) 1,|cR P Q x-abs x|≤ε):
    cMinus P Q≠0 ∧ cPlus P Q≠0:=by
  constructor
  · intro h
    have he:=congrArg (fun p:ℝ[X]=>p.eval (-1)) h
    change (cMinus P Q).eval (-1)=(0:ℝ[X]).eval (-1) at he
    rw [c_eval_minus,eval_zero] at he
    have hq':=hq (-1) (by norm_num)
    have hr:cR P Q (-1)= -1:=by unfold cR;apply (div_eq_iff hq').mpr;linarith
    have H:=herr (-1) (by norm_num)
    rw [hr] at H
    norm_num at H
    linarith
  · intro h
    have he:=congrArg (fun p:ℝ[X]=>p.eval 1) h
    change (cPlus P Q).eval 1=(0:ℝ[X]).eval 1 at he
    rw [c_eval_plus,eval_zero] at he
    have hq':=hq 1 (by norm_num)
    have hr:cR P Q 1= -1:=by unfold cR;apply (div_eq_iff hq').mpr;linarith
    have H:=herr 1 (by norm_num)
    rw [hr] at H
    norm_num at H
    linarith

theorem c_error_strict_pos (P Q:ℝ[X])(ε:ℝ)(hε:ε<1)
    (hq:∀ x∈Icc (-1:ℝ) 1,Q.eval x≠0)
    (herr:∀ x∈Icc (-1:ℝ) 1,|cR P Q x-abs x|≤ε):0<ε:=by
  by_contra! h
  have hn: cMinus P Q≠0:=(c_nonzero_polys P Q ε hε hq herr).1
  have hs:Icc (0:ℝ) 1 ⊆ {x|IsRoot (cMinus P Q) x}:=by
    intro x hx
    have hm:x∈Icc (-1:ℝ) 1:=⟨by linarith [hx.1],hx.2⟩
    have he:=herr x hm
    rw [abs_of_nonneg hx.1] at he
    have eq:cR P Q x=x:=sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (he.trans h) (abs_nonneg _)))
    change (cMinus P Q).eval x=0
    rw [c_eval_minus]
    exact sub_eq_zero.mpr ((div_eq_iff (hq x hm)).mp eq)
  exact (Set.Icc_infinite (show (0:ℝ)<1 by norm_num)).not_finite ((finite_setOf_isRoot hn).subset hs)

/-- Math Workspace anchor: h-665a67b83f0da40d
二侧实际商比率在 ε≤x≤1 的上界，孤立零极点作为有限零测集。 -/
theorem c_pointwise_ratio (P Q:ℝ[X])(ε x:ℝ)(hε:0<ε)(hx:ε≤x)(hx1:x≤1)
    (hq:∀ t∈Icc (-1:ℝ) 1,Q.eval t≠0)
    (herr:∀ t∈Icc (-1:ℝ) 1,|cR P Q t-abs t|≤ε)
    (_hminus:(cMinus P Q).eval (-x)≠0)(hplus:(cPlus P Q).eval (-x)≠0):
    |cS P Q x / cS P Q (-x)|≤(ε/x)^2:=by
  have hx0:0<x:=hε.trans_le hx
  have hm:x∈Icc (-1:ℝ) 1:=⟨by linarith,hx1⟩
  have hm':-x∈Icc (-1:ℝ) 1:=⟨by linarith,by linarith⟩
  have hp:=herr x hm
  have hn:=herr (-x) hm'
  rw [abs_of_pos hx0] at hp
  rw [abs_neg,abs_of_pos hx0] at hn
  have hp':x≤|cR P Q x+x|:=by
    have h:=abs_le.mp hp
    have h':x≤cR P Q x+x:=by linarith
    exact h'.trans (le_abs_self _)
  have hn':x≤|cR P Q (-x)+x|:=by
    have h:=abs_le.mp hn
    exact (show x≤cR P Q (-x)+x by linarith).trans (le_abs_self _)
  have hd:0 < abs (cR P Q (-x)-x):=by
    apply abs_pos.mpr
    intro hz
    apply hplus
    rw [c_eval_plus]
    have hq':=hq (-x) hm'
    unfold cR at hz
    have hzz: P.eval (-x)/Q.eval (-x)=x:=sub_eq_zero.mp hz
    have hzz':= (div_eq_iff hq').mp hzz
    nlinarith
  have hs: |cS P Q x|≤ε/x:=by
    rw [c_S_eval P Q x (hq x hm),abs_div]
    exact (div_le_div_of_nonneg_right hp (hx0.trans_le hp').le).trans (div_le_div_of_nonneg_left hε.le hx0 hp')
  have ht:x/ε≤|cS P Q (-x)|:=by
    rw [c_S_eval P Q (-x) (hq (-x) hm'),sub_neg_eq_add,←sub_eq_add_neg,abs_div]
    exact (div_le_div_of_nonneg_left hx0.le hd hn).trans (div_le_div_of_nonneg_right hn' hd.le)
  have hpos:0 < abs (cS P Q (-x)):=(div_pos hx0 hε).trans_le ht
  rw [abs_div,pow_two]
  calc _≤(ε/x)/|cS P Q (-x)|:=div_le_div_of_nonneg_right hs hpos.le
       _≤(ε/x)/(x/ε):=div_le_div_of_nonneg_left (div_nonneg hε.le hx0.le) (div_pos hx0 hε) ht
       _=_:=by field_simp [hε.ne',hx0.ne']

-- Normalized single-root positive majorant, actual Lebesgue integrals.
def cKernel (r x:ℝ):ℝ:=Real.log ((x+r)/|x-r|)/x
def cTerm (j:ℕ)(x:ℝ):ℝ:=2/(2*(j:ℝ)+1)*x^(2*j)
def cZeta (j:ℕ):ℝ:=1/(j:ℝ)^2
theorem c_odd_zeta :
    HasSum (fun j:ℕ=>1/(2*(j:ℝ)+1)^2) (Real.pi^2/8):=by
  have hz:=hasSum_zeta_two
  have he:Summable (fun j:ℕ=>cZeta (2*j)):=hz.summable.comp_injective (fun a b h=>by omega)
  have ho:Summable (fun j:ℕ=>cZeta (2*j+1)):=hz.summable.comp_injective (fun a b h=>by omega)
  have hEven:(∑' j:ℕ,cZeta (2*j))=Real.pi^2/24:=by
    calc _=(∑' j:ℕ,(1/4:ℝ)*cZeta j):=by
             congr 1;ext j;unfold cZeta;push_cast;rw [mul_pow];by_cases hj:(j:ℝ)=0
             · simp [hj]
             · field_simp [hj];norm_num
         _=_:=by rw [tsum_mul_left];change (1/4:ℝ)*(∑' j:ℕ,1/(j:ℝ)^2)=_;rw [hz.tsum_eq];ring
  have hsum:=tsum_even_add_odd he ho
  change (∑' j:ℕ,cZeta (2*j))+(∑' j:ℕ,cZeta (2*j+1))=∑' j:ℕ,cZeta j at hsum
  rw [hEven,show (∑' j:ℕ,cZeta j)=Real.pi^2/6 from hz.tsum_eq] at hsum
  have hOdd:(∑' j:ℕ,cZeta (2*j+1))=Real.pi^2/8:=by linarith
  have hh:HasSum (fun j:ℕ=>cZeta (2*j+1)) (Real.pi^2/8):=by simpa only [hOdd] using ho.hasSum
  convert hh using 1
  ext j;unfold cZeta;push_cast;rfl

theorem c_term_nonneg (j:ℕ)(x:ℝ)(hx:0≤x):0≤cTerm j x:=by unfold cTerm;positivity
theorem c_term_integrable (j:ℕ):IntegrableOn (cTerm j) (Ioo (0:ℝ) 1):=by
  have h:Continuous (cTerm j):=by unfold cTerm;fun_prop
  exact (h.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
theorem c_term_integral (j:ℕ):
    (∫ x in Ioo (0:ℝ) 1,cTerm j x)=2/(2*(j:ℝ)+1)^2:=by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num: (0:ℝ)≤1)]
  unfold cTerm
  rw [intervalIntegral.integral_const_mul,integral_pow]
  simp only [one_pow,zero_pow (by omega:2*j+1≠0),sub_zero]
  push_cast
  rw [pow_two]
  field_simp

theorem c_term_series (x:ℝ)(hx:0<x)(hx1:x<1):
    HasSum (fun j:ℕ=>cTerm j x) (cKernel 1 x):=by
  have h:|x|<1:=by rwa [abs_of_pos hx]
  have H:=(Real.hasSum_log_sub_log_of_abs_lt_one h).mul_right x⁻¹
  have eq:cKernel 1 x=(Real.log (1+x)-Real.log (1-x))*x⁻¹:=by
    unfold cKernel
    rw [abs_of_neg (by linarith: x-1<0),neg_sub,add_comm x 1,Real.log_div (by positivity) (by linarith)]
    ring
  rw [eq]
  convert H using 1
  ext j
  unfold cTerm
  rw [pow_succ]
  field_simp [hx.ne']

theorem c_kernel_half_of_sum (A:ℝ)(hsum:HasSum (fun j:ℕ=>2/(2*(j:ℝ)+1)^2) A):
    IntegrableOn (cKernel 1) (Ioo (0:ℝ) 1) ∧
    (∫ x in Ioo (0:ℝ) 1,cKernel 1 x)=A:=by
  let μ:=volume.restrict (Ioo (0:ℝ) 1)
  have h_meas:Measurable (cKernel 1):=by unfold cKernel;fun_prop
  have h_term_nonneg (j:ℕ):0≤ᵐ[μ] cTerm j:=(ae_restrict_mem measurableSet_Ioo).mono (fun x hx=>c_term_nonneg _ _ hx.1.le)
  have hterm: ∀ j:ℕ, Integrable (cTerm j) μ:=c_term_integrable
  have hlin(j:ℕ): (∫⁻ x,ENNReal.ofReal (cTerm j x) ∂μ)=ENNReal.ofReal (2/(2*(j:ℝ)+1)^2):=by
    rw [← ofReal_integral_eq_lintegral_ofReal (hterm j) (h_term_nonneg j)]
    exact congrArg ENNReal.ofReal (c_term_integral j)
  have hAE: ∀ᵐ x ∂μ, ENNReal.ofReal ‖cKernel 1 x‖=∑' j:ℕ,ENNReal.ofReal (cTerm j x):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have H:=c_term_series x hx.1 hx.2
    have hn:0≤cKernel 1 x:=H.nonneg (fun j=>c_term_nonneg _ _ hx.1.le)
    rw [Real.norm_of_nonneg hn,←H.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun j=>c_term_nonneg _ _ hx.1.le) H.summable]
  have hval:(∫⁻ x,ENNReal.ofReal ‖cKernel 1 x‖ ∂μ)=ENNReal.ofReal A:=by
    rw [lintegral_congr_ae hAE,lintegral_tsum (fun j=>(hterm j).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
    simp_rw [hlin]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _=>by positivity) hsum.summable,hsum.tsum_eq]
  have hI:Integrable (cKernel 1) μ:=⟨h_meas.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr (by rw [hval];exact ENNReal.ofReal_lt_top)⟩
  refine ⟨hI,?_⟩
  have hn:0≤ᵐ[μ] cKernel 1:=(ae_restrict_mem measurableSet_Ioo).mono (fun x hx=>(c_term_series x hx.1 hx.2).nonneg (fun j=>c_term_nonneg _ _ hx.1.le))
  have hi:=ofReal_integral_eq_lintegral_ofReal hI hn
  have hEq:(∫⁻ x,ENNReal.ofReal (cKernel 1 x) ∂μ)=∫⁻ x,ENNReal.ofReal ‖cKernel 1 x‖ ∂μ:=lintegral_congr_ae (hn.mono (fun x hx=>by change ENNReal.ofReal (cKernel 1 x)=ENNReal.ofReal ‖cKernel 1 x‖;rw [Real.norm_of_nonneg hx]))
  rw [hEq,hval] at hi
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hn) (hsum.nonneg (fun _=>by positivity))).mp hi

theorem c_kernel_half_integral :
    IntegrableOn (cKernel 1) (Ioo (0:ℝ) 1) ∧
    (∫ x in Ioo (0:ℝ) 1,cKernel 1 x)=Real.pi^2/4:=by
  apply c_kernel_half_of_sum
  convert c_odd_zeta.mul_left 2 using 1 <;> ring

-- Invert the upper half of the normalized positive axis.
theorem c_inversion_image:(fun t:ℝ=>t⁻¹) '' Ioo (0:ℝ) 1=Ioi 1:=by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact (one_lt_inv₀ ht.1).mpr ht.2
  · intro hx
    have hp:0<x:=zero_lt_one.trans hx
    exact ⟨x⁻¹,⟨inv_pos.mpr hp,(inv_lt_one₀ hp).mpr hx⟩,inv_inv x⟩
theorem c_inversion_identity (t:ℝ)(ht:0<t)(ht1:t<1):
    |-(t^2)⁻¹| * cKernel 1 (t⁻¹)=cKernel 1 t:=by
  have htinv:1<t⁻¹:=(one_lt_inv₀ ht).mpr ht1
  unfold cKernel
  rw [abs_of_neg (neg_lt_zero.mpr (inv_pos.mpr (pow_pos ht 2))),neg_neg,abs_of_pos (by linarith:0<t⁻¹-1),abs_of_neg (by linarith:t-1<0),neg_sub]
  have h:(t⁻¹+1)/(t⁻¹-1)=(t+1)/(1-t):=by field_simp [ht.ne',show t≠1 by linarith];ring
  rw [h]
  field_simp [ht.ne']

theorem c_kernel_upper_of_half (A:ℝ)(hhalf:IntegrableOn (cKernel 1) (Ioo (0:ℝ) 1) ∧ (∫ x in Ioo (0:ℝ) 1,cKernel 1 x)=A):
    IntegrableOn (cKernel 1) (Ioi (1:ℝ)) ∧
    (∫ x in Ioi (1:ℝ),cKernel 1 x)=A:=by
  have hder:∀ x∈Ioo (0:ℝ) 1, HasDerivWithinAt (fun t:ℝ=>t⁻¹) (-(x^2)⁻¹) (Ioo 0 1) x:=
    fun x hx=>(hasDerivAt_inv hx.1.ne').hasDerivWithinAt
  have hinj:InjOn (fun t:ℝ=>t⁻¹) (Ioo (0:ℝ) 1):=inv_injective.injOn
  have hi:=integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hder hinj (cKernel 1)
  rw [c_inversion_image] at hi
  have he:∀ x∈Ioo (0:ℝ) 1, |-(x^2)⁻¹| • cKernel 1 x⁻¹=cKernel 1 x:=fun x hx=>c_inversion_identity x hx.1 hx.2
  have hEq:=integrableOn_congr_fun (μ:=volume) he measurableSet_Ioo
  refine ⟨hi.mpr (hEq.mpr hhalf.1),?_⟩
  rw [←c_inversion_image,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj]
  rw [setIntegral_congr_fun measurableSet_Ioo he,hhalf.2]

theorem c_kernel_normalized_of_half (A:ℝ)(hhalf:IntegrableOn (cKernel 1) (Ioo (0:ℝ) 1) ∧ (∫ x in Ioo (0:ℝ) 1,cKernel 1 x)=A):
    IntegrableOn (cKernel 1) (Ioi (0:ℝ)) ∧
    (∫ x in Ioi (0:ℝ),cKernel 1 x)=2*A:=by
  have hupper:=c_kernel_upper_of_half A hhalf
  have hu:Ioo (0:ℝ) 1 ∪ Ioi 1 ∪ {1} = Ioi 0:=by
    ext x
    simp only [mem_union,mem_Ioo,mem_Ioi,mem_singleton_iff]
    constructor
    · rintro ((h|h)|h)
      · exact h.1
      · linarith
      · linarith
    · intro h
      rcases lt_trichotomy x 1 with hl|he|hg
      · exact Or.inl (Or.inl ⟨h,hl⟩)
      · exact Or.inr he
      · exact Or.inl (Or.inr hg)
  have hi:IntegrableOn (cKernel 1) (Ioo 0 1 ∪ Ioi 1):=integrableOn_union.mpr ⟨hhalf.1,hupper.1⟩
  have hs:IntegrableOn (cKernel 1) {1}:=integrableOn_singleton (by finiteness) (by simp)
  refine ⟨hu ▸ integrableOn_union.mpr ⟨hi,hs⟩,?_⟩
  have hd:Disjoint (Ioo (0:ℝ) 1 ∪ Ioi 1) {1}:=by
    rw [Set.disjoint_left]
    intro x hx hy
    have h:x=1:=hy
    subst x
    rcases hx with hx|hx
    · exact (lt_irrefl 1) hx.2
    · exact (lt_irrefl 1) (mem_Ioi.mp hx)
  rw [←hu,setIntegral_union hd (measurableSet_singleton 1) hi hs]
  rw [setIntegral_union (by rw [Set.disjoint_left];intro x hx hy;exact (not_lt_of_ge hx.2.le) hy) measurableSet_Ioi hhalf.1 hupper.1]
  rw [hhalf.2,hupper.2,integral_singleton];simp [cKernel];ring

theorem c_kernel_normalized :
    IntegrableOn (cKernel 1) (Ioi (0:ℝ)) ∧
    (∫ x in Ioi (0:ℝ),cKernel 1 x)=Real.pi^2/2:=by
  obtain ⟨h1,h2⟩:=c_kernel_normalized_of_half _ c_kernel_half_integral
  exact ⟨h1,h2.trans (by ring)⟩

-- Scale-change, including integrability, is an actual Jacobian identity.
theorem c_scale_image (r:ℝ)(hr:0<r):(fun t:ℝ=>r*t) '' Ioi (0:ℝ)=Ioi 0:=by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩;exact mul_pos hr ht
  · intro hx;exact ⟨x/r,div_pos hx hr,by field_simp [hr.ne']⟩
theorem c_scale_identity (r t:ℝ)(hr:0<r)(ht:0<t):
    r*cKernel r (r*t)=cKernel 1 t:=by
  unfold cKernel
  rw [show r*t+r=r*(t+1) by ring, show r*t-r=r*(t-1) by ring,abs_mul,abs_of_pos hr,mul_div_mul_left _ _ hr.ne']
  field_simp [hr.ne',ht.ne']
theorem c_kernel_scale_of_normalized (r A:ℝ)(hr:0<r)(hK:IntegrableOn (cKernel 1) (Ioi (0:ℝ)) ∧ (∫ x in Ioi (0:ℝ),cKernel 1 x)=A):
    IntegrableOn (cKernel r) (Ioi (0:ℝ)) ∧
    (∫ x in Ioi (0:ℝ),cKernel r x)=A:=by
  have hder:∀ x∈Ioi (0:ℝ),HasDerivWithinAt (fun t:ℝ=>r*t) r (Ioi 0) x:=by
    intro x hx
    simpa using ((hasDerivAt_id x).const_mul r).hasDerivWithinAt (s:=Ioi 0)
  have hinj:InjOn (fun t:ℝ=>r*t) (Ioi (0:ℝ)):= (mul_right_injective₀ hr.ne').injOn
  have he:∀ x∈Ioi (0:ℝ), |r| • cKernel r (r*x)=cKernel 1 x:=by intro x hx;rw [abs_of_pos hr];exact c_scale_identity r x hr hx
  have hi:=integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hder hinj (cKernel r)
  rw [c_scale_image r hr] at hi
  refine ⟨hi.mpr ((integrableOn_congr_fun he measurableSet_Ioi).mpr hK.1),?_⟩
  rw [←c_scale_image r hr,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj]
  rw [setIntegral_congr_fun measurableSet_Ioi he,hK.2]

/-- Math Workspace anchor: h-25bd27b4b0f9b026
真实正轴核尺度变换、反演，非负 log 幂级数积分及奇次 Basel 精确求和。 -/
theorem c_kernel_scale (r:ℝ)(hr:0<r):
    IntegrableOn (cKernel r) (Ioi (0:ℝ)) ∧
    (∫ x in Ioi (0:ℝ),cKernel r x)=Real.pi^2/2:=
  c_kernel_scale_of_normalized r _ hr c_kernel_normalized

-- Independent, non-Basel bound by a telescoping comparison.
theorem c_power_sum_bound (n:ℕ):
    (∑ j∈Finset.range (n+1),1/((j:ℝ)+1)^2)≤2-1/((n:ℝ)+1):=by
  induction n with
  | zero=>norm_num
  | succ n ih=>
    rw [Finset.sum_range_succ]
    push_cast
    have hn:0<(n:ℝ)+1:=by positivity
    have h:1/((n:ℝ)+1+1)^2≤1/((n:ℝ)+1)-1/((n:ℝ)+1+1):=by
      field_simp
      nlinarith
    linarith

theorem c_odd_sum_coarse :
    Summable (fun j:ℕ=>1/(2*(j:ℝ)+1)^2) ∧
    (∑' j:ℕ,1/(2*(j:ℝ)+1)^2)≤2:=by
  have hS:Summable (fun j:ℕ=>1/((j:ℝ)+1)^2):=by
    have h:=Real.summable_one_div_nat_pow.mpr (by decide:1<(2:ℕ))
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using h.comp_injective (show Function.Injective (fun j:ℕ=>j+1) by intro i j h;change i+1=j+1 at h;omega)
  have hb:(∑' j:ℕ,1/((j:ℝ)+1)^2)≤2:=by
    apply le_of_tendsto hS.hasSum.tendsto_sum_nat
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have h:=c_power_sum_bound (n-1)
    rw [Nat.sub_add_cancel hn] at h
    exact h.trans (sub_le_self _ (by positivity))
  have hcomp:∀ j:ℕ,1/(2*(j:ℝ)+1)^2≤1/((j:ℝ)+1)^2:=by
    intro j
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [Nat.cast_nonneg (α:=ℝ) j]
  have ho:Summable (fun j:ℕ=>1/(2*(j:ℝ)+1)^2):=Summable.of_nonneg_of_le (fun _=>by positivity) hcomp hS
  exact ⟨ho,(ho.tsum_le_tsum hcomp hS).trans hb⟩

theorem c_kernel_coarse (r:ℝ)(hr:0<r):
    IntegrableOn (cKernel r) (Ioi (0:ℝ)) ∧ (∫ x in Ioi (0:ℝ),cKernel r x)≤8:=by
  obtain ⟨hs,hb⟩:=c_odd_sum_coarse
  have H:HasSum (fun j:ℕ=>2/(2*(j:ℝ)+1)^2) (2*(∑' j:ℕ,1/(2*(j:ℝ)+1)^2)):=by
    convert hs.hasSum.mul_left 2 using 1
    ext j;ring
  have hK:=c_kernel_normalized_of_half _ (c_kernel_half_of_sum _ H)
  have h:=c_kernel_scale_of_normalized r _ hr hK
  exact ⟨h.1,by rw [h.2];linarith⟩

-- Signed single root term. Exceptional points are discarded only as null sets.
def cRoot (z:ℂ)(x:ℝ):ℝ:=Real.log (‖(x:ℂ)-z‖/‖(x:ℂ)+z‖)/x
theorem c_root_zero (x:ℝ):cRoot 0 x=0:=by
  unfold cRoot
  simp only [sub_zero,add_zero]
  by_cases h:x=0
  · simp [h]
  · rw [div_self (by simpa [Complex.norm_real,Real.norm_eq_abs] using abs_ne_zero.mpr h),Real.log_one,zero_div]

theorem c_norm_bounds (z:ℂ)(x:ℝ)(hx:0<x)(_hne:x≠‖z‖):
    |x-‖z‖|≤‖(x:ℂ)-z‖ ∧ ‖(x:ℂ)-z‖≤x+‖z‖ ∧
    |x-‖z‖|≤‖(x:ℂ)+z‖ ∧ ‖(x:ℂ)+z‖≤x+‖z‖:=by
  have hr:‖(x:ℂ)‖=x:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  have hl:=abs_norm_sub_norm_le (x:ℂ) z
  have hu:=norm_sub_le (x:ℂ) z
  have hl':=abs_norm_sub_norm_le (x:ℂ) (-z)
  rw [norm_neg,sub_neg_eq_add,hr] at hl'
  rw [hr] at hl hu
  exact ⟨hl,hu,hl',by have h:=norm_add_le (x:ℂ) z;rw [hr] at h;exact h⟩

theorem c_root_majorized (z:ℂ)(x:ℝ)(hx:0<x)(hne:x≠‖z‖):
    |cRoot z x|≤cKernel ‖z‖ x:=by
  obtain ⟨hl,hu,hl',hu'⟩:=c_norm_bounds z x hx hne
  have hd:0 < abs (x-‖z‖):=abs_pos.mpr (sub_ne_zero.mpr hne)
  have hm:0<‖(x:ℂ)-z‖:=hd.trans_le hl
  have hp:0<‖(x:ℂ)+z‖:=hd.trans_le hl'
  have hb:0<x+‖z‖:=add_pos_of_pos_of_nonneg hx (norm_nonneg z)
  have hL: |x-‖z‖|/(x+‖z‖)≤‖(x:ℂ)-z‖/‖(x:ℂ)+z‖:=(div_le_div_of_nonneg_right hl hb.le).trans (div_le_div_of_nonneg_left hm.le hp hu')
  have hU: ‖(x:ℂ)-z‖/‖(x:ℂ)+z‖≤(x+‖z‖)/|x-‖z‖|:=(div_le_div_of_nonneg_right hu hp.le).trans (div_le_div_of_nonneg_left hb.le hd hl')
  have h1:=Real.log_le_log (div_pos hd hb) hL
  have h2:=Real.log_le_log (div_pos hm hp) hU
  rw [show |x-‖z‖|/(x+‖z‖)=((x+‖z‖)/|x-‖z‖|)⁻¹ by rw [inv_div],Real.log_inv] at h1
  unfold cRoot cKernel
  rw [abs_div,abs_of_pos hx]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨h1,h2⟩) hx.le

theorem c_root_integrable (z:ℂ):IntegrableOn (cRoot z) (Ioi (0:ℝ)):=by
  by_cases hz:z=0
  · subst z
    have he:cRoot 0=(fun _:ℝ=>0):=funext c_root_zero
    rw [he]
    exact integrable_zero ℝ ℝ _
  have hk:= (c_kernel_coarse ‖z‖ (norm_pos_iff.mpr hz)).1
  have hmeas:Measurable (cRoot z):=by unfold cRoot;fun_prop
  apply hk.mono' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (volume.ae_ne ‖z‖)] with x hx hne
  rw [Real.norm_eq_abs]
  exact c_root_majorized z x hx hne

/-- Math Workspace anchor: h-dd3fff5e3651451c
任意复根带权绝对对数积分≤π²/2，零根贡献零。 -/
theorem c_root_bound (z:ℂ):
    (∫ x in Ioi (0:ℝ),|cRoot z x|)≤Real.pi^2/2:=by
  by_cases hz:z=0
  · subst z;simp [c_root_zero]; positivity
  have hk:=c_kernel_scale ‖z‖ (norm_pos_iff.mpr hz)
  rw [←hk.2]
  apply integral_mono_ae (c_root_integrable z).abs hk.1
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (volume.ae_ne ‖z‖)] with x hx hne
  exact c_root_majorized z x hx hne

theorem c_single_root_coarse (z:ℂ):
    (∫ x in Ioi (0:ℝ),|cRoot z x|)≤8:=by
  by_cases hz:z=0
  · subst z;norm_num [c_root_zero]
  have hk:=c_kernel_coarse ‖z‖ (norm_pos_iff.mpr hz)
  refine (integral_mono_ae (c_root_integrable z).abs hk.1 ?_).trans hk.2
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (volume.ae_ne ‖z‖)] with x hx hne
  exact c_root_majorized z x hx hne

def cRoots (P:ℝ[X]):Multiset ℂ:=(P.map Complex.ofRealHom).roots
def cMulti (s:Multiset ℂ)(x:ℝ):ℝ:=(s.map (fun z=>cRoot z x)).sum
def cPolyLog (P:ℝ[X])(x:ℝ):ℝ:=Real.log (|P.eval x|/|P.eval (-x)|)/x
def cSideLog (P Q:ℝ[X])(x:ℝ):ℝ:= -Real.log (|cS P Q x/cS P Q (-x)|)/x

theorem c_roots_card (P:ℝ[X]):(cRoots P).card≤P.natDegree:=card_roots_map_le_natDegree P

theorem c_multiset_prod_ne (s:Multiset ℂ)(f:ℂ→ℂ)(h:∀ z∈s,f z≠0):
    (s.map f).prod≠0:=by
  induction s using Multiset.induction_on with
  | empty=>simp
  | cons z s ih=>
    rw [Multiset.map_cons,Multiset.prod_cons]
    exact mul_ne_zero (h z (Multiset.mem_cons_self _ _)) (ih (fun w hw=>h w (Multiset.mem_cons_of_mem hw)))

theorem c_multiset_log (s:Multiset ℂ)(x:ℝ)
    (hn:∀ z∈s, (x:ℂ)-z≠0 ∧ (-(x:ℂ))-z≠0):
    Real.log (‖(s.map (fun z=>(x:ℂ)-z)).prod‖/‖(s.map (fun z=>-(x:ℂ)-z)).prod‖)/x=cMulti s x:=by
  induction s using Multiset.induction_on with
  | empty=>simp [cMulti]
  | cons z s ih=>
    have hz:=hn z (Multiset.mem_cons_self _ _)
    have hs:∀ w∈s,(x:ℂ)-w≠0 ∧ (-(x:ℂ))-w≠0:=fun w hw=>hn w (Multiset.mem_cons_of_mem hw)
    have hp:=c_multiset_prod_ne s (fun z=>(x:ℂ)-z) (fun w hw=>(hs w hw).1)
    have hq:=c_multiset_prod_ne s (fun z=>-(x:ℂ)-z) (fun w hw=>(hs w hw).2)
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons,norm_mul,norm_mul]
    rw [mul_div_mul_comm,Real.log_mul (div_ne_zero (norm_ne_zero_iff.mpr hz.1) (norm_ne_zero_iff.mpr hz.2))
      (div_ne_zero (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr hq)),add_div,ih hs]
    rw [show -(x:ℂ)-z = -((x:ℂ)+z) by ring,norm_neg]
    simp [cMulti,cRoot]

theorem c_poly_split (P:ℝ[X])(hp:P≠0)(x:ℝ)
    (hx:P.eval x≠0)(hy:P.eval (-x)≠0):
    cPolyLog P x=cMulti (cRoots P) x:=by
  let p:=P.map Complex.ofRealHom
  have hp0:p≠0:=(Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hp
  have hsplit:p.Splits:=IsAlgClosed.splits p
  have hEval (t:ℝ):p.eval (t:ℂ)=((P.eval t:ℝ):ℂ):=Polynomial.eval_map_apply (p:=P) Complex.ofRealHom t
  have hx':p.eval (x:ℂ)≠0:=by rw [hEval];exact_mod_cast hx
  have hy':p.eval (-(x:ℂ))≠0:=by rw [←Complex.ofReal_neg,hEval];exact_mod_cast hy
  have hn:∀ z∈p.roots,(x:ℂ)-z≠0 ∧ -(x:ℂ)-z≠0:=by
    intro z hz
    have hr: p.eval z=0:=(mem_roots hp0).mp hz
    constructor
    · intro hz';have he:=sub_eq_zero.mp hz';exact hx' (he.symm ▸ hr)
    · intro hz';have he:=sub_eq_zero.mp hz';exact hy' (he.symm ▸ hr)
  have h1:=hsplit.eval_eq_prod_roots (x:ℂ)
  have h2:=hsplit.eval_eq_prod_roots (-(x:ℂ))
  have hc:‖p.leadingCoeff‖≠0:=norm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hp0)
  unfold cPolyLog
  rw [←Real.norm_eq_abs,←Real.norm_eq_abs,←Complex.norm_real,←Complex.norm_real,←hEval,←hEval,Complex.ofReal_neg,h1,h2,norm_mul,norm_mul,mul_div_mul_left _ _ hc]
  exact c_multiset_log p.roots x hn

theorem c_poly_ae_split (P:ℝ[X])(hp:P≠0):
    ∀ᵐ x:ℝ, cPolyLog P x=cMulti (cRoots P) x:=by
  have hfinite:({x:ℝ|IsRoot P x}).Finite:=finite_setOf_isRoot hp
  have hfinite':({x:ℝ|IsRoot P (-x)}).Finite:=hfinite.preimage (fun _ _ _ _ h=>neg_injective h)
  filter_upwards [hfinite.countable.ae_notMem (volume:Measure ℝ),hfinite'.countable.ae_notMem (volume:Measure ℝ)] with x hx hy
  exact c_poly_split P hp x hx hy

theorem c_multi_integrable (s:Multiset ℂ):IntegrableOn (cMulti s) (Ioi (0:ℝ)):=by
  induction s using Multiset.induction_on with
  | empty=>
    have he:cMulti (0:Multiset ℂ)=(fun _:ℝ=>0):=by ext x;simp [cMulti]
    rw [he];exact integrable_zero ℝ ℝ _
  | cons z s ih=>
    have he:cMulti (z::ₘ s)=(fun x=>cRoot z x+cMulti s x):=by ext x;simp [cMulti]
    rw [he];exact (c_root_integrable z).add ih

theorem c_multi_abs_bound_of (B:ℝ)(hB:∀ z:ℂ,(∫ x in Ioi (0:ℝ),|cRoot z x|)≤B)(s:Multiset ℂ):
    (∫ x in Ioi (0:ℝ),|cMulti s x|)≤(s.card:ℝ)*B:=by
  induction s using Multiset.induction_on with
  | empty=>simp [cMulti]
  | cons z s ih=>
    have hi:(IntegrableOn (fun x=>|cRoot z x|+|cMulti s x|) (Ioi (0:ℝ))):=(c_root_integrable z).abs.add (c_multi_integrable s).abs
    calc (∫ x in Ioi (0:ℝ),|cMulti (z::ₘ s) x|)
       ≤(∫ x in Ioi (0:ℝ),(|cRoot z x|+|cMulti s x|)):=integral_mono (c_multi_integrable (z::ₘ s)).abs hi (fun x=>by simpa [cMulti] using abs_add_le (cRoot z x) (cMulti s x))
      _=(∫ x in Ioi (0:ℝ),|cRoot z x|)+(∫ x in Ioi (0:ℝ),|cMulti s x|):=integral_add (c_root_integrable z).abs (c_multi_integrable s).abs
      _≤B+(s.card:ℝ)*B:=add_le_add (hB z) ih
      _=_:=by rw [Multiset.card_cons];push_cast;ring

theorem c_poly_integrable (P:ℝ[X])(hp:P≠0):IntegrableOn (cPolyLog P) (Ioi (0:ℝ)):=
  (integrableOn_congr_fun_ae (ae_restrict_of_ae (c_poly_ae_split P hp))).mpr (c_multi_integrable _)

theorem c_poly_abs_bound_of (B:ℝ)(hb:0≤B)(hB:∀ z:ℂ,(∫ x in Ioi (0:ℝ),|cRoot z x|)≤B)(P:ℝ[X])(hp:P≠0):
    (∫ x in Ioi (0:ℝ),|cPolyLog P x|)≤(P.natDegree:ℝ)*B:=by
  have h:=ae_restrict_of_ae (s:=Ioi (0:ℝ)) (c_poly_ae_split P hp)
  rw [integral_congr_ae (h.mono (fun x hx=>by change abs (cPolyLog P x)=abs (cMulti (cRoots P) x);rw [hx]))]
  exact (c_multi_abs_bound_of B hB _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast c_roots_card P) hb)

theorem c_side_identity (P Q:ℝ[X])(x:ℝ)
    (h1:(cMinus P Q).eval x≠0)(h2:(cMinus P Q).eval (-x)≠0)
    (h3:(cPlus P Q).eval x≠0)(h4:(cPlus P Q).eval (-x)≠0):
    cSideLog P Q x=cPolyLog (cPlus P Q) x-cPolyLog (cMinus P Q) x:=by
  unfold cSideLog cPolyLog cS
  simp only [abs_div]
  rw [Real.log_div (div_ne_zero (abs_ne_zero.mpr h1) (abs_ne_zero.mpr h3)) (div_ne_zero (abs_ne_zero.mpr h2) (abs_ne_zero.mpr h4)),
    Real.log_div (abs_ne_zero.mpr h1) (abs_ne_zero.mpr h3),
    Real.log_div (abs_ne_zero.mpr h2) (abs_ne_zero.mpr h4),
    Real.log_div (abs_ne_zero.mpr h3) (abs_ne_zero.mpr h4),
    Real.log_div (abs_ne_zero.mpr h1) (abs_ne_zero.mpr h2)]
  ring

theorem c_ae_nonzeros (P:ℝ[X])(hp:P≠0):
    ∀ᵐ x:ℝ, P.eval x≠0 ∧ P.eval (-x)≠0:=by
  have hfinite:({x:ℝ|IsRoot P x}).Finite:=finite_setOf_isRoot hp
  have hfinite':({x:ℝ|IsRoot P (-x)}).Finite:=hfinite.preimage (fun _ _ _ _ h=>neg_injective h)
  filter_upwards [hfinite.countable.ae_notMem (volume:Measure ℝ),hfinite'.countable.ae_notMem (volume:Measure ℝ)] with x hx hy
  exact ⟨hx,hy⟩

theorem c_side_ae_identity (P Q:ℝ[X])(hm:cMinus P Q≠0)(hp:cPlus P Q≠0):
    ∀ᵐ x:ℝ, cSideLog P Q x=cPolyLog (cPlus P Q) x-cPolyLog (cMinus P Q) x:=by
  filter_upwards [c_ae_nonzeros _ hm,c_ae_nonzeros _ hp] with x hx hy
  exact c_side_identity P Q x hx.1 hx.2 hy.1 hy.2

theorem c_side_integrable (P Q:ℝ[X])(hm:cMinus P Q≠0)(hp:cPlus P Q≠0):
    IntegrableOn (cSideLog P Q) (Ioi (0:ℝ)):=
  (integrableOn_congr_fun_ae (ae_restrict_of_ae (c_side_ae_identity P Q hm hp))).mpr ((c_poly_integrable _ hp).sub (c_poly_integrable _ hm))

-- A quantitative bound for the actual logarithmic integral of the transformed ratio.
theorem c_side_integral_upper_of (B:ℝ)(hb:0≤B)(hB:∀ z:ℂ,(∫ x in Ioi (0:ℝ),|cRoot z x|)≤B)(P Q:ℝ[X])(hm:cMinus P Q≠0)(hp:cPlus P Q≠0)(ε:ℝ)(hε:0<ε):
    (∫ x in Icc ε 1,cSideLog P Q x)≤
       (((cMinus P Q).natDegree+(cPlus P Q).natDegree:ℕ):ℝ)*B:=by
  have hsub:Icc ε 1⊆Ioi (0:ℝ):=fun x hx=>hε.trans_le hx.1
  have hi:=((c_side_integrable P Q hm hp).mono_set hsub)
  have hpos:IntegrableOn (fun x=>|cPolyLog (cPlus P Q) x|+|cPolyLog (cMinus P Q) x|) (Ioi (0:ℝ)):=(c_poly_integrable _ hp).abs.add (c_poly_integrable _ hm).abs
  have H: (∫ x in Icc ε 1,cSideLog P Q x)≤(∫ x in Icc ε 1,|cPolyLog (cPlus P Q) x|+|cPolyLog (cMinus P Q) x|):=by
    apply integral_mono_ae hi (hpos.mono_set hsub)
    filter_upwards [ae_restrict_of_ae (c_side_ae_identity P Q hm hp)] with x hx
    rw [hx]
    linarith [le_abs_self (cPolyLog (cPlus P Q) x),neg_le_abs (cPolyLog (cMinus P Q) x)]
  have H' : (∫ x in Icc ε 1,|cPolyLog (cPlus P Q) x|+|cPolyLog (cMinus P Q) x|) ≤
      (∫ x in Ioi (0:ℝ),|cPolyLog (cPlus P Q) x|+|cPolyLog (cMinus P Q) x|):=by
    apply setIntegral_mono_set hpos
    · exact Eventually.of_forall (fun x=>add_nonneg (abs_nonneg _) (abs_nonneg _))
    · exact Eventually.of_forall (fun x hx=>hsub hx)
  refine H.trans (H'.trans ?_)
  rw [integral_add (c_poly_integrable _ hp).abs (c_poly_integrable _ hm).abs]
  calc _≤((cPlus P Q).natDegree:ℝ)*B+((cMinus P Q).natDegree:ℝ)*B:=add_le_add (c_poly_abs_bound_of B hb hB _ hp) (c_poly_abs_bound_of B hb hB _ hm)
       _=_:=by push_cast;ring

theorem c_side_integral_upper (P Q:ℝ[X])(hm:cMinus P Q≠0)(hp:cPlus P Q≠0)(ε:ℝ)(hε:0<ε):
    (∫ x in Icc ε 1,cSideLog P Q x)≤
       (((cMinus P Q).natDegree+(cPlus P Q).natDegree:ℕ):ℝ)*(Real.pi^2/2):=
  c_side_integral_upper_of _ (by positivity) c_root_bound P Q hm hp ε hε

theorem c_log_square_integral (ε:ℝ)(hε:0<ε)(hε1:ε≤1):
    IntegrableOn (fun x:ℝ=>2*Real.log (x/ε)/x) (Icc ε 1) ∧
    (∫ x in Icc ε 1,2*Real.log (x/ε)/x)=Real.log (1/ε)^2:=by
  have hcont:ContinuousOn (fun x:ℝ=>2*Real.log (x/ε)/x) (Icc ε 1):=by
    have hx:∀ x∈Icc ε 1,x≠0:=fun x hx=>(hε.trans_le hx.1).ne'
    apply ContinuousOn.div _ continuous_id.continuousOn hx
    exact continuousOn_const.mul ((continuous_id.div_const ε).continuousOn.log (fun x hx=>div_ne_zero (hε.trans_le hx.1).ne' hε.ne'))
  have hi:IntegrableOn (fun x:ℝ=>2*Real.log (x/ε)/x) (Icc ε 1) volume:=hcont.integrableOn_Icc
  refine ⟨hi,?_⟩
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hε1]
  have hd:∀ x∈uIcc ε 1,HasDerivAt (fun t:ℝ=>Real.log (t/ε)^2) (2*Real.log (x/ε)/x) x:=by
    intro x hx
    rw [uIcc_of_le hε1] at hx
    have hx0:0<x:=hε.trans_le hx.1
    have h:=(((hasDerivAt_id x).div_const ε).log (div_ne_zero hx0.ne' hε.ne')).pow 2
    convert h using 1
    simp
    field_simp [hx0.ne',hε.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((intervalIntegrable_iff_integrableOn_Icc_of_le hε1).mpr hi)]
  simp [hε.ne']

/-- Math Workspace anchor: h-300c8fe7073da5d9
真实二侧误差变换、多项式非零、严格正误差及尺度 Lebesgue 对数积分下界。 -/
theorem c_side_integral_lower (P Q:ℝ[X])(ε:ℝ)(hε:0<ε)(hε1:ε<1)
    (hq:∀ x∈Icc (-1:ℝ) 1,Q.eval x≠0)
    (herr:∀ x∈Icc (-1:ℝ) 1,|cR P Q x-abs x|≤ε):
    Real.log (1/ε)^2≤∫ x in Icc ε 1,cSideLog P Q x:=by
  obtain ⟨hm,hp⟩:=c_nonzero_polys P Q ε hε1 hq herr
  have hi:= (c_side_integrable P Q hm hp).mono_set (show Icc ε 1⊆Ioi (0:ℝ) from fun x hx=>hε.trans_le hx.1)
  rw [←(c_log_square_integral ε hε hε1.le).2]
  apply integral_mono_ae (c_log_square_integral ε hε hε1.le).1 hi
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (c_ae_nonzeros _ hm),ae_restrict_of_ae (c_ae_nonzeros _ hp)] with x hx hxM hxP
  have hx0:0<x:=hε.trans_le hx.1
  have hr:=c_pointwise_ratio P Q ε x hε hx.1 hx.2 hq herr hxM.2 hxP.2
  have hne:cS P Q x/cS P Q (-x)≠0:=by unfold cS;exact div_ne_zero (div_ne_zero hxM.1 hxP.1) (div_ne_zero hxM.2 hxP.2)
  have hlog:=Real.log_le_log (abs_pos.mpr hne) hr
  rw [Real.log_pow,Real.log_div hε.ne' hx0.ne'] at hlog
  unfold cSideLog
  rw [Real.log_div hx0.ne' hε.ne']
  exact (div_le_div_iff_of_pos_right hx0).mpr (by linarith)

-- No assumed attainment, no symmetry assumption on the original rational function.
/-- Math Workspace anchor: h-206e9f21aaf6acce
非等次数 p,q 的真实 p±Xq 次数≤max(p,q+1)，误差 exp(-π√max)。 -/
theorem c_lower_general (P Q:ℝ[X])(p q:ℕ)(hp:P.natDegree≤p)(hq:Q.natDegree≤q)
    (ε:ℝ)(hQ:∀ x∈Icc (-1:ℝ) 1,Q.eval x≠0)
    (herr:∀ x∈Icc (-1:ℝ) 1,|cR P Q x-abs x|≤ε):
    Real.exp (-Real.pi*Real.sqrt (max p (q+1):ℕ))≤ε:=by
  by_cases hε:ε<1
  · have hε0:=c_error_strict_pos P Q ε hε hQ herr
    obtain ⟨hM,hP⟩:=c_nonzero_polys P Q ε hε hQ herr
    have h1:=c_side_integral_lower P Q ε hε0 hε hQ herr
    have h2:=c_side_integral_upper P Q hM hP ε hε0
    have hdeg:=c_degrees P Q p q hp hq
    have hd:(((cMinus P Q).natDegree+(cPlus P Q).natDegree:ℕ):ℝ)≤2*(max p (q+1):ℕ):=by exact_mod_cast (show (cMinus P Q).natDegree+(cPlus P Q).natDegree≤2*max p (q+1) by omega)
    have hsq:Real.log (1/ε)^2≤Real.pi^2*(max p (q+1):ℕ):=by
      calc _≤_:=h1.trans h2
           _≤(2*(max p (q+1):ℕ))*(Real.pi^2/2):=mul_le_mul_of_nonneg_right hd (by positivity)
           _=_:=by ring
    have hw:0≤Real.sqrt (max p (q+1):ℕ):=Real.sqrt_nonneg _
    have he: (Real.pi*Real.sqrt (max p (q+1):ℕ))^2=Real.pi^2*(max p (q+1):ℕ):=by rw [mul_pow,Real.sq_sqrt (by positivity)]
    have hb:Real.log (1/ε)≤Real.pi*Real.sqrt (max p (q+1):ℕ):=by nlinarith [mul_nonneg Real.pi_pos.le hw]
    rw [Real.log_div one_ne_zero hε0.ne',Real.log_one,zero_sub] at hb
    conv_rhs=>rw [←Real.exp_log hε0]
    rw [Real.exp_le_exp]
    linarith
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (Real.sqrt_nonneg (max p (q+1):ℕ)))).trans (le_of_not_gt hε)

theorem c_lower_equal (P Q:ℝ[X])(N:ℕ)(hp:P.natDegree≤N)(hq:Q.natDegree≤N)
    (ε:ℝ)(hQ:∀ x∈Icc (-1:ℝ) 1,Q.eval x≠0)
    (herr:∀ x∈Icc (-1:ℝ) 1,|cR P Q x-abs x|≤ε):
    Real.exp (-Real.pi*Real.sqrt (N+1:ℕ))≤ε:=by
  simpa only [max_eq_right (Nat.le_succ N)] using c_lower_general P Q N N hp hq ε hQ herr

/-- Math Workspace anchor: h-080b8c72e2baf5dd
不用 Basel：独立级数积分比较单根界8与粗误差 exp(-4√(N+1))。 -/
theorem c_lower_coarse (P Q:ℝ[X])(N:ℕ)(hp:P.natDegree≤N)(hq:Q.natDegree≤N)
    (ε:ℝ)(hQ:∀ x∈Icc (-1:ℝ) 1,Q.eval x≠0)
    (herr:∀ x∈Icc (-1:ℝ) 1,|cR P Q x-abs x|≤ε):
    Real.exp (-4*Real.sqrt (N+1:ℕ))≤ε:=by
  by_cases hε:ε<1
  · have hε0:=c_error_strict_pos P Q ε hε hQ herr
    obtain ⟨hM,hP⟩:=c_nonzero_polys P Q ε hε hQ herr
    have h1:=c_side_integral_lower P Q ε hε0 hε hQ herr
    have h2:=c_side_integral_upper_of 8 (by norm_num) c_single_root_coarse P Q hM hP ε hε0
    have hdeg:=c_degrees P Q N N hp hq
    rw [max_eq_right (Nat.le_succ N)] at hdeg
    have hd:(((cMinus P Q).natDegree+(cPlus P Q).natDegree:ℕ):ℝ)≤2*((N+1:ℕ):ℝ):=by
      exact_mod_cast (show (cMinus P Q).natDegree+(cPlus P Q).natDegree≤2*(N+1) by omega)
    have hsq:Real.log (1/ε)^2≤16*((N+1:ℕ):ℝ):=by nlinarith [h1.trans h2]
    have hs:=Real.sq_sqrt (show 0≤((N+1:ℕ):ℝ) by positivity)
    have hb:Real.log (1/ε)≤4*Real.sqrt (N+1:ℕ):=by nlinarith [Real.sqrt_nonneg ((N+1:ℕ):ℝ)]
    rw [Real.log_div one_ne_zero hε0.ne',Real.log_one,zero_sub] at hb
    conv_rhs=>rw [←Real.exp_log hε0]
    rw [Real.exp_le_exp]
    linarith
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg (N+1:ℕ)))).trans (le_of_not_gt hε)

/-- Math Workspace anchor: h-da4d5fb5464ebb82
实际复根多重集因式分解，逐根绝对积分界，任意有理类误差与最佳误差 inf ≥ exp(-π√(N+1))。 -/
theorem c_best_lower (N:ℕ):Real.exp (-Real.pi*Real.sqrt (N+1:ℕ))≤gE N:=by
  apply g_E_lower
  intro r hr
  obtain ⟨P,Q,hP,hQ,hne,he⟩:=(g_class_no_zeros N r).mp hr
  apply c_lower_equal P Q N hP hQ _ hne
  intro x hx
  have h:|cR P Q x-abs x|=‖(gAbs-r) ⟨x,hx⟩‖:=by
    change _=‖abs x-r ⟨x,hx⟩‖
    rw [he,Real.norm_eq_abs,abs_sub_comm]
    rfl
  rw [h]
  exact (gAbs-r).norm_coe_le_norm ⟨x,hx⟩

theorem c_best_bounds (N:ℕ)(hN:5≤N):
    Real.exp (-Real.pi*Real.sqrt (N+1:ℕ))≤gE N ∧
    gE N≤gC*Real.exp (-gc*Real.sqrt (N-1:ℕ)):=by
  refine ⟨c_best_lower N,?_⟩
  have H:=g_best_root_error (N-1) (by omega)
  have h: N-1+1=N:=by omega
  rw [h] at H
  exact H.1.trans H.2

/-- Math Workspace anchor: h-4ab8e120ab62e287
实际 E_N 两侧根指数界、log(1/E_N) 两侧精确量级和排除固定几何上界。 -/
theorem c_log_best_bounds (N:ℕ)(hN:5≤N):
    gc*Real.sqrt (N-1:ℕ)-Real.log gC≤Real.log (1/gE N) ∧
    Real.log (1/gE N)≤Real.pi*Real.sqrt (N+1:ℕ):=by
  obtain ⟨hl,hu⟩:=c_best_bounds N hN
  have hE:0<gE N:=(Real.exp_pos _).trans_le hl
  have hC:0<gC:=zero_lt_one.trans_le g_C_ge_one
  have hlo:=Real.log_le_log (Real.exp_pos _) hl
  have hhi:=Real.log_le_log hE hu
  rw [Real.log_exp] at hlo
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp] at hhi
  rw [Real.log_div one_ne_zero hE.ne',Real.log_one,zero_sub]
  exact ⟨by linarith,by linarith⟩

theorem c_log_geometric_conflict (C η:ℝ)(hC:0<C)(N:ℕ)
    (h:gE N≤C*Real.exp (-η*(N:ℝ))):
    η*(N:ℝ)≤Real.log C+Real.pi*Real.sqrt (N+1:ℕ):=by
  have hh:=Real.log_le_log (Real.exp_pos _) ((c_best_lower N).trans h)
  rw [Real.log_exp,Real.log_mul hC.ne' (Real.exp_pos _).ne',Real.log_exp] at hh
  linarith

theorem c_root_bounds_compatible (C c:ℝ)(hC:1≤C)(hc:c≤Real.pi)(N:ℕ):
    Real.exp (-Real.pi*Real.sqrt (N+1:ℕ))≤C*Real.exp (-c*Real.sqrt N):=by
  have hs:Real.sqrt (N:ℝ)≤Real.sqrt (N+1:ℕ):=Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ N)
  have h: -Real.pi*Real.sqrt (N+1:ℕ)≤ -c*Real.sqrt N:=by
    nlinarith [mul_le_mul_of_nonneg_left hs Real.pi_pos.le,mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (N:ℝ))]
  exact (Real.exp_le_exp.mpr h).trans (le_mul_of_one_le_left (Real.exp_pos _).le hC)

/-- Math Workspace anchor: h-f824b1b7d4eba3e8
明确几何上界导致 ηN≤log C+π√(N+1) 并矛盾；较慢根指数不被排斥。 -/
theorem c_no_geometric_upper (C η:ℝ)(hC:0<C)(hη:0<η):
    ¬ (∀ᶠ N:ℕ in atTop,gE N≤C*Real.exp (-η*(N:ℝ))):=by
  intro H
  have hlim:=g_root_slower_exponential (η/2) (Real.pi*2) (by positivity) (by positivity)
  have hzero:Tendsto (fun N:ℕ=>C*(Real.exp (-(η/2)*(N:ℝ))/Real.exp (-(Real.pi*2)*Real.sqrt N))) atTop (𝓝 0):=by
    simpa using hlim.const_mul C
  have he:∀ᶠ N:ℕ in atTop,C*(Real.exp (-(η/2)*(N:ℝ))/Real.exp (-(Real.pi*2)*Real.sqrt N))<1:=hzero.eventually (gt_mem_nhds (by norm_num: (0:ℝ)<1))
  have hfalse:∀ᶠ N:ℕ in atTop,False:=by
    filter_upwards [H,he,eventually_ge_atTop (1:ℕ)] with N h hb hn
    have hs:Real.sqrt (N+1:ℕ)≤2*Real.sqrt N:=by
      have hN:1≤(N:ℝ):=by exact_mod_cast hn
      have hsq:((N+1:ℕ):ℝ)≤4*(N:ℝ):=by push_cast;linarith
      calc _≤Real.sqrt (4*(N:ℝ)):=Real.sqrt_le_sqrt hsq
           _=_:=by rw [Real.sqrt_mul (by norm_num),show Real.sqrt 4=2 by norm_num]
    have h1:Real.exp (-(Real.pi*2)*Real.sqrt N)≤gE N:= (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hs Real.pi_pos.le])).trans (c_best_lower N)
    have h2:Real.exp (-η*(N:ℝ))≤Real.exp (-(η/2)*(N:ℝ)):=Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hη.le (Nat.cast_nonneg N)])
    have h3:=h1.trans (h.trans (mul_le_mul_of_nonneg_left h2 hC.le))
    have hb':C*Real.exp (-(η/2)*(N:ℝ))<Real.exp (-(Real.pi*2)*Real.sqrt N):=by
      rw [←mul_div_assoc] at hb
      exact (div_lt_one (Real.exp_pos _)).mp hb
    exact (not_lt_of_ge h3) hb'
  obtain ⟨_,h⟩:=hfalse.exists
  exact h

end
end MathLibrary.ApproximationTheory.CornerLower
