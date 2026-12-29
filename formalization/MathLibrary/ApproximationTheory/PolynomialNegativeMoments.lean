import MathLibrary.ApproximationTheory.MeasurableNormingSets
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.Roots

namespace MathLibrary.ApproximationTheory.PolynomialNegativeMoments
open MeasureTheory Set Filter Metric Polynomial Polynomial.Chebyshev BernsteinEllipse MeasurableNormingSets
open scoped Topology ENNReal BigOperators Polynomial
noncomputable section

def nMu (a b:ℝ):Measure ℝ := (ENNReal.ofReal (b-a))⁻¹ • volume.restrict (Icc a b)

theorem n_mu_univ (a b:ℝ) (hab:a<b):nMu a b univ=1:=by
  unfold nMu
  rw [Measure.smul_apply,Measure.restrict_apply_univ,Real.volume_Icc,smul_eq_mul,
    ENNReal.inv_mul_cancel (by simpa using hab) ENNReal.ofReal_ne_top]

theorem n_mu_prob (a b:ℝ) (hab:a<b):IsProbabilityMeasure (nMu a b):=⟨n_mu_univ a b hab⟩

theorem n_mu_ae_interval (a b:ℝ):∀ᵐ x∂nMu a b,x∈Icc a b:=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

theorem n_mu_apply (a b:ℝ) (hab:a<b) (S:Set ℝ) (hS:MeasurableSet S):
    nMu a b S=ENNReal.ofReal (mLength (Icc a b∩S)/(b-a)):=by
  have hf:volume (Icc a b∩S)≠∞:=measure_ne_top_of_subset inter_subset_left isCompact_Icc.measure_ne_top
  unfold nMu
  rw [Measure.smul_apply,Measure.restrict_apply hS,inter_comm,smul_eq_mul,
    show volume (Icc a b∩S)=ENNReal.ofReal (mLength (Icc a b∩S)) by exact (ENNReal.ofReal_toReal hf).symm,
    ←ENNReal.ofReal_inv_of_pos (sub_pos.mpr hab),←ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr hab.le))]
  congr 1
  ring

def nNorm (a b:ℝ) (p:ℂ[X]):ℝ:=sSup (mValue p '' Icc a b)

theorem n_norm_attain (a b:ℝ) (hab:a≤b) (p:ℂ[X]):
    ∃ x∈Icc a b,mValue p x=nNorm a b p ∧ ∀ y∈Icc a b,mValue p y≤nNorm a b p:=by
  have hne:(Icc a b:Set ℝ).Nonempty:=⟨a,le_rfl,hab⟩
  obtain ⟨x,hx,hmax⟩:=isCompact_Icc.exists_isMaxOn hne (m_value_cont p).continuousOn
  have hs:nNorm a b p=mValue p x:=by
    apply csSup_eq_of_is_forall_le_of_forall_le_imp_ge
    · exact ⟨_,a,⟨le_rfl,hab⟩,rfl⟩
    · rintro _ ⟨y,hy,rfl⟩;exact hmax hy
    · intro y hy;exact hy _ ⟨x,hx,rfl⟩
  exact ⟨x,hx,hs.symm,fun y hy=>hs ▸ hmax hy⟩

theorem n_norm_bound (a b:ℝ) (hab:a≤b) (p:ℂ[X]) (x:ℝ) (hx:x∈Icc a b):
    mValue p x≤nNorm a b p:=(n_norm_attain a b hab p).choose_spec.2.2 x hx

theorem n_zero_finite (p:ℂ[X]) (hp:p≠0):{x:ℝ|mValue p x=0}.Finite:=by
  have hf:((fun x:ℝ=>(x:ℂ)) ⁻¹' {z:ℂ|IsRoot p z}).Finite:=
    (Polynomial.finite_setOf_isRoot hp).preimage Complex.ofReal_injective.injOn
  simpa only [Set.preimage_setOf_eq,Polynomial.IsRoot,mValue,norm_eq_zero] using hf

theorem n_value_pos_ae (a b:ℝ) (p:ℂ[X]) (hp:p≠0):
    ∀ᵐ x∂nMu a b,0<mValue p x:=by
  have hz:volume {x:ℝ|mValue p x=0}=0:=(n_zero_finite p hp).measure_zero _
  have h:∀ᵐ x∂(volume:Measure ℝ),0<mValue p x:=by
    rw [ae_iff]
    have he:{x:ℝ|¬0<mValue p x}={x:ℝ|mValue p x=0}:=by
      ext x
      simp only [mem_setOf_eq,not_lt]
      exact ⟨fun h=>le_antisymm h (norm_nonneg _),fun h=>h.le⟩
    rwa [he]
  exact Measure.ae_smul_measure (ae_restrict_of_ae h) _

theorem n_norm_pos (a b:ℝ) (hab:a<b) (p:ℂ[X]) (hp:p≠0):0<nNorm a b p:=by
  letI:=n_mu_prob a b hab
  obtain ⟨x,hx,hp⟩:=((n_mu_ae_interval a b).and (n_value_pos_ae a b p hp)).exists
  exact hp.trans_le (n_norm_bound a b hab.le p x hx)

def nX (a b:ℝ) (p:ℂ[X]) (x:ℝ):ℝ:=mValue p x/nNorm a b p

def nY (a b:ℝ) (p:ℂ[X]) (x:ℝ):ℝ:=-Real.log (nX a b p x)

theorem n_x_cont (a b:ℝ) (p:ℂ[X]):Continuous (nX a b p):=(m_value_cont p).div_const _

theorem n_y_measurable (a b:ℝ) (p:ℂ[X]):Measurable (nY a b p):=
  ((n_x_cont a b p).measurable.log).neg

theorem n_x_ae (a b:ℝ) (hab:a<b) (p:ℂ[X]) (hp:p≠0):
    ∀ᵐ x∂nMu a b,0<nX a b p x ∧ nX a b p x≤1:=by
  have hM:=n_norm_pos a b hab p hp
  filter_upwards [n_mu_ae_interval a b,n_value_pos_ae a b p hp] with x hx hpos
  exact ⟨div_pos hpos hM,(div_le_one hM).mpr (n_norm_bound a b hab.le p x hx)⟩

theorem n_y_ae_nonneg (a b:ℝ) (hab:a<b) (p:ℂ[X]) (hp:p≠0):
    0≤ᵐ[nMu a b] nY a b p:=
  (n_x_ae a b hab p hp).mono (fun _ hx=>neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2))

def nA : ℝ := 2*Real.exp 1

theorem n_A_gt_one : 1<nA:=by
  have h:1<Real.exp 1:=Real.one_lt_exp_iff.mpr (by norm_num)
  unfold nA;linarith

theorem n_A_nonneg : 0≤nA:=zero_le_one.trans n_A_gt_one.le

theorem n_small_length (a b:ℝ) (hab:a<b) (p:ℂ[X]) (hp:p≠0) (n:ℕ) (hn:0<n)
    (hd:p.natDegree≤n) (t:ℝ) (ht:0<t):
    mLength (mGood a b (t*nNorm a b p) p)/(b-a)≤nA*t^(1/(n:ℝ)):=by
  let M:=nNorm a b p
  let K:=mGood a b (t*M) p
  let m:=mLength K
  have hM:0<M:=n_norm_pos a b hab p hp
  have hK:IsCompact K:=m_good_compact a b (t*M) p
  have hm0:0≤m:=measureReal_nonneg
  have hL:0<b-a:=sub_pos.mpr hab
  by_cases hm:0<m
  · obtain ⟨x,hx,he,_⟩:=n_norm_attain a b hab.le p
    have h:=m_remez_compact a b K hK inter_subset_left hm n hn p hd (t*M) (fun y hy=>hy.2) x hx
    change mValue p x≤(nA*(b-a)/m)^n*(t*M) at h
    rw [he] at h
    have h1:1≤(nA*(b-a)/m)^n*t:=by
      apply (mul_le_mul_iff_left₀ hM).mp
      convert h using 1 <;> ring
    have h2:m^n≤(nA*(b-a))^n*t:=by
      rw [div_pow,div_mul_eq_mul_div] at h1
      simpa only [one_mul] using (le_div_iff₀ (pow_pos hm n)).mp h1
    have h3:=Real.rpow_le_rpow (pow_nonneg hm0 n) h2 (by positivity : 0≤1/(n:ℝ))
    rw [←Real.rpow_natCast_mul hm0,Real.mul_rpow (pow_nonneg (mul_nonneg n_A_nonneg hL.le) _) ht.le,
      ←Real.rpow_natCast_mul (show 0≤nA*(b-a) by unfold nA;positivity),
      show (n:ℝ)*(1/(n:ℝ))=1 by field_simp [show (n:ℝ)≠0 by exact_mod_cast hn.ne'],Real.rpow_one,Real.rpow_one] at h3
    change m/(b-a)≤_
    apply (div_le_iff₀ hL).mpr
    convert h3 using 1
    ring
  · have hz:m=0:=le_antisymm (le_of_not_gt hm) hm0
    change m/(b-a)≤_
    rw [hz,zero_div]
    exact mul_nonneg n_A_nonneg (Real.rpow_nonneg ht.le _)

theorem n_small_probability (a b:ℝ) (hab:a<b) (p:ℂ[X]) (hp:p≠0) (n:ℕ) (hn:0<n)
    (hd:p.natDegree≤n) (t:ℝ) (ht:0<t):
    nMu a b {x|nX a b p x≤t}≤min 1 (ENNReal.ofReal (nA*t^(1/(n:ℝ)))):=by
  have hM:=n_norm_pos a b hab p hp
  have hS:MeasurableSet {x|nX a b p x≤t}:=measurableSet_le (n_x_cont a b p).measurable measurable_const
  have he:Icc a b∩{x|nX a b p x≤t}=mGood a b (t*nNorm a b p) p:=by
    ext x
    simp only [mGood,mem_inter_iff,mem_setOf_eq,nX,div_le_iff₀ hM]
  apply le_min
  · exact (measure_mono (subset_univ _)).trans_eq (n_mu_univ a b hab)
  · rw [n_mu_apply a b hab _ hS,he]
    exact ENNReal.ofReal_le_ofReal (n_small_length a b hab p hp n hn hd t ht)

theorem n_tail (a b:ℝ) (hab:a<b) (p:ℂ[X]) (hp:p≠0) (n:ℕ) (hn:0<n)
    (hd:p.natDegree≤n) (u:ℝ):
    nMu a b {x|u<nY a b p x}≤min 1 (ENNReal.ofReal (nA*Real.exp (-u/n))) :=by
  have hsub:{x|u<nY a b p x}≤ᵐ[nMu a b]{x|nX a b p x≤Real.exp (-u)}:=by
    filter_upwards [n_x_ae a b hab p hp] with x hx h
    have hh:Real.log (nX a b p x)< -u:=by have hh':u< -Real.log (nX a b p x):=h;linarith
    exact ((Real.log_lt_iff_lt_exp hx.1).mp hh).le
  have hh:=(measure_mono_ae hsub).trans (n_small_probability a b hab p hp n hn hd _ (Real.exp_pos _))
  rw [show (Real.exp (-u))^(1/(n:ℝ))=Real.exp (-u/n) by
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp];congr 1;ring] at hh
  exact hh


section Moments

def nCut (n:ℕ):ℝ := (n:ℝ)*Real.log nA

theorem n_cut_pos (n:ℕ) (hn:0<n):0<nCut n:=mul_pos (by exact_mod_cast hn) (Real.log_pos n_A_gt_one)

theorem n_cut_tail (n:ℕ) (hn:0<n):nA*Real.exp (-(nCut n)/(n:ℝ))=1:=by
  have hA:0<nA:=zero_lt_one.trans n_A_gt_one
  rw [show -(nCut n)/(n:ℝ)= -Real.log nA by unfold nCut;field_simp [show (n:ℝ)≠0 by exact_mod_cast hn.ne'],
    Real.exp_neg,Real.exp_log hA,mul_inv_cancel₀ hA.ne']

theorem n_tail_weight_bound (a b:ℝ) (hab:a<b) (p:ℂ[X]) (hp:p≠0) (n:ℕ) (hn:0<n)
    (hd:p.natDegree≤n) (g:ℝ→ℝ) (hg:∀ u,0≤g u)
    (hi:IntervalIntegrable g volume 0 (nCut n))
    (hJ:IntegrableOn (fun u=>nA*Real.exp (-u/(n:ℝ))*g u) (Ioi (nCut n))):
    (∫⁻ u in Ioi 0,nMu a b {x|u<nY a b p x}*ENNReal.ofReal (g u))≤
      ENNReal.ofReal (∫ u in 0..nCut n,g u)+
        ENNReal.ofReal (∫ u in Ioi (nCut n),nA*Real.exp (-u/(n:ℝ))*g u):=by
  have hc:=n_cut_pos n hn
  have hset:Ioi (0:ℝ)=Ioc 0 (nCut n) ∪ Ioi (nCut n):=by ext x;simp only [mem_Ioi,mem_union,mem_Ioc];constructor <;> intro h <;> grind
  have hdis:Disjoint (Ioc 0 (nCut n)) (Ioi (nCut n)):=by
    rw [Set.disjoint_left];intro x hx hy;exact (not_lt_of_ge hx.2) hy
  rw [hset,lintegral_union measurableSet_Ioi hdis]
  apply add_le_add
  · calc
      _≤∫⁻ u in Ioc 0 (nCut n),ENNReal.ofReal (g u):=by
        apply setLIntegral_mono' measurableSet_Ioc
        intro u _
        simpa only [one_mul] using mul_le_mul_left ((n_tail a b hab p hp n hn hd u).trans (min_le_left _ _)) (ENNReal.ofReal (g u))
      _=_:=by
        rw [intervalIntegral.integral_of_le hc.le,ofReal_integral_eq_lintegral_ofReal hi.1 (Eventually.of_forall hg)]
  · calc
      _≤∫⁻ u in Ioi (nCut n),ENNReal.ofReal (nA*Real.exp (-u/(n:ℝ))*g u):=by
        apply setLIntegral_mono' measurableSet_Ioi
        intro u _
        rw [ENNReal.ofReal_mul (mul_nonneg n_A_nonneg (Real.exp_pos _).le)]
        exact mul_le_mul_left ((n_tail a b hab p hp n hn hd u).trans (min_le_right _ _)) (ENNReal.ofReal (g u))
      _=_:=(ofReal_integral_eq_lintegral_ofReal hJ (Eventually.of_forall (fun u=>mul_nonneg (mul_nonneg n_A_nonneg (Real.exp_pos _).le) (hg u)))).symm

theorem n_log_exp_integral (n:ℕ) (hn:0<n):
    IntegrableOn (fun u=>nA*Real.exp (-u/(n:ℝ))) (Ioi (nCut n)) ∧
    (∫ u in Ioi (nCut n),nA*Real.exp (-u/(n:ℝ)))=(n:ℝ):=by
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hneg:-(1/(n:ℝ))<0:=neg_neg_of_pos (by positivity)
  have hf:=integrableOn_exp_mul_Ioi hneg (nCut n)
  have he:(fun u:ℝ=>Real.exp (-u/(n:ℝ)))=(fun u=>Real.exp (-(1/(n:ℝ))*u)):=by
    funext u;congr 1;ring
  have he' : (fun u=>nA*Real.exp (-u/(n:ℝ))) = (fun u=>nA*Real.exp (-(1/(n:ℝ))*u)):=by
    funext u;rw [congrFun he u]
  constructor
  · rw [he']
    exact hf.const_mul nA
  · rw [integral_const_mul,he,integral_exp_mul_Ioi hneg,show -(1/(n:ℝ))*nCut n= -(nCut n)/(n:ℝ) by ring]
    calc
      _=(nA*Real.exp (-(nCut n)/(n:ℝ)))*(n:ℝ):=by field_simp
      _=_:=by rw [n_cut_tail n hn,one_mul]

theorem n_log_bound (a b:ℝ) (hab:a<b) (p:ℂ[X]) (hp:p≠0) (n:ℕ) (hn:0<n) (hd:p.natDegree≤n):
    Integrable (nY a b p) (nMu a b) ∧
      (∫ x,nY a b p x ∂nMu a b)≤(n:ℝ)*(1+Real.log nA):=by
  have hnn:=n_y_ae_nonneg a b hab p hp
  have hm:= (n_y_measurable a b p).aemeasurable (μ:=nMu a b)
  have hExp:=n_log_exp_integral n hn
  have hi:IntervalIntegrable (fun _:ℝ=>(1:ℝ)) volume 0 (nCut n):=intervalIntegrable_const
  have hb:=n_tail_weight_bound a b hab p hp n hn hd (fun _=>1) (fun _=>zero_le_one) hi (by simpa only [mul_one] using hExp.1)
  simp only [ENNReal.ofReal_one,mul_one,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one,hExp.2] at hb
  have hL: (∫⁻ x,ENNReal.ofReal (nY a b p x) ∂nMu a b)≤ENNReal.ofReal ((n:ℝ)*(1+Real.log nA)):=by
    rw [lintegral_eq_lintegral_meas_lt _ hnn hm]
    refine hb.trans_eq ?_
    rw [←ENNReal.ofReal_add (n_cut_pos n hn).le (by positivity)]
    congr 1
    unfold nCut;ring
  have hfi:Integrable (nY a b p) (nMu a b):=⟨(n_y_measurable a b p).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnn).mpr (lt_of_le_of_lt hL ENNReal.ofReal_lt_top)⟩
  refine ⟨hfi,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hfi hnn] at hL
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (by linarith [Real.log_pos n_A_gt_one]))).mp hL

theorem n_exp_primitive (q u:ℝ):
    (∫ t in 0..u,q*Real.exp (q*t))=Real.exp (q*u)-1:=by
  calc
    _=Real.exp (q*u)-Real.exp (q*0):=by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t:ℝ=>Real.exp (q*t))
      · intro t _
        convert (Real.hasDerivAt_exp (q*t)).comp t ((hasDerivAt_id t).const_mul q) using 1
        simp [mul_comm]
      · exact (by fun_prop : Continuous (fun t:ℝ=>q*Real.exp (q*t))).intervalIntegrable _ _
    _=_:=by simp

theorem n_exp_tail_integral (n:ℕ) (hn:0<n) (q:ℝ) (_hq:0<q) (hq':q<1/(n:ℝ)):
    IntegrableOn (fun u=>nA*Real.exp (-u/(n:ℝ))*(q*Real.exp (q*u))) (Ioi (nCut n)) ∧
    (∫ u in Ioi (nCut n),nA*Real.exp (-u/(n:ℝ))*(q*Real.exp (q*u)))=
      q*Real.exp (q*nCut n)/(1/(n:ℝ)-q):=by
  let c:ℝ:=q-1/(n:ℝ)
  have hc:c<0:=by unfold c;linarith
  have hEq:(fun u=>nA*Real.exp (-u/(n:ℝ))*(q*Real.exp (q*u)))=
      fun u=> (nA*q)*Real.exp (c*u):=by
    funext u
    rw [show nA*Real.exp (-u/(n:ℝ))*(q*Real.exp (q*u))=(nA*q)*(Real.exp (-u/(n:ℝ))*Real.exp (q*u)) by ring,
      ←Real.exp_add]
    congr 2
    unfold c;ring
  rw [hEq]
  constructor
  · exact (integrableOn_exp_mul_Ioi hc _).const_mul _
  · rw [integral_const_mul,integral_exp_mul_Ioi hc]
    have hE:Real.exp (c*nCut n)=Real.exp (q*nCut n)*Real.exp (-(nCut n)/(n:ℝ)):=by
      rw [←Real.exp_add];congr 1;unfold c;ring
    rw [hE]
    calc
      _=q*Real.exp (q*nCut n)*(nA*Real.exp (-(nCut n)/(n:ℝ)))/(1/(n:ℝ)-q):=by unfold c;rw [show 1/(n:ℝ)-q=-(q-1/(n:ℝ)) by ring,div_neg];ring
      _=_:=by rw [n_cut_tail n hn,mul_one]

/-- Math Workspace anchor: h-f999a9205bb946b4
任意非零复多项式次数≤n 且n>0，在任意正长度实区间的真实归一化 Lebesgue 概率中，X=|p|/M；P(X≤t)≤min(1,2e t^{1/n})，X>0 ae，0<q<1/n 时实际负阶矩可积且 E X^{-q}≤(2e)^{nq}/(1−nq)。实际根重数 m 对每侧局部可积门槛 mq<1；区间无根则任意负阶可积。 -/
theorem n_moment_bound (a b:ℝ) (hab:a<b) (p:ℂ[X]) (hp:p≠0) (n:ℕ) (hn:0<n)
    (hd:p.natDegree≤n) (q:ℝ) (hq:0<q) (hq':q<1/(n:ℝ)):
    Integrable (fun x=> (nX a b p x)^(-q)) (nMu a b) ∧
      (∫ x,(nX a b p x)^(-q) ∂nMu a b)≤nA^((n:ℝ)*q)/(1-(n:ℝ)*q):=by
  let μ:=nMu a b
  let Y:=nY a b p
  letI:IsProbabilityMeasure μ:=n_mu_prob a b hab
  have hnn:0≤ᵐ[μ] Y:=n_y_ae_nonneg a b hab p hp
  have hm:Measurable Y:=n_y_measurable a b p
  let g(u:ℝ):ℝ:=q*Real.exp (q*u)
  have hg:∀ u,0≤g u:=fun _=>mul_nonneg hq.le (Real.exp_pos _).le
  have hgcont:Continuous g:=by unfold g;fun_prop
  have htail:=n_exp_tail_integral n hn q hq hq'
  have hI:=n_tail_weight_bound a b hab p hp n hn hd g hg (hgcont.intervalIntegrable _ _) htail.1
  have hEq:=lintegral_comp_eq_lintegral_meas_lt_mul μ hnn hm.aemeasurable
    (fun t _=>hgcont.intervalIntegrable _ _) (Eventually.of_forall hg)
  simp_rw [show ∀ u:ℝ,(∫ t in 0..u,g t)=Real.exp (q*u)-1 from n_exp_primitive q] at hEq
  have hbound: (∫⁻ x,ENNReal.ofReal (Real.exp (q*Y x)-1) ∂μ)≤
      ENNReal.ofReal (Real.exp (q*nCut n)-1)+
        ENNReal.ofReal (q*Real.exp (q*nCut n)/(1/(n:ℝ)-q)):=by
    rw [hEq]
    have hI' : (∫ u in Ioi (nCut n),nA*Real.exp (-u/(n:ℝ))*g u)=_ :=htail.2
    simpa only [show ∀ u:ℝ,(∫ t in 0..u,g t)=Real.exp (q*u)-1 from n_exp_primitive q,hI'] using hI
  have hExpAE:∀ᵐ x∂μ,1≤Real.exp (q*Y x):=
    hnn.mono (fun x hx=>Real.one_le_exp_iff.mpr (mul_nonneg hq.le hx))
  have hE: (∫⁻ x,ENNReal.ofReal (Real.exp (q*Y x)) ∂μ)=
      1+∫⁻ x,ENNReal.ofReal (Real.exp (q*Y x)-1) ∂μ:=by
    calc
      _=∫⁻ x,(1:ℝ≥0∞)+ENNReal.ofReal (Real.exp (q*Y x)-1) ∂μ:=by
        apply lintegral_congr_ae
        filter_upwards [hExpAE] with x hx
        rw [←ENNReal.ofReal_one,←ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hx)]
        congr 1;ring
      _=_:=by rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,one_mul]
  have hcut:1≤Real.exp (q*nCut n):=Real.one_le_exp_iff.mpr (mul_nonneg hq.le (n_cut_pos n hn).le)
  have hden:0<1/(n:ℝ)-q:=sub_pos.mpr hq'
  have hExpBound: (∫⁻ x,ENNReal.ofReal (Real.exp (q*Y x)) ∂μ)≤
      ENNReal.ofReal (nA^((n:ℝ)*q)/(1-(n:ℝ)*q)):=by
    rw [hE]
    refine add_le_add_right hbound 1 |>.trans_eq ?_
    rw [←ENNReal.ofReal_add (sub_nonneg.mpr hcut) (by positivity),
      ←ENNReal.ofReal_one,←ENNReal.ofReal_add zero_le_one (add_nonneg (sub_nonneg.mpr hcut) (div_nonneg (mul_nonneg hq.le (Real.exp_pos _).le) hden.le))]
    congr 1
    have hpow:Real.exp (q*nCut n)=nA^((n:ℝ)*q):=by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans n_A_gt_one)];unfold nCut;congr 1;ring
    rw [←hpow]
    have hN:0<(n:ℝ):=by exact_mod_cast hn
    have hh:0<1-q*(n:ℝ):=sub_pos.mpr ((lt_div_iff₀ hN).mp hq')
    field_simp [hN.ne',hh.ne']
    ring
  have hX:∀ᵐ x∂μ,Real.exp (q*Y x)=(nX a b p x)^(-q):=by
    filter_upwards [n_x_ae a b hab p hp] with x hx
    rw [Real.rpow_def_of_pos hx.1]
    unfold Y nY
    congr 1;ring
  have hInt:Integrable (fun x=>Real.exp (q*Y x)) μ :=
    ⟨(Real.continuous_exp.measurable.comp (measurable_const.mul hm)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _=>(Real.exp_pos _).le))).mpr (lt_of_le_of_lt hExpBound ENNReal.ofReal_lt_top)⟩
  have hb: (∫ x,Real.exp (q*Y x) ∂μ)≤nA^((n:ℝ)*q)/(1-(n:ℝ)*q):=by
    rw [←ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall (fun _=>(Real.exp_pos _).le))] at hExpBound
    apply (ENNReal.ofReal_le_ofReal_iff (by
      have hN:0<(n:ℝ):=by exact_mod_cast hn
      exact div_nonneg (Real.rpow_nonneg (zero_lt_one.trans n_A_gt_one).le _) (by
        have := (lt_div_iff₀ hN).mp hq';nlinarith))).mp hExpBound
  exact ⟨hInt.congr hX,by rw [←integral_congr_ae hX];exact hb⟩

end Moments

section LocalThreshold

theorem n_rpow_measurable (f:ℝ→ℝ) (hf:Measurable f) (s:ℝ):
    Measurable (fun x=>f x^s):=by fun_prop

theorem n_compare_integrable (S:Set ℝ) (hS:MeasurableSet S) (f g:ℝ→ℝ)
    (hf:Measurable f) (hg:Measurable g) (c C:ℝ) (hc:0<c) (_hC:0≤C)
    (h:∀ x∈S,0≤g x ∧ c*g x≤f x ∧ f x≤C*g x):
    IntegrableOn f S ↔ IntegrableOn g S:=by
  constructor
  · intro hI
    apply (hI.const_mul c⁻¹).mono' hg.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hS] with x hx
    have hh:=h x hx
    rw [Real.norm_eq_abs,abs_of_nonneg hh.1]
    exact (le_div_iff₀ hc).mpr (by simpa [mul_comm] using hh.2.1) |>.trans_eq (by rw [div_eq_mul_inv,mul_comm])
  · intro hI
    apply (hI.const_mul C).mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hS] with x hx
    have hh:=h x hx
    have hf0:0≤f x:=(mul_nonneg hc.le hh.1).trans hh.2.1
    simpa [Real.norm_eq_abs,abs_of_nonneg hf0] using hh.2.2

theorem n_root_factor (p:ℂ[X]) (hp:p≠0) (a:ℝ):
    ∃ h:ℂ[X],p=(X-C (a:ℂ))^(p.rootMultiplicity (a:ℂ))*h ∧ h.eval (a:ℂ)≠0:=by
  obtain ⟨h,he,hn⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp (a:ℂ)
  exact ⟨h,he,fun hz=>hn (dvd_iff_isRoot.mpr hz)⟩

theorem n_factor_value (a:ℝ) (p h:ℂ[X]) (m:ℕ) (he:p=(X-C (a:ℂ))^m*h) (x:ℝ):
    mValue p x=|x-a|^m*mValue h x:=by
  rw [he,mValue,eval_mul,eval_pow,eval_sub,eval_X,eval_C,norm_mul,norm_pow,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rfl

theorem n_local_threshold (p:ℂ[X]) (hp:p≠0) (a:ℝ) (s:ℝ) (hs:|s| = 1)
    (q:ℝ) (hq:0<q):
    ∃ δ>0,∀ t:ℝ,0<t→t≤δ→
      (IntegrableOn (fun u:ℝ=>mValue p (a+s*u)^(-q)) (Ioo 0 t) ↔ (p.rootMultiplicity (a:ℂ):ℝ)*q<1):=by
  obtain ⟨h,hph,hh⟩:=n_root_factor p hp a
  let m:=p.rootMultiplicity (a:ℂ)
  let B:=mValue h a
  have hB:0<B:=norm_pos_iff.mpr hh
  have hc:ContinuousAt (fun u:ℝ=>mValue h (a+s*u)) 0:=((m_value_cont h).comp (by fun_prop : Continuous (fun u:ℝ=>a+s*u))).continuousAt
  obtain ⟨δ,hδ,hδ'⟩:=Metric.continuousAt_iff.mp hc (B/2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro t ht htδ
  have hcompare : IntegrableOn (fun u:ℝ=>mValue p (a+s*u)^(-q)) (Ioo 0 t) ↔
      IntegrableOn (fun u:ℝ=>u^(-(m:ℝ)*q)) (Ioo 0 t):=by
    apply n_compare_integrable (Ioo 0 t) measurableSet_Ioo _ _
      (n_rpow_measurable _ ((m_value_cont p).comp (by fun_prop : Continuous (fun u:ℝ=>a+s*u))).measurable _) (n_rpow_measurable _ measurable_id _)
      ((3*B/2)^(-q)) ((B/2)^(-q)) (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_nonneg (by positivity) _)
    intro u hu
    have hdist:dist u (0:ℝ)<δ:=by rw [Real.dist_eq,sub_zero,abs_of_pos hu.1];exact hu.2.trans_le htδ
    have hclose:=hδ' hdist
    simp only [mul_zero,add_zero,Real.dist_eq] at hclose
    have hclose':|mValue h (a+s*u)-B| < B/2:=hclose
    have hbounds:=abs_lt.mp hclose'
    have hL:0<B/2:=by positivity
    have hL':B/2≤mValue h (a+s*u):=by linarith [hbounds.1]
    have hU:mValue h (a+s*u)≤3*B/2:=by linarith [hbounds.2]
    have hpos:=hL.trans_le hL'
    have hfactor:mValue p (a+s*u)=u^m*mValue h (a+s*u):=by
      rw [n_factor_value a p h m hph,show a+s*u-a=s*u by ring,abs_mul,hs,abs_of_pos hu.1,one_mul]
    simp only [Function.comp_apply,id_eq]
    rw [hfactor,Real.mul_rpow (pow_nonneg hu.1.le _) hpos.le,←Real.rpow_natCast_mul hu.1.le]
    rw [show (m:ℝ)*(-q)=-(m:ℝ)*q by ring]
    have hlow:=Real.rpow_le_rpow_of_nonpos hpos hU (neg_nonpos.mpr hq.le)
    have hupp:=Real.rpow_le_rpow_of_nonpos hL hL' (neg_nonpos.mpr hq.le)
    exact ⟨Real.rpow_nonneg hu.1.le _,by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hlow (Real.rpow_nonneg hu.1.le _),
      by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hupp (Real.rpow_nonneg hu.1.le _)⟩
  rw [hcompare,intervalIntegral.integrableOn_Ioo_rpow_iff ht]
  change -1 < -(m:ℝ)*q ↔ (m:ℝ)*q<1
  constructor <;> intro h <;> linarith

theorem n_abs_power_ii (s c:ℝ) (hs:-1<s):
    IntervalIntegrable (fun x:ℝ=>|x|^s) volume 0 c:=by
  by_cases hc:0≤c
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hc]
    have hh:= (intervalIntegral.intervalIntegrable_rpow' hs (a:=0) (b:=c))
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hc] at hh
    exact hh.congr_fun (fun x hx=>by rw [abs_of_pos hx.1]) measurableSet_Ioo
  · rw [IntervalIntegrable.iff_comp_neg,neg_zero]
    have hh:= (intervalIntegral.intervalIntegrable_rpow' hs (a:=0) (b:=-c))
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : 0≤-c)] at hh ⊢
    exact hh.congr_fun (fun x hx=>by rw [abs_neg,abs_of_pos hx.1]) measurableSet_Ioo

theorem n_abs_shift_integrable (s c a b:ℝ) (hs:-1<s) (hab:a≤b):
    IntegrableOn (fun x:ℝ=>|x-c|^s) (Icc a b):=by
  have hI:IntervalIntegrable (fun x:ℝ=>|x|^s) volume (a-c) (b-c):=
    (n_abs_power_ii s (a-c) hs).symm.trans (n_abs_power_ii s (b-c) hs)
  have hh:=hI.comp_sub_right c
  simp only [sub_add_cancel] at hh
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab (by finiteness)).mp hh

theorem n_no_roots_integrable (a b:ℝ) (p:ℂ[X]) (q:ℝ)
    (h:∀ x∈Icc a b,p.eval (x:ℂ)≠0):
    IntegrableOn (fun x=>mValue p x^(-q)) (Icc a b):=by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  exact (m_value_cont p).continuousOn.rpow_const (fun x hx=>Or.inl (norm_ne_zero_iff.mpr (h x hx)))

end LocalThreshold

section PartialData

def nPowerMass (E:Set ℝ) (p:ℂ[X]) (r:ℝ):ℝ:=
  ∫ x in E,mValue p x^r

def nLp (E:Set ℝ) (p:ℂ[X]) (r:ℝ):ℝ:=(nPowerMass E p r)^(1/r)

theorem n_power_integrable (a b:ℝ) (E:Set ℝ) (hsub:E⊆Icc a b) (p:ℂ[X]) (r:ℝ) (hr:0<r):
    IntegrableOn (fun x=>mValue p x^r) E:=by
  have hc:Continuous (fun x=>mValue p x^r):=
    (m_value_cont p).rpow_const (fun _=>Or.inr hr.le)
  exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set hsub

theorem n_good_mass (a b:ℝ) (E:Set ℝ) (hE:MeasurableSet E) (hsub:E⊆Icc a b)
    (hm:0<mLength E) (p:ℂ[X]) (r:ℝ) (hr:0<r) (τ:ℝ) (hτ:0<τ) (_hτ':τ<1):
    ∃ G:Set ℝ,MeasurableSet G ∧ G⊆E ∧ (1-τ)*mLength E≤mLength G ∧
      (∀ᵐ x ∂volume.restrict G,mValue p x≤(τ*mLength E)^(-1/r)*nLp E p r):=by
  let m:=mLength E
  let J:=nPowerMass E p r
  have hm0:0<m:=hm
  have htm:0<τ*m:=mul_pos hτ hm0
  have hI:=n_power_integrable a b E hsub p r hr
  have hn:∀ x:ℝ,0≤mValue p x^r:=fun _=>Real.rpow_nonneg (norm_nonneg _) _
  have hJ:0≤J:=integral_nonneg hn
  have hEfin:volume E≠∞:=measure_ne_top_of_subset hsub isCompact_Icc.measure_ne_top
  by_cases hZ:J=0
  · have hzero:∀ᵐ x∂volume.restrict E,mValue p x^r=0:=
      (integral_eq_zero_iff_of_nonneg hn hI).mp hZ
    refine ⟨E,hE,subset_rfl,?_,?_⟩
    · change (1-τ)*m≤m; nlinarith [mul_nonneg hτ.le hm0.le]
    · filter_upwards [hzero] with x hx
      have hz:mValue p x=0:=by
        by_contra! hh
        have hp:0<mValue p x:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hh)
        exact (Real.rpow_pos_of_pos hp r).ne' hx
      rw [hz]
      exact mul_nonneg (Real.rpow_nonneg htm.le _) (Real.rpow_nonneg hJ _)
  · have hJpos:0<J:=lt_of_le_of_ne hJ (Ne.symm hZ)
    let T:=J/(τ*m)
    have hT:0<T:=div_pos hJpos htm
    let G:=E∩{x:ℝ|mValue p x^r≤T}
    have hmeas:MeasurableSet {x:ℝ|mValue p x^r≤T}:=
      measurableSet_le (n_rpow_measurable _ (m_value_cont p).measurable r) measurable_const
    have hG:MeasurableSet G:=hE.inter hmeas
    have hGE:G⊆E:=inter_subset_left
    have hGF:volume G≠∞:=measure_ne_top_of_subset hGE hEfin
    have hbad:E\G⊆{x:ℝ|T≤mValue p x^r}∩E:=by
      intro x hx
      have hlt:¬mValue p x^r≤T:=fun h=>hx.2 ⟨hx.1,h⟩
      exact ⟨(show T≤mValue p x^r from (lt_of_not_ge hlt).le),hx.1⟩
    have hBF:volume ({x:ℝ|T≤mValue p x^r}∩E)≠∞:=measure_ne_top_of_subset inter_subset_right hEfin
    have hmark:=mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hn) hI T
    rw [measureReal_restrict_apply (measurableSet_le measurable_const (n_rpow_measurable _ (m_value_cont p).measurable r))] at hmark
    have hbadbound:mLength (E\G)≤τ*m:=by
      have h:= (mul_le_mul_of_nonneg_left (measureReal_mono hbad hBF) hT.le).trans hmark
      change T*mLength (E\G)≤J at h
      have hh : mLength (E\G)≤J/T:=(le_div_iff₀ hT).mpr (by rwa [mul_comm])
      have hEq:J/T=τ*m:=by unfold T;field_simp
      rwa [hEq] at hh
    have hdiff: mLength (E\G)=m-mLength G:=measureReal_diff hGE hG hEfin
    rw [hdiff] at hbadbound
    refine ⟨G,hG,hGE,by nlinarith,?_⟩
    filter_upwards [ae_restrict_mem hG] with x hx
    have hpow:=Real.rpow_le_rpow (hn x) hx.2 (by positivity : 0≤1/r)
    rw [←Real.rpow_mul (show 0≤mValue p x from norm_nonneg _),show r*(1/r)=1 by field_simp,Real.rpow_one] at hpow
    have hThreshold:T^(1/r)=(τ*m)^(-1/r)*nLp E p r:=by
      unfold T nLp
      rw [Real.div_rpow hJ htm.le,show -1/r= -(1/r) by ring,Real.rpow_neg htm.le,div_eq_mul_inv,mul_comm]
    exact hpow.trans_eq hThreshold

theorem n_good_mass_pointwise (a b:ℝ) (E:Set ℝ) (hE:MeasurableSet E) (hsub:E⊆Icc a b)
    (hm:0<mLength E) (p:ℂ[X]) (r:ℝ) (hr:0<r) (τ:ℝ) (hτ:0<τ) (hτ':τ<1):
    ∃ G:Set ℝ,MeasurableSet G ∧ G⊆E ∧ (1-τ)*mLength E≤mLength G ∧
      ∀ x∈G,mValue p x≤(τ*mLength E)^(-1/r)*nLp E p r:=by
  obtain ⟨H,hH,hHE,hLength,hB⟩:=n_good_mass a b E hE hsub hm p r hr τ hτ hτ'
  let M:ℝ:=(τ*mLength E)^(-1/r)*nLp E p r
  let G:=H∩{x|mValue p x≤M}
  have hG:MeasurableSet G:=hH.inter (measurableSet_le (m_value_cont p).measurable measurable_const)
  have hsubG:G⊆H:=inter_subset_left
  have hfin:volume H≠∞:=measure_ne_top_of_subset (hHE.trans hsub) isCompact_Icc.measure_ne_top
  have hfinG:volume G≠∞:=measure_ne_top_of_subset hsubG hfin
  have hAE:∀ᵐ x∂(volume:Measure ℝ),x∈H→x∈G:=((ae_restrict_iff' hH).mp hB).mono (fun x hx hy=>⟨hy,hx hy⟩)
  have hlen:mLength H≤mLength G:=ENNReal.toReal_mono hfinG (measure_mono_ae hAE)
  exact ⟨G,hG,hsubG.trans hHE,hLength.trans hlen,fun x hx=>hx.2⟩

/-- Math Workspace anchor: h-8d8e4ad436eda5af
任意有界区间 I、可测 E 正长度 m、r>0、0<τ<1，存在真正可测好集合 G⊆E 长度≥(1−τ)m，每点 |p(x)|≤(τm)^{-1/r}||p||_{L^r(E)}；次数≤n 的全区间一致误差满足原系数 (2eL/((1−τ)m))^n 乘上述阈值。 -/
theorem n_partial_data (a b:ℝ) (E:Set ℝ) (hE:MeasurableSet E) (hsub:E⊆Icc a b)
    (hm:0<mLength E) (p:ℂ[X]) (n:ℕ) (hn:0<n) (hd:p.natDegree≤n)
    (r:ℝ) (hr:0<r) (τ:ℝ) (hτ:0<τ) (hτ':τ<1):
    ∀ x∈Icc a b,mValue p x≤(nA*(b-a)/((1-τ)*mLength E))^n*
      ((τ*mLength E)^(-1/r)*nLp E p r):=by
  obtain ⟨G,hG,hGE,hlen,hM⟩:=n_good_mass a b E hE hsub hm p r hr τ hτ hτ'
  have hpositive:0<(1-τ)*mLength E:=mul_pos (sub_pos.mpr hτ') hm
  have hmG:=hpositive.trans_le hlen
  intro x hx
  have hh:=m_remez_ae a b G hG (hGE.trans hsub) hmG n hn p hd _ hM x hx
  have hL:0≤b-a:=sub_nonneg.mpr (hx.1.trans hx.2)
  have hLp:0≤nLp E p r:=Real.rpow_nonneg (integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _) _
  have hh':(nA*(b-a)/mLength G)^n≤(nA*(b-a)/((1-τ)*mLength E))^n:=
    pow_le_pow_left₀ (div_nonneg (mul_nonneg n_A_nonneg hL) hmG.le)
      (div_le_div_of_nonneg_left (mul_nonneg n_A_nonneg hL) hpositive hlen) n
  exact hh.trans (mul_le_mul_of_nonneg_right hh' (mul_nonneg (Real.rpow_nonneg (mul_pos hτ hm).le _) hLp))

def nTauFactor (n:ℕ) (r τ:ℝ):ℝ:=(1-τ)^(-(n:ℝ))*τ^(-1/r)

def nTauBest (n:ℕ) (r:ℝ):ℝ:=1/(1+(n:ℝ)*r)

/-- Math Workspace anchor: h-d0023e4f02aef32e
n>0、r>0、0<τ<1，实际 τ 因子 (1−τ)^{-n} τ^{-1/r} 的唯一全局最小点是 1/(1+nr)，固定 r 随 n 严格下降。 -/
theorem n_tau_best (n:ℕ) (hn:0<n) (r:ℝ) (hr:0<r):
    0<nTauBest n r ∧ nTauBest n r<1 ∧
      ∀ τ:ℝ,0<τ→τ<1→ nTauFactor n r (nTauBest n r)≤nTauFactor n r τ ∧
        (nTauFactor n r (nTauBest n r)=nTauFactor n r τ↔τ=nTauBest n r):=by
  let s:=nTauBest n r
  have hN:0<(n:ℝ):=by exact_mod_cast hn
  have hs:0<s:=by unfold s nTauBest;positivity
  have hs1:s<1:=by unfold s nTauBest; apply (div_lt_iff₀ (by positivity)).mpr; nlinarith [mul_pos hN hr]
  refine ⟨hs,hs1,?_⟩
  intro τ hτ hτ'
  let A:ℝ:=(1-τ)/(1-s)
  let B:ℝ:=τ/s
  have hA:0<A:=div_pos (sub_pos.mpr hτ') (sub_pos.mpr hs1)
  have hB:0<B:=div_pos hτ hs
  have hc:(n:ℝ)*(A-1)+(1/r)*(B-1)=0:=by
    unfold A B s nTauBest
    field_simp
    ring
  have hLA:=Real.log_le_sub_one_of_pos hA
  have hLB:=Real.log_le_sub_one_of_pos hB
  have hlog:(n:ℝ)*Real.log A+(1/r)*Real.log B≤0:=by
    nlinarith [mul_le_mul_of_nonneg_left hLA hN.le,mul_le_mul_of_nonneg_left hLB (by positivity : 0≤1/r)]
  have hlogeq:Real.log (nTauFactor n r s)-Real.log (nTauFactor n r τ)=
      (n:ℝ)*Real.log A+(1/r)*Real.log B:=by
    unfold nTauFactor A B
    rw [Real.log_mul (Real.rpow_pos_of_pos (sub_pos.mpr hs1) _).ne' (Real.rpow_pos_of_pos hs _).ne',
      Real.log_mul (Real.rpow_pos_of_pos (sub_pos.mpr hτ') _).ne' (Real.rpow_pos_of_pos hτ _).ne',
      Real.log_rpow (sub_pos.mpr hs1),Real.log_rpow hs,
      Real.log_rpow (sub_pos.mpr hτ'),Real.log_rpow hτ,
      Real.log_div (sub_pos.mpr hτ').ne' (sub_pos.mpr hs1).ne',Real.log_div hτ.ne' hs.ne']
    ring
  have hFs:0<nTauFactor n r s:=mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs1) _) (Real.rpow_pos_of_pos hs _)
  have hFt:0<nTauFactor n r τ:=mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hτ') _) (Real.rpow_pos_of_pos hτ _)
  refine ⟨(Real.log_le_log_iff hFs hFt).mp (by linarith [hlogeq,hlog]),?_⟩
  constructor
  · intro h
    by_contra! hne
    have hBne:B≠1:=by unfold B;intro h;apply hne;exact (div_eq_iff hs.ne').mp h |>.trans (one_mul s)
    have hstrict:=Real.log_lt_sub_one_of_pos hB hBne
    have hh:(n:ℝ)*Real.log A+(1/r)*Real.log B<0:=by
      nlinarith [mul_le_mul_of_nonneg_left hLA hN.le,mul_lt_mul_of_pos_left hstrict (by positivity : 0<1/r)]
    rw [h,sub_self] at hlogeq
    linarith
  · intro h;subst τ;rfl

theorem n_tau_decreases (n m:ℕ) (hnm:n<m) (r:ℝ) (hr:0<r):
    nTauBest m r<nTauBest n r:=by
  unfold nTauBest
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith [mul_lt_mul_of_pos_right (show (n:ℝ)<m by exact_mod_cast hnm) hr]

end PartialData

section Examples
theorem n_mu_integral (a b:ℝ) (hab:a<b) (f:ℝ→ℝ):
    (∫ x,f x ∂nMu a b)=(b-a)⁻¹*(∫ x in Icc a b,f x):=by
  unfold nMu
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]

/-- Math Workspace anchor: h-0741af02698ff153
Y=−log X，P(Y>u)≤min(1,2e exp(−u/n))，真实归一化区间对数损失可积，平均值≤n(1+log(2e))。 -/
theorem n_log_loss_average (a b:ℝ) (hab:a<b) (p:ℂ[X]) (hp:p≠0) (n:ℕ) (hn:0<n)
    (hd:p.natDegree≤n):
    (∫ x,nY a b p x ∂nMu a b)=(b-a)⁻¹*(∫ x in Icc a b,Real.log (nNorm a b p/mValue p x)) ∧
      (b-a)⁻¹*(∫ x in Icc a b,Real.log (nNorm a b p/mValue p x))≤(n:ℝ)*(1+Real.log nA):=by
  have hM:=n_norm_pos a b hab p hp
  have he:nY a b p=ᵐ[nMu a b](fun x=>Real.log (nNorm a b p/mValue p x)):=by
    filter_upwards [n_value_pos_ae a b p hp] with x hx
    rw [nY,nX,Real.log_div hx.ne' hM.ne',Real.log_div hM.ne' hx.ne']
    ring
  have hEq:(∫ x,nY a b p x ∂nMu a b)=_ :=
    (integral_congr_ae he).trans (n_mu_integral a b hab _)
  exact ⟨hEq,hEq ▸ (n_log_bound a b hab p hp n hn hd).2⟩

theorem n_monomial_value (n:ℕ) (x:ℝ):mValue ((X:ℂ[X])^n) x=|x|^n:=by
  rw [mValue,eval_pow,eval_X,norm_pow,Complex.norm_real,Real.norm_eq_abs]

theorem n_monomial_norm (n:ℕ):nNorm (-1) 1 ((X:ℂ[X])^n)=1:=by
  obtain ⟨x,hx,he,hb⟩:=n_norm_attain (-1) 1 (by norm_num) ((X:ℂ[X])^n)
  apply le_antisymm
  · rw [←he,n_monomial_value]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx)
  · have hh:=hb 1 (by norm_num)
    simpa only [n_monomial_value,abs_one,one_pow] using hh

theorem n_monomial_X (n:ℕ) (x:ℝ):nX (-1) 1 ((X:ℂ[X])^n) x=|x|^n:=by
  rw [nX,n_monomial_norm,div_one,n_monomial_value]

theorem n_abs_power_moment (s:ℝ) (hs:-1<s):
    (∫ x in Icc (-1:ℝ) 1,|x|^s)=2/(s+1):=by
  have h₁:=n_abs_power_ii s (-1) hs
  have h₂:=n_abs_power_ii s 1 hs
  have hI:(∫ x in (0:ℝ)..1,|x|^s)=1/(s+1):=by
    calc
      _=∫ x in (0:ℝ)..1,x^s:=by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hx
        change |x|^s=x^s
        rw [abs_of_nonneg hx.1]
      _=_:=by rw [integral_rpow (Or.inl hs),Real.one_rpow,Real.zero_rpow (by linarith : s+1≠0),sub_zero]
  have hL:(∫ x in (-1:ℝ)..0,|x|^s)=1/(s+1):=by
    have hh:=intervalIntegral.integral_comp_neg (f:=fun x:ℝ=>|x|^s) (a:=0) (b:=1)
    simp only [abs_neg,neg_zero] at hh
    rw [←hh,hI]
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
    ←intervalIntegral.integral_add_adjacent_intervals h₁.symm h₂,hL,hI]
  ring

theorem n_monomial_threshold (n:ℕ) (hn:0<n) (q:ℝ) (_hq:0<q):
    Integrable (fun x=>nX (-1) 1 ((X:ℂ[X])^n) x^(-q)) (nMu (-1) 1) ↔
      q<1/(n:ℝ):=by
  simp_rw [n_monomial_X,←Real.rpow_natCast_mul (abs_nonneg _)]
  have hN:0<(n:ℝ):=by exact_mod_cast hn
  unfold nMu
  rw [integrable_smul_measure (by norm_num) (by norm_num)]
  constructor
  · intro h
    have h' : IntegrableOn (fun x:ℝ=>|x|^((n:ℝ)*(-q))) (Icc (-1) 1):=h
    have hh:IntegrableOn (fun x:ℝ=>x^((n:ℝ)*(-q))) (Ioo 0 1):=by
      apply (h'.mono_set (show Ioo (0:ℝ) 1⊆Icc (-1) 1 by intro x hx;exact ⟨by linarith [hx.1],hx.2.le⟩)).congr_fun
      · intro x hx;change |x|^((n:ℝ)*(-q))=x^((n:ℝ)*(-q));rw [abs_of_pos hx.1]
      · exact measurableSet_Ioo
    have hq: -1<(n:ℝ)*(-q):=(intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1)).mp hh
    exact (lt_div_iff₀ hN).mpr (by nlinarith)
  · intro hq
    have hs:-1<(n:ℝ)*(-q):=by nlinarith [(lt_div_iff₀ hN).mp hq]
    simpa only [sub_zero] using n_abs_shift_integrable ((n:ℝ)*(-q)) 0 (-1) 1 hs (by norm_num)

/-- Math Workspace anchor: h-2ac019427e42ec71
真实 p=X^n 在[-1,1] M=1，X(U)=|U|^n，正指数下负阶矩可积当且仅当 q<1/n，且精确为1/(1−nq)，平均对数损失精确为n。 -/
theorem n_monomial_exact_moment (n:ℕ) (hn:0<n) (q:ℝ) (_hq:0<q) (hq':q<1/(n:ℝ)):
    (∫ x,nX (-1) 1 ((X:ℂ[X])^n) x^(-q) ∂nMu (-1) 1)=1/(1-(n:ℝ)*q):=by
  have hN:0<(n:ℝ):=by exact_mod_cast hn
  have hs:-1<(n:ℝ)*(-q):=by nlinarith [(lt_div_iff₀ hN).mp hq']
  simp_rw [n_monomial_X,←Real.rpow_natCast_mul (abs_nonneg _)]
  rw [n_mu_integral (-1) 1 (by norm_num),n_abs_power_moment _ hs]
  norm_num
  ring

theorem n_monomial_log (n:ℕ):
    (∫ x,nY (-1) 1 ((X:ℂ[X])^n) x ∂nMu (-1) 1)=(n:ℝ):=by
  have hEq:nY (-1) 1 ((X:ℂ[X])^n)=(fun x=>-(n:ℝ)*Real.log x):=by
    funext x
    rw [nY,n_monomial_X,Real.log_pow,Real.log_abs]
    ring
  rw [hEq,n_mu_integral (-1) 1 (by norm_num),integral_const_mul,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),integral_log]
  norm_num [Real.log_one,Real.log_neg_eq_log]
  ring

def nTwoRoots:ℂ[X]:=(X+1)^2*(X-C (1/2))^3

theorem n_two_roots_value (x:ℝ) (q:ℝ):
    (mValue nTwoRoots x)^(-q)=|x+1|^(-(2:ℝ)*q)*|x-1/2|^(-(3:ℝ)*q):=by
  have he:mValue nTwoRoots x=|x+1|^2*|x-1/2|^3:=by
    simp only [mValue,nTwoRoots,eval_mul,eval_pow,eval_add,eval_X,eval_one,eval_sub,eval_C,norm_mul,norm_pow]
    have h1:(x:ℂ)+1=((x+1:ℝ):ℂ):=by push_cast;rfl
    have h2:(x:ℂ)-1/2=((x-1/2:ℝ):ℂ):=by push_cast;rfl
    rw [h1,h2,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  rw [he,Real.mul_rpow (pow_nonneg (abs_nonneg _) _) (pow_nonneg (abs_nonneg _) _),
    ←Real.rpow_natCast_mul (abs_nonneg _),←Real.rpow_natCast_mul (abs_nonneg _)]
  push_cast
  ring

/-- Math Workspace anchor: h-4df12068ab97d5b8
实际 p=(X+1)^2(X−1/2)^3 在[-1,1]上 q>0 的负阶矩可积当且仅当 q<1/3。 -/
theorem n_two_roots_threshold (q:ℝ) (hq:0<q):
    IntegrableOn (fun x=>mValue nTwoRoots x^(-q)) (Icc (-1) 1) ↔ q<1/3:=by
  simp_rw [n_two_roots_value]
  let f(x:ℝ):ℝ:=|x+1|^(-(2:ℝ)*q)
  let g(x:ℝ):ℝ:=|x-1/2|^(-(3:ℝ)*q)
  have hf:Measurable f:=by unfold f;fun_prop
  have hg:Measurable g:=by unfold g;fun_prop
  change IntegrableOn (fun x=>f x*g x) (Icc (-1) 1) ↔ _
  constructor
  · intro h
    have hi:=h.mono_set (Icc_subset_Icc_left (by norm_num : (-1:ℝ)≤1/2))
    have hgint:IntegrableOn g (Icc (1/2) 1):=by
      apply (hi.const_mul ((2:ℝ)^(-(2:ℝ)*q))⁻¹).mono' hg.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have hpos:0<x+1:=by linarith [hx.1]
      have hle:x+1≤2:=by linarith [hx.2]
      have hfge: (2:ℝ)^(-(2:ℝ)*q)≤f x:=by
        unfold f;rw [abs_of_pos hpos]
        exact Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
      have hgn:0≤g x:=Real.rpow_nonneg (abs_nonneg _) _
      rw [Real.norm_eq_abs,abs_of_nonneg hgn]
      have hc:0<(2:ℝ)^(-(2:ℝ)*q):=by positivity
      calc
        _≤(f x*g x)/((2:ℝ)^(-(2:ℝ)*q)):=
          (le_div_iff₀ hc).mpr (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hfge hgn)
        _=_:=by rw [div_eq_mul_inv,mul_comm]
    have hi':IntervalIntegrable g volume (1/2) 1:=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num) (by finiteness)).mpr hgint
    have hj:=hi'.comp_add_right (1/2)
    norm_num at hj
    have hK:IntervalIntegrable (fun x:ℝ=>|x|^(-(3:ℝ)*q)) volume 0 (1/2):=by
      convert hj using 1
      funext x;unfold g;congr 2;ring
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ)≤1/2)] at hK
    have hv:IntegrableOn (fun x:ℝ=>x^(-(3:ℝ)*q)) (Ioo 0 (1/2)):=
      hK.congr_fun (fun x hx=>by rw [abs_of_pos hx.1]) measurableSet_Ioo
    have hq': -1 < -(3:ℝ)*q:=(intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1/2)).mp hv
    linarith
  · intro hq'
    have hfI:IntegrableOn f (Icc (-1) (-(1/4))) := by
      convert n_abs_shift_integrable (-(2:ℝ)*q) (-1) (-1) (-(1/4)) (by linarith) (by norm_num) using 1
      funext x;unfold f;congr 2;ring
    have hgI:IntegrableOn g (Icc (-(1/4)) 1):=
      n_abs_shift_integrable (-(3:ℝ)*q) (1/2) (-(1/4)) 1 (by linarith) (by norm_num)
    have hL:IntegrableOn (fun x=>f x*g x) (Icc (-1) (-(1/4))):=by
      apply (hfI.const_mul ((3/4:ℝ)^(-(3:ℝ)*q))).mono' (hf.mul hg).aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have hlen:(3/4:ℝ)≤ |x-1/2|:=by rw [abs_of_nonpos (by linarith [hx.2])];linarith [hx.2]
      have hgb:g x≤(3/4:ℝ)^(-(3:ℝ)*q):=Real.rpow_le_rpow_of_nonpos (by norm_num) hlen (by linarith)
      have hfn:0≤f x:=Real.rpow_nonneg (abs_nonneg _) _
      have hgn:0≤g x:=Real.rpow_nonneg (abs_nonneg _) _
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hfn hgn)]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hgb hfn
    have hR:IntegrableOn (fun x=>f x*g x) (Icc (-(1/4)) 1):=by
      apply (hgI.const_mul ((3/4:ℝ)^(-(2:ℝ)*q))).mono' (hf.mul hg).aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have hlen:(3/4:ℝ)≤ |x+1|:=by rw [abs_of_nonneg (by linarith [hx.1])];linarith [hx.1]
      have hfb:f x≤(3/4:ℝ)^(-(2:ℝ)*q):=Real.rpow_le_rpow_of_nonpos (by norm_num) hlen (by linarith)
      have hfn:0≤f x:=Real.rpow_nonneg (abs_nonneg _) _
      have hgn:0≤g x:=Real.rpow_nonneg (abs_nonneg _) _
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hfn hgn)]
      exact mul_le_mul_of_nonneg_right hfb hgn
    have he:Icc (-1:ℝ) (-(1/4))∪Icc (-(1/4)) 1=Icc (-1) 1:=by
      ext x;simp only [mem_union,mem_Icc];constructor <;> intro h <;> grind
    rw [←he]
    exact hL.union hR

def nGeom (a b:ℝ) (p:ℂ[X]):ℝ:=Real.exp (∫ x,Real.log (mValue p x) ∂nMu a b)

theorem n_geom_relation (a b:ℝ) (hab:a<b) (p:ℂ[X]) (hp:p≠0) (n:ℕ) (hn:0<n) (hd:p.natDegree≤n):
    Integrable (fun x=>Real.log (mValue p x)) (nMu a b) ∧
    nGeom a b p/nNorm a b p=Real.exp (-(∫ x,nY a b p x ∂nMu a b)) :=by
  have hM:=n_norm_pos a b hab p hp
  letI:IsProbabilityMeasure (nMu a b):=n_mu_prob a b hab
  have hY:Integrable (nY a b p) (nMu a b):=(n_log_bound a b hab p hp n hn hd).1
  have he:(fun x=>Real.log (nNorm a b p)-nY a b p x)=ᵐ[nMu a b](fun x=>Real.log (mValue p x)):=by
    filter_upwards [n_value_pos_ae a b p hp] with x hx
    rw [nY,nX,Real.log_div hx.ne' hM.ne']
    ring
  have hh:Integrable (fun x=>Real.log (mValue p x)) (nMu a b):=(integrable_const _ |>.sub hY).congr he
  refine ⟨hh,?_⟩
  unfold nGeom
  rw [←integral_congr_ae he,integral_sub (integrable_const _) hY,integral_const,probReal_univ,one_smul,
    Real.exp_sub,Real.exp_log hM,Real.exp_neg]
  field_simp

/-- Math Workspace anchor: h-ee4a9dd1ca8751c0
真实几何均值 G=exp(归一化平均 log|p|)，G/M≥(2e²)^{-n}，对[-1,1]上 p=X^n 精确比值 e^{-n}。 -/
theorem n_geometric_lower (a b:ℝ) (hab:a<b) (p:ℂ[X]) (hp:p≠0) (n:ℕ) (hn:0<n) (hd:p.natDegree≤n):
    (2*Real.exp 1^2)^(-(n:ℝ))≤nGeom a b p/nNorm a b p :=by
  have h:= (n_log_bound a b hab p hp n hn hd).2
  rw [(n_geom_relation a b hab p hp n hn hd).2]
  have hC:Real.log (2*Real.exp 1^2)=1+Real.log nA:=by
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (by positivity),Real.log_pow,Real.log_exp]
    unfold nA;rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (Real.exp_pos _).ne',Real.log_exp];ring
  rw [Real.rpow_def_of_pos (by positivity),hC]
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem n_monomial_geom (n:ℕ) (hn:0<n):
    nGeom (-1) 1 ((X:ℂ[X])^n)/nNorm (-1) 1 ((X:ℂ[X])^n)=Real.exp (-(n:ℝ)):=by
  rw [(n_geom_relation (-1) 1 (by norm_num) _ (pow_ne_zero _ X_ne_zero) n hn (by simp)).2,n_monomial_log]

def nHalfCheb (n:ℕ):ℂ[X]:=(T ℂ (n:ℤ)).comp (C 2*X+1)

theorem n_half_cheb_degree (n:ℕ):(nHalfCheb n).natDegree=n:=by
  unfold nHalfCheb
  rw [natDegree_comp,natDegree_T,Int.natAbs_natCast]
  have h:(C (2:ℂ)*X+1:ℂ[X]).natDegree=1:=by
    change (C (2:ℂ)*X+C 1).natDegree=1
    rw [natDegree_add_C,natDegree_C_mul_X _ (by norm_num)]
  rw [h,mul_one]

def nExterior : ℝ:=3+Real.sqrt 8

theorem n_exterior_data : 1<nExterior ∧ nExterior⁻¹=3-Real.sqrt 8 ∧ eJ (nExterior:ℂ)=3:=by
  have hd:0≤Real.sqrt 8:=Real.sqrt_nonneg _
  have he:Real.sqrt 8^2=8:=Real.sq_sqrt (by norm_num)
  have hn0:0<nExterior:=by unfold nExterior;positivity
  have hi:nExterior⁻¹=3-Real.sqrt 8:=by
    apply inv_eq_of_mul_eq_one_left
    unfold nExterior
    nlinarith
  refine ⟨by unfold nExterior;linarith,hi,?_⟩
  unfold eJ
  rw [←Complex.ofReal_inv,hi,nExterior]
  push_cast
  ring

theorem n_half_cheb_norm (n:ℕ):nNorm (-1) 0 (nHalfCheb n)=1:=by
  obtain ⟨x,hx,he,hb⟩:=n_norm_attain (-1) 0 (by norm_num) (nHalfCheb n)
  have hval(y:ℝ):mValue (nHalfCheb n) y=|(T ℝ (n:ℤ)).eval (2*y+1)|:=by
    rw [mValue,nHalfCheb,eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_one,
      ←Complex.ofReal_ofNat,←Complex.ofReal_mul,←Complex.ofReal_one,←Complex.ofReal_add,
      e_T_real_value,Complex.norm_real,Real.norm_eq_abs]
  apply le_antisymm
  · rw [←he,hval]
    exact abs_eval_T_real_le_one (n:ℤ) (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  · have hh:=hb 0 (by norm_num)
    rw [hval,mul_zero,zero_add,T_eval_one,abs_one] at hh
    exact hh

theorem n_half_cheb_eval (n:ℕ):
    (nHalfCheb n).eval 1=((nExterior:ℂ)^n+((3-Real.sqrt 8:ℝ):ℂ)^n)/2:=by
  have he:=n_exterior_data
  rw [nHalfCheb,eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_one]
  norm_num
  have hEval:(T ℂ (n:ℤ)).eval (3:ℂ)=(T ℂ (n:ℤ)).eval (eJ (nExterior:ℂ)):=by rw [he.2.2]
  rw [hEval,e_T_J n _ (by exact_mod_cast (zero_lt_one.trans he.1).ne'),←Complex.ofReal_inv,he.2.1]
  push_cast
  rfl

theorem n_half_cheb_rate:Tendsto (fun n:ℕ=>mValue (nHalfCheb n) 1^(1/(n:ℝ))) atTop (𝓝 nExterior):=by
  have he:=n_exterior_data
  have hnorm:‖(nExterior:ℂ)‖=nExterior:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans he.1)]
  have hh:=e_T_root_asymptotic (nExterior:ℂ) (by rw [hnorm];exact he.1)
  rw [hnorm] at hh
  convert hh using 1
  funext n
  unfold mValue nHalfCheb
  rw [eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_one]
  norm_num
  rw [he.2.2]

/-- Math Workspace anchor: h-32104f4d6e91defd
实际 n 次 p_n=T_n(2x+1) 在E=[−1,0]上的一致范数=1，实际 p_n(1)=((3+√8)^n+(3−√8)^n)/2，真实 n 次根极限=3+√8>1；不存在统一 n 次根趋1的次指数常数。 -/
theorem n_half_no_subexponential (C:ℕ→ℝ) (_hC:∀ n,0≤C n)
    (hsub:Tendsto (fun n:ℕ=>(C n)^(1/(n:ℝ))) atTop (𝓝 1)):
    ¬∀ n,mValue (nHalfCheb n) 1≤C n*nNorm (-1) 0 (nHalfCheb n):=by
  intro h
  have hle:∀ n,mValue (nHalfCheb n) 1^(1/(n:ℝ))≤(C n)^(1/(n:ℝ)):=by
    intro n
    have hh:=h n
    rw [n_half_cheb_norm,mul_one] at hh
    exact Real.rpow_le_rpow (norm_nonneg _) hh (by positivity)
  have h:=le_of_tendsto_of_tendsto n_half_cheb_rate hsub (Eventually.of_forall hle)
  exact (not_le_of_gt n_exterior_data.1) h

end Examples
end
end MathLibrary.ApproximationTheory.PolynomialNegativeMoments
