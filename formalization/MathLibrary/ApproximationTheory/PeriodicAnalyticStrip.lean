import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open Set Filter Metric Complex Function MeasureTheory
open scoped Topology BigOperators Interval
noncomputable section

def pOpen (a:ℝ):Set ℂ:={z | |z.im|<a}
def pClosed (a:ℝ):Set ℂ:={z | |z.im|≤a}
def pClass (M a:ℝ)(f:ℂ→ℂ):Prop:=
  DifferentiableOn ℂ f (pOpen a) ∧ ContinuousOn f (pClosed a) ∧
    (∀ z∈pClosed a,f (z+(2*Real.pi:ℝ))=f z) ∧
    (∀ z∈pClosed a,‖f z‖≤M)
def pExp (k:ℤ)(z:ℂ):ℂ:=Complex.exp ((k:ℂ)*Complex.I*z)
def pCoeff (f:ℂ→ℂ)(k:ℤ):ℂ:=
  (1/(2*Real.pi):ℝ) • ∫ x:ℝ in 0..2*Real.pi,f (x:ℂ)*pExp (-k) (x:ℂ)
def pShift (f:ℂ→ℂ)(k:ℤ)(y:ℝ):ℂ:=
  (1/(2*Real.pi):ℝ) • ∫ x:ℝ in 0..2*Real.pi,f ((x:ℂ)+(y:ℂ)*Complex.I)*pExp (-k) ((x:ℂ)+(y:ℂ)*Complex.I)
def pLineCoeff (f:ℂ→ℂ)(k:ℤ)(y:ℝ):ℂ:=
  (1/(2*Real.pi):ℝ) • ∫ x:ℝ in 0..2*Real.pi,f ((x:ℂ)+(y:ℂ)*Complex.I)*pExp (-k) (x:ℂ)
def pTerm (f:ℂ→ℂ)(k:ℤ)(z:ℂ):ℂ:=pCoeff f k*pExp k z
def pCut (K:ℕ):Finset ℤ:=Finset.Icc (-(K:ℤ)) (K:ℤ)
def pPoly (f:ℂ→ℂ)(K:ℕ)(z:ℂ):ℂ:=∑ k∈pCut K,pTerm f k z
def pRate (M a b:ℝ)(K:ℕ):ℝ:=
  2*M*Real.exp (-(a-b)*(K+1:ℕ))/(1-Real.exp (-(a-b)))

theorem p_exp_periodic (k:ℤ)(z:ℂ):
    pExp k (z+(2*Real.pi:ℝ))=pExp k z:=by
  unfold pExp
  rw [show (k:ℂ)*I*(z+((2*Real.pi:ℝ):ℂ))=(k:ℂ)*I*z+(k:ℂ)*(2*Real.pi*I) by push_cast;ring,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem p_exp_norm (k:ℤ)(z:ℂ):
    ‖pExp k z‖=Real.exp (-(k:ℝ)*z.im):=by
  simp [pExp,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem p_exp_horizontal (k:ℤ)(x y:ℝ):
    pExp k ((x:ℂ)+(y:ℂ)*I)=pExp k (x:ℂ)*Complex.exp ((-(k:ℝ)*y:ℝ):ℂ):=by
  unfold pExp
  rw [←Complex.exp_add]
  congr 1
  push_cast
  rw [show (k:ℂ)*I*((x:ℂ)+(y:ℂ)*I)=(k:ℂ)*I*(x:ℂ)+(k:ℂ)*(y:ℂ)*(I*I) by ring,
    Complex.I_mul_I]
  ring

theorem p_rect_shift {M a y:ℝ}(ha:0<a)(hy:|y|≤a)(f:ℂ→ℂ)(hf:pClass M a f)(k:ℤ):
    pCoeff f k=pShift f k y:=by
  let F:ℂ→ℂ:=fun z=>f z*pExp (-k) z
  let w:ℂ:=((2*Real.pi:ℝ):ℂ)+(y:ℂ)*I
  have hwre:w.re=2*Real.pi:=by simp [w]
  have hwim:w.im=y:=by simp [w]
  have hC:ContinuousOn F ([[((0:ℂ).re),w.re]] ×ℂ [[((0:ℂ).im),w.im]]) :=by
    refine (hf.2.1.mul (show ContinuousOn (pExp (-k)) (pClosed a) by unfold pExp;fun_prop)).mono ?_
    intro z hz
    rw [mem_reProdIm,zero_im,hwim,mem_uIcc] at hz
    change |z.im|≤a
    rw [abs_le] at hy ⊢
    constructor
    · exact (le_min (by linarith) hy.1).trans hz.2.1
    · exact hz.2.2.trans (max_le (by linarith) hy.2)
  have hD:DifferentiableOn ℂ F
      (Ioo (min (0:ℂ).re w.re) (max (0:ℂ).re w.re) ×ℂ
        Ioo (min (0:ℂ).im w.im) (max (0:ℂ).im w.im)):=by
    refine (hf.1.mul (show DifferentiableOn ℂ (pExp (-k)) (pOpen a) by unfold pExp;fun_prop)).mono ?_
    intro z hz
    rw [mem_reProdIm,zero_im,hwim,mem_Ioo] at hz
    change |z.im|<a
    rw [abs_le] at hy
    rw [abs_lt]
    exact ⟨(le_min (by linarith) hy.1).trans_lt hz.2.1,
      hz.2.2.trans_le (max_le (by linarith) hy.2)⟩
  have H:=Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F 0 w hC hD
  rw [zero_re,zero_im,hwre,hwim] at H
  have hV:(∫ t:ℝ in 0..y,F ((2*Real.pi:ℝ)+(t:ℂ)*I)) =
      ∫ t:ℝ in 0..y,F ((t:ℂ)*I):=by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht':|t|≤a:=by
      rw [mem_uIcc] at ht
      rw [abs_le] at hy ⊢
      rcases ht with h|h <;> constructor <;> linarith [h.1,h.2,hy.1,hy.2]
    have hs:(t:ℂ)*I∈pClosed a:=by simpa [pClosed] using ht'
    change F (((2*Real.pi:ℝ):ℂ)+(t:ℂ)*I)=F ((t:ℂ)*I)
    rw [show ((2*Real.pi:ℝ):ℂ)+(t:ℂ)*I=(t:ℂ)*I+(2*Real.pi:ℝ) by ring]
    unfold F
    rw [hf.2.2.1 _ hs,p_exp_periodic]
  simp only [ofReal_zero,zero_mul,add_zero,zero_add] at H
  rw [hV] at H
  have he:(∫ x:ℝ in 0..2*Real.pi,F (x:ℂ))=
      ∫ x:ℝ in 0..2*Real.pi,F ((x:ℂ)+(y:ℂ)*I):=by
    exact sub_eq_zero.mp (by simpa only [add_sub_cancel_right] using H)
  unfold pCoeff pShift
  rw [show (fun x:ℝ=>f (x:ℂ)*pExp (-k) (x:ℂ))=(fun x:ℝ=>F (x:ℂ)) by rfl,
      show (fun x:ℝ=>f ((x:ℂ)+(y:ℂ)*I)*pExp (-k) ((x:ℂ)+(y:ℂ)*I))=
        (fun x:ℝ=>F ((x:ℂ)+(y:ℂ)*I)) by rfl,he]

theorem p_shift_bound {M a y:ℝ}(ha:0<a)(hy:|y|≤a)(f:ℂ→ℂ)(hf:pClass M a f)(k:ℤ):
    ‖pCoeff f k‖≤M*Real.exp ((k:ℝ)*y):=by
  have hT:0<(2:ℝ)*Real.pi:=by positivity
  rw [p_rect_shift ha hy f hf k,pShift,Complex.real_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hT)]
  have H:=intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=2*Real.pi) (C:=M*Real.exp ((k:ℝ)*y))
    (f:=fun x:ℝ=>f ((x:ℂ)+(y:ℂ)*I)*pExp (-k) ((x:ℂ)+(y:ℂ)*I))
    (by
      intro x _
      rw [norm_mul,p_exp_norm]
      simp only [Int.cast_neg,neg_neg,add_im,ofReal_im,mul_I_im,ofReal_re,zero_add]
      exact mul_le_mul_of_nonneg_right (hf.2.2.2 _ (by simpa [pClosed] using hy)) (Real.exp_pos _).le)
  rw [sub_zero,abs_of_pos hT] at H
  calc
    _≤(1/(2*Real.pi))*(M*Real.exp ((k:ℝ)*y)*(2*Real.pi)):=mul_le_mul_of_nonneg_left H (by positivity)
    _=_:=by field_simp

theorem p_abs_cast (k:ℤ):|(k:ℝ)|=(k.natAbs:ℝ):=by
  rw [←Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]

theorem p_decay {M a:ℝ}(ha:0<a)(f:ℂ→ℂ)(hf:pClass M a f)(k:ℤ):
    ‖pCoeff f k‖≤M*Real.exp (-a*(k.natAbs:ℝ)):=by
  by_cases hk:0≤k
  · have hkR:0≤(k:ℝ):=by exact_mod_cast hk
    have H:=p_shift_bound ha (y:=-a) (by simp [abs_of_pos ha]) f hf k
    rw [←p_abs_cast,abs_of_nonneg hkR]
    simpa only [show (k:ℝ)*(-a)=-a*(k:ℝ) by ring] using H
  · have hkR:(k:ℝ)<0:=by exact_mod_cast lt_of_not_ge hk
    have H:=p_shift_bound ha (y:=a) (by simp [abs_of_pos ha]) f hf k
    rw [←p_abs_cast,abs_of_neg hkR]
    simpa only [show (k:ℝ)*a=-a*(-(k:ℝ)) by ring] using H

theorem p_majorant_summable {q:ℝ}(hq:0≤q)(hq1:q<1)(M:ℝ):
    Summable (fun k:ℤ=>M*q^k.natAbs):=by
  rw [summable_int_iff_summable_nat_and_neg]
  have h:Summable (fun n:ℕ=>M*q^n):=(summable_geometric_of_lt_one hq hq1).mul_left M
  exact ⟨by simpa using h,by simpa using h⟩

theorem p_term_bound {M a b:ℝ}(hM:0≤M)(ha:0<a)(_hb:0≤b)(f:ℂ→ℂ)(hf:pClass M a f)
    (k:ℤ)(z:ℂ)(hz:z∈pClosed b):
    ‖pTerm f k z‖≤M*(Real.exp (-(a-b)))^k.natAbs:=by
  have hz':|z.im|≤b:=hz
  have H:-(k:ℝ)*z.im≤b*(k.natAbs:ℝ):=by
    calc
      _≤|-(k:ℝ)*z.im|:=le_abs_self _
      _=|(k:ℝ)| * |z.im|:=by rw [abs_mul,abs_neg]
      _≤_:=by rw [p_abs_cast]; nlinarith [show 0≤(k.natAbs:ℝ) by positivity]
  rw [pTerm,norm_mul,p_exp_norm]
  refine (mul_le_mul (p_decay ha f hf k) (Real.exp_le_exp.mpr H) (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [mul_assoc,←Real.exp_add,←Real.exp_nat_mul]
  congr 2
  ring

theorem p_line_relation {M a y:ℝ}(ha:0<a)(hy:|y|≤a)(f:ℂ→ℂ)(hf:pClass M a f)(k:ℤ):
    pLineCoeff f k y=Complex.exp ((-(k:ℝ)*y:ℝ):ℂ)*pCoeff f k:=by
  have H:=p_rect_shift ha hy f hf k
  unfold pShift at H
  have hI:(∫ x:ℝ in 0..2*Real.pi,f ((x:ℂ)+(y:ℂ)*I)*pExp (-k) ((x:ℂ)+(y:ℂ)*I))=
      (∫ x:ℝ in 0..2*Real.pi,f ((x:ℂ)+(y:ℂ)*I)*pExp (-k) (x:ℂ))*Complex.exp (((k:ℝ)*y:ℝ):ℂ):=by
    calc
      _=∫ x:ℝ in 0..2*Real.pi,f ((x:ℂ)+(y:ℂ)*I)*pExp (-k) (x:ℂ)*Complex.exp (((k:ℝ)*y:ℝ):ℂ):=by
        apply intervalIntegral.integral_congr
        intro x _
        change f ((x:ℂ)+(y:ℂ)*I)*pExp (-k) ((x:ℂ)+(y:ℂ)*I)=
          f ((x:ℂ)+(y:ℂ)*I)*pExp (-k) (x:ℂ)*Complex.exp (((k:ℝ)*y:ℝ):ℂ)
        rw [p_exp_horizontal,Int.cast_neg,neg_neg,mul_assoc]
      _=_:=intervalIntegral.integral_mul_const _ _
  rw [hI,←smul_mul_assoc] at H
  change pCoeff f k=pLineCoeff f k y*Complex.exp (((k:ℝ)*y:ℝ):ℂ) at H
  rw [H,show ((-(k:ℝ)*y:ℝ):ℂ)=-(((k:ℝ)*y:ℝ):ℂ) by push_cast;ring,Complex.exp_neg]
  field_simp [Complex.exp_ne_zero _]

theorem p_line_continuous {M a y:ℝ}(hy:|y|≤a)(f:ℂ→ℂ)(hf:pClass M a f):
    Continuous (fun x:ℝ=>f ((x:ℂ)+(y:ℂ)*I)):=by
  apply continuousOn_univ.mp
  refine hf.2.1.comp (show ContinuousOn (fun x:ℝ=>(x:ℂ)+(y:ℂ)*I) univ by fun_prop) ?_
  intro x _
  simpa [pClosed] using hy

theorem p_line_periodic {M a y:ℝ}(hy:|y|≤a)(f:ℂ→ℂ)(hf:pClass M a f):
    Periodic (fun x:ℝ=>f ((x:ℂ)+(y:ℂ)*I)) (2*Real.pi):=by
  intro x
  change f (((x+2*Real.pi:ℝ):ℂ)+(y:ℂ)*I)=f ((x:ℂ)+(y:ℂ)*I)
  rw [show (((x+2*Real.pi:ℝ):ℂ)+(y:ℂ)*I)=((x:ℂ)+(y:ℂ)*I)+(2*Real.pi:ℝ) by push_cast;ring]
  exact hf.2.2.1 _ (by simpa [pClosed] using hy)

def pLift {M a y:ℝ}(hy:|y|≤a)(f:ℂ→ℂ)(hf:pClass M a f):C(AddCircle (2*Real.pi),ℂ):=
  ⟨(p_line_periodic hy f hf).lift,continuous_coinduced_dom.mpr (p_line_continuous hy f hf)⟩

theorem p_lift_value {M a y:ℝ}(hy:|y|≤a)(f:ℂ→ℂ)(hf:pClass M a f)(x:ℝ):
    pLift hy f hf (x:AddCircle (2*Real.pi))=f ((x:ℂ)+(y:ℂ)*I):=
  (p_line_periodic hy f hf).lift_coe x

theorem p_fourier_eval (k:ℤ)(x:ℝ):
    @fourier (2*Real.pi) k (x:AddCircle (2*Real.pi))=pExp k (x:ℂ):=by
  rw [fourier_coe_apply,pExp]
  congr 1
  push_cast
  have hπ:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_pos.ne'
  field_simp [hπ]

theorem p_fourier_coeff {M a y:ℝ}(hy:|y|≤a)(f:ℂ→ℂ)(hf:pClass M a f)(k:ℤ):
    letI:Fact (0<2*Real.pi):=⟨by positivity⟩
    fourierCoeff (pLift hy f hf) k=pLineCoeff f k y:=by
  letI:Fact (0<2*Real.pi):=⟨by positivity⟩
  rw [fourierCoeff_eq_intervalIntegral _ k 0,zero_add,pLineCoeff]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  change fourier (-k) (x:AddCircle (2*Real.pi)) • pLift hy f hf (x:AddCircle (2*Real.pi))=
    f ((x:ℂ)+(y:ℂ)*I)*pExp (-k) (x:ℂ)
  rw [p_fourier_eval,p_lift_value,smul_eq_mul,mul_comm]

theorem p_line_product {M a y:ℝ}(ha:0<a)(hy:|y|≤a)(f:ℂ→ℂ)(hf:pClass M a f)(k:ℤ)(x:ℝ):
    pLineCoeff f k y*pExp k (x:ℂ)=pTerm f k ((x:ℂ)+(y:ℂ)*I):=by
  rw [p_line_relation ha hy f hf,pTerm,p_exp_horizontal]
  ring

theorem p_line_summable {M a y:ℝ}(hM:0≤M)(ha:0<a)(hy:|y|<a)(f:ℂ→ℂ)(hf:pClass M a f):
    Summable (pLineCoeff f · y):=by
  have hb:0≤|y|:=abs_nonneg _
  have hq:Real.exp (-(a-|y|))<1:=Real.exp_lt_one_iff.mpr (by linarith)
  apply Summable.of_norm_bounded (p_majorant_summable (Real.exp_pos _).le hq M)
  intro k
  have H:=p_term_bound hM ha hb f hf k ((y:ℂ)*I) (by simp [pClosed])
  have he:pLineCoeff f k y=pTerm f k ((y:ℂ)*I):=by
    simpa [pExp] using p_line_product ha hy.le f hf k 0
  rwa [he]

/-- Math Workspace anchor: h-467c2ba3775bde5f
实际矩形位移与指数系数衰减复用主定理；用真实水平 Fourier 变换、绝对 M-test、正负整数几何尾项精确求和推导窄闭带截断上界。 -/
theorem p_series {M a b:ℝ}(hM:0≤M)(ha:0<a)(_hb:0≤b)(hba:b<a)
    (f:ℂ→ℂ)(hf:pClass M a f)(z:ℂ)(hz:z∈pClosed b):
    HasSum (fun k:ℤ=>pTerm f k z) (f z):=by
  let y:=z.im
  let x:=z.re
  have hy:|y|<a:=lt_of_le_of_lt hz hba
  letI:Fact (0<2*Real.pi):=⟨by positivity⟩
  let g:=pLift hy.le f hf
  have hS:Summable (fourierCoeff g):=by
    apply (p_line_summable hM ha hy f hf).congr
    intro k
    exact (p_fourier_coeff hy.le f hf k).symm
  have H:=has_pointwise_sum_fourier_series_of_summable hS (x:AddCircle (2*Real.pi))
  have he:((x:ℂ)+(y:ℂ)*I)=z:=Complex.re_add_im z
  have hterm:∀ k:ℤ,fourierCoeff g k • fourier k (x:AddCircle (2*Real.pi))=pTerm f k z:=by
    intro k
    dsimp only [g]
    rw [p_fourier_coeff,p_fourier_eval,smul_eq_mul,p_line_product ha hy.le f hf,he]
  have hv:g (x:AddCircle (2*Real.pi))=f z:=by dsimp only [g];rw [p_lift_value,he]
  simpa only [hterm,hv] using H

theorem p_uniform_sum {M a b:ℝ}(hM:0≤M)(ha:0<a)(hb:0≤b)(hba:b<a)
    (f:ℂ→ℂ)(hf:pClass M a f):
    HasSumUniformlyOn (pTerm f) f (pClosed b):=by
  have hq:Real.exp (-(a-b))<1:=Real.exp_lt_one_iff.mpr (by linarith)
  have H:=HasSumUniformlyOn.of_norm_le_summable (p_majorant_summable (Real.exp_pos _).le hq M)
    (p_term_bound hM ha hb f hf)
  apply H.congr_right
  intro z hz
  exact (p_series hM ha hb hba f hf z hz).tsum_eq

theorem p_nat_tail {q:ℝ}(hq:0≤q)(hq1:q<1)(M:ℝ)(K:ℕ):
    (∑' n:ℕ, if K<n+1 then M*q^(n+1) else 0)=M*q^(K+1)/(1-q):=by
  let F:ℕ→ℝ:=fun n=>if K<n+1 then M*q^(n+1) else 0
  have hS:Summable (fun n:ℕ=>M*q^(n+1)):=((summable_geometric_of_lt_one hq hq1).mul_left M).comp_injective (add_left_injective 1)
  have hs:Summable F:=by
    apply Summable.of_norm_bounded (g:=fun n=>‖M*q^(n+1)‖) hS.norm
    intro n
    dsimp [F]
    split_ifs
    · exact le_rfl
    · rw [abs_zero];exact abs_nonneg _
  have hzero:(∑ n∈Finset.range K,F n)=0:=by
    apply Finset.sum_eq_zero
    intro n hn
    have hh:¬K<n+1:=by have :=Finset.mem_range.mp hn;omega
    exact if_neg hh
  rw [←hs.sum_add_tsum_nat_add K,hzero,zero_add]
  have he:∀ n:ℕ,F (n+K)=M*q^(K+1)*q^n:=by
    intro n
    simp only [F,if_pos (by omega:K<n+K+1)]
    rw [show n+K+1=K+1+n by omega,pow_add]
    ring
  simp_rw [he,tsum_mul_left,tsum_geometric_of_lt_one hq hq1]
  ring

set_option maxHeartbeats 800000 in
theorem p_int_tail {q:ℝ}(hq:0≤q)(hq1:q<1)(M:ℝ)(K:ℕ):
    (∑' k:ℤ, if K<k.natAbs then M*q^k.natAbs else 0)=2*M*q^(K+1)/(1-q):=by
  let F:ℤ→ℝ:=fun k=>if K<k.natAbs then M*q^k.natAbs else 0
  have hs:Summable F:=by
    have hS:Summable (fun k:ℤ=>‖M*q^k.natAbs‖):=(p_majorant_summable hq hq1 M).norm
    refine hS.of_norm_bounded (f:=F) ?_
    intro k
    dsimp [F]
    split_ifs
    · exact le_rfl
    · rw [abs_zero];exact abs_nonneg _
  have hEven:Function.Even F:=by intro k;simp [F]
  change ∑' k:ℤ,F k=_
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hEven hs]
  have hzero:F 0=0:=by simp [F]
  rw [hzero,zero_add,two_nsmul]
  have hPN:(∑' n:ℕ+,F ((n:ℕ):ℤ))=∑' n:ℕ,F ((n+1:ℕ):ℤ):=
    tsum_pnat_eq_tsum_succ (f:=fun n:ℕ=>F (n:ℤ))
  rw [hPN]
  have he:∀ n:ℕ,F ((n+1:ℕ):ℤ)=(if K<n+1 then M*q^(n+1) else 0):=by
    intro n
    have hn:((n+1:ℕ):ℤ).natAbs=n+1:=Int.natAbs_natCast _
    simp only [F,hn]
  simp_rw [he,p_nat_tail hq hq1 M K]
  ring

theorem p_cut_mem (K:ℕ)(k:ℤ):k∈pCut K ↔ k.natAbs≤K:=by
  rw [pCut,Finset.mem_Icc]
  constructor
  · intro h
    have H:|(k:ℤ)|≤(K:ℤ):=abs_le.mpr h
    rw [Int.abs_eq_natAbs] at H
    exact_mod_cast H
  · intro h
    apply abs_le.mp
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h

theorem p_sum_cut (u:ℤ→ℂ)(hu:Summable u)(K:ℕ):
    (∑' k:ℤ,u k)-(∑ k∈pCut K,u k)=
      ∑' k:{k:ℤ // k∉pCut K},u k.val:=by
  rw [←hu.sum_add_tsum_subtype_compl (pCut K),add_sub_cancel_left]

theorem p_tail_bound {q M:ℝ}(hq:0≤q)(hq1:q<1)(u:ℤ→ℂ)
    (h:∀ k,‖u k‖≤M*q^k.natAbs)(K:ℕ):
    ‖(∑' k:ℤ,u k)-(∑ k∈pCut K,u k)‖≤2*M*q^(K+1)/(1-q):=by
  have hB:Summable (fun k:ℤ=>M*q^k.natAbs):=p_majorant_summable hq hq1 M
  have hNorm:Summable (fun k:ℤ=>‖u k‖):=
    Summable.of_nonneg_of_le (fun k=>norm_nonneg _) h hB
  let S:Set ℤ:=(↑(pCut K):Set ℤ)ᶜ
  have hSN:Summable (fun k:S=>‖u k.val‖):=hNorm.subtype S
  have hSB:Summable (fun k:S=>M*q^k.val.natAbs):=hB.subtype S
  rw [p_sum_cut u hNorm.of_norm K]
  change ‖∑' k:S,u k.val‖≤_
  calc
    _≤∑' k:S,‖u k.val‖:=norm_tsum_le_tsum_norm hSN
    _≤∑' k:S,M*q^k.val.natAbs:=hSN.tsum_le_tsum (fun k=>h k.val) hSB
    _=(∑' k:ℤ,S.indicator (fun k=>M*q^k.natAbs) k):=tsum_subtype S (fun k:ℤ=>M*q^k.natAbs)
    _=_:=by
      have he:∀ k:ℤ,S.indicator (fun k=>M*q^k.natAbs) k=
          (if K<k.natAbs then M*q^k.natAbs else 0):=by
        intro k
        rw [Set.indicator_apply]
        simp only [S,mem_compl_iff,Finset.mem_coe,p_cut_mem,not_le]
      simp_rw [he]
      exact p_int_tail hq hq1 M K

theorem p_trunc_point {M a b:ℝ}(hM:0≤M)(ha:0<a)(hb:0≤b)(hba:b<a)
    (f:ℂ→ℂ)(hf:pClass M a f)(K:ℕ)(z:ℂ)(hz:z∈pClosed b):
    ‖f z-pPoly f K z‖≤pRate M a b K:=by
  let q:=Real.exp (-(a-b))
  have hq:0≤q:=(Real.exp_pos _).le
  have hq1:q<1:=Real.exp_lt_one_iff.mpr (by linarith)
  have H:=p_tail_bound hq hq1 (fun k:ℤ=>pTerm f k z) (fun k=>p_term_bound hM ha hb f hf k z hz) K
  rw [(p_series hM ha hb hba f hf z hz).tsum_eq] at H
  change ‖f z-pPoly f K z‖≤2*M*q^(K+1)/(1-q) at H
  refine H.trans_eq ?_
  unfold pRate q
  rw [←Real.exp_nat_mul]
  congr 2
  ring

/-- Math Workspace anchor: h-b837c14a3cedb41f
真实闭解析周期带的 Fourier 系数 c_k 精确水平线位移，|c_k|≤M exp(−a|k|)，全窄闭带绝对一致 Fourier 级数确实恢复 f，截断误差≤2M exp(−(a−b)(K+1))/(1−exp(−(a−b)))。 -/
theorem p_strip_sup {M a b:ℝ}(hM:0≤M)(ha:0<a)(hb:0≤b)(hba:b<a)
    (f:ℂ→ℂ)(hf:pClass M a f)(K:ℕ):
    sSup {v:ℝ | ∃ z∈(Icc (0:ℝ) (2*Real.pi) ×ℂ Icc (-b) b),‖f z-pPoly f K z‖=v}≤pRate M a b K:=by
  apply csSup_le
  · refine ⟨_,0,?_,rfl⟩
    simp [mem_reProdIm,hb,Real.pi_pos.le]
  · rintro v ⟨z,hz,rfl⟩
    exact p_trunc_point hM ha hb hba f hf K z (by
      have H : -b≤z.im ∧ z.im≤b := (mem_reProdIm.mp hz).2
      exact abs_le.mpr H)

end
end MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
