import MathLibrary.ApproximationTheory.LejaDerivativeNoise
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.LejaTruncation
open Set Filter Polynomial Complex Metric
open MathLibrary.ApproximationTheory.DyadicLeja MathLibrary.ApproximationTheory.LejaAnalytic
open MathLibrary.ApproximationTheory.LejaStability MathLibrary.ApproximationTheory.LejaPrefix
open MathLibrary.ApproximationTheory.LejaExtended MathLibrary.ApproximationTheory.LejaDerivativeNoise
open scoped BigOperators Topology
noncomputable section

def wL (ε:ℝ):ℝ:=Real.log ε⁻¹
def wC (q:ℝ):ℝ:=Real.log q⁻¹
def wN (q ε:ℝ):ℕ:=Nat.ceil (wL ε/wC q)
def wM (q ε:ℝ):ℕ:=bM (pLevel (wN q ε))
def wU (q:ℝ):ℝ:=2*(1+(wC q)⁻¹)
def wRate (j:ℕ)(ε:ℝ):ℝ:=ε*(wL ε)^j*(1+Real.log (wL ε))

theorem w_L_gt {ε:ℝ}(he:0<ε)(hε:ε<Real.exp (-1)):1<wL ε:=by
  have h:=Real.log_lt_log he hε
  rw [Real.log_exp] at h
  unfold wL
  rw [Real.log_inv]
  linarith

theorem w_c_pos {q:ℝ}(hq:0<q)(hq':q<1):0<wC q:=by
  unfold wC
  rw [Real.log_inv]
  linarith [Real.log_neg hq hq']

theorem w_exp_eq {ε:ℝ}(he:0<ε):Real.exp (-wL ε)=ε:=by
  rw [wL,Real.log_inv,neg_neg,Real.exp_log he]

theorem w_geom_eq {q:ℝ}(hq:0<q)(n:ℕ):
    q^n=Real.exp (-(n:ℝ)*wC q):=by
  unfold wC
  rw [Real.log_inv,neg_mul_neg,Real.exp_nat_mul,Real.exp_log hq]

theorem w_trunc_num {q ε:ℝ}(hq:0<q)(hq':q<1)(he:0<ε)(hε:ε<Real.exp (-1)):
    0<wN q ε ∧ q^(wN q ε)≤ε ∧
      (wN q ε:ℝ)≤(1+(wC q)⁻¹)*wL ε:=by
  have hL:=w_L_gt he hε
  have hc:=w_c_pos hq hq'
  have hpos:0<wL ε/wC q:=div_pos (by linarith) hc
  have hn:0<wN q ε:=Nat.ceil_pos.mpr hpos
  have hl:wL ε/wC q≤(wN q ε:ℝ):=Nat.le_ceil _
  have hl':wL ε≤(wN q ε:ℝ)*wC q:=(div_le_iff₀ hc).mp hl
  have hg:q^(wN q ε)≤ε:=by
    calc
      _=Real.exp (-(wN q ε:ℝ)*wC q):=w_geom_eq hq _
      _≤Real.exp (-wL ε):=Real.exp_le_exp.mpr (by linarith)
      _=ε:=w_exp_eq he
  have hh:(wN q ε:ℝ)<wL ε/wC q+1:=Nat.ceil_lt_add_one hpos.le
  refine ⟨hn,hg,hh.le.trans ?_⟩
  rw [div_eq_mul_inv]
  linarith

theorem w_U_ge {q:ℝ}(hq:0<q)(hq':q<1):2≤wU q:=by
  unfold wU
  have h:=inv_pos.mpr (w_c_pos hq hq')
  linarith

theorem w_block_min {n:ℕ}(hn:0<n):
    n≤bM (pLevel n) ∧ bM (pLevel n)<2*n ∧
      ∀ m:ℕ,n≤bM m→pLevel n≤m:=by
  refine ⟨(p_minimal_block n).1,?_,(p_minimal_block n).2⟩
  by_cases h:2≤n
  · exact p_block_lt_twice h
  have H:n=1:=by omega
  simp [H,pLevel,bM,Nat.clog_one_right]

theorem w_trunc_sizes {q ε:ℝ}(hq:0<q)(hq':q<1)(he:0<ε)(hε:ε<Real.exp (-1)):
    0<wN q ε ∧ wN q ε≤wM q ε ∧ wM q ε<2*wN q ε ∧
      q^(wN q ε)≤ε ∧ q^(wM q ε)≤ε ∧
      (wN q ε:ℝ)≤wU q*wL ε ∧ (wM q ε:ℝ)≤wU q*wL ε:=by
  obtain ⟨hn,hg,hu⟩:=w_trunc_num hq hq' he hε
  obtain ⟨hm,hm',_⟩:=w_block_min hn
  have hM:(wM q ε:ℝ)<2*(wN q ε:ℝ):=by
    exact_mod_cast hm'
  have hMub:(wM q ε:ℝ)≤wU q*wL ε:=by
    calc
      _≤2*(wN q ε:ℝ):=hM.le
      _≤2*((1+(wC q)⁻¹)*wL ε):=mul_le_mul_of_nonneg_left hu (by norm_num)
      _=_:=by unfold wU;ring
  have hNub:(wN q ε:ℝ)≤wU q*wL ε:=
    (show (wN q ε:ℝ)≤(wM q ε:ℝ) by exact_mod_cast hm).trans hMub
  exact ⟨hn,hm,hm',hg,(pow_le_pow_of_le_one hq.le hq'.le hm).trans hg,hNub,hMub⟩

theorem w_size_bigO {q:ℝ}(hq:0<q)(hq':q<1):
    Asymptotics.IsBigO (𝓝[>] (0:ℝ)) (fun ε=>(wN q ε:ℝ)) wL ∧
    Asymptotics.IsBigO (𝓝[>] (0:ℝ)) (fun ε=>(wM q ε:ℝ)) wL:=by
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨wU q,?_⟩
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with ε hε
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤(wN q ε:ℝ)),Real.norm_eq_abs,
      abs_of_nonneg (show 0≤wL ε by linarith [w_L_gt hε.1 hε.2])]
    exact (w_trunc_sizes hq hq' hε.1 hε.2).2.2.2.2.2.1
  · rw [Asymptotics.isBigO_iff]
    refine ⟨wU q,?_⟩
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with ε hε
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤(wM q ε:ℝ)),Real.norm_eq_abs,
      abs_of_nonneg (show 0≤wL ε by linarith [w_L_gt hε.1 hε.2])]
    exact (w_trunc_sizes hq hq' hε.1 hε.2).2.2.2.2.2.2

theorem w_lambda_general {n:ℕ}(hn:0<n):
    pLambda n≤(n:ℝ)*(4*Real.exp 1+2+2*Real.log (2*(n:ℝ))):=by
  by_cases h:2≤n
  · exact p_prefix_bound h
  have H:n=1:=by omega
  rw [H,p_lambda_one]
  norm_num
  have hp:=Real.exp_pos 1
  have hl:0≤Real.log 2:=Real.log_nonneg (by norm_num)
  linarith

theorem w_lambda_block (m:ℕ):pLambda (bM m)≤3+Real.log (bM m):=by
  by_cases hm:0<m
  · exact v_block_bound hm
  have h:m=0:=by omega
  rw [h]
  norm_num [bM,p_lambda_one]

def wPrefixFactor (U:ℝ):ℝ:=4*Real.exp 1+2+2*Real.log (2*U)
def wBlockFactor (U:ℝ):ℝ:=3+Real.log U

theorem w_prefix_factor_ge {U:ℝ}(hU:2≤U):2≤wPrefixFactor U:=by
  unfold wPrefixFactor
  have hl:0≤Real.log (2*U):=Real.log_nonneg (by linarith)
  linarith [Real.exp_pos 1]

theorem w_block_factor_ge {U:ℝ}(hU:2≤U):1≤wBlockFactor U:=by
  unfold wBlockFactor
  have h:=Real.log_nonneg (show 1≤U by linarith)
  linarith

theorem w_log_mul_bound {L U:ℝ}{n:ℕ}(hL:1≤L)(hU:2≤U)(hn:0<n)(hN:(n:ℝ)≤U*L):
    Real.log (n:ℝ)≤Real.log U+Real.log L ∧
    Real.log (2*(n:ℝ))≤Real.log (2*U)+Real.log L:=by
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn
  have h1:=Real.log_le_log hnR hN
  rw [Real.log_mul (by linarith:U≠0) (by linarith:L≠0)] at h1
  have h2:=Real.log_le_log (show 0<2*(n:ℝ) by positivity)
    (show 2*(n:ℝ)≤(2*U)*L by linarith)
  rw [Real.log_mul (by linarith:2*U≠0) (by linarith:L≠0)] at h2
  exact ⟨h1,h2⟩

theorem w_prefix_mult {L U:ℝ}{n:ℕ}(hL:1≤L)(hU:2≤U)(hn:0<n)(hN:(n:ℝ)≤U*L)(j:ℕ):
    (n:ℝ)^j*pLambda n≤(U^(j+1)*wPrefixFactor U)*L^(j+1)*(1+Real.log L):=by
  have hn0:(0:ℝ)≤n:=by positivity
  have hC:=w_prefix_factor_ge hU
  have hlog:0≤Real.log L:=Real.log_nonneg hL
  have hl:4*Real.exp 1+2+2*Real.log (2*(n:ℝ))≤wPrefixFactor U*(1+Real.log L):=by
    have H:Real.log (2*(n:ℝ))≤Real.log (2*U)+Real.log L:=(w_log_mul_bound hL hU hn hN).2
    unfold wPrefixFactor at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) hlog]
  have hbound:pLambda n≤(n:ℝ)*(wPrefixFactor U*(1+Real.log L)):=
    (w_lambda_general hn).trans (mul_le_mul_of_nonneg_left hl hn0)
  have hp:((n:ℝ)^(j+1))≤(U*L)^(j+1):=pow_le_pow_left₀ hn0 hN _
  have hc:0≤wPrefixFactor U*(1+Real.log L):=mul_nonneg (by linarith) (by linarith)
  calc
    _≤(n:ℝ)^j*((n:ℝ)*(wPrefixFactor U*(1+Real.log L))):=
      mul_le_mul_of_nonneg_left hbound (pow_nonneg hn0 _)
    _=(n:ℝ)^(j+1)*(wPrefixFactor U*(1+Real.log L)):=by rw [pow_succ];ring
    _≤(U*L)^(j+1)*(wPrefixFactor U*(1+Real.log L)):=mul_le_mul_of_nonneg_right hp hc
    _=_:=by rw [mul_pow];ring

theorem w_block_mult {L U:ℝ}(hL:1≤L)(hU:2≤U)(m j:ℕ)(hN:(bM m:ℝ)≤U*L):
    (bM m:ℝ)^j*pLambda (bM m)≤(U^j*wBlockFactor U)*L^j*(1+Real.log L):=by
  have hC:=w_block_factor_ge hU
  have hlog:0≤Real.log L:=Real.log_nonneg hL
  have hN0:(0:ℝ)≤bM m:=by positivity
  have hLam:pLambda (bM m)≤wBlockFactor U*(1+Real.log L):=by
    have H:=w_lambda_block m
    have hl:Real.log (bM m:ℝ)≤Real.log U+Real.log L:=(w_log_mul_bound hL hU (bM_pos m) hN).1
    unfold wBlockFactor at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) hlog]
  have HP: (bM m:ℝ)^j≤(U*L)^j:=pow_le_pow_left₀ hN0 hN _
  calc
    _≤(bM m:ℝ)^j*(wBlockFactor U*(1+Real.log L)):=mul_le_mul_of_nonneg_left hLam (pow_nonneg hN0 _)
    _≤(U*L)^j*(wBlockFactor U*(1+Real.log L)):=mul_le_mul_of_nonneg_right HP (mul_nonneg (by linarith) (by linarith))
    _=_:=by rw [mul_pow];ring

theorem w_rate_lower {ε:ℝ}(he:0<ε)(hε:ε<Real.exp (-1))(j:ℕ):ε≤wRate j ε:=by
  have hL:1≤wL ε:=(w_L_gt he hε).le
  have hl:0≤Real.log (wL ε):=Real.log_nonneg hL
  have hp:1≤(wL ε)^j:=one_le_pow₀ hL
  have h:1≤(wL ε)^j*(1+Real.log (wL ε)):=by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) hl]
  unfold wRate
  have H:=mul_le_mul_of_nonneg_left h he.le
  simpa [mul_assoc] using H

theorem w_err_nonneg {r R:ℝ}{n:ℕ}(hr:1<r)(hR:r<R)(hn:0<n)(j:ℕ)(f:ℂ→ℂ)
    (hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R))(η:ℕ→ℂ)(ε:ℝ)(he:0≤ε)
    (hη:∀ k<n,‖η k‖≤ε):
    0≤vNoisyErr f n j η:=by
  have hB:BddAbove {t:ℝ | ∃ z∈lDisk,‖iteratedDeriv j f z-iteratedDeriv j (fun w=>(vNoisy f n η).eval w) z‖=t}:=
    ⟨_,by rintro t ⟨z,hz,rfl⟩;exact v_total_point hr hR hn j f hf η ε he hη z hz⟩
  exact (norm_nonneg _).trans (le_csSup hB ⟨0,(l_disk_mem _).mpr (by simp),rfl⟩)

def wA (f:ℂ→ℂ)(r R:ℝ)(j:ℕ):ℝ:=(j.factorial:ℝ)/(r-1)^j*dConst f r R
def wB (j:ℕ):ℝ:=Real.exp 1*(j.factorial:ℝ)

theorem w_A_nonneg {r R:ℝ}(hr:1<r)(hR:r<R)(j:ℕ)(f:ℂ→ℂ)
    (hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R)):0≤wA f r R j:=by
  unfold wA
  have hp:0<r-1:=by linarith
  exact mul_nonneg (div_nonneg (by positivity) (pow_nonneg hp.le _)) (d_const_nonneg hr hR f hf)

theorem w_error_transfer {r R:ℝ}{n k:ℕ}(hr:1<r)(hR:r<R)(hn:0<n)(j:ℕ)(f:ℂ→ℂ)
    (hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R))(η:ℕ→ℂ){ε:ℝ}(he:0<ε)(hε:ε<Real.exp (-1))
    (hη:∀ i<n,‖η i‖≤ε)(hg:(r/R)^n≤ε)(C:ℝ)
    (hm:(n:ℝ)^j*pLambda n≤C*(wL ε)^k*(1+Real.log (wL ε))):
    vNoisyErr f n j η≤(wA f r R j+wB j*C)*wRate k ε:=by
  have H:=v_total_sup hr hR hn j f hf η ε he.le hη
  have hA:=w_A_nonneg hr hR j f hf
  have hB:0≤wB j:=by unfold wB;positivity
  have h1:=mul_le_mul_of_nonneg_left hg hA
  have h2:=mul_le_mul_of_nonneg_left (w_rate_lower he hε k) hA
  have h3:=mul_le_mul_of_nonneg_left hm (mul_nonneg hB he.le)
  unfold wA wB wRate at *
  calc
    _≤_:=H
    _≤_:=by
      calc
        _ = (j.factorial:ℝ)/(r-1)^j*dConst f r R*(r/R)^n+
           (Real.exp 1*(j.factorial:ℝ)*ε)*((n:ℝ)^j*pLambda n):=by ring
        _ ≤ (j.factorial:ℝ)/(r-1)^j*dConst f r R*ε+
           (Real.exp 1*(j.factorial:ℝ)*ε)*(C*(wL ε)^k*(1+Real.log (wL ε))):=add_le_add h1 h3
        _ ≤ ((j.factorial:ℝ)/(r-1)^j*dConst f r R)*(ε*(wL ε)^k*(1+Real.log (wL ε)))+
           (Real.exp 1*(j.factorial:ℝ)*ε)*(C*(wL ε)^k*(1+Real.log (wL ε))):=add_le_add h2 le_rfl
        _ = _:=by ring

theorem w_prefix_upper {r R:ℝ}(hr:1<r)(hR:r<R)(j:ℕ)(f:ℂ→ℂ)
    (hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R)):
    ∃ K:ℝ,0≤K ∧ ∀ ε:ℝ,0<ε→ε<Real.exp (-1)→
      ∀ η:ℕ→ℂ,(∀ i<wN (r/R) ε,‖η i‖≤ε)→
       vNoisyErr f (wN (r/R) ε) j η≤K*wRate (j+1) ε:=by
  let q:=r/R
  have hq:0<q:=div_pos (by linarith) (by linarith)
  have hq':q<1:=(div_lt_one (by linarith:0<R)).mpr hR
  have hU:=w_U_ge hq hq'
  have hC:=w_prefix_factor_ge hU
  let C:=wU q^(j+1)*wPrefixFactor (wU q)
  have hC0:0≤C:=mul_nonneg (pow_nonneg (by linarith) _) (by linarith)
  refine ⟨wA f r R j+wB j*C,add_nonneg (w_A_nonneg hr hR j f hf) (mul_nonneg (by unfold wB;positivity) hC0),?_⟩
  intro ε he hε η hη
  obtain ⟨hn,_,_,hg,_,hN,_⟩:=w_trunc_sizes hq hq' he hε
  have hm:=w_prefix_mult (w_L_gt he hε).le hU hn hN j
  exact w_error_transfer hr hR hn j f hf η he hε hη hg C hm

/-- Math Workspace anchor: h-8f9e3e4c7602553b
真实 n=ceil(log ε⁻¹/log q⁻¹) 与最小完整二进块 M，显式规模、几何项界及两种真实带噪插值误差统一上界和右极限。 -/
theorem w_block_upper {r R:ℝ}(hr:1<r)(hR:r<R)(j:ℕ)(f:ℂ→ℂ)
    (hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R)):
    ∃ K:ℝ,0≤K ∧ ∀ ε:ℝ,0<ε→ε<Real.exp (-1)→
      ∀ η:ℕ→ℂ,(∀ i<wM (r/R) ε,‖η i‖≤ε)→
       vNoisyErr f (wM (r/R) ε) j η≤K*wRate j ε:=by
  let q:=r/R
  have hq:0<q:=div_pos (by linarith) (by linarith)
  have hq':q<1:=(div_lt_one (by linarith:0<R)).mpr hR
  have hU:=w_U_ge hq hq'
  have hC:=w_block_factor_ge hU
  let C:=wU q^j*wBlockFactor (wU q)
  have hC0:0≤C:=mul_nonneg (pow_nonneg (by linarith) _) (by linarith)
  refine ⟨wA f r R j+wB j*C,add_nonneg (w_A_nonneg hr hR j f hf) (mul_nonneg (by unfold wB;positivity) hC0),?_⟩
  intro ε he hε η hη
  obtain ⟨hn,hNM,_,_,hg,_,hM⟩:=w_trunc_sizes hq hq' he hε
  have hnM:0<wM q ε:=hn.trans_le hNM
  have hm:=w_block_mult (w_L_gt he hε).le hU (pLevel (wN q ε)) j hM
  exact w_error_transfer hr hR hnM j f hf η he hε hη hg C hm

theorem w_L_tends:Tendsto wL (𝓝[>] (0:ℝ)) atTop:=by
  unfold wL
  simp_rw [Real.log_inv]
  exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

theorem w_rate_tends (j:ℕ):Tendsto (wRate j) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have hT:Tendsto (fun ε=> (wL ε)^(j+1)*Real.exp (-wL ε)) (𝓝[>] (0:ℝ)) (𝓝 0):=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (j+1)).comp w_L_tends
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
  · filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with ε hε
    exact hε.1.le.trans (w_rate_lower hε.1 hε.2 j)
  · filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with ε hε
    have hL:1<wL ε:=w_L_gt hε.1 hε.2
    have hlog:1+Real.log (wL ε)≤wL ε:=by linarith [Real.log_le_sub_one_of_pos (show 0<wL ε by linarith)]
    unfold wRate
    have H:=mul_le_mul_of_nonneg_left hlog (mul_nonneg hε.1.le (pow_nonneg (show 0≤wL ε by linarith) j))
    calc _≤_:=H
         _=_:=by rw [w_exp_eq hε.1,pow_succ];ring

theorem w_one_error_bigO {r R:ℝ}(hr:1<r)(hR:r<R)(j k:ℕ)(f:ℂ→ℂ)
    (hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R))(N:ℝ→ℕ)(η:ℝ→ℕ→ℂ)
    (hN:∀ ε,0<ε→ε<Real.exp (-1)→0<N ε)
    (hη:∀ ε,0<ε→ε<Real.exp (-1)→∀ i<N ε,‖η ε i‖≤ε)
    (K:ℝ)(_hK:0≤K)
    (H:∀ ε,0<ε→ε<Real.exp (-1)→vNoisyErr f (N ε) j (η ε)≤K*wRate k ε):
    Asymptotics.IsBigO (𝓝[>] (0:ℝ)) (fun ε=>vNoisyErr f (N ε) j (η ε)) (wRate k) ∧
      Tendsto (fun ε=>vNoisyErr f (N ε) j (η ε)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have nonneg:∀ ε,0<ε→ε<Real.exp (-1)→0≤vNoisyErr f (N ε) j (η ε):=by
    intro ε he hε
    exact w_err_nonneg hr hR (hN ε he hε) j f hf (η ε) ε he.le (hη ε he hε)
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨K,?_⟩
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with ε hε
    rw [Real.norm_eq_abs,abs_of_nonneg (nonneg ε hε.1 hε.2),Real.norm_eq_abs,
      abs_of_nonneg (hε.1.le.trans (w_rate_lower hε.1 hε.2 k))]
    exact H ε hε.1 hε.2
  · have hT:Tendsto (fun ε=>K*wRate k ε) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa using (w_rate_tends k).const_mul K
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    · filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with ε hε
      exact nonneg ε hε.1 hε.2
    · filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with ε hε
      exact H ε hε.1 hε.2

/-- Math Workspace anchor: h-d7376d92c99fc643
真实两个误差阶 εL^{j+1}(1+log L)、εL^j(1+log L) 的 IsBigO（ε→0⁺）及两者 Tendsto 0。 -/
theorem w_truncation_rates {r R:ℝ}(hr:1<r)(hR:r<R)(j:ℕ)(f:ℂ→ℂ)
    (hf:DifferentiableOn ℂ f (closedBall (0:ℂ) R))(η:ℝ→ℕ→ℂ)
    (hη:∀ ε,0<ε→ε<Real.exp (-1)→∀ i<wM (r/R) ε,‖η ε i‖≤ε):
    Asymptotics.IsBigO (𝓝[>] (0:ℝ)) (fun ε=>vNoisyErr f (wN (r/R) ε) j (η ε)) (wRate (j+1)) ∧
      Asymptotics.IsBigO (𝓝[>] (0:ℝ)) (fun ε=>vNoisyErr f (wM (r/R) ε) j (η ε)) (wRate j) ∧
      Tendsto (fun ε=>vNoisyErr f (wN (r/R) ε) j (η ε)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun ε=>vNoisyErr f (wM (r/R) ε) j (η ε)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have hq:0<r/R:=div_pos (by linarith) (by linarith)
  have hq':r/R<1:=(div_lt_one (by linarith:0<R)).mpr hR
  have hN:∀ ε,0<ε→ε<Real.exp (-1)→0<wN (r/R) ε:=by
    intro ε he hε;exact (w_trunc_num hq hq' he hε).1
  have hM:∀ ε,0<ε→ε<Real.exp (-1)→0<wM (r/R) ε:=by
    intro ε he hε;exact (hN ε he hε).trans_le (w_block_min (hN ε he hε)).1
  have hηN:∀ ε,0<ε→ε<Real.exp (-1)→∀ i<wN (r/R) ε,‖η ε i‖≤ε:=by
    intro ε he hε i hi
    exact hη ε he hε i (hi.trans_le (w_block_min (hN ε he hε)).1)
  obtain ⟨K1,hK1,H1⟩:=w_prefix_upper hr hR j f hf
  obtain ⟨K2,hK2,H2⟩:=w_block_upper hr hR j f hf
  obtain ⟨hO1,hT1⟩:=w_one_error_bigO hr hR j (j+1) f hf (wN (r/R)) η hN hηN K1 hK1
    (fun ε he hε=>H1 ε he hε (η ε) (hηN ε he hε))
  obtain ⟨hO2,hT2⟩:=w_one_error_bigO hr hR j j f hf (wM (r/R)) η hM hη K2 hK2
    (fun ε he hε=>H2 ε he hε (η ε) (hη ε he hε))
  exact ⟨hO1,hO2,hT1,hT2⟩

end
end MathLibrary.ApproximationTheory.LejaTruncation
