import MathLibrary.ApproximationTheory.SmolyakRectangle

namespace MathLibrary.ApproximationTheory.AnisotropicMixedDifference
open MathLibrary.ApproximationTheory.TensorStripSeries
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakLayerBound
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakRectangle
open Set Function Filter
open scoped BigOperators Classical Topology
noncomputable section

def hMajor {d:ℕ}(s:Fin d→ℝ)(k:Fin d→ℤ):ℝ:=∏ i,zW (s i) (k i)

def hClass {d:ℕ}(M:ℝ)(s:Fin d→ℝ)(c:(Fin d→ℤ)→ℂ):Prop:=
  ∀ k,‖c k‖≤M*hMajor s k

def hConst {d:ℕ}(s:Fin d→ℝ):ℝ:=∏ i,yC (s i)

def hDecay {d:ℕ}(s:Fin d→ℝ)(l:Fin d→ℕ):ℝ:=
  (2:ℝ)^(-∑ i,s i*(l i:ℝ))

theorem h_major_summable {d:ℕ}{s:Fin d→ℝ}(hs:∀ i,1<s i):
    Summable (hMajor s):=
  z_product_summable (fun i=>zW (s i)) (fun i=>z_weight_summable (hs i))
    (fun i=>z_weight_nonneg (s i))

theorem h_major_total {d:ℕ}{s:Fin d→ℝ}(hs:∀ i,1<s i):
    (∑' k:Fin d→ℤ,hMajor s k)=∏ i,∑' k:ℤ,zW (s i) k:=
  z_product_total (fun i=>zW (s i)) (fun i=>z_weight_summable (hs i))
    (fun i=>z_weight_nonneg (s i))

theorem h_coeff_summable {d:ℕ}{M:ℝ}{s:Fin d→ℝ}(hs:∀ i,1<s i)
    (c:(Fin d→ℤ)→ℂ)(hc:hClass M s c):Summable (fun k=>‖c k‖):=
  Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hc ((h_major_summable hs).mul_left M)

theorem h_series {d:ℕ}{M:ℝ}{s:Fin d→ℝ}(hs:∀ i,1<s i)
    (c:(Fin d→ℤ)→ℂ)(hc:hClass M s c)(x:Fin d→ℝ):
    HasSum (fun k=>zTerm c k x) (zFun c x):=by
  have H:=h_coeff_summable hs c hc
  have h:Summable (fun k=>‖zTerm c k x‖):=by simpa only [z_term_norm] using H
  exact h.of_norm.hasSum

theorem h_uniform {d:ℕ}{M:ℝ}{s:Fin d→ℝ}(hs:∀ i,1<s i)
    (c:(Fin d→ℤ)→ℂ)(hc:hClass M s c):
    HasSumUniformlyOn (zTerm c) (zFun c) univ ∧ Summable (fun k=>‖c k‖):=
  ⟨HasSumUniformlyOn.of_norm_le_summable (h_coeff_summable hs c hc)
    (fun k x _=>(z_term_norm c k x).le),h_coeff_summable hs c hc⟩

theorem h_integral {d:ℕ}{M:ℝ}{s:Fin d→ℝ}(hs:∀ i,1<s i)
    (c:(Fin d→ℤ)→ℂ)(hc:hClass M s c):zI (zFun c)=c 0:=by
  have hC:∀ k:Fin d→ℤ,Continuous (zTerm c k):=fun k=>continuous_const.mul (z_basis_continuous k)
  have H:=z_I_sum (zTerm c) (fun k=>‖c k‖) hC (z_term_norm c) (h_coeff_summable hs c hc)
  unfold zFun
  rw [H,tsum_eq_single (0:Fin d→ℤ)]
  · unfold zTerm
    rw [z_I_mul,z_mode_integral,if_pos rfl,mul_one]
  · intro k hk
    unfold zTerm
    rw [z_I_mul,z_mode_integral,if_neg hk,mul_zero]

theorem h_const_nonneg {d:ℕ}(s:Fin d→ℝ):0≤hConst s:=
  Finset.prod_nonneg (fun i _=>m_C_nonneg (s i))

theorem h_decay_product {d:ℕ}(s:Fin d→ℝ)(l:Fin d→ℕ):
    (∏ i,mDecay (s i) (l i))=hDecay s l:=by
  unfold mDecay hDecay
  rw [←Real.rpow_sum_of_pos (by norm_num:0<(2:ℝ))]
  congr 1
  simp only [neg_mul,Finset.sum_neg_distrib]

theorem hD_series {d:ℕ}{M:ℝ}{s:Fin d→ℝ}(hs:∀ i,1<s i)
    (c:(Fin d→ℤ)→ℂ)(hc:hClass M s c)(l:Fin d→ℕ):
    HasSum (fun k=>c k*mResponse l k) (mD l (zFun c)):=by
  have H:HasSum (fun k=>∑ x∈mGrid l,(∏ i,mWeight (l i) (x i))*zTerm c k x)
      (∑ x∈mGrid l,(∏ i,mWeight (l i) (x i))*zFun c x):=
    hasSum_sum (fun x _=>(h_series hs c hc x).mul_left _)
  change HasSum (fun k=>mD l (zTerm c k)) (mD l (zFun c)) at H
  simpa only [mD_term] using H

theorem h_term_bound {d:ℕ}{M:ℝ}{s:Fin d→ℝ}(c:(Fin d→ℤ)→ℂ)
    (hc:hClass M s c)(l:Fin d→ℕ)(k:Fin d→ℤ):
    ‖c k*mResponse l k‖≤M*(∏ i,yLayer (s i) (l i) (k i)):=by
  rw [norm_mul,m_response_norm]
  refine (mul_le_mul_of_nonneg_right (hc k) (Finset.prod_nonneg fun _ _=>norm_nonneg _)).trans_eq ?_
  unfold hMajor yLayer
  rw [Finset.prod_mul_distrib,mul_assoc]

theorem hD_product_bound {d:ℕ}{M:ℝ}{s:Fin d→ℝ}(hs:∀ i,1<s i)
    (c:(Fin d→ℤ)→ℂ)(hc:hClass M s c)(l:Fin d→ℕ):
    ‖mD l (zFun c)‖≤M*∏ i,yB (s i) (l i):=by
  have hS:Summable (fun k:Fin d→ℤ=>M*∏ i,yLayer (s i) (l i) (k i)):=
    (z_product_summable (fun i=>yLayer (s i) (l i)) (fun i=>y_layer_summable (hs i) (l i))
      (fun i=>y_layer_nonneg (s i) (l i))).mul_left M
  have hN:Summable (fun k=>‖c k*mResponse l k‖):=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (h_term_bound c hc l) hS
  rw [←(hD_series hs c hc l).tsum_eq]
  calc
    _≤∑' k:Fin d→ℤ,‖c k*mResponse l k‖:=norm_tsum_le_tsum_norm hN
    _≤∑' k:Fin d→ℤ,M*∏ i,yLayer (s i) (l i) (k i):=
      hN.tsum_le_tsum (h_term_bound c hc l) hS
    _=_:=by
      rw [tsum_mul_left,z_product_total _ (fun i=>y_layer_summable (hs i) (l i))
        (fun i=>y_layer_nonneg (s i) (l i))]
      rfl

theorem hD_exp_bound {d:ℕ}{M:ℝ}{s:Fin d→ℝ}(hM:0≤M)(hs:∀ i,1<s i)
    (c:(Fin d→ℤ)→ℂ)(hc:hClass M s c)(l:Fin d→ℕ):
    ‖mD l (zFun c)‖≤M*hConst s*hDecay s l:=by
  have H:(∏ i,yB (s i) (l i))≤∏ i,yC (s i)*mDecay (s i) (l i):=
    Finset.prod_le_prod (fun i _=>y_B_nonneg (s i) (l i)) (fun i _=>y_uniform_layer (hs i) (l i))
  rw [Finset.prod_mul_distrib,h_decay_product] at H
  exact (hD_product_bound hs c hc l).trans
    ((mul_le_mul_of_nonneg_left H hM).trans_eq (mul_assoc _ _ _).symm)

/-- Math Workspace anchor: h-c52c993284f9a29f
逐方向s_i>1的真实混合代数Fourier系数类，真实绝对一致收敛并恢复归一积分；实际 dyadic D_l 对原乘积主控精确给出 M·∏max(1+2ζ(s_i),2^(s_i+1)ζ(s_i))·2^(−Σ s_i l_i)。 -/
theorem h_mixed_bound {d:ℕ}{M:ℝ}{s:Fin d→ℝ}(hM:0≤M)(hs:∀ i,1<s i)
    (c:(Fin d→ℤ)→ℂ)(hc:hClass M s c):
    Summable (hMajor s) ∧ (∑' k:Fin d→ℤ,hMajor s k)=∏ i,∑' k:ℤ,zW (s i) k ∧
    HasSumUniformlyOn (zTerm c) (zFun c) univ ∧ Summable (fun k=>‖c k‖) ∧
    ∀ l:Fin d→ℕ,‖mD l (zFun c)‖≤
      M*(∏ i,max (1+2*yZeta (s i)) ((2:ℝ)^(s i+1)*yZeta (s i)))*
        (2:ℝ)^(-∑ i,s i*(l i:ℝ)):=
  ⟨h_major_summable hs,h_major_total hs,(h_uniform hs c hc).1,(h_uniform hs c hc).2,
    hD_exp_bound hM hs c hc⟩

theorem h_decay_summable {d:ℕ}{s:Fin d→ℝ}(hs:∀ i,1<s i):
    Summable (hDecay s):=by
  have H:=m_nat_prod_summable (fun i=>mDecay (s i))
    (fun i=>m_decay_summable (hs i)) (fun i=>m_decay_nonneg (s i))
  simpa only [h_decay_product] using H

theorem hD_absolute_summable {d:ℕ}{M:ℝ}{s:Fin d→ℝ}(hM:0≤M)(hs:∀ i,1<s i)
    (c:(Fin d→ℤ)→ℂ)(hc:hClass M s c):
    Summable (fun l:Fin d→ℕ=>‖mD l (zFun c)‖):=
  Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (hD_exp_bound hM hs c hc)
    ((h_decay_summable hs).mul_left (M*hConst s))

theorem hQ_series {d:ℕ}{M:ℝ}{s:Fin d→ℝ}(hs:∀ i,1<s i)
    (c:(Fin d→ℤ)→ℂ)(hc:hClass M s c)(R:ℕ):
    HasSum (fun k=>c k*nResponse R k) (nTensorQ R (zFun c)):=by
  have H:HasSum (fun k=>∑ x∈mGrid (fun _=>R),(∏ _ :Fin d,mQWeight R)*zTerm c k x)
      (∑ x∈mGrid (fun _=>R),(∏ _ :Fin d,mQWeight R)*zFun c x):=
    hasSum_sum (fun x _=>(h_series hs c hc x).mul_left _)
  change HasSum (fun k=>nTensorQ R (zTerm c k)) (nTensorQ R (zFun c)) at H
  simpa only [nQ_term] using H

theorem hQ_limit {d:ℕ}{M:ℝ}{s:Fin d→ℝ}(hs:∀ i,1<s i)
    (c:(Fin d→ℤ)→ℂ)(hc:hClass M s c):
    Tendsto (fun R:ℕ=>nTensorQ R (zFun c)) atTop (𝓝 (zI (zFun c))):=by
  have H:=tendsto_tsum_of_dominated_convergence
    (f:=fun R:ℕ=>fun k:Fin d→ℤ=>c k*nResponse R k)
    (g:=fun k:Fin d→ℤ=>c k*(if k=0 then 1 else 0))
    (h_coeff_summable hs c hc)
    (fun k=>tendsto_const_nhds.mul (nResponse_limit k))
    (Eventually.of_forall fun R k=>by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (n_response_norm R k) (norm_nonneg _)).trans_eq (mul_one _))
  have hSum:(∑' k:Fin d→ℤ,c k*(if k=0 then 1 else 0))=c 0:=by
    rw [tsum_eq_single 0]
    · simp
    · intro k hk;rw [if_neg hk,mul_zero]
  rw [hSum] at H
  have he:(fun R:ℕ=>∑' k:Fin d→ℤ,c k*nResponse R k)=fun R=>nTensorQ R (zFun c):=
    funext (fun R=>(hQ_series hs c hc R).tsum_eq)
  rw [he,←h_integral hs c hc] at H
  exact H

theorem hD_integral_sum {d:ℕ}{M:ℝ}{s:Fin d→ℝ}(hM:0≤M)(hs:∀ i,1<s i)
    (c:(Fin d→ℤ)→ℂ)(hc:hClass M s c):
    HasSum (fun l:Fin d→ℕ=>mD l (zFun c)) (zI (zFun c)):=by
  have H:Summable (fun l:Fin d→ℕ=>mD l (zFun c)):=(hD_absolute_summable hM hs c hc).of_norm
  have hrect:=H.hasSum.comp (n_rect_eventually d)
  change Tendsto (fun R:ℕ=>∑ l∈nRect d R,mD l (zFun c)) atTop
    (𝓝 (∑' l:Fin d→ℕ,mD l (zFun c))) at hrect
  simp_rw [n_rectangle_identity] at hrect
  have he:=tendsto_nhds_unique hrect (hQ_limit hs c hc)
  rw [←he]
  exact H.hasSum

/-- Math Workspace anchor: h-dc5c05376e7eb9a8
完整配答：每方向加权差值矩的显式 ζ 常数、真实乘积模式响应、真实差值张量指数和上界、全层级几何绝对可和、真实矩形望远镜和与逐频零/非零极限、由实际 Fourier 系数绝对可和换极限，完整差值和精确等于真实归一积分。 -/
theorem h_ex1 {d:ℕ}{M:ℝ}{s:Fin d→ℝ}(hM:0≤M)(hs:∀ i,1<s i)
    (c:(Fin d→ℤ)→ℂ)(hc:hClass M s c):
    (∀ i:Fin d,∀ l:ℕ,yB (s i) l≤
      max (1+2*yZeta (s i)) ((2:ℝ)^(s i+1)*yZeta (s i))*(2:ℝ)^(-s i*(l:ℝ))) ∧
    (∀ l:Fin d→ℕ,∀ k:Fin d→ℤ,mD l (vBasis k)=∏ i,xDelta (l i) (xMode (k i))) ∧
    (∀ l:Fin d→ℕ,‖mD l (zFun c)‖≤M*hConst s*hDecay s l) ∧
    Summable (hDecay s) ∧ Summable (fun l:Fin d→ℕ=>‖mD l (zFun c)‖) ∧
    (∀ R:ℕ,∀ f:(Fin d→ℝ)→ℂ,(∑ l∈nRect d R,mD l f)=nTensorQ R f) ∧
    (∀ k:Fin d→ℤ,Tendsto (fun R:ℕ=>nResponse R k) atTop (𝓝 (if k=0 then 1 else 0))) ∧
    Summable (fun k=>‖c k‖) ∧ Tendsto (fun R:ℕ=>nTensorQ R (zFun c)) atTop (𝓝 (zI (zFun c))) ∧
    HasSum (fun l:Fin d→ℕ=>mD l (zFun c)) (zI (zFun c)) ∧
    zI (zFun c)=∑' l:Fin d→ℕ,mD l (zFun c):=
  ⟨fun i l=>y_uniform_layer (hs i) l,mD_basis,hD_exp_bound hM hs c hc,h_decay_summable hs,
    hD_absolute_summable hM hs c hc,n_rectangle_identity,nResponse_limit,
    h_coeff_summable hs c hc,hQ_limit hs c hc,hD_integral_sum hM hs c hc,
    (hD_integral_sum hM hs c hc).tsum_eq.symm⟩

end
end MathLibrary.ApproximationTheory.AnisotropicMixedDifference
