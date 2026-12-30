import MathLibrary.ApproximationTheory.StripMinimaxNoise
import MathLibrary.ApproximationTheory.BilateralSpectralNoise
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.StripTruncationBound
open Set Filter Metric Complex
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open MathLibrary.ApproximationTheory.PeriodicTrapezoid
open MathLibrary.ApproximationTheory.StripMinimaxNoise
open MathLibrary.ApproximationTheory.BilateralSpectralSampling
open MathLibrary.ApproximationTheory.BilateralSpectralNoise
open scoped Topology ENNReal BigOperators
noncomputable section

def vC1 (a b:ℝ):ℝ:=2/(1-Real.exp (-(a-b)))
def vC2 (a b:ℝ):ℝ:=4/((1-Real.exp (-2*a))*(1-Real.exp (-(a+b))))
def vC3 (b:ℝ):ℝ:=2/(1-Real.exp (-b))
def vC (a b:ℝ):ℝ:=vC1 a b+vC2 a b+vC3 b
def vTail (M a b:ℝ)(K:ℕ):ℝ:=M*Real.exp (-(a-b)*(K+1:ℕ))
def vAmplified (δ b:ℝ)(K:ℕ):ℝ:=δ*Real.exp (b*K)
def vUpper (M a b δ:ℝ)(K:ℕ):ℝ:=vC a b*(vTail M a b K+vAmplified δ b K)
def vExtend {N:ℕ}(y:Fin N→ℂ)(j:ℕ):ℂ:=if h:j<N then y ⟨j,h⟩ else 0

theorem v_extend_eq {N:ℕ}(y:Fin N→ℂ){j:ℕ}(h:j<N):vExtend y j=y ⟨j,h⟩:=by simp [vExtend,h]

theorem v_recovery_continuous (N K:ℕ)(y:ℕ→ℂ):Continuous (sDataRecover N K y):=by
  unfold sDataRecover dPoly
  exact continuous_finset_sum _ (fun k _=>continuous_const.mul (q_mode_entire k).continuous)

def vAlgorithm (N K:ℕ)(b:ℝ):yAlg N b:=
  fun y=>⟨fun z=>sDataRecover N K (vExtend y) z.val,
    (v_recovery_continuous N K (vExtend y)).comp continuous_subtype_val⟩

theorem v_algo_eq (N K:ℕ)(b:ℝ)(f:ℂ→ℂ)(η:Fin N→ℂ)(z:↑(yRect b)):
    vAlgorithm N K b (yObserve N f η) z=sReconstruct N K f (vExtend η) z.val:=by
  change sDataRecover N K (vExtend (yObserve N f η)) z.val=
    sDataRecover N K (sObserve N f (vExtend η)) z.val
  rw [s_recover_congr N K (vExtend (yObserve N f η)) (sObserve N f (vExtend η))]
  intro j hj
  rw [v_extend_eq _ hj,sObserve,v_extend_eq _ hj]
  rfl

theorem v_c_positive {a b:ℝ}(hb:0<b)(hba:b<a):
    0<vC1 a b ∧ 0<vC2 a b ∧ 0<vC3 b ∧ 0<vC a b:=by
  have ha:0<a:=hb.trans hba
  have h1:0<1-Real.exp (-(a-b)):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h2:0<1-Real.exp (-2*a):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h3:0<1-Real.exp (-(a+b)):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h4:0<1-Real.exp (-b):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold vC vC1 vC2 vC3
  exact ⟨by positivity,by positivity,by positivity,by positivity⟩

theorem v_weight_bound {c:ℝ}(hc:0<c)(K:ℕ):
    sWeight c K≤2*Real.exp (c*K)/(1-Real.exp (-c)):=by
  let E:=Real.exp c
  have hE:1<E:=Real.one_lt_exp_iff.mpr hc
  have hE0:0<E:=zero_lt_one.trans hE
  have hD:0<E-1:=sub_pos.mpr hE
  have hD':0<1-Real.exp (-c):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [s_weight_geometric hc]
  change 1+2*E*(E^K-1)/(E-1)≤_
  calc
    _=((E-1)+2*E*(E^K-1))/(E-1):=by field_simp [hD.ne']
    _≤(2*E*E^K)/(E-1):=div_le_div_of_nonneg_right (by linarith) hD.le
    _=2*Real.exp (c*K)/(1-Real.exp (-c)):=by
      unfold E
      rw [←Real.exp_nat_mul,Real.exp_neg,show (K:ℝ)*c=c*K by ring]
      field_simp [Real.exp_ne_zero _,hD.ne',hD'.ne']

theorem v_alias_exponent {a b:ℝ}(hb:0<b)(hba:b<a){m K:ℕ}(hK:K<m):
    -a*((2*m:ℕ):ℝ)+(a+b)*K≤-(a-b)*(K+1:ℕ):=by
  have ha:0<a:=hb.trans hba
  have hKm:(K+1:ℝ)≤m:=by exact_mod_cast Nat.succ_le_of_lt hK
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hKm ha.le]

theorem v_alias_den {a:ℝ}(ha:0<a){m:ℕ}(hm:0<m):
    0<1-Real.exp (-2*a) ∧ 1-Real.exp (-2*a)≤1-Real.exp (-a*((2*m:ℕ):ℝ)):=by
  have hm1:1≤(m:ℝ):=by exact_mod_cast hm
  constructor
  · exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  · apply sub_le_sub_left
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hm1 ha.le]

theorem v_tail_exact (M a b:ℝ)(K:ℕ):pRate M a b K=vC1 a b*vTail M a b K:=by unfold pRate vC1 vTail;ring

theorem v_alias_upper {M a b:ℝ}(hM:0≤M)(hb:0<b)(hba:b<a){m K:ℕ}(hK:K<m):
    sAliasBound M a b (2*m) K≤vC2 a b*vTail M a b K:=by
  have ha:0<a:=hb.trans hba
  have hab:0<a+b:=by linarith
  have hm:0<m:=Nat.zero_le K |>.trans_lt hK
  obtain ⟨hD1,hD⟩:=v_alias_den ha hm
  have hD2:0<1-Real.exp (-(a+b)):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hDN:0<1-Real.exp (-a*((2*m:ℕ):ℝ)):=hD1.trans_le hD
  have hbnd:0≤qBound M a (2*m):=by unfold qBound;positivity
  unfold sAliasBound
  refine (mul_le_mul_of_nonneg_left (v_weight_bound hab K) hbnd).trans ?_
  unfold qBound vC2 vTail
  let N:=2*m
  change (2*M*Real.exp (-a*N)/(1-Real.exp (-a*N)))*
    (2*Real.exp ((a+b)*K)/(1-Real.exp (-(a+b))))≤
    4/((1-Real.exp (-2*a))*(1-Real.exp (-(a+b))))*(M*Real.exp (-(a-b)*(K+1:ℕ)))
  have Hexp:Real.exp (-a*N+(a+b)*K)≤Real.exp (-(a-b)*(K+1:ℕ)):=
    Real.exp_le_exp.mpr (v_alias_exponent hb hba hK)
  calc
    _=4*M*Real.exp (-a*N+(a+b)*K)/((1-Real.exp (-a*N))*(1-Real.exp (-(a+b)))):=by
      rw [Real.exp_add]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _≤4*M*Real.exp (-(a-b)*(K+1:ℕ))/((1-Real.exp (-a*N))*(1-Real.exp (-(a+b)))):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Hexp (by positivity)) (mul_nonneg hDN.le hD2.le)
    _≤4*M*Real.exp (-(a-b)*(K+1:ℕ))/((1-Real.exp (-2*a))*(1-Real.exp (-(a+b)))):=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hD1 hD2) (mul_le_mul_of_nonneg_right hD hD2.le)
    _=_:=by ring

theorem v_noise_upper {δ b:ℝ}(hδ:0≤δ)(hb:0<b)(K:ℕ):
    sNoiseBound δ b K≤vC3 b*vAmplified δ b K:=by
  unfold sNoiseBound vC3 vAmplified
  exact (mul_le_mul_of_nonneg_left (v_weight_bound hb K) hδ).trans_eq (by ring)

/-- Math Workspace anchor: h-846dd3b63c295e4c
严格从真实双边有限几何和推出 ∑_{|k|≤K}e^{c|k|}≤2 e^{cK}/(1−e^{−c})；N≥2(K+1) 的指数与分母控制，三项分别对应指定 C_ab 第一、第二、第三部分。 -/
theorem v_three_terms {M a b δ:ℝ}(hM:0≤M)(hδ:0≤δ)(hb:0<b)(hba:b<a){m K:ℕ}(hK:K<m):
    pRate M a b K+sAliasBound M a b (2*m) K+sNoiseBound δ b K≤vUpper M a b δ K:=by
  obtain ⟨h1,h2,h3,h4⟩:=v_c_positive hb hba
  have hT:0≤vTail M a b K:=by unfold vTail;positivity
  have hA:0≤vAmplified δ b K:=by unfold vAmplified;positivity
  rw [v_tail_exact]
  refine (add_le_add (add_le_add le_rfl (v_alias_upper hM hb hba hK)) (v_noise_upper hδ hb K)).trans ?_
  unfold vUpper vC
  nlinarith [mul_nonneg h1.le hA,mul_nonneg h2.le hA,mul_nonneg h3.le hT]

theorem v_trunc_sup {M a b δ:ℝ}(hM:0≤M)(hδ:0≤δ)(hb:0<b)(hba:b<a)
    {m K:ℕ}(hK:K<m)(f:ℂ→ℂ)(hf:pClass M a f)(η:ℕ→ℂ)(hη:∀ j<2*m,‖η j‖≤δ):
    sSupErr (2*m) K b f η≤vUpper M a b δ K:=by
  have ha:0<a:=hb.trans hba
  have hKN:2*K<2*m:=by omega
  exact (s_sup_bound hM ha hb.le hba f hf hKN η δ hη).trans (v_three_terms hM hδ hb hba hK)

theorem v_trunc_point {M a b δ:ℝ}(hM:0≤M)(hδ:0≤δ)(hb:0<b)(hba:b<a)
    {m K:ℕ}(hK:K<m)(f:ℂ→ℂ)(hf:pClass M a f)(η:ℕ→ℂ)(hη:∀ j<2*m,‖η j‖≤δ)
    (z:ℂ)(hz:z∈pClosed b):
    ‖f z-sReconstruct (2*m) K f η z‖≤vUpper M a b δ K:=by
  have ha:0<a:=hb.trans hba
  have hKN:2*K<2*m:=by omega
  exact (s_point_bound hM ha hb.le hba f hf hKN η δ hη z hz).trans (v_three_terms hM hδ hb hba hK)

/-- Math Workspace anchor: h-509d0f37ccd1dd1c
固定偶数 N=2m 与 0≤K<m 的真实带噪 Fourier 截断恢复误差 ≤ C_ab [M exp(−(a−b)(K+1))+δ exp(bK)]，完全对应给定三组成常数 C_ab。 -/
theorem v_worst_upper {M a b δ:ℝ}(hM:0≤M)(hδ:0≤δ)(hb:0<b)(hba:b<a)
    {m K:ℕ}(hK:K<m):
    yWorst M a b δ (2*m) (vAlgorithm (2*m) K b)≤ENNReal.ofReal (vUpper M a b δ K):=by
  unfold yWorst
  apply iSup_le
  intro f
  apply iSup_le
  intro η
  unfold yError
  apply iSup_le
  intro z
  rw [v_algo_eq,norm_sub_rev]
  apply ENNReal.ofReal_le_ofReal
  apply v_trunc_point hM hδ hb hba hK f.val f.property (vExtend η.val) (fun j hj=>by rw [v_extend_eq _ hj];exact η.property ⟨j,hj⟩)
  exact y_rect_closed le_rfl z.property

theorem v_minimax_upper {M a b δ:ℝ}(hM:0≤M)(hδ:0≤δ)(hb:0<b)(hba:b<a)
    {m K:ℕ}(hK:K<m):
    yMinimax M a b δ (2*m)≤ENNReal.ofReal (vUpper M a b δ K):=by
  unfold yMinimax
  exact (iInf_le _ (vAlgorithm (2*m) K b)).trans (v_worst_upper hM hδ hb hba hK)

end
end MathLibrary.ApproximationTheory.StripTruncationBound
