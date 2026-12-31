import MathLibrary.ApproximationTheory.AnisotropicGeometricRate
import MathLibrary.ApproximationTheory.WeightedSparseGridNoise

namespace MathLibrary.ApproximationTheory.WeightedSparseJointError
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.AnisotropicMixedDifference
open MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
open MathLibrary.ApproximationTheory.AnisotropicGeometricRate
open MathLibrary.ApproximationTheory.WeightedSparseCombination
open MathLibrary.ApproximationTheory.WeightedSparseBandCount
open MathLibrary.ApproximationTheory.WeightedSparseGridNoise
open Set Function
open scoped BigOperators Classical
noncomputable section

def vC1 {d:ℕ}(hd:0<d)(s w:Fin d→ℝ):ℝ:=qConstant s (jMinimum hd s) w
def vC2 : {d:ℕ}→(Fin d→ℝ)→ℝ
  | 0,_=>1
  | n+1,w=>(2:ℝ)^n*bPolyConstant w 0
def vBias {d:ℕ}(hd:0<d)(s w:Fin d→ℝ)(M:ℝ)(L:ℕ):ℝ:=
  vC1 hd s w*M*(1+(L:ℝ))^(jM s (jMinimum hd s)-1)*(2:ℝ)^(-jMinimum hd s*(L:ℝ))
def vNoise {d:ℕ}(w:Fin d→ℝ)(δ:ℝ)(L:ℕ):ℝ:=
  vC2 w*δ*(1+(L:ℝ))^(d-1)
def vCert {d:ℕ}(hd:0<d)(s w:Fin d→ℝ)(M δ:ℝ)(L:ℕ):ℝ:=
  vBias hd s w M L+vNoise w δ L

theorem v_weight_pos {d:ℕ}{s w:Fin d→ℝ}{t:ℝ}(hw:jWeights s t w):∀ i,0<w i:=
  fun i=>zero_lt_one.trans_le (j_weight_ge_one hw i)

theorem v_C2_pos {d:ℕ}{w:Fin d→ℝ}(hw:∀ i,0<w i):0<vC2 w:=by
  cases d with
  | zero=>norm_num [vC2]
  | succ n=>
    rw [vC2]
    exact mul_pos (by positivity) (b_constant_pos hw 0)

theorem v_C1_pos {d:ℕ}(hd:0<d){s w:Fin d→ℝ}(hs:∀ i,1<s i)
    (hw:jWeights s (jMinimum hd s) w):0<vC1 hd s w:=
  q_constant_pos (show 0<jMinimum hd s by linarith [j_min_gt_one hd hs]) hw

theorem v_bias_nonneg {d:ℕ}(hd:0<d){s w:Fin d→ℝ}(hs:∀ i,1<s i)
    (hw:jWeights s (jMinimum hd s) w){M:ℝ}(hM:0≤M)(L:ℕ):0≤vBias hd s w M L:=by
  have hC:=v_C1_pos hd hs hw
  unfold vBias
  positivity

theorem v_noise_nonneg {d:ℕ}{s w:Fin d→ℝ}{t δ:ℝ}(hw:jWeights s t w)(hδ:0≤δ)(L:ℕ):
    0≤vNoise w δ L:=by
  have hC:=v_C2_pos (v_weight_pos hw)
  unfold vNoise
  positivity

theorem v_true_bias {d:ℕ}(hd:0<d){M:ℝ}{s w:Fin d→ℝ}(hM:0≤M)(hs:∀ i,1<s i)
    (hw:jWeights s (jMinimum hd s) w)(c:(Fin d→ℤ)→ℂ)(hc:hClass M s c)(L:ℕ):
    ‖uRule w (L:ℝ) (zFun c)-zI (zFun c)‖≤vBias hd s w M L:=by
  rw [u_rule_bridge (j_weight_ge_one hw),norm_sub_rev]
  have H:=(q_final_rate hd hM hs hw c hc).2.2.2.1 L
  calc
    _≤M*qConstant s (jMinimum hd s) w*(1+(L:ℝ))^(jM s (jMinimum hd s)-1)*(2:ℝ)^(-jMinimum hd s*(L:ℝ)):=H
    _=_:=by unfold vBias vC1;ring

theorem v_true_noise {d:ℕ}(hd:0<d){w:Fin d→ℝ}(hw:∀ i,0<w i)(L:ℕ)
    (f η:(Fin d→ℝ)→ℂ){δ:ℝ}(hδ:0≤δ)(hη:∀ x∈wGrid w (L:ℝ),‖η x‖≤δ):
    ‖uRule w (L:ℝ) (fun x=>f x+η x)-uRule w (L:ℝ) f‖≤vNoise w δ L:=by
  cases d with
  | zero=>omega
  | succ n=>
    simpa only [vNoise,vC2,Nat.succ_sub_one] using w_noise_poly hw (Nat.cast_nonneg L) f η hδ hη 0

theorem v_true_joint {d:ℕ}(hd:0<d){M δ:ℝ}{s w:Fin d→ℝ}(hM:0≤M)(hs:∀ i,1<s i)
    (hw:jWeights s (jMinimum hd s) w)(hδ:0≤δ)
    (c:(Fin d→ℤ)→ℂ)(hc:hClass M s c)(L:ℕ)
    (η:(Fin d→ℝ)→ℂ)(hη:∀ x∈wGrid w (L:ℝ),‖η x‖≤δ):
    ‖uRule w (L:ℝ) (fun x=>zFun c x+η x)-zI (zFun c)‖≤vCert hd s w M δ L:=by
  have he:uRule w (L:ℝ) (fun x=>zFun c x+η x)-zI (zFun c)=
      (uRule w (L:ℝ) (zFun c)-zI (zFun c))+
        (uRule w (L:ℝ) (fun x=>zFun c x+η x)-uRule w (L:ℝ) (zFun c)):=by ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (v_true_bias hd hM hs hw c hc L)
    (v_true_noise hd (v_weight_pos hw) L (zFun c) η hδ hη))

/-- Math Workspace anchor: h-d0b1fd5cd8a6d1a0
任意总维数d>0，真实混合Fourier系数类、最小指数s与实际临界方向条件jWeights，C₁=qConstant与C₂=2^(d−1)bPolyConstant固定pivot严格为正且与M、δ、L无关；真实无噪规则偏差≤C₁M(1+L)^(m−1)2^(−sL)、真实共同网格单值噪声≤C₂δ(1+L)^(d−1)，因此实际观察规则与归一积分的真实模误差≤两项之和。 -/
theorem v_joint_complete {d:ℕ}(hd:0<d){s w:Fin d→ℝ}(hs:∀ i,1<s i)
    (hw:jWeights s (jMinimum hd s) w):
    0<vC1 hd s w ∧ 0<vC2 w ∧
    (∀ M δ:ℝ,0≤M→0≤δ→∀ c:(Fin d→ℤ)→ℂ,hClass M s c→∀ L:ℕ,
      ∀ η:(Fin d→ℝ)→ℂ,(∀ x∈wGrid w (L:ℝ),‖η x‖≤δ)→
      ‖uRule w (L:ℝ) (zFun c)-zI (zFun c)‖≤vC1 hd s w*M*
        (1+(L:ℝ))^(jM s (jMinimum hd s)-1)*(2:ℝ)^(-jMinimum hd s*(L:ℝ)) ∧
      ‖uRule w (L:ℝ) (fun x=>zFun c x+η x)-uRule w (L:ℝ) (zFun c)‖≤
        vC2 w*δ*(1+(L:ℝ))^(d-1) ∧
      ‖uRule w (L:ℝ) (fun x=>zFun c x+η x)-zI (zFun c)‖≤
        vC1 hd s w*M*(1+(L:ℝ))^(jM s (jMinimum hd s)-1)*(2:ℝ)^(-jMinimum hd s*(L:ℝ))+
        vC2 w*δ*(1+(L:ℝ))^(d-1)):=by
  refine ⟨v_C1_pos hd hs hw,v_C2_pos (v_weight_pos hw),?_⟩
  intro M δ hM hδ c hc L η hη
  exact ⟨v_true_bias hd hM hs hw c hc L,v_true_noise hd (v_weight_pos hw) L (zFun c) η hδ hη,
    v_true_joint hd hM hs hw hδ c hc L η hη⟩

end
end MathLibrary.ApproximationTheory.WeightedSparseJointError
