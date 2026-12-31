import MathLibrary.ApproximationTheory.WeightedSparseStableChoice
import MathLibrary.ApproximationTheory.WeightedSparseBudget
import MathLibrary.ApproximationTheory.AnisotropicThreeDirection

namespace MathLibrary.ApproximationTheory.WeightedSparseNumericChoice
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.AnisotropicMixedDifference
open MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
open MathLibrary.ApproximationTheory.AnisotropicWeightedGrid
open MathLibrary.ApproximationTheory.AnisotropicThreeDirection
open MathLibrary.ApproximationTheory.WeightedSparseCombination
open MathLibrary.ApproximationTheory.WeightedSparseGridNoise
open MathLibrary.ApproximationTheory.WeightedSparseMergedGain
open MathLibrary.ApproximationTheory.WeightedSparseJointError
open MathLibrary.ApproximationTheory.WeightedSparseStableChoice
open MathLibrary.ApproximationTheory.WeightedSparseBudget
open MathLibrary.ApproximationTheory.SparseBudgetCertificate
open Set Function
open scoped BigOperators Classical
noncomputable section

def gDelta:ℝ:=1/1048576
def gC1:ℝ:=vC1 (by decide:0<3) vS1 vW1
def gC2:ℝ:=vC2 vW1

theorem g_delta_pos:0<gDelta:=by norm_num [gDelta]
theorem g_delta_lt_one:gDelta<1:=by norm_num [gDelta]
theorem g_delta_rpow:gDelta=(2:ℝ)^(-20:ℝ):=by
  rw [show (-20:ℝ)=-(20:ℝ) by norm_num,Real.rpow_neg (by norm_num),show (20:ℝ)=((20:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  norm_num [gDelta]

theorem g_weight_valid:jWeights vS1 (jMinimum (by decide:0<3) vS1) vW1:=by
  rw [v_s1_min]
  exact v_weights1

theorem g_C_pos:0<gC1 ∧ 0<gC2:=
  ⟨v_C1_pos (by decide) v_s1_gt_one g_weight_valid,v_C2_pos (v_weight_pos g_weight_valid)⟩

theorem g_level_ten:rChoice (by decide:0<3) vS1 1 gDelta=10:=by
  unfold rChoice
  rw [v_s1_min]
  unfold eChoice
  rw [show (1:ℝ)/gDelta=(2:ℝ)^20 by norm_num [gDelta],Real.log_pow]
  have hLog:Real.log 2≠0:=(Real.log_pos (by norm_num)).ne'
  have H:((20:ℕ):ℝ)*Real.log 2/(2*Real.log 2)=((10:ℕ):ℝ):=by
    field_simp [hLog]
    norm_num
  rw [H,Nat.ceil_natCast]

theorem g_bias_ten:vBias (by decide:0<3) vS1 vW1 1
    (rChoice (by decide:0<3) vS1 1 gDelta)=gC1*gDelta:=by
  rw [g_level_ten]
  unfold vBias gC1
  rw [v_s1_min,v_m1]
  simp only [mul_one,Nat.sub_self,pow_zero,Nat.cast_ofNat]
  rw [show -(2:ℝ)*10= -20 by norm_num,←g_delta_rpow]

theorem g_noise_ten:vNoise vW1 gDelta (rChoice (by decide:0<3) vS1 1 gDelta)=121*gC2*gDelta:=by
  rw [g_level_ten]
  unfold vNoise gC2
  have H:(1+(10:ℝ))^(3-1:ℕ)=121:=by norm_num
  change vC2 vW1*gDelta*(1+(10:ℝ))^(3-1:ℕ)=121*vC2 vW1*gDelta
  rw [H]
  ring

theorem g_certificate_ten:vCert (by decide:0<3) vS1 vW1 1 gDelta
    (rChoice (by decide:0<3) vS1 1 gDelta)=(gC1+121*gC2)*(2:ℝ)^(-20:ℝ):=by
  rw [vCert,g_bias_ten,g_noise_ten,←g_delta_rpow]
  ring

theorem g_actual_error (c:(Fin 3→ℤ)→ℂ)(hc:hClass 1 vS1 c)(η:(Fin 3→ℝ)→ℂ)
    (hη:∀ x∈wGrid vW1 10,‖η x‖≤gDelta):
    ‖uRule vW1 10 (fun x=>zFun c x+η x)-zI (zFun c)‖≤(gC1+121*gC2)*(2:ℝ)^(-20:ℝ):=by
  have H:=v_true_joint (by decide:0<3) (by norm_num:0≤(1:ℝ)) v_s1_gt_one g_weight_valid
    g_delta_pos.le c hc (rChoice (by decide:0<3) vS1 1 gDelta) η
    (by rw [g_level_ten];exact hη)
  rw [g_certificate_ten,g_level_ten] at H
  exact H

theorem g_variable_certificate {δ:ℝ}(hδ:0<δ)(h1:δ<1):
    vCert (by decide:0<3) vS1 vW1 1 δ (rChoice (by decide:0<3) vS1 1 δ)≤
    rC (by decide:0<3) vS1 vW1*δ*(1+Real.log (1/δ))^2:=by
  exact r_choice_cert (by decide) v_s1_gt_one g_weight_valid hδ h1

theorem g_variable_actual {δ:ℝ}(hδ:0<δ)(h1:δ<1)(c:(Fin 3→ℤ)→ℂ)(hc:hClass 1 vS1 c)
    (η:(Fin 3→ℝ)→ℂ)(hη:∀ x∈wGrid vW1 (rChoice (by decide:0<3) vS1 1 δ:ℝ),‖η x‖≤δ):
    ‖uRule vW1 (rChoice (by decide:0<3) vS1 1 δ:ℝ) (fun x=>zFun c x+η x)-zI (zFun c)‖≤
    rC (by decide:0<3) vS1 vW1*δ*(1+Real.log (1/δ))^2:=
  r_true_rate (by decide) v_s1_gt_one g_weight_valid hδ h1 c hc η hη

theorem g_downward (L:ℕ)(a b:Fin 3→ℕ)(hb:b∈uIndex vW1 (L:ℝ))(h:∀ i,a i≤b i):
    a∈uIndex vW1 (L:ℝ):=
  u_index_downward (v_weight_pos g_weight_valid) (Nat.cast_nonneg L) hb h

theorem g_budget {P:ℕ}(hP:0<P):
    (∃ L:ℕ,pN vW1 L≤P ∧ ∀ K:ℕ,pN vW1 K≤P→
      vCert (by decide:0<3) vS1 vW1 1 gDelta L≤vCert (by decide:0<3) vS1 vW1 1 gDelta K) ∧
    (∃ L:ℕ,pN vW1 L≤P ∧ ∀ K:ℕ,pN vW1 K≤P→
      pSharpCert (by decide:0<3) vS1 vW1 1 gDelta L≤pSharpCert (by decide:0<3) vS1 vW1 1 gDelta K):=
  ⟨p_min_certificate (by decide) g_weight_valid hP _,p_min_certificate (by decide) g_weight_valid hP _⟩

/-- Math Workspace anchor: h-684587c7cbbd132c
完整配答5：真实Fin3指数(2,3,5)/权重(1,5/4,2)，最小指数2、唯一临界方向、m=1且高平滑两轴严格权重间隙；M=1、δ精确2^(−20)，实际对数ceil层10，实际偏差证书C₁δ、噪声证书121C₂δ，实际联合误差上界(C₁+121C₂)2^(−20)，且δ变量真实联合上界O(δ(1+log(1/δ))²)。固定预算真实差层计数、向下封闭、非减与有限全可行层，普通/真实合并L1锐证书均可取最小，且锐证书不大于原；合并实际最大噪声。 -/
theorem g_ex5:
    vS1= ![2,3,5] ∧ vW1= ![1,5/4,2] ∧
    jMinimum (by decide:0<3) vS1=2 ∧ jCritical vS1 2=({0}:Finset (Fin 3)) ∧ jM vS1 2=1 ∧
    jWeights vS1 (jMinimum (by decide:0<3) vS1) vW1 ∧
    (1:ℝ)<5/4 ∧ (5/4:ℝ)<3/2 ∧ (1:ℝ)<2 ∧ (2:ℝ)<5/2 ∧
    0<gC1 ∧ 0<gC2 ∧ gDelta=(2:ℝ)^(-20:ℝ) ∧ 0<gDelta ∧ gDelta<1 ∧
    rChoice (by decide:0<3) vS1 1 gDelta=10 ∧
    vBias (by decide:0<3) vS1 vW1 1 (rChoice (by decide:0<3) vS1 1 gDelta)=gC1*gDelta ∧
    vNoise vW1 gDelta (rChoice (by decide:0<3) vS1 1 gDelta)=121*gC2*gDelta ∧
    vCert (by decide:0<3) vS1 vW1 1 gDelta (rChoice (by decide:0<3) vS1 1 gDelta)=
      (gC1+121*gC2)*(2:ℝ)^(-20:ℝ) ∧
    (∀ c:(Fin 3→ℤ)→ℂ,hClass 1 vS1 c→∀ η:(Fin 3→ℝ)→ℂ,
      (∀ x∈wGrid vW1 10,‖η x‖≤gDelta)→
      ‖uRule vW1 10 (fun x=>zFun c x+η x)-zI (zFun c)‖≤(gC1+121*gC2)*(2:ℝ)^(-20:ℝ)) ∧
    0<rC (by decide:0<3) vS1 vW1 ∧
    (∀ δ:ℝ,0<δ→δ<1→vCert (by decide:0<3) vS1 vW1 1 δ (rChoice (by decide:0<3) vS1 1 δ)≤
      rC (by decide:0<3) vS1 vW1*δ*(1+Real.log (1/δ))^2) ∧
    (∀ δ:ℝ,0<δ→δ<1→∀ c:(Fin 3→ℤ)→ℂ,hClass 1 vS1 c→∀ η:(Fin 3→ℝ)→ℂ,
      (∀ x∈wGrid vW1 (rChoice (by decide:0<3) vS1 1 δ:ℝ),‖η x‖≤δ)→
      ‖uRule vW1 (rChoice (by decide:0<3) vS1 1 δ:ℝ) (fun x=>zFun c x+η x)-zI (zFun c)‖≤
        rC (by decide:0<3) vS1 vW1*δ*(1+Real.log (1/δ))^2) ∧
    (∀ L:ℕ,pN vW1 L=∑ l∈uIndex vW1 (L:ℝ),∏ i,rHn (l i)) ∧
    (∀ (L:ℕ) (a b:Fin 3→ℕ),b∈uIndex vW1 (L:ℝ)→(∀ i,a i≤b i)→a∈uIndex vW1 (L:ℝ)) ∧
    Monotone (pN vW1) ∧
    (∀ P L:ℕ,L∈pFeasible vW1 P↔pN vW1 L≤P) ∧
    (∀ P:ℕ,0<P→∃ L:ℕ,pN vW1 L≤P ∧ ∀ K:ℕ,pN vW1 K≤P→
      vCert (by decide:0<3) vS1 vW1 1 gDelta L≤vCert (by decide:0<3) vS1 vW1 1 gDelta K) ∧
    (∀ P:ℕ,0<P→∃ L:ℕ,pN vW1 L≤P ∧ ∀ K:ℕ,pN vW1 K≤P→
      pSharpCert (by decide:0<3) vS1 vW1 1 gDelta L≤pSharpCert (by decide:0<3) vS1 vW1 1 gDelta K) ∧
    (∀ L:ℕ,pSharpCert (by decide:0<3) vS1 vW1 1 gDelta L≤vCert (by decide:0<3) vS1 vW1 1 gDelta L) ∧
    (∀ L:ℕ,∀ f:(Fin 3→ℝ)→ℂ,IsGreatest (xErrors vW1 (L:ℝ) f gDelta)
      (gDelta*∑ x∈wGrid vW1 (L:ℝ),|xWeight vW1 (L:ℝ) x|)):=by
  refine ⟨rfl,rfl,v_s1_min,v_crit1,v_m1,g_weight_valid,by norm_num,by norm_num,by norm_num,by norm_num,
    g_C_pos.1,g_C_pos.2,g_delta_rpow,g_delta_pos,g_delta_lt_one,g_level_ten,g_bias_ten,g_noise_ten,g_certificate_ten,
    g_actual_error,r_C_pos (by decide) v_s1_gt_one g_weight_valid,
    fun _ hδ h1=>g_variable_certificate hδ h1,fun _ hδ h1=>g_variable_actual hδ h1,
    p_count_exact (j_weight_ge_one g_weight_valid),g_downward,p_count_mono (j_weight_ge_one g_weight_valid),
    p_feasible_mem (by decide) g_weight_valid,fun _ hP=>(g_budget hP).1,fun _ hP=>(g_budget hP).2,
    p_sharp_cert_le (by decide) (v_weight_pos g_weight_valid) 1 g_delta_pos.le,
    fun L f=>x_error_maximum vW1 (L:ℝ) f g_delta_pos.le⟩

end
end MathLibrary.ApproximationTheory.WeightedSparseNumericChoice
