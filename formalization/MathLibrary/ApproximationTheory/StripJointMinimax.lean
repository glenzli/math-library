import MathLibrary.ApproximationTheory.StripTruncationBound
import MathLibrary.ApproximationTheory.StripSamplingMinimax
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.StripJointMinimax
open MathLibrary.ApproximationTheory.StripMinimaxNoise
open MathLibrary.ApproximationTheory.StripSamplingMinimax
open MathLibrary.ApproximationTheory.StripTruncationBound
open scoped ENNReal
noncomputable section

def uK (M δ a:ℝ)(m:ℕ):ℕ:=if δ=0 then m-1 else min (m-1) ⌊yL M δ a⌋₊
def uJoint (M δ a b:ℝ)(m:ℕ):ℝ:=max (yRate M δ a b) (zRate M a b m)

theorem u_k_lt (M δ a:ℝ){m:ℕ}(hm:0<m):uK M δ a m<m:=by
  unfold uK
  split
  · omega
  · exact (min_le_left _ _).trans_lt (by omega)

theorem u_floor_le {M δ a:ℝ}(hδ:0<δ)(hδM:δ≤M)(ha:0<a)(m:ℕ):
    (uK M δ a m:ℝ)≤yL M δ a:=by
  have hL:0≤yL M δ a:=(y_sizes hδ hδM ha).1
  rw [uK,if_neg hδ.ne']
  exact (show ((min (m-1) ⌊yL M δ a⌋₊:ℕ):ℝ)≤(⌊yL M δ a⌋₊:ℕ) by exact_mod_cast min_le_right _ _).trans (Nat.floor_le hL)

theorem u_rate_amplified {M δ a b:ℝ}(hM:0<M)(hδ:0<δ)(ha:0<a):
    δ*Real.exp (b*yL M δ a)=yRate M δ a b:=by
  let L:=yL M δ a
  have hL:a*L=Real.log (M/δ):=by unfold L yL;field_simp [ha.ne']
  have hM':δ*Real.exp (a*L)=M:=by
    rw [hL,Real.exp_log (div_pos hM hδ)]
    field_simp [hδ.ne']
  rw [y_rate_identity hM hδ ha]
  change δ*Real.exp (b*L)=M*Real.exp (-(a-b)*L)
  calc
    _=δ*(Real.exp (a*L)*Real.exp (-(a-b)*L)):=by
      rw [←Real.exp_add,show a*L+ -(a-b)*L=b*L by ring]
    _=_:=by rw [←mul_assoc,hM']

theorem u_rate_zero {M a b:ℝ}(hb:0<b)(hba:b<a):
    yRate M 0 a b=0:=by
  rw [yRate,Real.zero_rpow (y_theta hb hba).1.ne',mul_zero]

theorem u_tail_cap (M a b:ℝ){m:ℕ}(hm:0<m):
    vTail M a b (m-1)=zRate M a b m:=by
  rw [vTail,zRate,show m-1+1=m by omega]
  rw [show -(a-b)*(m:ℝ)=-(m:ℝ)*(a-b) by ring]

theorem u_noise_le {M δ a b:ℝ}(hM:0<M)(hδ:0<δ)(hδM:δ≤M)(hb:0<b)(hba:b<a)(m:ℕ):
    vAmplified δ b (uK M δ a m)≤yRate M δ a b:=by
  rw [vAmplified,←u_rate_amplified hM hδ (hb.trans hba)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (u_floor_le hδ hδM (hb.trans hba) m) hb.le)) hδ.le

theorem u_tail_le {M δ a b:ℝ}(hM:0<M)(hδ:0<δ)(hb:0<b)(hba:b<a){m:ℕ}(hm:0<m):
    vTail M a b (uK M δ a m)≤uJoint M δ a b m:=by
  rw [uK,if_neg hδ.ne']
  by_cases hcap:m-1≤⌊yL M δ a⌋₊
  · rw [min_eq_left hcap,u_tail_cap M a b hm]
    exact le_max_right _ _
  · rw [min_eq_right (le_of_not_ge hcap),vTail]
    have hL:yL M δ a<((⌊yL M δ a⌋₊:ℕ):ℝ)+1:=Nat.lt_floor_add_one _
    have hE:-(a-b)*((⌊yL M δ a⌋₊+1:ℕ):ℝ)≤-(a-b)*yL M δ a:=by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hL.le (sub_nonneg.mpr hba.le)]
    calc
      _≤M*Real.exp (-(a-b)*yL M δ a):=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) hM.le
      _=yRate M δ a b:=(y_rate_identity hM hδ (hb.trans hba)).symm
      _≤uJoint M δ a b m:=le_max_left _ _

theorem u_zero_cutoff {M a b:ℝ}(hM:0≤M)(hb:0<b)(hba:b<a){m:ℕ}(hm:0<m):
    uK M 0 a m=m-1 ∧ uJoint M 0 a b m=zRate M a b m ∧
    vUpper M a b 0 (uK M 0 a m)=vC a b*zRate M a b m:=by
  have hZ:0≤zRate M a b m:=by unfold zRate;positivity
  have hK:uK M 0 a m=m-1:=by simp [uK]
  refine ⟨hK,?_,?_⟩
  · rw [uJoint,u_rate_zero hb hba,max_eq_right hZ]
  · rw [hK,vUpper,u_tail_cap M a b hm,vAmplified,zero_mul,add_zero]

theorem u_zero_noise_minimax {M a b:ℝ}(hM:0≤M)(hb:0<b)(hba:b<a){m:ℕ}(hm:0<m):
    ENNReal.ofReal (zRate M a b m)≤yMinimax M a b 0 (2*m) ∧
    yWorst M a b 0 (2*m) (vAlgorithm (2*m) (uK M 0 a m) b)≤ENNReal.ofReal (vC a b*zRate M a b m) ∧
    yMinimax M a b 0 (2*m)≤ENNReal.ofReal (vC a b*zRate M a b m):=by
  have H:=(u_zero_cutoff hM hb hba hm).2.2
  exact ⟨(z_sampling_lower hM hb hba le_rfl hm).2,
    by simpa only [H] using v_worst_upper hM (show (0:ℝ)≤0 from le_rfl) hb hba (u_k_lt M 0 a hm),
    by simpa only [H] using v_minimax_upper hM (show (0:ℝ)≤0 from le_rfl) hb hba (u_k_lt M 0 a hm)⟩

/-- Math Workspace anchor: h-01e92f797570943b
证明所选 K<m 与 K≤L，真实噪声放大界和两种截断分支，δ=0 时精确采样下界及更紧 C_ab 上界，δ=M 时 L=K=0、噪声率=M、第一项≤M且精确 minimax=M。 -/
theorem u_equal_noise {M a b:ℝ}(hM:0<M)(hb:0<b)(hba:b<a){m:ℕ}:
    yL M M a=0 ∧ uK M M a m=0 ∧ yRate M M a b=M ∧
    vTail M a b (uK M M a m)≤M ∧ yMinimax M a b M (2*m)=ENNReal.ofReal M:=by
  have hL:yL M M a=0:=by simp [yL,hM.ne']
  have hK:uK M M a m=0:=by simp [uK,hM.ne',hL]
  have hRate:yRate M M a b=M:=by rw [y_rate_identity hM hM (hb.trans hba),hL,mul_zero,Real.exp_zero,mul_one]
  have hCeil:yK M M a=0:=by simp [yK,hL]
  refine ⟨hL,hK,hRate,?_,?_⟩
  · rw [hK,vTail]
    have H:Real.exp (-(a-b)*((0+1:ℕ):ℝ))≤1:=Real.exp_le_one_iff.mpr (by norm_num;linarith)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left H hM.le
  · apply le_antisymm (y_minimax_zero_bound hM.le hba.le _)
    have H:=(y_noise_minimax hM hM le_rfl hb hba (2*m)).1
    simpa [hCeil] using H

theorem u_alg_upper {M δ a b:ℝ}(hM:0<M)(hδ:0≤δ)(hδM:δ≤M)(hb:0<b)(hba:b<a){m:ℕ}(hm:0<m):
    yWorst M a b δ (2*m) (vAlgorithm (2*m) (uK M δ a m) b)≤
      ENNReal.ofReal (2*vC a b*uJoint M δ a b m):=by
  have hC:0<vC a b:=(v_c_positive hb hba).2.2.2
  apply (v_worst_upper hM.le hδ hb hba (u_k_lt M δ a hm)).trans
  apply ENNReal.ofReal_le_ofReal
  by_cases hzero:δ=0
  · subst δ
    obtain ⟨_,hj,hu⟩:=u_zero_cutoff hM.le hb hba hm
    rw [hu,hj]
    have hZ:0≤zRate M a b m:=by unfold zRate;positivity
    nlinarith [mul_nonneg hC.le hZ]
  · have hδ':0<δ:=lt_of_le_of_ne hδ (Ne.symm hzero)
    have hT:=u_tail_le hM hδ' hb hba hm
    have hN: vAmplified δ b (uK M δ a m)≤uJoint M δ a b m:=
      (u_noise_le hM hδ' hδM hb hba m).trans (le_max_left _ _)
    unfold vUpper
    have h:=mul_le_mul_of_nonneg_left (add_le_add hT hN) hC.le
    nlinarith

theorem u_joint_lower {M δ a b:ℝ}(hM:0<M)(hδ:0≤δ)(hδM:δ≤M)(hb:0<b)(hba:b<a){m:ℕ}(hm:0<m):
    ENNReal.ofReal (Real.exp (-(a-b))*uJoint M δ a b m)≤yMinimax M a b δ (2*m):=by
  have hs:ENNReal.ofReal (zRate M a b m)≤yMinimax M a b δ (2*m):=(z_sampling_lower hM.le hb hba hδ hm).2
  have hz:0≤zRate M a b m:=by unfold zRate;positivity
  have he:Real.exp (-(a-b))≤1:=Real.exp_le_one_iff.mpr (by linarith)
  have hs':ENNReal.ofReal (Real.exp (-(a-b))*zRate M a b m)≤yMinimax M a b δ (2*m):=
    (ENNReal.ofReal_le_ofReal (by simpa only [one_mul] using mul_le_mul_of_nonneg_right he hz)).trans hs
  have hn:ENNReal.ofReal (Real.exp (-(a-b))*yRate M δ a b)≤yMinimax M a b δ (2*m):=by
    by_cases hzero:δ=0
    · subst δ
      rw [u_rate_zero hb hba,mul_zero,ENNReal.ofReal_zero]
      exact bot_le
    · exact (y_noise_minimax hM (lt_of_le_of_ne hδ (Ne.symm hzero)) hδM hb hba _).2.1
  unfold uJoint
  rcases le_total (yRate M δ a b) (zRate M a b m) with h|h
  · rw [max_eq_right h]
    exact hs'
  · rw [max_eq_left h]
    exact hn

/-- Math Workspace anchor: h-ceb15da75395e6e4
固定 0<b<a、M>0、0≤δ≤M、m>0，选择真实 K=min(m−1,⌊log(M/δ)/a⌋) 或 δ=0 时 m−1，得到原联合 minimax 率下界 exp(−(a−b)) J 和上界 2C_ab J，J=max(M^(1−θ)δ^θ,M exp(−m(a−b)))。 -/
theorem u_joint_minimax {M δ a b:ℝ}(hM:0<M)(hδ:0≤δ)(hδM:δ≤M)(hb:0<b)(hba:b<a){m:ℕ}(hm:0<m):
    ENNReal.ofReal (Real.exp (-(a-b))*uJoint M δ a b m)≤yMinimax M a b δ (2*m) ∧
    yMinimax M a b δ (2*m)≤ENNReal.ofReal (2*vC a b*uJoint M δ a b m):=by
  refine ⟨u_joint_lower hM hδ hδM hb hba hm,?_⟩
  unfold yMinimax
  exact (iInf_le _ (vAlgorithm (2*m) (uK M δ a m) b)).trans (u_alg_upper hM hδ hδM hb hba hm)

end
end MathLibrary.ApproximationTheory.StripJointMinimax
