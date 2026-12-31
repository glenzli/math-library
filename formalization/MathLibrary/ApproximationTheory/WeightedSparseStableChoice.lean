import MathLibrary.ApproximationTheory.WeightedSparseJointError
import MathLibrary.ApproximationTheory.SparseBudgetCertificate

namespace MathLibrary.ApproximationTheory.WeightedSparseStableChoice
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.AnisotropicMixedDifference
open MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
open MathLibrary.ApproximationTheory.WeightedSparseCombination
open MathLibrary.ApproximationTheory.WeightedSparseGridNoise
open MathLibrary.ApproximationTheory.WeightedSparseJointError
open MathLibrary.ApproximationTheory.SparseBudgetCertificate
open Set Function
open scoped BigOperators Classical
noncomputable section

def rChoice {d:ℕ}(hd:0<d)(s:Fin d→ℝ)(M δ:ℝ):ℕ:=eChoice (jMinimum hd s) M δ
def rScale {d:ℕ}(hd:0<d)(s:Fin d→ℝ):ℝ:=eScale 1 (jMinimum hd s)
def rC {d:ℕ}(hd:0<d)(s w:Fin d→ℝ):ℝ:=
  (vC1 hd s w+vC2 w)*(rScale hd s)^(d-1)

theorem r_m_le (d:ℕ)(s:Fin d→ℝ)(t:ℝ):jM s t≤d:=by
  unfold jM
  exact (Finset.card_le_univ (jCritical s t)).trans_eq (Fintype.card_fin d)

theorem r_choice_eq {d:ℕ}(hd:0<d)(s:Fin d→ℝ)(M δ:ℝ):
    rChoice hd s M δ=⌈Real.log (M/δ)/(jMinimum hd s*Real.log 2)⌉₊:=rfl

theorem r_choice_decay {d:ℕ}(hd:0<d){s:Fin d→ℝ}(hs:∀ i,1<s i){M δ:ℝ}
    (hδ:0<δ)(hM:δ<M):
    M*(2:ℝ)^(-jMinimum hd s*(rChoice hd s M δ:ℝ))≤δ:=
  e_choice_decay (j_min_gt_one hd hs) hδ hM

theorem r_C_pos {d:ℕ}(hd:0<d){s w:Fin d→ℝ}(hs:∀ i,1<s i)
    (hw:jWeights s (jMinimum hd s) w):0<rC hd s w:=by
  unfold rC rScale
  exact mul_pos (add_pos (v_C1_pos hd hs hw) (v_C2_pos (v_weight_pos hw)))
    (pow_pos (e_scale_pos 1 (j_min_gt_one hd hs)) _)

theorem r_choice_bias {d:ℕ}(hd:0<d){s w:Fin d→ℝ}(hs:∀ i,1<s i)
    (hw:jWeights s (jMinimum hd s) w){M δ:ℝ}(hδ:0<δ)(hM:δ<M):
    vBias hd s w M (rChoice hd s M δ)≤
      vC1 hd s w*δ*(1+(rChoice hd s M δ:ℝ))^(jM s (jMinimum hd s)-1):=by
  have hC:=v_C1_pos hd hs hw
  calc
    _=(vC1 hd s w*(1+(rChoice hd s M δ:ℝ))^(jM s (jMinimum hd s)-1))*
      (M*(2:ℝ)^(-jMinimum hd s*(rChoice hd s M δ:ℝ))):=by unfold vBias;ring
    _≤(vC1 hd s w*(1+(rChoice hd s M δ:ℝ))^(jM s (jMinimum hd s)-1))*δ:=
      mul_le_mul_of_nonneg_left (r_choice_decay hd hs hδ hM) (by positivity)
    _=_:=by ring

theorem r_level_bound {d:ℕ}(hd:0<d){s:Fin d→ℝ}(hs:∀ i,1<s i){M δ:ℝ}
    (hδ:0<δ)(hM:δ<M):
    1+(rChoice hd s M δ:ℝ)≤rScale hd s*(1+Real.log (M/δ)):=by
  have H:=e_level_bound 1 (j_min_gt_one hd hs) hδ hM
  simpa only [rChoice,rScale,Nat.cast_add,Nat.cast_one,add_comm] using H

theorem r_choice_cert {d:ℕ}(hd:0<d){s w:Fin d→ℝ}(hs:∀ i,1<s i)
    (hw:jWeights s (jMinimum hd s) w){M δ:ℝ}(hδ:0<δ)(hM:δ<M):
    vCert hd s w M δ (rChoice hd s M δ)≤rC hd s w*δ*(1+Real.log (M/δ))^(d-1):=by
  let L:=rChoice hd s M δ
  have hC1:=v_C1_pos hd hs hw
  have hC2:=v_C2_pos (v_weight_pos hw)
  have hpow:(1+(L:ℝ))^(jM s (jMinimum hd s)-1)≤(1+(L:ℝ))^(d-1):=
    pow_le_pow_right₀ (by have h:=Nat.cast_nonneg (α:=ℝ) L;linarith : (1:ℝ)≤1+(L:ℝ))
      (Nat.sub_le_sub_right (r_m_le d s (jMinimum hd s)) 1)
  have h1:vBias hd s w M L≤vC1 hd s w*δ*(1+(L:ℝ))^(d-1):=
    (r_choice_bias hd hs hw hδ hM).trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have h2:(1+(L:ℝ))^(d-1)≤(rScale hd s*(1+Real.log (M/δ)))^(d-1):=
    pow_le_pow_left₀ (by positivity) (r_level_bound hd hs hδ hM) _
  change vBias hd s w M L+vNoise w δ L≤_
  calc
    _≤vC1 hd s w*δ*(1+(L:ℝ))^(d-1)+vC2 w*δ*(1+(L:ℝ))^(d-1):=
      add_le_add h1 (le_refl _)
    _=(vC1 hd s w+vC2 w)*δ*(1+(L:ℝ))^(d-1):=by ring
    _≤(vC1 hd s w+vC2 w)*δ*(rScale hd s*(1+Real.log (M/δ)))^(d-1):=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _=_:=by unfold rC;rw [mul_pow];ring

theorem r_true_rate {d:ℕ}(hd:0<d){s w:Fin d→ℝ}(hs:∀ i,1<s i)
    (hw:jWeights s (jMinimum hd s) w){M δ:ℝ}(hδ:0<δ)(hM:δ<M)
    (c:(Fin d→ℤ)→ℂ)(hc:hClass M s c)(η:(Fin d→ℝ)→ℂ)
    (hη:∀ x∈wGrid w (rChoice hd s M δ:ℝ),‖η x‖≤δ):
    ‖uRule w (rChoice hd s M δ:ℝ) (fun x=>zFun c x+η x)-zI (zFun c)‖≤
      rC hd s w*δ*(1+Real.log (M/δ))^(d-1):=
  (v_true_joint hd (hδ.trans hM).le hs hw hδ.le c hc (rChoice hd s M δ) η hη).trans
    (r_choice_cert hd hs hw hδ hM)

/-- Math Workspace anchor: h-1112c717ee3a2bab
不受节点预算限制，固定d、指数和带权规则，真实保守层级L=ceil(log(M/δ)/(s log2))，0<δ<M时M·2^(−sL)≤δ，偏差项至多C₁δ(1+L)^(m−1)，噪声项恰证书C₂δ(1+L)^(d−1)；固定m≤d以及实际ceil对数上界给显式正常数R，实际综合证书及真实观察−积分误差均≤Rδ(1+log(M/δ))^(d−1)，对所有0<δ<M统一成立。 -/
theorem r_conservative_complete {d:ℕ}(hd:0<d){s w:Fin d→ℝ}(hs:∀ i,1<s i)
    (hw:jWeights s (jMinimum hd s) w):
    0<rC hd s w ∧
    (∀ M δ:ℝ,0<δ→δ<M→
      rChoice hd s M δ=⌈Real.log (M/δ)/(jMinimum hd s*Real.log 2)⌉₊ ∧
      M*(2:ℝ)^(-jMinimum hd s*(rChoice hd s M δ:ℝ))≤δ ∧
      vBias hd s w M (rChoice hd s M δ)≤
        vC1 hd s w*δ*(1+(rChoice hd s M δ:ℝ))^(jM s (jMinimum hd s)-1) ∧
      vNoise w δ (rChoice hd s M δ)=vC2 w*δ*(1+(rChoice hd s M δ:ℝ))^(d-1) ∧
      vCert hd s w M δ (rChoice hd s M δ)≤rC hd s w*δ*(1+Real.log (M/δ))^(d-1) ∧
      (∀ c:(Fin d→ℤ)→ℂ,hClass M s c→∀ η:(Fin d→ℝ)→ℂ,
        (∀ x∈wGrid w (rChoice hd s M δ:ℝ),‖η x‖≤δ)→
        ‖uRule w (rChoice hd s M δ:ℝ) (fun x=>zFun c x+η x)-zI (zFun c)‖≤
          rC hd s w*δ*(1+Real.log (M/δ))^(d-1))):=
  ⟨r_C_pos hd hs hw,fun M δ hδ hM=>⟨r_choice_eq hd s M δ,r_choice_decay hd hs hδ hM,
    r_choice_bias hd hs hw hδ hM,rfl,r_choice_cert hd hs hw hδ hM,r_true_rate hd hs hw hδ hM⟩⟩

end
end MathLibrary.ApproximationTheory.WeightedSparseStableChoice
