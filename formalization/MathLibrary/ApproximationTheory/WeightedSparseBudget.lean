import MathLibrary.ApproximationTheory.WeightedSparseJointError
import MathLibrary.ApproximationTheory.WeightedSparseMergedGain

namespace MathLibrary.ApproximationTheory.WeightedSparseBudget
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.AnisotropicMixedDifference
open MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
open MathLibrary.ApproximationTheory.AnisotropicWeightedGrid
open MathLibrary.ApproximationTheory.WeightedSparseCombination
open MathLibrary.ApproximationTheory.WeightedSparseGridNoise
open MathLibrary.ApproximationTheory.WeightedSparseMergedGain
open MathLibrary.ApproximationTheory.WeightedSparseJointError
open Set Function
open scoped BigOperators Classical
noncomputable section

def pN {d:ℕ}(w:Fin d→ℝ)(L:ℕ):ℕ:=(wGrid w (L:ℝ)).card
def pFeasible {d:ℕ}(w:Fin d→ℝ)(P:ℕ):Finset ℕ:=
  (Finset.range (P+1)).filter (fun L=>pN w L≤P)
def pSharpCert {d:ℕ}(hd:0<d)(s w:Fin d→ℝ)(M δ:ℝ)(L:ℕ):ℝ:=
  vBias hd s w M L+δ*xGain w (L:ℝ)

theorem p_N_bridge {d:ℕ}{w:Fin d→ℝ}(hw:∀ i,1≤w i)(L:ℕ):pN w L=aN w L:=by
  rw [pN,aN,w_grid_bridge hw]

theorem p_count_exact {d:ℕ}{w:Fin d→ℝ}(hw:∀ i,1≤w i)(L:ℕ):
    pN w L=∑ l∈uIndex w (L:ℝ),∏ i,rHn (l i):=by
  rw [p_N_bridge hw,a_grid_exact_count hw,u_index_bridge hw]

theorem p_count_mono {d:ℕ}{w:Fin d→ℝ}(hw:∀ i,1≤w i):Monotone (pN w):=by
  intro L K h
  rw [p_N_bridge hw,p_N_bridge hw]
  exact Finset.card_le_card (a_grid_nondecreasing hw h)

theorem p_count_exponential {d:ℕ}(hd:0<d){s w:Fin d→ℝ}
    (hw:jWeights s (jMinimum hd s) w)(L:ℕ):
    2^L≤pN w L:=by
  obtain ⟨i,hi⟩:=j_min_attain hd s
  have hwi:w i=1:=hw.1 i ((j_critical_mem s _ i).mpr hi)
  let l:Fin d→ℕ:=fun j=>if j=i then L else 0
  have hlevel:mLevel l=L:=by
    unfold mLevel l
    rw [Finset.sum_ite_eq'];simp
  have hcost:jCost w l=(L:ℝ):=by
    unfold jCost
    rw [Finset.sum_eq_single i]
    · simp [l,hwi]
    · intro j _ hj
      simp [l,hj]
    · simp
  have hmem:l∈uIndex w (L:ℝ):=(u_index_mem (v_weight_pos hw) (Nat.cast_nonneg L) l).mpr hcost.le
  have H:=Finset.card_le_card (w_grid_sub hmem)
  rw [r_tensor_card,hlevel] at H
  exact H

theorem p_count_zero {d:ℕ}{w:Fin d→ℝ}(hw:∀ i,1≤w i):pN w 0=1:=by
  have hIndex:jIndex w 0={0}:=by
    ext l
    constructor
    · intro hl
      apply Finset.mem_singleton.mpr
      have H:mLevel l≤0:=by
        have HH: (mLevel l:ℝ)≤(0:ℕ):=(j_level_le_cost hw l).trans ((j_index_mem hw 0 l).mp hl)
        exact_mod_cast HH
      funext i
      exact Nat.eq_zero_of_le_zero ((o_level_coordinate l i).trans H)
    · intro hl
      rw [Finset.mem_singleton.mp hl]
      exact j_index_zero hw 0
  rw [p_N_bridge hw,a_grid_exact_count hw,hIndex,Finset.sum_singleton]
  simp [rHn]

theorem p_feasible_mem {d:ℕ}(hd:0<d){s w:Fin d→ℝ}(hw:jWeights s (jMinimum hd s) w)(P L:ℕ):
    L∈pFeasible w P↔pN w L≤P:=by
  simp only [pFeasible,Finset.mem_filter,Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    have H:L<2^L:=Nat.lt_pow_self (by decide)
    have hN:=p_count_exponential hd hw L
    exact ⟨by omega,h⟩

theorem p_feasible_nonempty {d:ℕ}(hd:0<d){s w:Fin d→ℝ}
    (hw:jWeights s (jMinimum hd s) w){P:ℕ}(hP:0<P):(pFeasible w P).Nonempty:=by
  exact ⟨0,(p_feasible_mem hd hw P 0).mpr (by rw [p_count_zero (j_weight_ge_one hw)];omega)⟩

theorem p_no_budget_zero {d:ℕ}(hd:0<d){s w:Fin d→ℝ}
    (hw:jWeights s (jMinimum hd s) w):pFeasible w 0=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro L hL
  have H: pN w L≤0:=(p_feasible_mem hd hw 0 L).mp hL
  have hN:=p_count_exponential hd hw L
  have hpos:0<(2:ℕ)^L:=by positivity
  omega

theorem p_min_certificate {d:ℕ}(hd:0<d){s w:Fin d→ℝ}
    (hw:jWeights s (jMinimum hd s) w){P:ℕ}(hP:0<P)(F:ℕ→ℝ):
    ∃ L:ℕ,pN w L≤P ∧ ∀ K:ℕ,pN w K≤P→F L≤F K:=by
  obtain ⟨L,hL,hmin⟩:=Finset.exists_min_image (pFeasible w P) F (p_feasible_nonempty hd hw hP)
  exact ⟨L,(p_feasible_mem hd hw P L).mp hL,fun K hK=>hmin K ((p_feasible_mem hd hw P K).mpr hK)⟩

theorem p_sharp_noise_le {d:ℕ}(hd:0<d){w:Fin d→ℝ}(hw:∀ i,0<w i)
    (L:ℕ){δ:ℝ}(hδ:0≤δ):δ*xGain w (L:ℝ)≤vNoise w δ L:=by
  let f:(Fin d→ℝ)→ℂ:=fun _=>0
  have H:=v_true_noise hd hw L f (xNoise w (L:ℝ) δ) hδ
    (fun x _=>(x_noise_norm w (L:ℝ) hδ x).le)
  rw [x_noise_attained w (L:ℝ) f hδ] at H
  exact H

theorem p_sharp_cert_le {d:ℕ}(hd:0<d){s w:Fin d→ℝ}(hw:∀ i,0<w i)
    (M:ℝ){δ:ℝ}(hδ:0≤δ)(L:ℕ):pSharpCert hd s w M δ L≤vCert hd s w M δ L:=
  add_le_add le_rfl (p_sharp_noise_le hd hw L hδ)

theorem p_true_sharp {d:ℕ}(hd:0<d){M δ:ℝ}{s w:Fin d→ℝ}(hM:0≤M)(hs:∀ i,1<s i)
    (hw:jWeights s (jMinimum hd s) w)
    (c:(Fin d→ℤ)→ℂ)(hc:hClass M s c)(L:ℕ)
    (η:(Fin d→ℝ)→ℂ)(hη:∀ x∈wGrid w (L:ℝ),‖η x‖≤δ):
    ‖uRule w (L:ℝ) (fun x=>zFun c x+η x)-zI (zFun c)‖≤pSharpCert hd s w M δ L:=by
  have he:uRule w (L:ℝ) (fun x=>zFun c x+η x)-zI (zFun c)=
      (uRule w (L:ℝ) (zFun c)-zI (zFun c))+
        (uRule w (L:ℝ) (fun x=>zFun c x+η x)-uRule w (L:ℝ) (zFun c)):=by ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (v_true_bias hd hM hs hw c hc L)
    (x_noise_upper w (L:ℝ) (zFun c) η hη))

/-- Math Workspace anchor: h-4e0bf71b92fa7b73
C₁,C₂只依赖固定数学参数且严格为正，实际共同加权网格点数pN为差层精确计数、随层级非减；临界权重1的实际轴张量提供2^L≤pN且零层一点，故正预算所有可行整数层有限非空（零预算无解），原综合证书和真实共享节点权重绝对和替换成的锐证书均有全可行最小层。真实合并噪声达到δΣ|aₓ|，锐证书总误差上界且不大于原证书。 -/
theorem p_budget_complete {d:ℕ}(hd:0<d){s w:Fin d→ℝ}(hs:∀ i,1<s i)
    (hw:jWeights s (jMinimum hd s) w){M δ:ℝ}(hM:0≤M)(hδ:0≤δ)
    (c:(Fin d→ℤ)→ℂ)(hc:hClass M s c):
    0<vC1 hd s w ∧ 0<vC2 w ∧
    (∀ L:ℕ,pN w L=∑ l∈uIndex w (L:ℝ),∏ i,rHn (l i)) ∧
    Monotone (pN w) ∧ pFeasible w 0=∅ ∧
    (∀ P L:ℕ,L∈pFeasible w P↔pN w L≤P) ∧
    (∀ P:ℕ,0<P→∃ L:ℕ,pN w L≤P ∧ ∀ K:ℕ,pN w K≤P→vCert hd s w M δ L≤vCert hd s w M δ K) ∧
    (∀ P:ℕ,0<P→∃ L:ℕ,pN w L≤P ∧ ∀ K:ℕ,pN w K≤P→pSharpCert hd s w M δ L≤pSharpCert hd s w M δ K) ∧
    (∀ L:ℕ,IsGreatest (xErrors w (L:ℝ) (zFun c) δ)
      (δ*∑ x∈wGrid w (L:ℝ),|xWeight w (L:ℝ) x|)) ∧
    (∀ L:ℕ,pSharpCert hd s w M δ L≤vCert hd s w M δ L) ∧
    (∀ L:ℕ,∀ η:(Fin d→ℝ)→ℂ,(∀ x∈wGrid w (L:ℝ),‖η x‖≤δ)→
      ‖uRule w (L:ℝ) (fun x=>zFun c x+η x)-zI (zFun c)‖≤pSharpCert hd s w M δ L):=
  ⟨v_C1_pos hd hs hw,v_C2_pos (v_weight_pos hw),p_count_exact (j_weight_ge_one hw),
    p_count_mono (j_weight_ge_one hw),p_no_budget_zero hd hw,p_feasible_mem hd hw,
    fun _ hP=>p_min_certificate hd hw hP (vCert hd s w M δ),
    fun _ hP=>p_min_certificate hd hw hP (pSharpCert hd s w M δ),
    fun L=>x_error_maximum w (L:ℝ) (zFun c) hδ,
    p_sharp_cert_le hd (v_weight_pos hw) M hδ,
    fun L η hη=>p_true_sharp hd hM hs hw c hc L η hη⟩

end
end MathLibrary.ApproximationTheory.WeightedSparseBudget
