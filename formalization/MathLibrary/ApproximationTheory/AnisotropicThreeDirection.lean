-- Static Ch73 Exercise5 complete two-case numeric comparison.
import MathLibrary.ApproximationTheory.AnisotropicSharpRate

namespace MathLibrary.ApproximationTheory.AnisotropicThreeDirection
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakGridLower
open MathLibrary.ApproximationTheory.SparseWorstRate
open MathLibrary.ApproximationTheory.SparseCostRate
open MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
open MathLibrary.ApproximationTheory.AnisotropicWeightedGrid
open MathLibrary.ApproximationTheory.AnisotropicGeometricRate
open MathLibrary.ApproximationTheory.AnisotropicSharpRate
open Set Function
open scoped BigOperators Classical
noncomputable section

def vS1 : Fin 3→ℝ:=![2,3,5]
def vW1 : Fin 3→ℝ:=![1,5/4,2]
def vS2 : Fin 3→ℝ:=![2,3,2]
def vW2 : Fin 3→ℝ:=![1,5/4,1]

theorem v_s1_gt_one:∀ i,1<vS1 i:=by
  intro i
  fin_cases i <;> norm_num [vS1]
theorem v_s2_gt_one:∀ i,1<vS2 i:=by
  intro i
  fin_cases i <;> norm_num [vS2]

theorem v_s1_min:jMinimum (by decide:0<3) vS1=2:=by
  have hlo:∀ i,2≤vS1 i:=by
    intro i
    fin_cases i <;> norm_num [vS1]
  obtain ⟨i,hi⟩:=j_min_attain (by decide:0<3) vS1
  have h1:2≤jMinimum (by decide:0<3) vS1:=hi ▸ hlo i
  have h2:=j_min_le (by decide:0<3) vS1 0
  norm_num [vS1] at h2
  exact le_antisymm h2 h1

theorem v_s2_min:jMinimum (by decide:0<3) vS2=2:=by
  have hlo:∀ i,2≤vS2 i:=by
    intro i
    fin_cases i <;> norm_num [vS2]
  obtain ⟨i,hi⟩:=j_min_attain (by decide:0<3) vS2
  have h1:2≤jMinimum (by decide:0<3) vS2:=hi ▸ hlo i
  have h2:=j_min_le (by decide:0<3) vS2 0
  norm_num [vS2] at h2
  exact le_antisymm h2 h1

theorem v_crit1:jCritical vS1 2=({0}:Finset (Fin 3)):=by
  ext i
  rw [j_critical_mem]
  fin_cases i <;> norm_num [vS1]
theorem v_crit2:jCritical vS2 2=({0,2}:Finset (Fin 3)):=by
  ext i
  rw [j_critical_mem]
  fin_cases i <;> norm_num [vS2] <;> decide

theorem v_m1:jM vS1 2=1:=by simp [jM,v_crit1]
theorem v_m2:jM vS2 2=2:=by rw [jM,v_crit2];decide

theorem v_weights1:jWeights vS1 2 vW1:=by
  constructor
  · intro i hi
    rw [j_critical_mem] at hi
    fin_cases i <;> norm_num [vS1,vW1] at *
  · intro i hi
    rw [j_smooth_mem] at hi
    fin_cases i <;> norm_num [vS1,vW1] at *

theorem v_weights2:jWeights vS2 2 vW2:=by
  constructor
  · intro i hi
    rw [j_critical_mem] at hi
    fin_cases i <;> norm_num [vS2,vW2] at *
  · intro i hi
    rw [j_smooth_mem] at hi
    fin_cases i <;> norm_num [vS2,vW2] at *

-- Explicit common form for the two cases, with genuine aN and fixed-rule hWorst.
def vRate (s w:Fin 3→ℝ)(m:ℕ):Prop:=
  ∃ A B C D a b:ℝ,0<A ∧ 0<B ∧ 0<C ∧ 0<D ∧ 0<a ∧ 0<b ∧
    ∀ L≥2*m,
      A*(2:ℝ)^L*((L:ℝ)+1)^(m-1)≤(aN w L:ℝ) ∧
      (aN w L:ℝ)≤B*(2:ℝ)^L*((L:ℝ)+1)^(m-1) ∧
      (∀ M≥0,C*M*((L:ℝ)+1)^(m-1)*(2:ℝ)^(-2*(L:ℝ))≤hWorst M s w L ∧
        hWorst M s w L≤D*M*((L:ℝ)+1)^(m-1)*(2:ℝ)^(-2*(L:ℝ)) ∧
        a*M*((aN w L:ℝ)^(-2:ℝ)*(1+Real.log (aN w L:ℝ))^((3:ℝ)*((m-1:ℕ):ℝ)))≤hWorst M s w L ∧
        hWorst M s w L≤b*M*((aN w L:ℝ)^(-2:ℝ)*(1+Real.log (aN w L:ℝ))^((3:ℝ)*((m-1:ℕ):ℝ))))

theorem v_rate {s w:Fin 3→ℝ}{m:ℕ}(hm:jM s 2=m)(hm0:0<m)(hs:∀ i,1<s i)(hw:jWeights s 2 w):
    vRate s w m:=by
  have hm':0<jM s 2:=hm.symm ▸ hm0
  have ht:(1:ℝ)<2:=by norm_num
  have hp:0<qConstant s 2 w:=q_constant_pos (by norm_num) hw
  refine ⟨hNLo s 2,hNHi s 2 w,xLo m 2,qConstant s 2 w,
    xLo m 2*hCostLo s 2 w,qConstant s 2 w*hCostHi s 2 w,
    h_nlo_pos s 2,h_nhi_pos hm' hw,x_lo_pos m 2,hp,
    mul_pos (x_lo_pos m 2) (h_costlo_pos s w 2),mul_pos hp (h_costhi_pos hm' hw),?_⟩
  intro L hL
  have hl':2*jM s 2≤L:=by rw [hm];exact hL
  refine ⟨by simpa only [hm] using h_count_lower hm' hl' hw,
    by simpa only [hm] using h_count_upper (L:=L) hm' hw,?_⟩
  intro M hM
  have hl:=h_worst_lower hm' hl' hM ht hs hw
  have hu:=h_worst_upper (L:=L) hm' hM ht hs hw
  have hc:=h_cost_worst hm' hl' hM ht hs hw
  rw [hm] at hl
  simp only [dBase,hm,mDecay,mul_assoc] at hl hu ⊢
  refine ⟨hl,hu,?_,?_⟩
  · simpa only [hCost,dExp,hm,show (2:ℝ)+1=3 by norm_num,mul_assoc] using hc.1
  · simpa only [hCost,dExp,hm,show (2:ℝ)+1=3 by norm_num,mul_assoc] using hc.2

theorem v_rate1:
    ∃ A B C D a b:ℝ,0<A ∧ 0<B ∧ 0<C ∧ 0<D ∧ 0<a ∧ 0<b ∧
      ∀ (L:ℕ),L≥2→
        A*(2:ℝ)^L≤(aN vW1 L:ℝ) ∧ (aN vW1 L:ℝ)≤B*(2:ℝ)^L ∧
        (∀ M≥0,C*M*(2:ℝ)^(-2*(L:ℝ))≤hWorst M vS1 vW1 L ∧
          hWorst M vS1 vW1 L≤D*M*(2:ℝ)^(-2*(L:ℝ)) ∧
          a*M*(aN vW1 L:ℝ)^(-2:ℝ)≤hWorst M vS1 vW1 L ∧
          hWorst M vS1 vW1 L≤b*M*(aN vW1 L:ℝ)^(-2:ℝ)):=by
  have H:=v_rate v_m1 (by decide:0<1) v_s1_gt_one v_weights1
  norm_num [vRate,Real.rpow_zero] at H ⊢
  exact H

theorem v_rate2:
    ∃ A B C D a b:ℝ,0<A ∧ 0<B ∧ 0<C ∧ 0<D ∧ 0<a ∧ 0<b ∧
      ∀ (L:ℕ),L≥4→
        A*(2:ℝ)^L*((L:ℝ)+1)≤(aN vW2 L:ℝ) ∧
        (aN vW2 L:ℝ)≤B*(2:ℝ)^L*((L:ℝ)+1) ∧
        (∀ M≥0,C*M*((L:ℝ)+1)*(2:ℝ)^(-2*(L:ℝ))≤hWorst M vS2 vW2 L ∧
          hWorst M vS2 vW2 L≤D*M*((L:ℝ)+1)*(2:ℝ)^(-2*(L:ℝ)) ∧
          a*M*((aN vW2 L:ℝ)^(-2:ℝ)*(1+Real.log (aN vW2 L:ℝ))^(3:ℝ))≤hWorst M vS2 vW2 L ∧
          hWorst M vS2 vW2 L≤b*M*((aN vW2 L:ℝ)^(-2:ℝ)*(1+Real.log (aN vW2 L:ℝ))^(3:ℝ))):=by
  have H:=v_rate v_m2 (by decide:0<2) v_s2_gt_one v_weights2
  norm_num [vRate] at H ⊢
  exact H

/-- Math Workspace anchor: h-4e6301aa0b7c0cb7
完整配答5：三维实际指数(2,3,5)的最小指数2、临界集{0}、权重(1,5/4,2)满足严格间隙，真实点数阶2^L、固定规则最坏误差M2^(−2L)与MN^(−2)；指数改为(2,3,2)时最小指数仍2、临界集{0,2}、权重(1,5/4,1)满足严格间隙，真实点数阶2^L(1+L)、误差M(1+L)2^(−2L)与MN^(−2)(1+log N)^3。 -/
theorem v_ex5:
    jMinimum (by decide:0<3) vS1=2 ∧ jCritical vS1 2=({0}:Finset (Fin 3)) ∧ jM vS1 2=1 ∧
    jWeights vS1 2 vW1 ∧ (1:ℝ)<5/4 ∧ (5/4:ℝ)<3/2 ∧ (1:ℝ)<2 ∧ (2:ℝ)<5/2 ∧
    vRate vS1 vW1 1 ∧
    jMinimum (by decide:0<3) vS2=2 ∧ jCritical vS2 2=({0,2}:Finset (Fin 3)) ∧ jM vS2 2=2 ∧
    jWeights vS2 2 vW2 ∧ vRate vS2 vW2 2 ∧
    dExp 1 2=0 ∧ dExp 2 2=3:=by
  exact ⟨v_s1_min,v_crit1,v_m1,v_weights1,by norm_num,by norm_num,by norm_num,by norm_num,
    v_rate v_m1 (by decide) v_s1_gt_one v_weights1,v_s2_min,v_crit2,v_m2,v_weights2,
    v_rate v_m2 (by decide) v_s2_gt_one v_weights2,by norm_num [dExp],by norm_num [dExp]⟩

end
end MathLibrary.ApproximationTheory.AnisotropicThreeDirection
