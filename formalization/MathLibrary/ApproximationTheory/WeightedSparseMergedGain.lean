-- Ch74.2 line57 exact actual merged common-point gain and complete paired Ex3.
import MathLibrary.ApproximationTheory.WeightedSparseGridNoise
import MathLibrary.ApproximationTheory.SparseMergedNoiseGain

namespace MathLibrary.ApproximationTheory.WeightedSparseMergedGain
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakRectangle
open MathLibrary.ApproximationTheory.SparseCombination
open MathLibrary.ApproximationTheory.SparseCombinationExample
open MathLibrary.ApproximationTheory.SparseCombinationNoise
open MathLibrary.ApproximationTheory.SparseMergedNoiseGain
open MathLibrary.ApproximationTheory.WeightedSparseCombination
open MathLibrary.ApproximationTheory.WeightedSparseParity
open MathLibrary.ApproximationTheory.WeightedSparseGridNoise
open Set Function
open scoped BigOperators Classical
noncomputable section

def xWeight {d:ℕ}(w:Fin d→ℝ)(L:ℝ)(x:Fin d→ℝ):ℝ:=
  ∑ l∈uIndex w L,∏ i,bDWeight (l i) (x i)
def xGain {d:ℕ}(w:Fin d→ℝ)(L:ℝ):ℝ:=∑ x∈wGrid w L,|xWeight w L x|
def xSign {d:ℕ}(w:Fin d→ℝ)(L:ℝ)(x:Fin d→ℝ):ℝ:=if 0≤xWeight w L x then 1 else -1
def xNoise {d:ℕ}(w:Fin d→ℝ)(L δ:ℝ)(x:Fin d→ℝ):ℂ:=((δ*xSign w L x:ℝ):ℂ)
def xErrors {d:ℕ}(w:Fin d→ℝ)(L:ℝ)(f:(Fin d→ℝ)→ℂ)(δ:ℝ):Set ℝ:=
  {e | ∃ η:(Fin d→ℝ)→ℂ,(∀ x∈wGrid w L,‖η x‖≤δ) ∧
    e=‖uRule w L (fun x=>f x+η x)-uRule w L f‖}

theorem x_weight_cast {d:ℕ}(w:Fin d→ℝ)(L:ℝ)(x:Fin d→ℝ):
    (xWeight w L x:ℂ)=∑ l∈uIndex w L,∏ i,nDW (l i) (x i):=by
  simp only [xWeight,Complex.ofReal_sum,Complex.ofReal_prod,b_D_cast]

theorem x_weight_off {d:ℕ}{w:Fin d→ℝ}{L:ℝ}{x:Fin d→ℝ}(hx:x∉wGrid w L):xWeight w L x=0:=by
  unfold xWeight
  apply Finset.sum_eq_zero
  intro l hl
  have H:¬∀ i,x i∈xGrid (l i):=fun h=>hx (w_grid_sub hl (Fintype.mem_piFinset.mpr h))
  push Not at H
  obtain ⟨i,hi⟩:=H
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have hz:(bDWeight (l i) (x i):ℂ)=0:=by rw [b_D_cast,n_weight_outside hi]
  exact_mod_cast hz

theorem x_expand {d:ℕ}{w:Fin d→ℝ}{L:ℝ}(l:Fin d→ℕ)(hl:l∈uIndex w L)(f:(Fin d→ℝ)→ℂ):
    mD l f=∑ x∈wGrid w L,(∏ i,nDW (l i) (x i))*f x:=by
  have hSub:mGrid l⊆wGrid w L:=w_grid_sub hl
  unfold mD
  calc
    _=(∑ x∈mGrid l,(∏ i,nDW (l i) (x i))*f x):=by
      apply Finset.sum_congr rfl
      intro x hx
      congr 1
      exact Finset.prod_congr rfl (fun i _=>(n_weight_inside (Fintype.mem_piFinset.mp hx i)).symm)
    _=_:=Finset.sum_subset hSub (by
      intro x _ hx
      have H:¬∀ i,x i∈xGrid (l i):=fun h=>hx (Fintype.mem_piFinset.mpr h)
      push Not at H
      obtain ⟨i,hi⟩:=H
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (n_weight_outside hi),zero_mul])

theorem x_merged {d:ℕ}(w:Fin d→ℝ)(L:ℝ)(f:(Fin d→ℝ)→ℂ):
    uRule w L f=∑ x∈wGrid w L,(xWeight w L x:ℂ)*f x:=by
  unfold uRule
  calc
    _=(∑ l∈uIndex w L,∑ x∈wGrid w L,(∏ i,nDW (l i) (x i))*f x):=
      Finset.sum_congr rfl (fun l hl=>x_expand l hl f)
    _=(∑ x∈wGrid w L,∑ l∈uIndex w L,(∏ i,nDW (l i) (x i))*f x):=Finset.sum_comm
    _=_:=Finset.sum_congr rfl (fun x _=>by rw [←Finset.sum_mul,x_weight_cast])

def xQPoint {d:ℕ}(j:Fin d→ℕ)(x:Fin d→ℝ):ℝ:=if x∈mGrid j then aWeight j else 0

theorem x_q_point {d:ℕ}(j:Fin d→ℕ)(y:Fin d→ℝ):
    yQ j (fun x=>if x=y then 1 else 0)=(xQPoint j y:ℂ):=by
  unfold yQ xQPoint
  simp_rw [mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs <;> simp only [a_weight_cast,Complex.ofReal_zero]

theorem x_weight_point {d:ℕ}{w:Fin d→ℝ}{L:ℝ}(y:Fin d→ℝ)(hy:y∈wGrid w L):
    uRule w L (fun x=>if x=y then 1 else 0)=(xWeight w L y:ℂ):=by
  rw [x_merged]
  simp_rw [mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq',if_pos hy]

theorem x_weight_combination {d:ℕ}(hd:0<d){w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)(x:Fin d→ℝ):
    xWeight w L x=∑ j∈uBoundary w L,(uCoeff w L j:ℝ)*xQPoint j x:=by
  by_cases hx:x∈wGrid w L
  · have H:=x_weight_point x hx
    rw [u_band_formula hd hw hL] at H
    simp_rw [x_q_point] at H
    have h:((∑ j∈uBoundary w L,(uCoeff w L j:ℝ)*xQPoint j x:ℝ):ℂ)=(xWeight w L x:ℂ):=by
      push_cast
      exact H
    exact_mod_cast h.symm
  · rw [x_weight_off hx]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have hn:x∉mGrid j:=fun h=>hx (w_band_grid_sub hj h)
    rw [xQPoint,if_neg hn,mul_zero]

theorem x_weight_sum {d:ℕ}{w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L):
    (∑ x∈wGrid w L,xWeight w L x)=1:=by
  have H:=v_rule_const hw hL
  rw [x_merged] at H
  simp only [mul_one] at H
  exact_mod_cast H

theorem x_gain_ge_one {d:ℕ}{w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L):1≤xGain w L:=by
  calc
    1=‖∑ x∈wGrid w L,xWeight w L x‖:=by rw [x_weight_sum hw hL,norm_one]
    _≤xGain w L:=by simpa only [xGain,Real.norm_eq_abs] using norm_sum_le (wGrid w L) (xWeight w L)

theorem x_gain_nonneg {d:ℕ}(w:Fin d→ℝ)(L:ℝ):0≤xGain w L:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)

theorem x_sign_abs {d:ℕ}(w:Fin d→ℝ)(L:ℝ)(x:Fin d→ℝ):
    xWeight w L x*xSign w L x=|xWeight w L x|:=by
  unfold xSign
  split_ifs with h
  · rw [mul_one,abs_of_nonneg h]
  · rw [mul_neg,mul_one,abs_of_nonpos (le_of_not_ge h)]

theorem x_sign_norm {d:ℕ}(w:Fin d→ℝ)(L:ℝ)(x:Fin d→ℝ):|xSign w L x|=1:=by
  unfold xSign
  split_ifs <;> norm_num

theorem x_noise_norm {d:ℕ}(w:Fin d→ℝ)(L:ℝ){δ:ℝ}(hδ:0≤δ)(x:Fin d→ℝ):‖xNoise w L δ x‖=δ:=by
  rw [xNoise,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hδ,x_sign_norm,mul_one]

theorem x_error_identity {d:ℕ}(w:Fin d→ℝ)(L:ℝ)(f η:(Fin d→ℝ)→ℂ):
    uRule w L (fun x=>f x+η x)-uRule w L f=∑ x∈wGrid w L,(xWeight w L x:ℂ)*η x:=by
  rw [x_merged w L (fun x=>f x+η x),x_merged w L f,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem x_noise_upper {d:ℕ}(w:Fin d→ℝ)(L:ℝ)(f η:(Fin d→ℝ)→ℂ)
    {δ:ℝ}(hη:∀ x∈wGrid w L,‖η x‖≤δ):
    ‖uRule w L (fun x=>f x+η x)-uRule w L f‖≤δ*xGain w L:=by
  rw [x_error_identity]
  calc
    _≤∑ x∈wGrid w L,‖(xWeight w L x:ℂ)*η x‖:=norm_sum_le _ _
    _=∑ x∈wGrid w L,|xWeight w L x| *‖η x‖:=by simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    _≤∑ x∈wGrid w L,|xWeight w L x| *δ:=
      Finset.sum_le_sum (fun x hx=>mul_le_mul_of_nonneg_left (hη x hx) (abs_nonneg _))
    _=δ*xGain w L:=by rw [xGain,←Finset.sum_mul,mul_comm]

theorem x_attain_term {d:ℕ}(w:Fin d→ℝ)(L δ:ℝ)(x:Fin d→ℝ):
    (xWeight w L x:ℂ)*xNoise w L δ x=((δ*|xWeight w L x|:ℝ):ℂ):=by
  rw [xNoise,←Complex.ofReal_mul]
  congr 1
  calc
    _=δ*(xWeight w L x*xSign w L x):=by ring
    _=_:=by rw [x_sign_abs]

theorem x_noise_attained {d:ℕ}(w:Fin d→ℝ)(L:ℝ)(f:(Fin d→ℝ)→ℂ)
    {δ:ℝ}(hδ:0≤δ):
    ‖uRule w L (fun x=>f x+xNoise w L δ x)-uRule w L f‖=δ*xGain w L:=by
  rw [x_error_identity]
  have H:(∑ x∈wGrid w L,(xWeight w L x:ℂ)*xNoise w L δ x)=((δ*xGain w L:ℝ):ℂ):=by
    rw [xGain,Finset.mul_sum,Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun x _=>x_attain_term w L δ x)
  rw [H,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hδ (x_gain_nonneg w L))]

theorem x_error_maximum {d:ℕ}(w:Fin d→ℝ)(L:ℝ)(f:(Fin d→ℝ)→ℂ){δ:ℝ}(hδ:0≤δ):
    IsGreatest (xErrors w L f δ) (δ*xGain w L):=by
  refine ⟨⟨xNoise w L δ,fun x _=>(x_noise_norm w L hδ x).le,(x_noise_attained w L f hδ).symm⟩,?_⟩
  rintro e ⟨η,hη,rfl⟩
  exact x_noise_upper w L f η hη

theorem x_gain_le_mass {d:ℕ}(hd:0<d){w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L):
    xGain w L≤wCoeffMass w L:=by
  have H:=w_noise_combination hd hw hL (fun _=>0) (xNoise w L 1)
    (δ:=1) (fun x _=>(x_noise_norm w L (by norm_num:0≤(1:ℝ)) x).le)
  simp only [x_noise_attained w L (fun _=>0) (by norm_num:0≤(1:ℝ)),one_mul] at H
  exact H

theorem x_gain_bounds {d:ℕ}(hd:0<d){w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L):
    1≤xGain w L ∧ xGain w L≤wCoeffMass w L ∧
    wCoeffMass w L≤(2:ℝ)^(d-1)*((uBoundary w L).card:ℝ):=
  ⟨x_gain_ge_one hw hL,x_gain_le_mass hd hw hL,w_mass_bound hd w L⟩

-- Complete source57: exact attained physical-node noise gain, always no larger than combination upper bound.
/-- Math Workspace anchor: h-36303485e0217525
真实公共网格实权重逐点合并，实际加权规则等于公共节点权重和；噪声差恒等式，符号噪声达到δΣ|a_x|且所有噪声至多此，真实误差集有精确最大值；实际合并放大≤真实组合项绝对和≤2^(d−1)|B|，不虚称一般严格。 -/
theorem x_exact_gain_complete {d:ℕ}(hd:0<d){w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)
    (f:(Fin d→ℝ)→ℂ){δ:ℝ}(hδ:0≤δ):
    (∀ x:Fin d→ℝ,xWeight w L x=∑ j∈uBoundary w L,(uCoeff w L j:ℝ)*xQPoint j x) ∧
    uRule w L f=∑ x∈wGrid w L,(xWeight w L x:ℂ)*f x ∧
    (∀ η:(Fin d→ℝ)→ℂ,uRule w L (fun x=>f x+η x)-uRule w L f=
      ∑ x∈wGrid w L,(xWeight w L x:ℂ)*η x) ∧
    (∀ η:(Fin d→ℝ)→ℂ,(∀ x∈wGrid w L,‖η x‖≤δ)→
      ‖uRule w L (fun x=>f x+η x)-uRule w L f‖≤δ*xGain w L) ∧
    (∀ x:Fin d→ℝ,‖xNoise w L δ x‖=δ) ∧
    ‖uRule w L (fun x=>f x+xNoise w L δ x)-uRule w L f‖=δ*xGain w L ∧
    IsGreatest (xErrors w L f δ) (δ*xGain w L) ∧
    xGain w L≤wCoeffMass w L ∧ wCoeffMass w L≤(2:ℝ)^(d-1)*((uBoundary w L).card:ℝ):=
  ⟨x_weight_combination hd hw hL,x_merged w L f,x_error_identity w L f,
    fun η hη=>x_noise_upper w L f η hη,x_noise_norm w L hδ,x_noise_attained w L f hδ,
    x_error_maximum w L f hδ,x_gain_le_mass hd hw hL,w_mass_bound hd w L⟩

-- Full paired Exercise3: both ordinary bounds, true merged-node realization and constant lower bound.
/-- Math Workspace anchor: h-34a0aeeb4ac80e34
完整配答3：真实归一非负张量均值误差上界与两级组合上界，实际共享节点实权重的精确最大噪声，以实符号噪声达到；真实D0=1、其它零、零层入集，规则精确积分常数，权重总和1、L1增益≥1及最大误差至少δ。 -/
theorem x_ex3 {d:ℕ}(hd:0<d){w:Fin d→ℝ}{L:ℝ}(hw:∀ i,0<w i)(hL:0≤L)
    (f:(Fin d→ℝ)→ℂ){δ:ℝ}(hδ:0≤δ):
    (∀ j:Fin d→ℕ,0≤aWeight j ∧ (∑ _∈mGrid j,aWeight j)=1) ∧
    (∀ η:(Fin d→ℝ)→ℂ,(∀ x∈wGrid w L,‖η x‖≤δ)→
      (∀ j∈uIndex w L,‖yQ j (fun x=>f x+η x)-yQ j f‖≤δ) ∧
      ‖uRule w L (fun x=>f x+η x)-uRule w L f‖≤δ*wCoeffMass w L ∧
      δ*wCoeffMass w L≤δ*(2:ℝ)^(d-1)*((uBoundary w L).card:ℝ)) ∧
    (∀ η:(Fin d→ℝ)→ℂ,uRule w L (fun x=>f x+η x)-uRule w L f=
      ∑ x∈wGrid w L,(xWeight w L x:ℂ)*η x) ∧
    (∀ x:Fin d→ℝ,‖xNoise w L δ x‖=δ) ∧
    ‖uRule w L (fun x=>f x+xNoise w L δ x)-uRule w L f‖=δ*xGain w L ∧
    IsGreatest (xErrors w L f δ) (δ*xGain w L) ∧
    mD (0:Fin d→ℕ) (fun _=>1)=1 ∧ (∀ l:Fin d→ℕ,l≠0→mD l (fun _=>1)=0) ∧
    (0:Fin d→ℕ)∈uIndex w L ∧ uRule w L (fun _=>1)=1 ∧
    (∑ x∈wGrid w L,xWeight w L x)=1 ∧ 1≤xGain w L ∧ δ≤δ*xGain w L:=by
  refine ⟨fun j=>⟨a_weight_nonneg j,a_weight_sum j⟩,?_,x_error_identity w L f,
    x_noise_norm w L hδ,x_noise_attained w L f hδ,x_error_maximum w L f hδ,?_,?_,
    v_zero_mem hw hL,v_rule_const hw hL,x_weight_sum hw hL,x_gain_ge_one hw hL,?_⟩
  · intro η hη
    exact ⟨fun j hj=>w_q_observed j hj f η δ hη,w_noise_combination hd hw hL f η hη,
      by calc
        _≤δ*((2:ℝ)^(d-1)*((uBoundary w L).card:ℝ)):=mul_le_mul_of_nonneg_left (w_mass_bound hd w L) hδ
        _=_:=by ring⟩
  · rw [e_D_const,if_pos rfl]
  · intro l hl
    rw [e_D_const,if_neg hl]
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left (x_gain_ge_one hw hL) hδ

end
end MathLibrary.ApproximationTheory.WeightedSparseMergedGain
