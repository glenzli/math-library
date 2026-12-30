import MathLibrary.ApproximationTheory.SparseCombinationExample
import Mathlib.Data.Nat.Choose.Sum

namespace MathLibrary.ApproximationTheory.SparseCombinationNoise
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakRectangle
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SparseCombination
open MathLibrary.ApproximationTheory.SparseCombinationExample
open Set Function
open scoped BigOperators Classical
noncomputable section

def aWeight {d:ℕ}(j:Fin d→ℕ):ℝ:=∏ i,((2^(j i):ℕ):ℝ)⁻¹

theorem a_weight_nonneg {d:ℕ}(j:Fin d→ℕ):0≤aWeight j:=by
  unfold aWeight
  exact Finset.prod_nonneg (fun _ _=>by positivity)

theorem a_weight_cast {d:ℕ}(j:Fin d→ℕ):
    (aWeight j:ℂ)=∏ i,mQWeight (j i):=by
  simp [aWeight,mQWeight,Complex.ofReal_prod]

theorem a_weight_sum {d:ℕ}(j:Fin d→ℕ):
    (∑ _∈mGrid j,aWeight j)=1:=by
  have h:=e_Q_const j
  unfold yQ at h
  simp only [mul_one,←a_weight_cast] at h
  exact_mod_cast h

theorem a_grid_sub {d L:ℕ}(j:Fin d→ℕ)(hj:mLevel j≤L):
    mGrid j⊆rGrid d L:=by
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨j,(o_sparse_mem j).mpr hj,hx⟩

theorem a_Q_sub {d:ℕ}(j:Fin d→ℕ)(f η:(Fin d→ℝ)→ℂ):
    yQ j (fun x=>f x+η x)-yQ j f=yQ j η:=by
  unfold yQ
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem a_Q_noise {d L:ℕ}(j:Fin d→ℕ)(hj:mLevel j≤L)
    (η:(Fin d→ℝ)→ℂ)(δ:ℝ)(hη:∀ x∈rGrid d L,‖η x‖≤δ):
    ‖yQ j η‖≤δ:=by
  unfold yQ
  calc
    _≤∑ x∈mGrid j,‖(∏ i,mQWeight (j i))*η x‖:=norm_sum_le _ _
    _=∑ x∈mGrid j,aWeight j*‖η x‖:=by
      apply Finset.sum_congr rfl
      intro x _
      rw [←a_weight_cast,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (a_weight_nonneg j)]
    _≤∑ _∈mGrid j,aWeight j*δ:=
      Finset.sum_le_sum (fun x hx=>mul_le_mul_of_nonneg_left (hη x (a_grid_sub j hj hx)) (a_weight_nonneg j))
    _=δ:=by rw [←Finset.sum_mul,a_weight_sum,one_mul]

theorem a_Q_observed {d L:ℕ}(j:Fin d→ℕ)(hj:mLevel j≤L)(f η:(Fin d→ℝ)→ℂ)
    (δ:ℝ)(hη:∀ x∈rGrid d L,‖η x‖≤δ):
    ‖yQ j (fun x=>f x+η x)-yQ j f‖≤δ:=by
  rw [a_Q_sub]
  exact a_Q_noise j hj η δ hη

theorem a_A_sub {d:ℕ}(hd:0<d)(L:ℕ)(f η:(Fin d→ℝ)→ℂ):
    oA L (fun x=>f x+η x)-oA L f=oA L η:=by
  rw [y_combination hd L (fun x=>f x+η x),y_combination hd L f,y_combination hd L η,
    ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [←mul_sub,a_Q_sub]

def aCoeffNat (d L:ℕ):ℕ:=∑ j∈yShell d L,(d-1).choose (L-mLevel j)

def aBudgetSum (d L:ℕ):ℕ:=
  ∑ m∈Finset.range (min (d-1) L+1),(d-1).choose m*oCount d (L-m)

theorem a_shell_fiber {d L m:ℕ}(hd:0<d)(hm:m≤min (d-1) L):
    (yShell d L).filter (fun j=>L-mLevel j=m)=rLayerFin d L (L-m):=by
  ext j
  have hml:m≤L:=(le_min_iff.mp hm).2
  have hmd:m≤d-1:=(le_min_iff.mp hm).1
  rw [Finset.mem_filter,y_shell_mem,r_layer_fin_mem (Nat.sub_le L m)]
  omega

theorem a_coeff_group {d:ℕ}(hd:0<d)(L:ℕ):
    aCoeffNat d L=aBudgetSum d L:=by
  have hm:∀ j∈yShell d L,L-mLevel j∈Finset.range (min (d-1) L+1):=by
    intro j hj
    have H:=(y_shell_mem j).mp hj
    apply Finset.mem_range.mpr
    have h1:L-mLevel j≤d-1:=by omega
    exact Nat.lt_succ_iff.mpr (le_min h1 (Nat.sub_le L (mLevel j)))
  unfold aCoeffNat aBudgetSum
  calc
    _=∑ m∈Finset.range (min (d-1) L+1),∑ j∈(yShell d L).filter (fun j=>L-mLevel j=m),
        (d-1).choose m:=
      (Finset.sum_fiberwise_of_maps_to' hm (fun m=>(d-1).choose m)).symm
    _=_:=by
      apply Finset.sum_congr rfl
      intro m hm'
      have hm'':m≤min (d-1) L:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hm')
      rw [a_shell_fiber hd hm'',Finset.sum_const,r_layer_fin_card hd (Nat.sub_le L m),nsmul_eq_mul,Nat.mul_comm]
      rfl

theorem a_budget_binomial (d L:ℕ):
    aBudgetSum d L=∑ m∈Finset.range (min (d-1) L+1),
      (d-1).choose m*(L-m+d-1).choose (d-1):=rfl

theorem a_budget_upper (d L:ℕ):
    aBudgetSum d L≤2^(d-1)*oCount d L:=by
  unfold aBudgetSum
  calc
    _≤∑ m∈Finset.range (min (d-1) L+1),(d-1).choose m*oCount d L:=
      Finset.sum_le_sum (fun m _=>Nat.mul_le_mul_left _ (r_count_mono d (Nat.sub_le L m)))
    _≤∑ m∈Finset.range (d-1+1),(d-1).choose m*oCount d L:=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ (min_le_left _ _))) (fun _ _ _=>Nat.zero_le _)
    _=_:=by rw [←Finset.sum_mul,Nat.sum_range_choose]

theorem a_noise_combination {d:ℕ}(hd:0<d)(L:ℕ)(f η:(Fin d→ℝ)→ℂ)
    {δ:ℝ}(hη:∀ x∈rGrid d L,‖η x‖≤δ):
    ‖oA L (fun x=>f x+η x)-oA L f‖≤δ*(aCoeffNat d L:ℝ):=by
  rw [a_A_sub hd L f η,y_combination hd L η]
  calc
    _≤∑ j∈yShell d L,‖(-1:ℂ)^(L-mLevel j)*((d-1).choose (L-mLevel j):ℂ)*yQ j η‖:=norm_sum_le _ _
    _=∑ j∈yShell d L,((d-1).choose (L-mLevel j):ℝ)*‖yQ j η‖:=by
      apply Finset.sum_congr rfl
      intro j _
      simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast]
    _≤∑ j∈yShell d L,((d-1).choose (L-mLevel j):ℝ)*δ:=
      Finset.sum_le_sum (fun j hj=>mul_le_mul_of_nonneg_left
        (a_Q_noise j ((y_shell_mem j).mp hj).2 η δ hη) (Nat.cast_nonneg _))
    _=δ*(aCoeffNat d L:ℝ):=by
      rw [aCoeffNat,Nat.cast_sum,←Finset.sum_mul,mul_comm]

theorem a_noise_bound {d:ℕ}(hd:0<d)(L:ℕ)(f η:(Fin d→ℝ)→ℂ)
    {δ:ℝ}(hδ:0≤δ)(hη:∀ x∈rGrid d L,‖η x‖≤δ):
    ‖oA L (fun x=>f x+η x)-oA L f‖≤
      δ*∑ m∈Finset.range (min (d-1) L+1),
        ((d-1).choose m:ℝ)*((L-m+d-1).choose (d-1):ℝ) ∧
    δ*(∑ m∈Finset.range (min (d-1) L+1),
        ((d-1).choose m:ℝ)*((L-m+d-1).choose (d-1):ℝ))≤
      δ*2^(d-1)*((L+d-1).choose (d-1):ℝ):=by
  have hcast:(aBudgetSum d L:ℝ)=∑ m∈Finset.range (min (d-1) L+1),
      ((d-1).choose m:ℝ)*((L-m+d-1).choose (d-1):ℝ):=by
    rw [a_budget_binomial,Nat.cast_sum]
    simp only [Nat.cast_mul]
  constructor
  · rw [←hcast,←a_coeff_group hd]
    exact a_noise_combination hd L f η hη
  · rw [←hcast,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hδ
    exact_mod_cast a_budget_upper d L

/-- Math Workspace anchor: h-b6c3548db8444c99
真实公共稀疏网格上单值噪声，逐坐标张量实际权重非负且归一，单项误差≤δ；通过真实组合式及有限壳层纤维精确计数，导出两级显式组合数上界 δ Σ binom(d−1,m) binom(L−m+d−1,d−1) ≤ δ 2^(d−1) binom(L+d−1,d−1)。 -/
theorem a_common_grid_noise {d:ℕ}(hd:0<d)(L:ℕ)(f η:(Fin d→ℝ)→ℂ)
    {δ:ℝ}(hδ:0≤δ)(hη:∀ x∈rGrid d L,‖η x‖≤δ):
    (∀ j:Fin d→ℕ,mLevel j≤L→mGrid j⊆rGrid d L) ∧
    (∀ j:Fin d→ℕ,0≤aWeight j ∧ (aWeight j:ℂ)=(∏ i,mQWeight (j i))) ∧
    (∀ j:Fin d→ℕ,(∑ _∈mGrid j,aWeight j)=1) ∧
    (∀ j:Fin d→ℕ,mLevel j≤L→‖yQ j (fun x=>f x+η x)-yQ j f‖≤δ) ∧
    aCoeffNat d L=aBudgetSum d L ∧
    (‖oA L (fun x=>f x+η x)-oA L f‖≤
      δ*∑ m∈Finset.range (min (d-1) L+1),
        ((d-1).choose m:ℝ)*((L-m+d-1).choose (d-1):ℝ)) ∧
    δ*(∑ m∈Finset.range (min (d-1) L+1),
        ((d-1).choose m:ℝ)*((L-m+d-1).choose (d-1):ℝ))≤
      δ*2^(d-1)*((L+d-1).choose (d-1):ℝ):=
  ⟨a_grid_sub,fun j=>⟨a_weight_nonneg j,a_weight_cast j⟩,a_weight_sum,
    fun j hj=>a_Q_observed j hj f η δ hη,a_coeff_group hd L,
    a_noise_bound hd L f η hδ hη⟩

end
end MathLibrary.ApproximationTheory.SparseCombinationNoise
