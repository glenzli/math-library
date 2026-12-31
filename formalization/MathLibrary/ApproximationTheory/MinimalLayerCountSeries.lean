import MathLibrary.ApproximationTheory.MinimalLayerCoefficientSeries

namespace MathLibrary.ApproximationTheory.MinimalLayerCountSeries
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.MinimalLayerWeights
open MathLibrary.ApproximationTheory.MinimalLayerMergedWeights
open MathLibrary.ApproximationTheory.MinimalLayerCoefficientSeries
open Set Function
open scoped BigOperators Classical
noncomputable section

def pLayerGrid (d q:ℕ):Finset (Fin d→ℝ):=(mExact d q).biUnion rHGrid
def pCount (d q:ℕ):ℕ:=(pLayerGrid d q).card
def pB (d q:ℕ):ℝ:=(1/2:ℝ)^q*(pCount d q:ℝ)
def pHNorm (j:ℕ):ℝ:=(1/2:ℝ)^j*(rHn j:ℝ)
def pHSeries:PowerSeries ℝ:=PowerSeries.mk pHNorm
def pBSeries (d:ℕ):PowerSeries ℝ:=PowerSeries.mk (pB d)

theorem p_layer_mem {d q:ℕ}(x:Fin d→ℝ):
    x∈pLayerGrid d q↔∃ j:Fin d→ℕ,mLevel j=q ∧ ∀ i,x i∈rH (j i):=by
  simp only [pLayerGrid,Finset.mem_biUnion,m_exact_mem,rHGrid,Fintype.mem_piFinset]

theorem p_layers_disjoint {d q s:ℕ}(h:q≠s):Disjoint (pLayerGrid d q) (pLayerGrid d s):=by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨j,hj,hjx⟩:=(p_layer_mem x).mp hx
  obtain ⟨l,hl,hlx⟩:=(p_layer_mem x).mp hy
  have He:j=l:=funext fun i=>r_H_unique (hjx i) (hlx i)
  rw [He] at hj
  exact h (hj.symm.trans hl)

theorem p_count_sum (d q:ℕ):pCount d q=∑ j∈mExact d q,∏ i,rHn (j i):=by
  unfold pCount pLayerGrid
  rw [Finset.card_biUnion (fun _ _ _ _ h=>r_HGrid_disjoint h)]
  exact Finset.sum_congr rfl (fun j _=>r_HGrid_card j)

theorem p_H_zero:pHNorm 0=1:=by norm_num [pHNorm,rHn]

theorem p_H_pos {j:ℕ}(hj:0<j):pHNorm j=1/2:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold pHNorm
  simp only [rHn,Nat.cast_pow,Nat.cast_ofNat,pow_succ (1/2:ℝ)]
  calc
    _=((1/2:ℝ)^k*(2:ℝ)^k)*(1/2:ℝ):=by ring
    _=_:=by rw [←mul_pow];norm_num

theorem p_product_normalized {d q:ℕ}{j:Fin d→ℕ}(hj:mLevel j=q):
    (∏ i,pHNorm (j i))=(1/2:ℝ)^q*((∏ i,rHn (j i):ℕ):ℝ):=by
  unfold mLevel at hj
  simp only [pHNorm,Finset.prod_mul_distrib,Nat.cast_prod,Finset.prod_pow_eq_pow_sum,hj]

theorem p_B_sum (d q:ℕ):pB d q=∑ j∈mExact d q,∏ i,pHNorm (j i):=by
  unfold pB
  rw [p_count_sum,Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact (p_product_normalized ((m_exact_mem j).mp hj)).symm

theorem p_H_coeff (j:ℕ):PowerSeries.coeff j pHSeries=pHNorm j:=PowerSeries.coeff_mk j pHNorm

theorem p_Hseries_mul:(1-PowerSeries.X)*pHSeries=gDen:=by
  ext n
  simp only [gDen,sub_mul,one_mul,map_sub,PowerSeries.coeff_C_mul,p_H_coeff]
  cases n with
  | zero=>simp [p_H_zero]
  | succ n=>
    rw [PowerSeries.coeff_succ_X_mul,p_H_coeff,PowerSeries.coeff_one,PowerSeries.coeff_X]
    cases n with
    | zero=>norm_num [p_H_zero,p_H_pos (by decide:0<(1:ℕ))]
    | succ k=>
      rw [p_H_pos (by omega:0<k+1+1),p_H_pos (by omega:0<k+1)]
      simp

theorem p_Hseries_fraction:pHSeries=gDen*(1-PowerSeries.X)⁻¹:=by
  have H:PowerSeries.constantCoeff (1-PowerSeries.X:PowerSeries ℝ)≠0:=by simp
  calc
    _=(1-PowerSeries.X)⁻¹*((1-PowerSeries.X)*pHSeries):=by
      rw [←mul_assoc,PowerSeries.inv_mul_cancel _ H,one_mul]
    _=_:=by rw [p_Hseries_mul,mul_comm]

theorem p_Hseries_geometric:
    pHSeries=1+PowerSeries.C (1/2:ℝ)*PowerSeries.X*(1-PowerSeries.X)⁻¹:=by
  have hhalf:(PowerSeries.C (1/2:ℝ):PowerSeries ℝ)+PowerSeries.C (1/2:ℝ)=1:=by
    rw [←map_add];norm_num
  have Heq:gDen=(1-PowerSeries.X)+PowerSeries.C (1/2:ℝ)*PowerSeries.X:=by
    unfold gDen
    calc
      _=1-((PowerSeries.C (1/2:ℝ):PowerSeries ℝ)+PowerSeries.C (1/2:ℝ))*PowerSeries.X+
        PowerSeries.C (1/2:ℝ)*PowerSeries.X:=by ring
      _=_:=by rw [hhalf,one_mul]
  rw [p_Hseries_fraction,Heq,add_mul,PowerSeries.mul_inv_cancel _ (by simp)]

theorem p_tensor_coeff (d q:ℕ):
    PowerSeries.coeff q (pHSeries^d)=∑ j∈mExact d q,∏ i,pHNorm (j i):=by
  have he:(∏ _ :Fin d,pHSeries)=pHSeries^d:=by simp
  rw [←he,PowerSeries.coeff_prod (fun _ :Fin d=>pHSeries) q Finset.univ]
  simp_rw [p_H_coeff]
  refine Finset.sum_bij' (fun j _=>(j:Fin d→ℕ))
    (fun u _=>Finsupp.equivFunOnFinite.symm u) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact (m_exact_mem (j:Fin d→ℕ)).mpr (Finset.mem_finsuppAntidiag.mp hj).1
  · intro u hu
    apply Finset.mem_finsuppAntidiag.mpr
    exact ⟨(m_exact_mem u).mp hu,Finset.subset_univ _⟩
  · intro j _
    exact Finsupp.equivFunOnFinite_symm_coe j
  · intro u _
    exact Finsupp.coe_equivFunOnFinite_symm u
  · intro j _
    rfl

theorem p_B_coeff (d q:ℕ):PowerSeries.coeff q (pBSeries d)=pB d q:=PowerSeries.coeff_mk q (pB d)

theorem p_Bseries_product (d:ℕ):pBSeries d=pHSeries^d:=by
  ext q
  rw [p_B_coeff,p_B_sum,p_tensor_coeff]

theorem p_Bseries_rational (d:ℕ):pBSeries d=gDen^d*((1-PowerSeries.X)⁻¹)^d:=by
  rw [p_Bseries_product,p_Hseries_fraction,mul_pow]

theorem p_Bseries_geometric (d:ℕ):
    pBSeries d=(1+PowerSeries.C (1/2:ℝ)*PowerSeries.X*(1-PowerSeries.X)⁻¹)^d:=by
  rw [p_Bseries_product,p_Hseries_geometric]

/-- Math Workspace anchor: h-d1db4addf8fb57b6
真实最小层q网格节点数通过逐坐标最小层唯一互斥分割，m_{d,q}=Σ_{|j|=q} ∏h_{j_i}，b_{d,q}=2^(−q)m_{d,q}，h归一零层1/正层1/2；真实形式幂级数Σ b z^q=(1+z/(2(1−z)))^d=(1−z/2)^d/(1−z)^d。 -/
theorem p_count_series_complete (d:ℕ):
    (∀ q:ℕ,∀ x:Fin d→ℝ,x∈pLayerGrid d q↔∃ j:Fin d→ℕ,mLevel j=q ∧ ∀ i,x i∈rH (j i)) ∧
    (∀ q s:ℕ,q≠s→Disjoint (pLayerGrid d q) (pLayerGrid d s)) ∧
    (∀ q:ℕ,pCount d q=∑ j∈mExact d q,∏ i,rHn (j i)) ∧
    (∀ q:ℕ,pB d q=(1/2:ℝ)^q*(pCount d q:ℝ)) ∧
    pHNorm 0=1 ∧ (∀ j:ℕ,0<j→pHNorm j=1/2) ∧
    (∀ q:ℕ,pB d q=∑ j∈mExact d q,∏ i,pHNorm (j i)) ∧
    (∀ q:ℕ,PowerSeries.coeff q (pBSeries d)=pB d q) ∧
    pBSeries d=(1+PowerSeries.C (1/2:ℝ)*PowerSeries.X*(1-PowerSeries.X)⁻¹)^d ∧
    pBSeries d=gDen^d*((1-PowerSeries.X)⁻¹)^d:=
  ⟨fun _ x=>p_layer_mem x,fun _ _ h=>p_layers_disjoint h,p_count_sum d,fun _=>rfl,
    p_H_zero,fun _ h=>p_H_pos h,p_B_sum d,p_B_coeff d,p_Bseries_geometric d,p_Bseries_rational d⟩

end
end MathLibrary.ApproximationTheory.MinimalLayerCountSeries
