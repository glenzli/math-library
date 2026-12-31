import MathLibrary.ApproximationTheory.WeightedSparseTwoNoise
import MathLibrary.ApproximationTheory.WeightedSparseMergedGain

namespace MathLibrary.ApproximationTheory.WeightedSparseTenNodes
open MathLibrary.ApproximationTheory.PeriodicTrapezoid
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakRectangle
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SparseCombination
open MathLibrary.ApproximationTheory.SparseCombinationNoise
open MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
open MathLibrary.ApproximationTheory.WeightedSparseCombination
open MathLibrary.ApproximationTheory.WeightedSparseGridNoise
open MathLibrary.ApproximationTheory.WeightedSparseMergedGain
open MathLibrary.ApproximationTheory.WeightedSparseTwoDimension
open MathLibrary.ApproximationTheory.WeightedSparseTwoNoise
open Set Function
open scoped BigOperators Classical
noncomputable section

def sCode (i:Fin 10):Fin 2→ℕ:=
  if i.val<8 then ![i.val,0] else ![4*(i.val-8),4]
def sNode (i:Fin 10):Fin 2→ℝ:=fun k=>qGrid 8 (sCode i k)
def sNodes:Finset (Fin 2→ℝ):=Finset.univ.image sNode
def sAngles (i:Fin 10):Fin 2→ℝ:=
  if i.val<8 then ![Real.pi*(i.val:ℝ)/4,0] else ![Real.pi*((i.val:ℝ)-8),Real.pi]
def sVal (i:Fin 10):ℝ:=if i.val=0∨i.val=4 then -1/8 else if i.val<8 then 1/8 else 1/4

theorem s_grid_as_union:
    wGrid (tW 2) 3=mGrid (tPair 3 0)∪mGrid (tPair 1 1):=by
  ext x
  rw [w_grid_mem (t_positive (by norm_num:1<(2:ℝ))) (by norm_num:0≤(3:ℝ)),Finset.mem_union]
  constructor
  · rintro ⟨l,hl,hx⟩
    rw [t_cost] at hl
    have H:l 0+2*l 1≤3:=by exact_mod_cast hl
    by_cases h0:l 1=0
    · left
      have hm:∀ k,l k≤tPair 3 0 k:=by
        intro k
        fin_cases k
        · change l 0≤3;omega
        · change l 1≤0;omega
      exact Fintype.mem_piFinset.mpr (fun i=>n_grid_mono (hm i) (Fintype.mem_piFinset.mp hx i))
    · right
      have hm:∀ k,l k≤tPair 1 1 k:=by
        intro k
        fin_cases k
        · change l 0≤1;omega
        · change l 1≤1;omega
      exact Fintype.mem_piFinset.mpr (fun i=>n_grid_mono (hm i) (Fintype.mem_piFinset.mp hx i))
  · rintro (h|h)
    · exact ⟨tPair 3 0,by norm_num [t_cost,tPair],h⟩
    · exact ⟨tPair 1 1,by norm_num [t_cost,tPair],h⟩

theorem s_grid_inter:
    mGrid (tPair 3 0)∩mGrid (tPair 1 1)=mGrid (tPair 1 0):=by
  ext x
  simp only [Finset.mem_inter,mGrid,Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1,h2⟩ k
    fin_cases k
    · simpa [tPair] using h2 0
    · simpa [tPair] using h1 1
  · intro h
    have h1:∀ k,tPair 1 0 k≤tPair 3 0 k:=by intro k;fin_cases k <;> norm_num [tPair]
    have h2:∀ k,tPair 1 0 k≤tPair 1 1 k:=by intro k;fin_cases k <;> norm_num [tPair]
    exact ⟨fun i=>n_grid_mono (h1 i) (h i),fun i=>n_grid_mono (h2 i) (h i)⟩

theorem s_card_base:(mGrid (tPair 3 0)).card=8:=by
  norm_num [r_tensor_card,mLevel,Fin.sum_univ_two,tPair]
theorem s_card_extra:(mGrid (tPair 1 1)).card=4:=by
  norm_num [r_tensor_card,mLevel,Fin.sum_univ_two,tPair]
theorem s_card_inter:(mGrid (tPair 1 0)).card=2:=by
  norm_num [r_tensor_card,mLevel,Fin.sum_univ_two,tPair]
theorem s_grid_card:(wGrid (tW 2) 3).card=10:=by
  have H:=Finset.card_union_add_card_inter (mGrid (tPair 3 0)) (mGrid (tPair 1 1))
  rw [←s_grid_as_union,s_grid_inter,s_card_base,s_card_extra,s_card_inter] at H
  omega

theorem s_angles (i:Fin 10):sNode i=sAngles i:=by
  fin_cases i <;> funext k <;> fin_cases k <;>
    simp [sNode,sCode,sAngles,qGrid] <;> ring

theorem s_code_injective:Function.Injective sCode:=by
  have H:∀ i j:Fin 10,sCode i 0=sCode j 0→sCode i 1=sCode j 1→i=j:=by decide
  intro i j h
  exact H i j (congrFun h 0) (congrFun h 1)

theorem s_node_injective:Function.Injective sNode:=by
  intro i j h
  apply s_code_injective
  funext k
  exact x_grid_injective (by decide :0<8) (congrFun h k)

theorem s_q_scale {l:ℕ}(hl:l≤3)(b:ℕ):qGrid (2^l) b=qGrid 8 (2^(3-l)*b):=by
  have H:(2:ℕ)^l*2^(3-l)=8:=by rw [←pow_add,Nat.add_sub_of_le hl];rfl
  have HR:((2^l:ℕ):ℝ)*((2^(3-l):ℕ):ℝ)=8:=by exact_mod_cast H
  unfold qGrid
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  rw [show (8:ℝ)=((2^l:ℕ):ℝ)*((2^(3-l):ℕ):ℝ) from HR.symm]
  have h1:((2^l:ℕ):ℝ)≠0:=by positivity
  have h2:((2^(3-l):ℕ):ℝ)≠0:=by positivity
  field_simp [h1,h2]

theorem s_grid_iff {l a:ℕ}(hl:l≤3)(ha:a<8):
    qGrid 8 a∈xGrid l↔2^(3-l)∣a:=by
  unfold xGrid
  constructor
  · intro h
    obtain ⟨b,_,hb⟩:=Finset.mem_image.mp h
    rw [s_q_scale hl] at hb
    exact ⟨b,(x_grid_injective (by decide:0<8) hb).symm⟩
  · rintro ⟨b,hb⟩
    subst a
    refine Finset.mem_image.mpr ⟨b,Finset.mem_range.mpr ?_,s_q_scale hl b⟩
    have H:(2:ℕ)^(3-l)*2^l=8:=by rw [mul_comm,←pow_add,Nat.add_sub_of_le hl];rfl
    by_contra hn
    have hh:2^l≤b:=le_of_not_gt hn
    have H':=Nat.mul_le_mul_left (2^(3-l)) hh
    rw [H] at H'
    omega

theorem s_code_bound (i:Fin 10)(k:Fin 2):sCode i k<8:=by
  have H:∀ i:Fin 10,∀ k:Fin 2,sCode i k<8:=by decide
  exact H i k

theorem s_node_on_grid (i:Fin 10)(p q:ℕ)(hp:p≤3)(hq:q≤3):
    sNode i∈mGrid (tPair p q)↔2^(3-p)∣sCode i 0 ∧ 2^(3-q)∣sCode i 1:=by
  simp only [mGrid,Fintype.mem_piFinset,Fin.forall_fin_two,tPair,Matrix.cons_val_zero,Matrix.cons_val_one,sNode]
  rw [s_grid_iff hp (s_code_bound i 0),s_grid_iff hq (s_code_bound i 1)]

theorem s_class_base (i:Fin 10):sNode i∈mGrid (tPair 3 0)↔i.val<8:=by
  rw [s_node_on_grid i 3 0 (by decide) (by decide)]
  have H:∀ i:Fin 10,(2^(3-3)∣sCode i 0 ∧ 2^(3-0)∣sCode i 1)↔i.val<8:=by decide
  exact H i

theorem s_class_extra (i:Fin 10):sNode i∈mGrid (tPair 1 1)↔(i.val = 0 ∨ i.val = 4 ∨ 8 ≤ i.val):=by
  rw [s_node_on_grid i 1 1 (by decide) (by decide)]
  have H:∀ i:Fin 10,(2^(3-1)∣sCode i 0 ∧ 2^(3-1)∣sCode i 1)↔(i.val = 0 ∨ i.val = 4 ∨ 8 ≤ i.val):=by decide
  exact H i

theorem s_class_inter (i:Fin 10):sNode i∈mGrid (tPair 1 0)↔i.val=0∨i.val=4:=by
  rw [s_node_on_grid i 1 0 (by decide) (by decide)]
  have H:∀ i:Fin 10,(2^(3-1)∣sCode i 0 ∧ 2^(3-0)∣sCode i 1)↔i.val=0∨i.val=4:=by decide
  exact H i

theorem s_node_mem (i:Fin 10):sNode i∈wGrid (tW 2) 3:=by
  rw [s_grid_as_union,Finset.mem_union,s_class_base,s_class_extra]
  omega

theorem s_nodes_card:sNodes.card=10:=by
  rw [sNodes,Finset.card_image_of_injective _ s_node_injective,Finset.card_univ,Fintype.card_fin]

theorem s_grid_exact:wGrid (tW 2) 3=sNodes:=by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
    exact s_node_mem i
  · rw [s_nodes_card,s_grid_card]

theorem s_weight_three (x:Fin 2→ℝ)(hx:x∈wGrid (tW 2) 3):
    xWeight (tW 2) 3 x=xQPoint (tPair 3 0) x+xQPoint (tPair 1 1) x-xQPoint (tPair 1 0) x:=by
  have H:=x_weight_point x hx
  rw [q_numeric_combination] at H
  simp_rw [x_q_point] at H
  exact_mod_cast H.symm

theorem s_weight_value (i:Fin 10):xWeight (tW 2) 3 (sNode i)=sVal i:=by
  rw [s_weight_three _ (s_node_mem i)]
  simp only [xQPoint,s_class_base,s_class_extra,s_class_inter]
  simp only [aWeight,Fin.prod_univ_two,tPair,Matrix.cons_val_zero,Matrix.cons_val_one]
  fin_cases i <;> norm_num [sVal]

theorem s_negative_points:
    xWeight (tW 2) 3 ![0,0]=(-1:ℝ)/8 ∧ xWeight (tW 2) 3 ![Real.pi,0]=(-1:ℝ)/8:=by
  have H:∀ i:Fin 10,xWeight (tW 2) 3 (sAngles i)=sVal i:=fun i=>(s_angles i) ▸ s_weight_value i
  constructor
  · simpa [sAngles,sVal] using H 0
  · have h:sAngles 4= ![Real.pi,0]:=by funext k;fin_cases k <;> norm_num [sAngles]
    have h4:=H 4
    rw [h] at h4
    simpa [sVal] using h4

theorem s_extra_points:
    xWeight (tW 2) 3 ![0,Real.pi]=(1:ℝ)/4 ∧ xWeight (tW 2) 3 ![Real.pi,Real.pi]=(1:ℝ)/4:=by
  have H:∀ i:Fin 10,xWeight (tW 2) 3 (sAngles i)=sVal i:=fun i=>(s_angles i) ▸ s_weight_value i
  constructor
  · simpa [sAngles,sVal] using H 8
  · have h:sAngles 9= ![Real.pi,Real.pi]:=by funext k;fin_cases k <;> norm_num [sAngles]
    have h9:=H 9
    rw [h] at h9
    simpa [sVal] using h9

theorem s_gain:xGain (tW 2) 3=3/2:=by
  rw [xGain,s_grid_exact,sNodes,Finset.sum_image (fun _ _ _ _ h=>s_node_injective h)]
  simp_rw [s_weight_value]
  norm_num [Fin.sum_univ_succ,sVal]

theorem s_weight_sum:(∑ x∈wGrid (tW 2) 3,xWeight (tW 2) 3 x)=1:=
  x_weight_sum (t_positive (by norm_num)) (by norm_num)

theorem s_sharp (f:(Fin 2→ℝ)→ℂ){δ:ℝ}(hδ:0≤δ):
    IsGreatest (xErrors (tW 2) 3 f δ) (3*δ/2):=by
  have H:=x_error_maximum (tW 2) 3 f hδ
  rw [s_gain] at H
  convert H using 1
  ring

/-- Math Workspace anchor: h-b8d739f4f84d5453
实际二维权重(1,2)、L=3，共享网格真并G₃×G₀与G₁×G₁、真交G₁×G₀，其点数8、4、2故总10点；真实有限节点按qGrid8注入枚举，两交点(0,0),(π,0)权重−1/8，其余基行六点1/8，额外(0,π),(π,π)权重1/4；所有权重和1、绝对和3/2，小于组合增益3，实际误差集最大3δ/2。 -/
theorem s_exact_noise_complete (f:(Fin 2→ℝ)→ℂ){δ:ℝ}(hδ:0≤δ):
    wGrid (tW 2) 3=mGrid (tPair 3 0)∪mGrid (tPair 1 1) ∧
    mGrid (tPair 3 0)∩mGrid (tPair 1 1)=mGrid (tPair 1 0) ∧
    (mGrid (tPair 3 0)).card=8 ∧ (mGrid (tPair 1 1)).card=4 ∧
    (mGrid (tPair 1 0)).card=2 ∧ (wGrid (tW 2) 3).card=10 ∧
    wGrid (tW 2) 3=sNodes ∧ Function.Injective sNode ∧
    (∀ i,sNode i=sAngles i) ∧ (∀ i,xWeight (tW 2) 3 (sNode i)=sVal i) ∧
    (∀ i,sNode i∈mGrid (tPair 3 0)↔i.val<8) ∧
    (∀ i,sNode i∈mGrid (tPair 1 1)↔(i.val = 0 ∨ i.val = 4 ∨ 8 ≤ i.val)) ∧
    (∀ i,sNode i∈mGrid (tPair 1 0)↔i.val=0∨i.val=4) ∧
    (xWeight (tW 2) 3 ![0,0]=(-1:ℝ)/8 ∧ xWeight (tW 2) 3 ![Real.pi,0]=(-1:ℝ)/8) ∧
    (xWeight (tW 2) 3 ![0,Real.pi]=(1:ℝ)/4 ∧ xWeight (tW 2) 3 ![Real.pi,Real.pi]=(1:ℝ)/4) ∧
    (∑ x∈wGrid (tW 2) 3,xWeight (tW 2) 3 x)=1 ∧
    xGain (tW 2) 3=3/2 ∧ xGain (tW 2) 3<3 ∧
    IsGreatest (xErrors (tW 2) 3 f δ) (3*δ/2):=
  ⟨s_grid_as_union,s_grid_inter,s_card_base,s_card_extra,s_card_inter,s_grid_card,s_grid_exact,
    s_node_injective,s_angles,s_weight_value,s_class_base,s_class_extra,s_class_inter,s_negative_points,s_extra_points,s_weight_sum,
    s_gain,by rw [s_gain];norm_num,s_sharp f hδ⟩

/-- Math Workspace anchor: h-8ce66f4a7ed77432
完整配答4：任意实a>1、L≥0真实二维权重的允许纤维与逐第一方向实际差值望远镜，真实规则求和；当a=2,L=3的实际三项组合、真并交和精确10节点全体各类权重，归一总和1、绝对和3/2与实际锐误差3δ/2。 -/
theorem s_ex4 {a L:ℝ}(ha:1<a)(hL:0≤L)(f g:(Fin 2→ℝ)→ℂ){δ:ℝ}(hδ:0≤δ):
    (∀ i j:ℕ, (⟨j,i⟩:Σ _:ℕ,ℕ)∈tFibres a L↔tPair i j∈uIndex (tW a) L) ∧
    (∀ I j:ℕ,(∑ i∈Finset.range (I+1),mD (tPair i j) f)=tMixed I j f) ∧
    uRule (tW a) L f=(∑ j∈Finset.range (tJ a L+1),tMixed (tI a L j) j f) ∧
    uRule (tW 2) 3 g=yQ (tPair 3 0) g+yQ (tPair 1 1) g-yQ (tPair 1 0) g ∧
    wGrid (tW 2) 3=mGrid (tPair 3 0)∪mGrid (tPair 1 1) ∧
    mGrid (tPair 3 0)∩mGrid (tPair 1 1)=mGrid (tPair 1 0) ∧
    (mGrid (tPair 3 0)).card=8 ∧ (mGrid (tPair 1 1)).card=4 ∧
    (mGrid (tPair 1 0)).card=2 ∧ (wGrid (tW 2) 3).card=10 ∧
    wGrid (tW 2) 3=sNodes ∧ Function.Injective sNode ∧
    (∀ i,sNode i=sAngles i) ∧ (∀ i,xWeight (tW 2) 3 (sNode i)=sVal i) ∧
    (∀ i,sNode i∈mGrid (tPair 3 0)↔i.val<8) ∧
    (∀ i,sNode i∈mGrid (tPair 1 1)↔(i.val = 0 ∨ i.val = 4 ∨ 8 ≤ i.val)) ∧
    (∀ i,sNode i∈mGrid (tPair 1 0)↔i.val=0∨i.val=4) ∧
    (xWeight (tW 2) 3 ![0,0]=(-1:ℝ)/8 ∧ xWeight (tW 2) 3 ![Real.pi,0]=(-1:ℝ)/8) ∧
    (xWeight (tW 2) 3 ![0,Real.pi]=(1:ℝ)/4 ∧ xWeight (tW 2) 3 ![Real.pi,Real.pi]=(1:ℝ)/4) ∧
    (∑ x∈wGrid (tW 2) 3,xWeight (tW 2) 3 x)=1 ∧
    xGain (tW 2) 3=3/2 ∧ xGain (tW 2) 3<3 ∧
    IsGreatest (xErrors (tW 2) 3 g δ) (3*δ/2):=
  ⟨t_fibre_mem ha hL,fun I j=>t_first_telescope I j f,t_first_formula ha hL f,q_numeric_combination g,
    s_exact_noise_complete g hδ⟩

end
end MathLibrary.ApproximationTheory.WeightedSparseTenNodes
