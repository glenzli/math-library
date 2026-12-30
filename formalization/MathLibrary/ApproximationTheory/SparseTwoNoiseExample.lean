import MathLibrary.ApproximationTheory.SparseMergedNoiseGain

namespace MathLibrary.ApproximationTheory.SparseTwoNoiseExample
open MathLibrary.ApproximationTheory.PeriodicTrapezoid
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakRectangle
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SmolyakGridLower
open MathLibrary.ApproximationTheory.SparseCombination
open MathLibrary.ApproximationTheory.SparseCombinationExample
open MathLibrary.ApproximationTheory.SparseCombinationNoise
open MathLibrary.ApproximationTheory.SparseMergedNoiseGain
open Set Function
open scoped BigOperators Classical
noncomputable section

def cCode (i:Fin 8):Fin 2→ℕ:=
  match i.val with
  | 0=>![0,0]
  | 1=>![2,0]
  | 2=>![0,2]
  | 3=>![1,0]
  | 4=>![3,0]
  | 5=>![0,1]
  | 6=>![0,3]
  | _=>![2,2]

def cLevel (i:Fin 8):Fin 2→ℕ:=
  match i.val with
  | 0=>![0,0]
  | 1=>![1,0]
  | 2=>![0,1]
  | 3=>![2,0]
  | 4=>![2,0]
  | 5=>![0,2]
  | 6=>![0,2]
  | _=>![1,1]

def cNode (i:Fin 8):Fin 2→ℝ:=fun j=>qGrid 4 (cCode i j)

def cAngles (i:Fin 8):Fin 2→ℝ:=
  match i.val with
  | 0=>![0,0]
  | 1=>![Real.pi,0]
  | 2=>![0,Real.pi]
  | 3=>![Real.pi/2,0]
  | 4=>![3*Real.pi/2,0]
  | 5=>![0,Real.pi/2]
  | 6=>![0,3*Real.pi/2]
  | _=>![Real.pi,Real.pi]

theorem c_angles (i:Fin 8):cNode i=cAngles i:=by
  fin_cases i <;> funext j <;> fin_cases j <;>
    simp [cNode,cCode,cAngles,qGrid] <;> ring

theorem c_code_injective : Function.Injective cCode:=by
  have H:∀ i j:Fin 8,cCode i 0=cCode j 0→cCode i 1=cCode j 1→i=j:=by decide
  intro i j h
  exact H i j (congrFun h 0) (congrFun h 1)

theorem c_node_injective : Function.Injective cNode:=by
  intro i j h
  apply c_code_injective
  funext k
  exact x_grid_injective (by decide :0<4) (congrFun h k)

theorem c_q_scale {l:ℕ}(hl:l≤2)(b:ℕ):qGrid (2^l) b=qGrid 4 (2^(2-l)*b):=by
  have H:(2:ℕ)^l*2^(2-l)=4:=by rw [←pow_add,Nat.add_sub_of_le hl];rfl
  have HR:((2^l:ℕ):ℝ)*((2^(2-l):ℕ):ℝ)=4:=by exact_mod_cast H
  unfold qGrid
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  rw [show (4:ℝ)=((2^l:ℕ):ℝ)*((2^(2-l):ℕ):ℝ) from HR.symm]
  have h1:((2^l:ℕ):ℝ)≠0:=by positivity
  have h2:((2^(2-l):ℕ):ℝ)≠0:=by positivity
  field_simp [h1,h2]

theorem c_grid_iff {l a:ℕ}(hl:l≤2)(ha:a<4):
    qGrid 4 a∈xGrid l↔2^(2-l)∣a:=by
  unfold xGrid
  constructor
  · intro h
    obtain ⟨b,_,hb⟩:=Finset.mem_image.mp h
    rw [c_q_scale hl] at hb
    exact ⟨b,(x_grid_injective (by decide :0<4) hb).symm⟩
  · rintro ⟨b,hb⟩
    subst a
    refine Finset.mem_image.mpr ⟨b,Finset.mem_range.mpr ?_,c_q_scale hl b⟩
    have H:(2:ℕ)^(2-l)*2^l=4:=by rw [mul_comm,←pow_add,Nat.add_sub_of_le hl];rfl
    by_contra hn
    have hh:2^l≤b:=le_of_not_gt hn
    have H' := Nat.mul_le_mul_left (2^(2-l)) hh
    rw [H] at H'
    omega

theorem c_code_bound (i:Fin 8)(j:Fin 2):cCode i j<4:=by
  have H:∀ i:Fin 8,∀ j:Fin 2,cCode i j<4:=by decide
  exact H i j

theorem c_level_bound (i:Fin 8):mLevel (cLevel i)≤2:=by
  have H:∀ i:Fin 8,mLevel (cLevel i)≤2:=by decide
  exact H i

theorem c_level_dvd (i:Fin 8)(j:Fin 2):2^(2-cLevel i j)∣cCode i j:=by
  have H:∀ i:Fin 8,∀ j:Fin 2,2^(2-cLevel i j)∣cCode i j:=by decide
  exact H i j

theorem c_node_mem (i:Fin 8):cNode i∈rGrid 2 2:=by
  apply (r_grid_mem _).mpr
  refine ⟨cLevel i,c_level_bound i,fun j=>?_⟩
  exact (c_grid_iff ((o_level_coordinate (cLevel i) j).trans (c_level_bound i)) (c_code_bound i j)).mpr (c_level_dvd i j)

def cNodes:Finset (Fin 2→ℝ):=Finset.univ.image cNode

theorem c_nodes_card:cNodes.card=8:=by
  rw [cNodes,Finset.card_image_of_injective _ c_node_injective,Finset.card_univ,Fintype.card_fin]

theorem c_grid_exact:rGrid 2 2=cNodes:=by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
    exact c_node_mem i
  · rw [c_nodes_card]
    exact s_two_counts.2.2.1.le

def cQCode (l a:ℕ):ℂ:=if 2^(2-l)∣a then ((2^l:ℕ):ℂ)⁻¹ else 0

def cDCode :ℕ→ℕ→ℂ
  | 0,a=>cQCode 0 a
  | l+1,a=>cQCode (l+1) a-cQCode l a

theorem c_Q_code {l a:ℕ}(hl:l≤2)(ha:a<4):nQW l (qGrid 4 a)=cQCode l a:=by
  unfold nQW cQCode
  by_cases h:2^(2-l)∣a
  · rw [if_pos ((c_grid_iff hl ha).mpr h),if_pos h]
    rfl
  · rw [if_neg (fun hx=>h ((c_grid_iff hl ha).mp hx)),if_neg h]

theorem c_D_code {l a:ℕ}(hl:l≤2)(ha:a<4):nDW l (qGrid 4 a)=cDCode l a:=by
  cases l with
  | zero=>exact c_Q_code (by decide) ha
  | succ l=>
    simp only [nDW,cDCode]
    rw [c_Q_code hl ha,c_Q_code (by omega :l≤2) ha]

def cWeightCode (i:Fin 8):ℂ:=
  ∑ n∈Finset.range 3,∑ a∈Finset.range (n+1),
    cDCode a (cCode i 0)*cDCode (n-a) (cCode i 1)

theorem c_weight_code (i:Fin 8):sWeight 2 (cNode i)=cWeightCode i:=by
  rw [e_weight_two_formula,cWeightCode]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro a ha
  have hn':n≤2:=by have :=Finset.mem_range.mp hn;omega
  have ha':a≤n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  change nDW a (qGrid 4 (cCode i 0))*nDW (n-a) (qGrid 4 (cCode i 1))=_
  rw [c_D_code (ha'.trans hn') (c_code_bound i 0),
    c_D_code ((Nat.sub_le n a).trans hn') (c_code_bound i 1)]

def cWVal (i:Fin 8):ℂ:=if i.val=0 then -1/4 else if i.val≤2 then 0 else 1/4

theorem c_weight_value (i:Fin 8):sWeight 2 (cNode i)=cWVal i:=by
  rw [c_weight_code]
  fin_cases i <;> norm_num [cWeightCode,cDCode,cQCode,cCode,cWVal,Finset.sum_range_succ]

theorem c_weights_all:
    sWeight 2 ![0,0]=(-1:ℂ)/4 ∧ sWeight 2 ![Real.pi,0]=0 ∧ sWeight 2 ![0,Real.pi]=0 ∧
    sWeight 2 ![Real.pi/2,0]=(1:ℂ)/4 ∧ sWeight 2 ![3*Real.pi/2,0]=(1:ℂ)/4 ∧
    sWeight 2 ![0,Real.pi/2]=(1:ℂ)/4 ∧ sWeight 2 ![0,3*Real.pi/2]=(1:ℂ)/4 ∧
    sWeight 2 ![Real.pi,Real.pi]=(1:ℂ)/4:=by
  have H:∀ i:Fin 8,sWeight 2 (cAngles i)=cWVal i:=fun i=>(c_angles i) ▸ c_weight_value i
  exact ⟨H 0,H 1,H 2,H 3,H 4,H 5,H 6,H 7⟩

theorem c_gain:bGain 2 2=3/2:=by
  rw [bGain,c_grid_exact,cNodes,Finset.sum_image (fun _ _ _ _ h=>c_node_injective h)]
  simp_rw [c_weight_value]
  norm_num [Fin.sum_univ_succ,cWVal,Complex.norm_div]

theorem c_shell:yShell 2 2=({![2,0],![1,1],![0,2],![1,0],![0,1]}:Finset (Fin 2→ℕ)):=by
  ext l
  simp only [y_shell_mem,mLevel,Fin.sum_univ_two,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    have H:(l 0=2∧l 1=0)∨(l 0=1∧l 1=1)∨(l 0=0∧l 1=2)∨(l 0=1∧l 1=0)∨(l 0=0∧l 1=1):=by omega
    rcases H with ⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩|⟨h0,h1⟩
    · left;funext j;fin_cases j <;> simp [h0,h1]
    · right;left;funext j;fin_cases j <;> simp [h0,h1]
    · right;right;left;funext j;fin_cases j <;> simp [h0,h1]
    · right;right;right;left;funext j;fin_cases j <;> simp [h0,h1]
    · right;right;right;right;funext j;fin_cases j <;> simp [h0,h1]
  · rintro (rfl|rfl|rfl|rfl|rfl) <;> norm_num

theorem c_combination (f:(Fin 2→ℝ)→ℂ):
    oA 2 f=yQ ![2,0] f+yQ ![1,1] f+yQ ![0,2] f-yQ ![1,0] f-yQ ![0,1] f:=by
  have h01:(![2,0]:Fin 2→ℕ)≠![1,1]:=by intro h;have H:=congrFun h 0;norm_num at H
  have h02:(![2,0]:Fin 2→ℕ)≠![0,2]:=by intro h;have H:=congrFun h 0;norm_num at H
  have h03:(![2,0]:Fin 2→ℕ)≠![1,0]:=by intro h;have H:=congrFun h 0;norm_num at H
  have h04:(![2,0]:Fin 2→ℕ)≠![0,1]:=by intro h;have H:=congrFun h 0;norm_num at H
  have h12:(![1,1]:Fin 2→ℕ)≠![0,2]:=by intro h;have H:=congrFun h 0;norm_num at H
  have h13:(![1,1]:Fin 2→ℕ)≠![1,0]:=by intro h;have H:=congrFun h 1;norm_num at H
  have h14:(![1,1]:Fin 2→ℕ)≠![0,1]:=by intro h;have H:=congrFun h 0;norm_num at H
  have h23:(![0,2]:Fin 2→ℕ)≠![1,0]:=by intro h;have H:=congrFun h 0;norm_num at H
  have h24:(![0,2]:Fin 2→ℕ)≠![0,1]:=by intro h;have H:=congrFun h 1;norm_num at H
  have h34:(![1,0]:Fin 2→ℕ)≠![0,1]:=by intro h;have H:=congrFun h 0;norm_num at H
  rw [y_combination (d:=2) (by decide) 2 f,c_shell,
    Finset.sum_insert (by simp [h01,h02,h03,h04]),Finset.sum_insert (by simp [h12,h13,h14]),
    Finset.sum_insert (by simp [h23,h24]),Finset.sum_insert (by simp [h34]),Finset.sum_singleton]
  norm_num [mLevel,Fin.sum_univ_two]
  ring

theorem c_combination_gain:aCoeffNat 2 2=5:=by
  rw [a_coeff_group (d:=2) (by decide)]
  norm_num [aBudgetSum,oCount,Finset.sum_range_succ]

theorem c_sharp_error (f:(Fin 2→ℝ)→ℂ){δ:ℝ}(hδ:0≤δ):
    IsGreatest (bErrors 2 f δ) (3*δ/2):=by
  have H:=b_error_maximum 2 f hδ
  rw [c_gain] at H
  convert H using 1
  ring

/-- Math Workspace anchor: h-e8a7ff5e29770605
实际二维L=2稀疏网格恰八点：原点−1/4、两半圈点零、四轴四分之一/四分之三圈点和(π,π)各1/4；真实组合五个张量项，总权重1、绝对权重和3/2，准确可达噪声3δ/2，小于组合系数和5。 -/
theorem c_example (f:(Fin 2→ℝ)→ℂ){δ:ℝ}(hδ:0≤δ):
    oA 2 f=yQ ![2,0] f+yQ ![1,1] f+yQ ![0,2] f-yQ ![1,0] f-yQ ![0,1] f ∧
    rGrid 2 2=cNodes ∧ cNodes.card=8 ∧ (∀ i,cNode i=cAngles i) ∧
    (∀ i,sWeight 2 (cNode i)=cWVal i) ∧
    (∑ x∈rGrid 2 2,sWeight 2 x)=1 ∧ bGain 2 2=3/2 ∧
    aCoeffNat 2 2=5 ∧ bGain 2 2<(aCoeffNat 2 2:ℝ) ∧
    IsGreatest (bErrors 2 f δ) (3*δ/2):=
  ⟨c_combination f,c_grid_exact,c_nodes_card,c_angles,c_weight_value,b_weight_sum 2,c_gain,
    c_combination_gain,by rw [c_gain,c_combination_gain];norm_num,c_sharp_error f hδ⟩

/-- Math Workspace anchor: h-b75dea6947172c5d
完整配答：实际同一公共网格有界误差，两级组合数噪声界，实际合并权重加权和及绝对和精确最大误差、实符号达到；实际二维L=2五项组合、八节点全体真实权重、归一总和与3/2、精确3δ/2。 -/
theorem c_ex3 {d:ℕ}(hd:0<d)(L:ℕ)(f:(Fin d→ℝ)→ℂ)(g:(Fin 2→ℝ)→ℂ)
    {δ:ℝ}(hδ:0≤δ):
    (∀ (η:(Fin d→ℝ)→ℂ),(∀ x∈rGrid d L,‖η x‖≤δ)→
      ‖oA L (fun x=>f x+η x)-oA L f‖≤
        δ*∑ m∈Finset.range (min (d-1) L+1),((d-1).choose m:ℝ)*((L-m+d-1).choose (d-1):ℝ)) ∧
    δ*(∑ m∈Finset.range (min (d-1) L+1),((d-1).choose m:ℝ)*((L-m+d-1).choose (d-1):ℝ))≤
      δ*2^(d-1)*((L+d-1).choose (d-1):ℝ) ∧
    (∀ η:(Fin d→ℝ)→ℂ,oA L (fun x=>f x+η x)-oA L f=∑ x∈rGrid d L,sWeight L x*η x) ∧
    (∀ η:(Fin d→ℝ)→ℂ,(∀ x∈rGrid d L,‖η x‖≤δ)→
      ‖oA L (fun x=>f x+η x)-oA L f‖≤δ*bGain d L) ∧
    (∀ x:Fin d→ℝ,‖bNoise L δ x‖=δ) ∧
    ‖oA L (fun x=>f x+bNoise L δ x)-oA L f‖=δ*bGain d L ∧
    IsGreatest (bErrors L f δ) (δ*bGain d L) ∧
    oA 2 g=yQ ![2,0] g+yQ ![1,1] g+yQ ![0,2] g-yQ ![1,0] g-yQ ![0,1] g ∧
    rGrid 2 2=cNodes ∧ cNodes.card=8 ∧ (∀ i,cNode i=cAngles i) ∧
    (∀ i,sWeight 2 (cNode i)=cWVal i) ∧
    (∑ x∈rGrid 2 2,sWeight 2 x)=1 ∧ bGain 2 2=3/2 ∧
    IsGreatest (bErrors 2 g δ) (3*δ/2):=by
  have hzero:∀ x∈rGrid d L,‖(fun _ :Fin d→ℝ=>(0:ℂ)) x‖≤δ:=by
    intro _ _
    simpa only [norm_zero] using hδ
  exact ⟨fun η hη=>(a_noise_bound hd L f η hδ hη).1,
    (a_noise_bound hd L f (fun _=>0) hδ hzero).2,
    b_error_identity L f,fun η hη=>b_noise_upper L f η hη,b_noise_norm L hδ,
    b_noise_attained L f hδ,b_error_maximum L f hδ,
    c_combination g,c_grid_exact,c_nodes_card,c_angles,c_weight_value,b_weight_sum 2,c_gain,c_sharp_error g hδ⟩

end
end MathLibrary.ApproximationTheory.SparseTwoNoiseExample
