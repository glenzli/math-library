import MathLibrary.ApproximationTheory.SmolyakTail

namespace MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakRectangle
open MathLibrary.ApproximationTheory.SmolyakTail
open Set Function
open scoped BigOperators Classical
noncomputable section

def jMinimum {d:ℕ}(hd:0<d)(s:Fin d→ℝ):ℝ:=
  (Finset.univ.image s).min' ⟨s ⟨0,hd⟩,Finset.mem_image.mpr ⟨⟨0,hd⟩,Finset.mem_univ _,rfl⟩⟩

theorem j_min_attain {d:ℕ}(hd:0<d)(s:Fin d→ℝ):∃ i:Fin d,s i=jMinimum hd s:=by
  obtain ⟨i,_,hi⟩:=Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image s)
    ⟨s ⟨0,hd⟩,Finset.mem_image.mpr ⟨⟨0,hd⟩,Finset.mem_univ _,rfl⟩⟩)
  exact ⟨i,hi⟩

theorem j_min_le {d:ℕ}(hd:0<d)(s:Fin d→ℝ)(i:Fin d):jMinimum hd s≤s i:=by
  unfold jMinimum
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem j_min_gt_one {d:ℕ}(hd:0<d){s:Fin d→ℝ}(hs:∀ i,1<s i):1<jMinimum hd s:=by
  obtain ⟨i,hi⟩:=j_min_attain hd s
  rw [←hi]
  exact hs i

def jCritical {d:ℕ}(s:Fin d→ℝ)(t:ℝ):Finset (Fin d):=
  Finset.univ.filter (fun i=>s i=t)

def jSmooth {d:ℕ}(s:Fin d→ℝ)(t:ℝ):Finset (Fin d):=
  Finset.univ\jCritical s t

def jM {d:ℕ}(s:Fin d→ℝ)(t:ℝ):ℕ:=(jCritical s t).card

theorem j_critical_mem {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(i:Fin d):
    i∈jCritical s t↔s i=t:=by simp [jCritical]

theorem j_smooth_mem {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(i:Fin d):
    i∈jSmooth s t↔s i≠t:=by simp [jSmooth,j_critical_mem]

theorem j_partition {d:ℕ}(s:Fin d→ℝ)(t:ℝ):
    Disjoint (jCritical s t) (jSmooth s t) ∧
    jCritical s t∪jSmooth s t=Finset.univ:=by
  constructor
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    exact ((j_smooth_mem s t i).mp hj) ((j_critical_mem s t i).mp hi)
  · ext i
    simp only [Finset.mem_union,j_critical_mem,j_smooth_mem,Finset.mem_univ,iff_true]
    exact em (s i=t)

theorem j_m_pos {d:ℕ}(hd:0<d)(s:Fin d→ℝ):1≤jM s (jMinimum hd s):=by
  obtain ⟨i,hi⟩:=j_min_attain hd s
  exact Finset.card_pos.mpr ⟨i,(j_critical_mem s _ i).mpr hi⟩

theorem j_smooth_strict {d:ℕ}(hd:0<d)(s:Fin d→ℝ){i:Fin d}
    (hi:i∈jSmooth s (jMinimum hd s)):jMinimum hd s<s i:=
  lt_of_le_of_ne (j_min_le hd s i) (Ne.symm ((j_smooth_mem s _ i).mp hi))

def jWeights {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(w:Fin d→ℝ):Prop:=
  (∀ i∈jCritical s t,w i=1) ∧
  (∀ i∈jSmooth s t,1<w i ∧ w i<s i/t)

def jChoice {d:ℕ}(s:Fin d→ℝ)(t:ℝ):Fin d→ℝ:=fun i=>(1+s i/t)/2

theorem j_choice_valid {d:ℕ}(hd:0<d){s:Fin d→ℝ}(hs:∀ i,1<s i):
    jWeights s (jMinimum hd s) (jChoice s (jMinimum hd s)):=by
  have ht:0<jMinimum hd s:=lt_trans (by norm_num) (j_min_gt_one hd hs)
  constructor
  · intro i hi
    have H:= (j_critical_mem s _ i).mp hi
    unfold jChoice
    rw [H,div_self ht.ne']
    norm_num
  · intro i hi
    have H:1<s i/jMinimum hd s:=(lt_div_iff₀ ht).mpr (by
      simpa only [one_mul] using j_smooth_strict hd s hi)
    unfold jChoice
    constructor <;> linarith

theorem j_weight_ge_one {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}
    (hw:jWeights s t w)(i:Fin d):1≤w i:=by
  by_cases hi:i∈jCritical s t
  · exact (hw.1 i hi).ge
  · exact (hw.2 i ((j_smooth_mem s t i).mpr (fun h=>hi ((j_critical_mem s t i).mpr h)))).1.le

theorem j_strict_gaps {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}
    (ht:0<t)(hw:jWeights s t w){i:Fin d}(hi:i∈jSmooth s t):
    0<w i-1 ∧ 0<s i-t*w i:=by
  have H:=hw.2 i hi
  refine ⟨sub_pos.mpr H.1,?_⟩
  have hh: w i*t<s i:=(lt_div_iff₀ ht).mp H.2
  exact sub_pos.mpr (by simpa only [mul_comm] using hh)

theorem j_empty_smooth {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}
    (hw:jWeights s t w)(h:jSmooth s t=∅):w=(fun _=>1):=by
  funext i
  by_contra hi
  have hnot:i∉jCritical s t:=fun hh=>hi (hw.1 i hh)
  have hyes:i∈jSmooth s t:=(j_smooth_mem s t i).mpr (fun he=>hnot ((j_critical_mem s t i).mpr he))
  rw [h] at hyes
  exact Finset.notMem_empty _ hyes

def jCost {d:ℕ}(w:Fin d→ℝ)(l:Fin d→ℕ):ℝ:=∑ i,w i*(l i:ℝ)

def jIndex {d:ℕ}(w:Fin d→ℝ)(L:ℕ):Finset (Fin d→ℕ):=
  (nRect d L).filter (fun l=>jCost w l≤(L:ℝ))

def jRule {d:ℕ}(w:Fin d→ℝ)(L:ℕ)(f:(Fin d→ℝ)→ℂ):ℂ:=
  ∑ l∈jIndex w L,mD l f

theorem j_level_le_cost {d:ℕ}{w:Fin d→ℝ}(hw:∀ i,1≤w i)(l:Fin d→ℕ):
    (mLevel l:ℝ)≤jCost w l:=by
  unfold mLevel jCost
  rw [Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _=>by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw i) (Nat.cast_nonneg (l i):0≤(l i:ℝ)))

theorem j_index_mem {d:ℕ}{w:Fin d→ℝ}(hw:∀ i,1≤w i)(L:ℕ)(l:Fin d→ℕ):
    l∈jIndex w L↔jCost w l≤(L:ℝ):=by
  simp only [jIndex,Finset.mem_filter,n_rect_mem]
  constructor
  · exact And.right
  · intro H
    have hlevel:mLevel l≤L:=by exact_mod_cast (j_level_le_cost hw l).trans H
    exact ⟨fun i=>(o_level_coordinate l i).trans hlevel,H⟩

theorem j_index_zero {d:ℕ}{w:Fin d→ℝ}(hw:∀ i,1≤w i)(L:ℕ):
    (0:Fin d→ℕ)∈jIndex w L:=by
  apply (j_index_mem hw L 0).mpr
  simp [jCost]

theorem j_cost_mono {d:ℕ}{w:Fin d→ℝ}(hw:∀ i,1≤w i){a b:Fin d→ℕ}
    (h:∀ i,a i≤b i):jCost w a≤jCost w b:=by
  unfold jCost
  exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left
    (by exact_mod_cast h i) (le_trans (by norm_num) (hw i)))

theorem j_index_downward {d:ℕ}{w:Fin d→ℝ}(hw:∀ i,1≤w i){L:ℕ}{a b:Fin d→ℕ}
    (hb:b∈jIndex w L)(h:∀ i,a i≤b i):a∈jIndex w L:=
  (j_index_mem hw L a).mpr ((j_cost_mono hw h).trans ((j_index_mem hw L b).mp hb))

theorem j_index_nested {d:ℕ}{w:Fin d→ℝ}(hw:∀ i,1≤w i){L K:ℕ}(h:L≤K):
    jIndex w L⊆jIndex w K:=by
  intro l hl
  exact (j_index_mem hw K l).mpr (((j_index_mem hw L l).mp hl).trans (by exact_mod_cast h))

theorem j_ones_cost {d:ℕ}(l:Fin d→ℕ):
    jCost (fun _ : Fin d=>1) l=(mLevel l:ℝ):=by
  unfold jCost mLevel
  simp [Nat.cast_sum]

theorem j_ones_index (d L:ℕ):jIndex (fun _:Fin d=>1) L=oSparse d L:=by
  ext l
  rw [j_index_mem (fun _=>le_rfl),o_sparse_mem,j_ones_cost]
  exact Nat.cast_le

theorem j_ones_rule {d:ℕ}(L:ℕ)(f:(Fin d→ℝ)→ℂ):jRule (fun _:Fin d=>1) L f=oA L f:=by
  rw [jRule,j_ones_index,oA]

/-- Math Workspace anchor: h-93f5242a65c2a12f
真实有限维最小指数 t=min s_i>1 达到；临界集合R非空，m≥1，与其余方向S严格分割；明确中点权重满足临界1、高平滑1<w_i<s_i/t，两个严格间隙成立。实际层级预算集合为所有非负整数向量满足真实加权和≤L，精确有限枚举、向下封闭、零层入集；真实规则加权有限张量差值和；S为空时还原实际等权oSparse/oA。 -/
theorem j_critical_budget {d:ℕ}(hd:0<d){s:Fin d→ℝ}(hs:∀ i,1<s i):
    1<jMinimum hd s ∧ (∀ i,jMinimum hd s≤s i) ∧
    (∃ i:Fin d,s i=jMinimum hd s) ∧
    1≤jM s (jMinimum hd s) ∧
    Disjoint (jCritical s (jMinimum hd s)) (jSmooth s (jMinimum hd s)) ∧
    jCritical s (jMinimum hd s)∪jSmooth s (jMinimum hd s)=Finset.univ ∧
    jWeights s (jMinimum hd s) (jChoice s (jMinimum hd s)) ∧
    (∀ w:Fin d→ℝ,jWeights s (jMinimum hd s) w→
      (∀ i,1≤w i) ∧
      (∀ i∈jSmooth s (jMinimum hd s),0<w i-1 ∧ 0<s i-jMinimum hd s*w i) ∧
      (∀ L l,l∈jIndex w L↔(∑ i,w i*(l i:ℝ))≤(L:ℝ)) ∧
      (∀ L,(0:Fin d→ℕ)∈jIndex w L) ∧
      (∀ L a b,b∈jIndex w L→(∀ i,a i≤b i)→a∈jIndex w L) ∧
      (∀ L (f:(Fin d→ℝ)→ℂ),jRule w L f=∑ l∈jIndex w L,mD l f) ∧
      (jSmooth s (jMinimum hd s)=∅→w=(fun _=>1) ∧
        ∀ L (f:(Fin d→ℝ)→ℂ),jIndex w L=oSparse d L ∧ jRule w L f=oA L f)):=by
  have ht:=j_min_gt_one hd hs
  refine ⟨ht,j_min_le hd s,j_min_attain hd s,j_m_pos hd s,
    (j_partition s (jMinimum hd s)).1,(j_partition s (jMinimum hd s)).2,j_choice_valid hd hs,
    fun w hw=>?_⟩
  refine ⟨j_weight_ge_one hw,fun _ hi=>j_strict_gaps (by linarith) hw hi,
    j_index_mem (j_weight_ge_one hw),j_index_zero (j_weight_ge_one hw),
    fun _ _ _ hb h=>j_index_downward (j_weight_ge_one hw) hb h,fun _ _=>rfl,fun he=>?_⟩
  have H:=j_empty_smooth hw he
  refine ⟨H,fun L f=>?_⟩
  rw [H]
  exact ⟨j_ones_index d L,j_ones_rule L f⟩

end
end MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
