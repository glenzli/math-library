import MathLibrary.ApproximationTheory.AnisotropicGridUpper

namespace MathLibrary.ApproximationTheory.AnisotropicGridLower
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SmolyakGridLower
open MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
open MathLibrary.ApproximationTheory.AnisotropicCriticalGrouping
open MathLibrary.ApproximationTheory.AnisotropicGeometricRate
open MathLibrary.ApproximationTheory.AnisotropicWeightedGrid
open MathLibrary.ApproximationTheory.AnisotropicGridUpper
open Set Function
open scoped BigOperators Classical
noncomputable section

def cEmbed {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(u:Fin (jM s t)→ℕ):Fin d→ℕ:=
  lFill s t 0 u

def cPositive {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(L:ℕ):Finset (Fin d→ℕ):=
  (sPositive (jM s t) L).image (cEmbed s t)

theorem c_embed_injective {d:ℕ}(s:Fin d→ℝ)(t:ℝ):Injective (cEmbed s t):=by
  intro u v h
  have he:=congrArg (lCrit s t) h
  simpa only [cEmbed,l_crit_fill] using he

theorem c_embed_cost {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}
    (hw:jWeights s t w)(u:Fin (jM s t)→ℕ):jCost w (cEmbed s t u)=(mLevel u:ℝ):=by
  unfold cEmbed
  rw [l_cost_split hw,l_crit_fill,l_smooth_fill]
  simp [lA]

theorem c_prod_split {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(g:Fin d→ℕ):
    (∏ i,g i)=(∏ i:↥(jCritical s t),g i)*(∏ i:↥(jSmooth s t),g i):=by
  calc
    _=∏ i∈jCritical s t∪jSmooth s t,g i:=by rw [(j_partition s t).2]
    _=(∏ i∈jCritical s t,g i)*(∏ i∈jSmooth s t,g i):=Finset.prod_union (j_partition s t).1
    _=_:=by
      change _=(∏ i∈(jCritical s t).attach,g i)*(∏ i∈(jSmooth s t).attach,g i)
      rw [Finset.prod_attach,Finset.prod_attach]

theorem c_embed_product {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(u:Fin (jM s t)→ℕ):
    (∏ i,rHn (cEmbed s t u i))=∏ j,rHn (u j):=by
  rw [c_prod_split s t]
  have hcrit:(∏ i:↥(jCritical s t),rHn (cEmbed s t u i))=∏ j,rHn (u j):=by
    apply Fintype.prod_equiv (lCritEquiv s t)
    intro i
    rw [cEmbed,l_fill_crit_at]
  have hsm:(∏ i:↥(jSmooth s t),rHn (cEmbed s t u i))=1:=by
    apply Finset.prod_eq_one
    intro i _
    simpa only [cEmbed,l_fill_smooth_at] using (show rHn (0:ℕ)=1 from rfl)
  rw [hcrit,hsm,mul_one]

theorem c_positive_subset {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}
    (hw:jWeights s t w)(L:ℕ):cPositive s t L⊆jIndex w L:=by
  intro l hl
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hl
  rw [j_index_mem (j_weight_ge_one hw),c_embed_cost hw,((s_positive_mem u).mp hu).1]

theorem c_positive_card {d L:ℕ}{s:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hL:jM s t≤L):
    (cPositive s t L).card=(L-1).choose (jM s t-1):=by
  unfold cPositive
  rw [Finset.card_image_of_injective _ (c_embed_injective s t),s_positive_card hm hL]

theorem c_positive_product {d L:ℕ}{s:Fin d→ℝ}{t:ℝ}(l:Fin d→ℕ)(hl:l∈cPositive s t L):
    (∏ i,rHn (l i))=2^(L-jM s t):=by
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hl
  rw [c_embed_product]
  exact s_positive_tensor u hu

theorem c_grid_lower {d L:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}
    (hm:0<jM s t)(hL:jM s t≤L)(hw:jWeights s t w):
    2^(L-jM s t)*(L-1).choose (jM s t-1)≤aN w L:=by
  rw [a_grid_exact_count (j_weight_ge_one hw)]
  calc
    _=(cPositive s t L).card*2^(L-jM s t):=by rw [c_positive_card hm hL,Nat.mul_comm]
    _=∑ l∈cPositive s t L,∏ i,rHn (l i):=
      (Finset.sum_const_nat (fun l hl=>c_positive_product l hl)).symm
    _≤_:=Finset.sum_le_sum_of_subset (c_positive_subset hw L)

theorem c_grid_asymp_lower {d L:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}
    (hm:0<jM s t)(hL:2*jM s t≤L)(hw:jWeights s t w):
    sLo (jM s t)*(2:ℝ)^L*((L:ℝ)+1)^(jM s t-1)≤(aN w L:ℝ):=by
  let m:=jM s t
  have hmL:m≤L:=by dsimp [m];omega
  have hpow:(2:ℝ)^L=(2:ℝ)^(L-m)*(2:ℝ)^m:=by rw [←pow_add,Nat.sub_add_cancel hmL]
  change sLo m*(2:ℝ)^L*((L:ℝ)+1)^(m-1)≤(aN w L:ℝ)
  calc
    _=(2:ℝ)^(L-m)*((((L:ℝ)+1)/2)^(m-1)/((m-1).factorial:ℝ)):=by
      unfold sLo
      rw [hpow,div_pow]
      have h₂:(2:ℝ)^m≠0:=by positivity
      have h₃:(2:ℝ)^(m-1)≠0:=by positivity
      have h₄:((m-1).factorial:ℝ)≠0:=by positivity
      field_simp [h₂,h₃,h₄]
    _≤(2:ℝ)^(L-m)*((L-1).choose (m-1):ℝ):=
      mul_le_mul_of_nonneg_left (s_lower_choose hm hL) (by positivity)
    _≤_:=by exact_mod_cast c_grid_lower hm hmL hw

theorem c_cost_geom_pos {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}
    (hw:jWeights s t w):0<bGeom s t w:=by
  unfold bGeom
  apply Finset.prod_pos
  intro i _
  have hg:0<bGap w i:=sub_pos.mpr (hw.2 i i.property).1
  exact inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (neg_neg_of_pos hg)))

theorem c_grid_asymptotic {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}
    (hm:0<jM s t)(hw:jWeights s t w):
    ∃ a b:ℝ,0<a ∧ 0<b ∧ ∀ L≥2*jM s t,
      a*(2:ℝ)^L*(1+(L:ℝ))^(jM s t-1)≤(aN w L:ℝ) ∧
      (aN w L:ℝ)≤b*(2:ℝ)^L*(1+(L:ℝ))^(jM s t-1):=by
  refine ⟨sLo (jM s t),bC d*bGeom s t w,s_lower_const_pos _,
    mul_pos (b_C_pos (b_dimension_positive hm).1) (c_cost_geom_pos hw),fun L hL=>⟨?_,?_⟩⟩
  · rw [add_comm 1 (L:ℝ)]
    exact c_grid_asymp_lower hm hL hw
  · exact (b_upper hm hw L).trans_eq (by ring)

-- Complete source111–117: actual positive critical layer family, precise count, actual weighted-grid lower,
-- and two-sided fixed-parameter order, with no claim about arbitrary grid algorithms.
/-- Math Workspace anchor: h-a1a187f6f6d8c26a
实际加权网格下界：所有高平滑坐标置零且临界坐标为正、和L的差层向量由真正 lFill 注入实际 jIndex，L≥m时恰 binom(L−1,m−1) 个且每个差层张量2^(L−m) 个节点，实际差层互斥使 N_L^w≥2^(L−m) binom(L−1,m−1)。固定参数下结合已验实际正余隙上界，真实点数双边阶 2^L(1+L)^(m−1)，统一充分大 L≥2m、显式正上下常数。 -/
theorem c_lower_complete {d:ℕ}(hd:0<d){s w:Fin d→ℝ}(hw:jWeights s (jMinimum hd s) w):
    (∀ L≥jM s (jMinimum hd s),
      (cPositive s (jMinimum hd s) L).card=(L-1).choose (jM s (jMinimum hd s)-1) ∧
      cPositive s (jMinimum hd s) L⊆jIndex w L ∧
      (∀ l∈cPositive s (jMinimum hd s) L,(∏ i,rHn (l i))=2^(L-jM s (jMinimum hd s))) ∧
      2^(L-jM s (jMinimum hd s))*(L-1).choose (jM s (jMinimum hd s)-1)≤aN w L) ∧
    (∃ a b:ℝ,0<a ∧ 0<b ∧ ∀ L≥2*jM s (jMinimum hd s),
      a*(2:ℝ)^L*(1+(L:ℝ))^(jM s (jMinimum hd s)-1)≤(aN w L:ℝ) ∧
      (aN w L:ℝ)≤b*(2:ℝ)^L*(1+(L:ℝ))^(jM s (jMinimum hd s)-1)):=by
  have hm:0<jM s (jMinimum hd s):=j_m_pos hd s
  exact ⟨fun L hL=>⟨c_positive_card hm hL,c_positive_subset hw L,c_positive_product,c_grid_lower hm hL hw⟩,
    c_grid_asymptotic hm hw⟩

-- Complete Exercise3. Source159–163, entire paired solution4075–4091.
/-- Math Workspace anchor: h-87fd074ccd77c291
完整配答：实际加权差层网格互斥并及精确N，真临界方向有限分组、点数上界和真正正临界层下界、两个严格几何余隙分别为 w_i−1>0 和 s_i−tw_i>0，相应有限几何积；任一等号造成相应余隙级数实际非 Summable（非声称实际有限网格发散）。 -/
theorem c_ex3 {d:ℕ}(hd:0<d){s w:Fin d→ℝ}(hs:∀ i,1<s i)(hw:jWeights s (jMinimum hd s) w):
    (∀ L:ℕ,aGrid w L=(jIndex w L).biUnion rHGrid) ∧
    (∀ a b:Fin d→ℕ,a≠b→Disjoint (rHGrid a) (rHGrid b)) ∧
    rHn 0=1 ∧ (∀ n:ℕ,0<n → rHn n=2^(n-1)) ∧
    (∀ L:ℕ,aN w L=∑ l∈jIndex w L,∏ i,rHn (l i)) ∧
    (∀ L:ℕ,aN w L≤∑ v∈bVIndex s (jMinimum hd s) w L,
      2^(bVLevel v)*bInner (jM s (jMinimum hd s)) (bB w L v)) ∧
    (∀ L:ℕ,(aN w L:ℝ)≤bC d*(2:ℝ)^L*(1+(L:ℝ))^(jM s (jMinimum hd s)-1)*
      bGeom s (jMinimum hd s) w) ∧
    (∀ L≥jM s (jMinimum hd s),
      2^(L-jM s (jMinimum hd s))*(L-1).choose (jM s (jMinimum hd s)-1)≤aN w L) ∧
    (∀ i∈jSmooth s (jMinimum hd s),0<w i-1 ∧ 0<s i-jMinimum hd s*w i) ∧
    Summable (bSurplus (s:=s) (t:=jMinimum hd s) w) ∧
    (∑' v:↥(jSmooth s (jMinimum hd s))→ℕ,bSurplus w v)=
      ∏ i:↥(jSmooth s (jMinimum hd s)),(1-(2:ℝ)^(-(w i-1)))⁻¹ ∧
    Summable (qSurplus s (jMinimum hd s) w) ∧
    (∑' v:↥(jSmooth s (jMinimum hd s))→ℕ,qSurplus s (jMinimum hd s) w v)=
      ∏ i:↥(jSmooth s (jMinimum hd s)),(1-(2:ℝ)^(-(s i-jMinimum hd s*w i)))⁻¹ ∧
    (∀ w':Fin d→ℝ,∀ i:↥(jSmooth s (jMinimum hd s)),w' i=1→
      ¬Summable (bSurplus (s:=s) (t:=jMinimum hd s) w')) ∧
    (∀ w':Fin d→ℝ,∀ i:↥(jSmooth s (jMinimum hd s)),w' i=s i/jMinimum hd s→
      ¬Summable (qSurplus s (jMinimum hd s) w')):=by
  have ht:0<jMinimum hd s:=by linarith [j_min_gt_one hd hs]
  have hm:0<jM s (jMinimum hd s):=j_m_pos hd s
  have hw1:=j_weight_ge_one hw
  refine ⟨a_grid_difference_partition hw1,fun _ _ h=>r_HGrid_disjoint h,rfl,?_,
    a_grid_exact_count hw1,b_grouped_upper hm hw,b_upper hm hw,fun _ hL=>c_grid_lower hm hL hw,
    fun _ hi=>j_strict_gaps ht hw hi,(b_surplus_sum hw).1,(b_surplus_sum hw).2,
    (q_surplus_sum ht hw).1,(q_surplus_sum ht hw).2,
    fun _ i hi=>b_zero_cost_gap_diverges i hi,fun _ i hi=>q_saturated_diverges ht i hi⟩
  intro n hn
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [rHn,Nat.succ_sub_one]

end
end MathLibrary.ApproximationTheory.AnisotropicGridLower
