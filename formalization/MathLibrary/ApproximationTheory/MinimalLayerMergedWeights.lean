import MathLibrary.ApproximationTheory.MinimalLayerWeights

namespace MathLibrary.ApproximationTheory.MinimalLayerMergedWeights
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SmolyakGridLower
open MathLibrary.ApproximationTheory.SparseMergedNoiseGain
open MathLibrary.ApproximationTheory.MinimalLayerWeights
open Set Function
open scoped BigOperators Classical
noncomputable section

def kCoeff (d t:ℕ):ℝ:=∑ u∈oSparse d t,∏ i,gV (u i)
def kEligible {d:ℕ}(j:Fin d→ℕ)(L:ℕ):Finset (Fin d→ℕ):=
  (oSparse d L).filter (fun l=>∀ i,j i≤l i)

theorem k_tensor_mem {d:ℕ}{j:Fin d→ℕ}{x:Fin d→ℝ}(hx:∀ i,x i∈rH (j i))(l:Fin d→ℕ):
    x∈mGrid l↔∀ i,j i≤l i:=by
  simp only [mGrid,Fintype.mem_piFinset]
  exact forall_congr' (fun i=>g_grid_iff (hx i) (l i))

theorem k_grid_unique {d L:ℕ}(x:Fin d→ℝ):
    x∈rGrid d L↔∃! j:Fin d→ℕ,mLevel j≤L ∧ ∀ i,x i∈rH (j i):=by
  constructor
  · intro hx
    obtain ⟨l,hl,hxl⟩:=(r_grid_mem x).mp hx
    choose j hj hxj using (fun i:Fin d=>r_H_cover (l i) (hxl i))
    have hsum:mLevel j≤mLevel l:=Finset.sum_le_sum (fun i _=>hj i)
    refine ⟨j,⟨hsum.trans hl,hxj⟩,?_⟩
    intro j' hj'
    funext i
    exact r_H_unique (hj'.2 i) (hxj i)
  · rintro ⟨j,⟨hj,hx⟩,_⟩
    exact (r_grid_mem x).mpr ⟨j,hj,fun i=>r_H_subset (j i) (hx i)⟩

theorem k_grid_level_iff {d L:ℕ}{j:Fin d→ℕ}{x:Fin d→ℝ}(hx:∀ i,x i∈rH (j i)):
    x∈rGrid d L↔mLevel j≤L:=by
  constructor
  · intro H
    obtain ⟨l,hl,hxl⟩:=(r_grid_mem x).mp H
    have h:∀ i,j i≤l i:=fun i=>(g_grid_iff (hx i) (l i)).mp (hxl i)
    exact (show mLevel j≤mLevel l from Finset.sum_le_sum (fun i _=>h i)).trans hl
  · intro h
    exact (r_grid_mem x).mpr ⟨j,h,fun i=>r_H_subset (j i) (hx i)⟩

theorem k_level_add {d:ℕ}(j u:Fin d→ℕ):mLevel (j+u)=mLevel j+mLevel u:=by
  simp [mLevel,Pi.add_apply,Finset.sum_add_distrib]

theorem k_eligible_mem {d L:ℕ}(j l:Fin d→ℕ):
    l∈kEligible j L↔mLevel l≤L ∧ ∀ i,j i≤l i:=by
  simp only [kEligible,Finset.mem_filter,o_sparse_mem]

theorem k_add_sub {d:ℕ}{j l:Fin d→ℕ}(h:∀ i,j i≤l i):j+(l-j)=l:=by
  funext i
  change j i+(l i-j i)=l i
  have hi:=h i
  omega

theorem k_sub_add {d:ℕ}(j u:Fin d→ℕ):(j+u)-j=u:=by
  funext i
  change j i+u i-j i=u i
  omega

theorem k_shift_forward {d L:ℕ}(j l:Fin d→ℕ)(hl:l∈kEligible j L):
    l-j∈oSparse d (L-mLevel j):=by
  have H: mLevel l≤L ∧ ∀ i,j i≤l i:=(k_eligible_mem j l).mp hl
  have he:=k_level_add j (l-j)
  rw [k_add_sub H.2] at he
  exact (o_sparse_mem (l-j)).mpr (by omega)

theorem k_shift_backward {d L:ℕ}(j u:Fin d→ℕ)(hj:mLevel j≤L)
    (hu:u∈oSparse d (L-mLevel j)):j+u∈kEligible j L:=by
  apply (k_eligible_mem j (j+u)).mpr
  refine ⟨?_,fun i=>?_⟩
  · rw [k_level_add]
    have H: mLevel u≤L-mLevel j:=(o_sparse_mem u).mp hu
    omega
  · change j i≤j i+u i
    omega

theorem k_shift_sum {d L:ℕ}(j:Fin d→ℕ)(hj:mLevel j≤L):
    (∑ l∈kEligible j L,∏ i,gV (l i-j i))=
      ∑ u∈oSparse d (L-mLevel j),∏ i,gV (u i):=by
  refine Finset.sum_bij' (fun l _=>l-j) (fun u _=>j+u)
    (fun l hl=>k_shift_forward j l hl) (fun u hu=>k_shift_backward j u hj hu) ?_ ?_ ?_
  · intro l hl
    exact k_add_sub ((k_eligible_mem j l).mp hl).2
  · intro u _
    exact k_sub_add j u
  · intro l _
    rfl

theorem k_tensor_factor {d:ℕ}{j:Fin d→ℕ}{x:Fin d→ℝ}(hx:∀ i,x i∈rH (j i))
    {l:Fin d→ℕ}(h:∀ i,j i≤l i):
    (∏ i,bDWeight (l i) (x i))=(1/2:ℝ)^(mLevel j)*∏ i,gV (l i-j i):=by
  calc
    _=∏ i,(1/2:ℝ)^(j i)*gV (l i-j i):=
      Finset.prod_congr rfl (fun i _=>g_normalized_weight (hx i) (h i))
    _=(∏ i,(1/2:ℝ)^(j i))*(∏ i,gV (l i-j i)):=Finset.prod_mul_distrib
    _=_:=by unfold mLevel;rw [Finset.prod_pow_eq_pow_sum]

theorem k_tensor_zero {d:ℕ}{j:Fin d→ℕ}{x:Fin d→ℝ}(hx:∀ i,x i∈rH (j i))
    (l:Fin d→ℕ)(h:¬∀ i,j i≤l i):(∏ i,bDWeight (l i) (x i))=0:=by
  push Not at h
  obtain ⟨i,hi⟩:=h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [g_normalized_all (hx i),if_neg (not_le.mpr hi)])

theorem k_actual_weight {d L:ℕ}{j:Fin d→ℕ}{x:Fin d→ℝ}(hx:∀ i,x i∈rH (j i))
    (hj:mLevel j≤L):
    bWeight L x=(1/2:ℝ)^(mLevel j)*kCoeff d (L-mLevel j):=by
  unfold bWeight
  calc
    _=∑ l∈kEligible j L,∏ i,bDWeight (l i) (x i):=by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro l hl hn
      apply k_tensor_zero hx
      intro H
      exact hn (Finset.mem_filter.mpr ⟨hl,H⟩)
    _=∑ l∈kEligible j L,(1/2:ℝ)^(mLevel j)*∏ i,gV (l i-j i):=
      Finset.sum_congr rfl (fun l hl=>k_tensor_factor hx ((k_eligible_mem j l).mp hl).2)
    _=_:=by unfold kCoeff;rw [←Finset.mul_sum,k_shift_sum j hj]

theorem k_actual_rule {d:ℕ}(L:ℕ)(f:(Fin d→ℝ)→ℂ):
    oA L f=∑ x∈rGrid d L,(bWeight L x:ℂ)*f x:=by
  simpa only [b_weight_cast] using s_merged_weights L f

/-- Math Workspace anchor: h-ed2414b1dc76cd87
真实任意维稀疏公共网格rGrid每点有唯一最小多层j，坐标x_i∈H_{j_i}；真实张量网格含点恰各j_i≤l_i，总最小层q=Σj_i≤L恰在实际公共网格，不排除零合并权重点。真正合并实权重bWeight=2^(−q)c_{d,L−q}，c_{d,t}是全部u_i≥0、Σu≤t的实际有限∏gV(u_i)和；真实规则oA为这些公共实权重的有限加权和。 -/
theorem k_joint_layer_complete {d:ℕ}(L:ℕ):
    (∀ x:Fin d→ℝ,x∈rGrid d L↔∃! j:Fin d→ℕ,mLevel j≤L ∧ ∀ i,x i∈rH (j i)) ∧
    rGrid d L=(oSparse d L).biUnion rHGrid ∧
    (∀ j l:Fin d→ℕ,∀ x:Fin d→ℝ,(∀ i,x i∈rH (j i))→
      (x∈mGrid l↔∀ i,j i≤l i)) ∧
    (∀ j:Fin d→ℕ,∀ x:Fin d→ℝ,(∀ i,x i∈rH (j i))→
      (x∈rGrid d L↔mLevel j≤L)) ∧
    (∀ j:Fin d→ℕ,∀ x:Fin d→ℝ,(∀ i,x i∈rH (j i))→mLevel j≤L→
      bWeight L x=(1/2:ℝ)^(mLevel j)*kCoeff d (L-mLevel j)) ∧
    (∀ f:(Fin d→ℝ)→ℂ,oA L f=∑ x∈rGrid d L,(bWeight L x:ℂ)*f x):=
  ⟨k_grid_unique,r_grid_disjoint_union d L,fun _ l _ hx=>k_tensor_mem hx l,
    fun _ _ hx=>k_grid_level_iff hx,fun _ _ hx hj=>k_actual_weight hx hj,k_actual_rule L⟩

end
end MathLibrary.ApproximationTheory.MinimalLayerMergedWeights
