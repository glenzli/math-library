import MathLibrary.ApproximationTheory.MinimalLayerCountSeries

namespace MathLibrary.ApproximationTheory.MinimalLayerNoiseConvolution
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SparseCombinationNoise
open MathLibrary.ApproximationTheory.SparseMergedNoiseGain
open MathLibrary.ApproximationTheory.MinimalLayerMergedWeights
open MathLibrary.ApproximationTheory.MinimalLayerCountSeries
open Set Function
open scoped BigOperators Classical
noncomputable section

def sT (d L:ℕ):ℝ:=∑ x∈rGrid d L,|bWeight L x|
def sRealErrors {d:ℕ}(L:ℕ)(f:(Fin d→ℝ)→ℂ)(δ:ℝ):Set ℝ:=
  {e | ∃ η:(Fin d→ℝ)→ℝ,(∀ x∈rGrid d L,|η x|≤δ) ∧
    e=‖oA L (fun x=>f x+(η x:ℂ))-oA L f‖}

def sRealNoise {d:ℕ}(L:ℕ)(δ:ℝ)(x:Fin d→ℝ):ℝ:=δ*bSign L x

theorem s_T_gain (d L:ℕ):sT d L=bGain d L:=by
  unfold sT bGain
  simp only [←b_weight_cast,Complex.norm_real,Real.norm_eq_abs]

theorem s_real_noise_bound {d:ℕ}(L:ℕ)(f:(Fin d→ℝ)→ℂ)(η:(Fin d→ℝ)→ℝ)
    {δ:ℝ}(hη:∀ x∈rGrid d L,|η x|≤δ):
    ‖oA L (fun x=>f x+(η x:ℂ))-oA L f‖≤δ*sT d L:=by
  rw [s_T_gain]
  exact b_noise_upper L f (fun x=>(η x:ℂ)) (fun x hx=>by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hη x hx)

theorem s_real_noise_sign {d:ℕ}(L:ℕ){δ:ℝ}(hδ:0≤δ)(x:Fin d→ℝ):
    |sRealNoise L δ x|=δ:=by
  unfold sRealNoise
  rw [abs_mul,abs_of_nonneg hδ,b_sign_norm,mul_one]

theorem s_real_noise_attains {d:ℕ}(L:ℕ)(f:(Fin d→ℝ)→ℂ){δ:ℝ}(hδ:0≤δ):
    ‖oA L (fun x=>f x+(sRealNoise L δ x:ℂ))-oA L f‖=δ*sT d L:=by
  rw [s_T_gain]
  exact b_noise_attained L f hδ

theorem s_real_maximum {d:ℕ}(L:ℕ)(f:(Fin d→ℝ)→ℂ){δ:ℝ}(hδ:0≤δ):
    IsGreatest (sRealErrors L f δ) (δ*sT d L):=by
  refine ⟨⟨sRealNoise L δ,fun x _=>(s_real_noise_sign L hδ x).le,
    (s_real_noise_attains L f hδ).symm⟩,?_⟩
  rintro _ ⟨η,hη,rfl⟩
  exact s_real_noise_bound L f η hη

theorem s_layer_union (d L:ℕ):rGrid d L=(Finset.range (L+1)).biUnion (pLayerGrid d):=by
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,_⟩:=(k_grid_unique x).mp hx
    exact Finset.mem_biUnion.mpr ⟨mLevel j,Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj.1),
      (p_layer_mem x).mpr ⟨j,rfl,hj.2⟩⟩
  · intro hx
    obtain ⟨q,hq,hx⟩:=Finset.mem_biUnion.mp hx
    obtain ⟨j,hj,hxj⟩:=(p_layer_mem x).mp hx
    apply (k_grid_level_iff hxj).mpr
    rw [hj]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)

theorem s_layer_abs_weight {d q L:ℕ}(hq:q≤L){x:Fin d→ℝ}(hx:x∈pLayerGrid d q):
    |bWeight L x|=(1/2:ℝ)^q*|kCoeff d (L-q)|:=by
  obtain ⟨j,hj,hxj⟩:=(p_layer_mem x).mp hx
  rw [k_actual_weight hxj (hj.le.trans hq),hj,abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤(1/2:ℝ)^q)]

theorem s_layer_abs_sum {d q L:ℕ}(hq:q≤L):
    ∑ x∈pLayerGrid d q,|bWeight L x|=pB d q*|kCoeff d (L-q)|:=by
  calc
    _=∑ _∈pLayerGrid d q,(1/2:ℝ)^q*|kCoeff d (L-q)|:=
      Finset.sum_congr rfl (fun x hx=>s_layer_abs_weight hq hx)
    _=_:=by
      rw [Finset.sum_const,nsmul_eq_mul,pB,pCount]
      ring

theorem s_T_convolution (d L:ℕ):
    sT d L=∑ q∈Finset.range (L+1),pB d q*|kCoeff d (L-q)|:=by
  unfold sT
  rw [s_layer_union,Finset.sum_biUnion (fun _ _ _ _ h=>p_layers_disjoint h)]
  exact Finset.sum_congr rfl (fun q hq=>s_layer_abs_sum (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)))

theorem s_T_reverse (d L:ℕ):
    sT d L=∑ t∈Finset.range (L+1),pB d (L-t)*|kCoeff d t|:=by
  rw [s_T_convolution]
  refine Finset.sum_bij' (fun q _=>L-q) (fun t _=>L-t) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_range] at hq ⊢
    change L-q<L+1
    omega
  · intro t ht
    rw [Finset.mem_range] at ht ⊢
    change L-t<L+1
    omega
  · intro q hq
    rw [Finset.mem_range] at hq
    change L-(L-q)=q
    omega
  · intro t ht
    rw [Finset.mem_range] at ht
    change L-(L-t)=t
    omega
  · intro q hq
    rw [Finset.mem_range] at hq
    rw [show L-(L-q)=q by omega]

/-- Math Workspace anchor: h-f161148c3d80f6bd
真实确定性点噪声下，实际稀疏规则公共网格合并实权重bWeight的绝对和T_{d,L}，实际可达误差最大δT（符号噪声取等）；真实公共节点总最小层互斥划分，归一计数pB与实际系数kCoeff给两精确有限卷积Σ_{q≤L} b_{d,q}|c_{d,L−q}|=Σ_{t≤L}b_{d,L−t}|c_{d,t}|。 -/
theorem s_convolution_complete (d L:ℕ)(f:(Fin d→ℝ)→ℂ){δ:ℝ}(hδ:0≤δ):
    sT d L=(∑ x∈rGrid d L,|bWeight L x|) ∧
    (∀ η:(Fin d→ℝ)→ℝ,(∀ x∈rGrid d L,|η x|≤δ)→
      ‖oA L (fun x=>f x+(η x:ℂ))-oA L f‖≤δ*sT d L) ∧
    (∀ x:Fin d→ℝ,|sRealNoise L δ x|=δ) ∧
    ‖oA L (fun x=>f x+(sRealNoise L δ x:ℂ))-oA L f‖=δ*sT d L ∧
    IsGreatest (sRealErrors L f δ) (δ*sT d L) ∧
    sT d L=(∑ q∈Finset.range (L+1),pB d q*|kCoeff d (L-q)|) ∧
    sT d L=(∑ t∈Finset.range (L+1),pB d (L-t)*|kCoeff d t|):=
  ⟨rfl,fun _ h=>s_real_noise_bound L f _ h,s_real_noise_sign L hδ,
    s_real_noise_attains L f hδ,s_real_maximum L f hδ,s_T_convolution d L,s_T_reverse d L⟩

end
end MathLibrary.ApproximationTheory.MinimalLayerNoiseConvolution
