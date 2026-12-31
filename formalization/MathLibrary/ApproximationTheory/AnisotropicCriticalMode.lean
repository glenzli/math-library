-- Static candidate: Ch73.4 121–126 actual critical-frequency response.
import MathLibrary.ApproximationTheory.AnisotropicGridLower
import MathLibrary.ApproximationTheory.SparseHighMode

namespace MathLibrary.ApproximationTheory.AnisotropicCriticalMode
open MathLibrary.ApproximationTheory.TensorStripSeries

open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakModeExact
open MathLibrary.ApproximationTheory.SparseHighMode
open MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
open MathLibrary.ApproximationTheory.AnisotropicCriticalGrouping
open MathLibrary.ApproximationTheory.AnisotropicGridLower
open Set Function
open scoped BigOperators Classical
noncomputable section

def fExtend {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(k:Fin (jM s t)→ℤ):Fin d→ℤ:=
  fun i=>if hi:i∈jCritical s t then k (lCritEquiv s t ⟨i,hi⟩) else 0

theorem f_extend_crit {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(k:Fin (jM s t)→ℤ)(i:↥(jCritical s t)):
    fExtend s t k i=k (lCritEquiv s t i):=by
  unfold fExtend
  rw [dif_pos i.property]

theorem f_extend_smooth {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(k:Fin (jM s t)→ℤ)(i:↥(jSmooth s t)):
    fExtend s t k i=0:=by
  unfold fExtend
  have hi:(i:Fin d)∉jCritical s t:=fun h=>
    ((j_smooth_mem s t i).mp i.property) ((j_critical_mem s t i).mp h)
  rw [dif_neg hi]

theorem f_extend_injective {d:ℕ}(s:Fin d→ℝ)(t:ℝ):Injective (fExtend s t):=by
  intro k q h
  funext j
  let i:↥(jCritical s t):=(lCritEquiv s t).symm j
  have hh:=congrFun h (i:Fin d)
  rw [f_extend_crit,f_extend_crit] at hh
  simp only [i,Equiv.apply_symm_apply] at hh
  exact hh

theorem f_extend_zero {d:ℕ}(s:Fin d→ℝ)(t:ℝ):fExtend s t 0=0:=by
  funext i
  unfold fExtend
  split_ifs <;> rfl

theorem f_extend_neg {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(k:Fin (jM s t)→ℤ):fExtend s t (-k)= -fExtend s t k:=by
  funext i
  unfold fExtend
  simp only [Pi.neg_apply]
  split_ifs <;> simp

theorem f_extend_nonzero {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{k:Fin (jM s t)→ℤ}(hk:k≠0):
    fExtend s t k≠0:=by
  intro h
  apply hk
  exact f_extend_injective s t (h.trans (f_extend_zero s t).symm)

theorem f_embed_mem {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}(hw:jWeights s t w)
    (L:ℕ)(u:Fin (jM s t)→ℕ):cEmbed s t u∈jIndex w L↔u∈oSparse (jM s t) L:=by
  rw [j_index_mem (j_weight_ge_one hw),c_embed_cost hw,o_sparse_mem,Nat.cast_le]

theorem f_product_split {d:ℕ}(s:Fin d→ℝ)(t:ℝ){A:Type*}[CommMonoid A](g:Fin d→A):
    (∏ i,g i)=(∏ i:↥(jCritical s t),g i)*(∏ i:↥(jSmooth s t),g i):=by
  calc
    _=∏ i∈jCritical s t∪jSmooth s t,g i:=by rw [(j_partition s t).2]
    _=(∏ i∈jCritical s t,g i)*(∏ i∈jSmooth s t,g i):=Finset.prod_union (j_partition s t).1
    _=_:=by
      change _=(∏ i∈(jCritical s t).attach,g i)*(∏ i∈(jSmooth s t).attach,g i)
      rw [Finset.prod_attach,Finset.prod_attach]

theorem f_embed_response {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(u:Fin (jM s t)→ℕ)(k:Fin (jM s t)→ℤ):
    mResponse (cEmbed s t u) (fExtend s t k)=mResponse u k:=by
  unfold mResponse
  rw [f_product_split s t]
  have hc:(∏ i:↥(jCritical s t),xDelta (cEmbed s t u i) (xMode (fExtend s t k i)))=
      ∏ j,xDelta (u j) (xMode (k j)):=by
    apply Fintype.prod_equiv (lCritEquiv s t)
    intro i
    rw [cEmbed,l_fill_crit_at,f_extend_crit]
  have hs:(∏ i:↥(jSmooth s t),xDelta (cEmbed s t u i) (xMode (fExtend s t k i)))=1:=by
    apply Finset.prod_eq_one
    intro i _
    simpa only [cEmbed,l_fill_smooth_at,f_extend_smooth,u_delta_zero] using (show uE 0 0=1 from rfl)
  rw [hc,hs,mul_one]

theorem f_nonzero_response_smooth {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(p:Fin d→ℕ)(k:Fin (jM s t)→ℤ)
    (h:mResponse p (fExtend s t k)≠0):lSmooth s t p=0:=by
  funext i
  by_contra hi
  have hp:p i≠0:=hi
  apply h
  unfold mResponse
  exact Finset.prod_eq_zero (Finset.mem_univ (i:Fin d)) (by
    rw [f_extend_smooth,u_delta_zero,uE,if_neg hp])

theorem f_embed_actual {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(p:Fin d→ℕ)(k:Fin (jM s t)→ℤ)
    (h:mResponse p (fExtend s t k)≠0):cEmbed s t (lCrit s t p)=p:=by
  have he:=l_fill_project s t p
  rw [f_nonzero_response_smooth s t p k h] at he
  exact he

theorem f_rule_restrict {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}
    (hw:jWeights s t w)(L:ℕ)(k:Fin (jM s t)→ℤ):
    jRule w L (vBasis (fExtend s t k))=oA L (vBasis k):=by
  let B:Finset (Fin d→ℕ):=(oSparse (jM s t) L).image (cEmbed s t)
  have hSub:B⊆jIndex w L:=by
    intro p hp
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hp
    exact (f_embed_mem hw L u).mpr hu
  have he:(∑ p∈B,mD p (vBasis (fExtend s t k)))=
      ∑ p∈jIndex w L,mD p (vBasis (fExtend s t k)):=by
    apply Finset.sum_subset hSub
    intro p hp hn
    rw [mD_basis]
    by_contra h
    have hE:=f_embed_actual s t p k h
    have hu:lCrit s t p∈oSparse (jM s t) L:=(f_embed_mem hw L _).mp (hE.symm ▸ hp)
    exact hn (Finset.mem_image.mpr ⟨lCrit s t p,hu,hE⟩)
  unfold jRule oA
  rw [←he]
  unfold B
  rw [Finset.sum_image (c_embed_injective s t).injOn]
  exact Finset.sum_congr rfl (fun u _=>by rw [mD_basis,f_embed_response,mD_basis])

theorem f_critical_freq_injective {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(L:ℕ):
    Set.InjOn (fun u:Fin (jM s t)→ℕ=>fExtend s t (tFreq u)) (↑(tPos (jM s t) L):Set (Fin (jM s t)→ℕ)):=by
  intro u hu v hv hh
  exact t_freq_injective ((t_pos_mem u).mp hu).2 ((t_pos_mem v).mp hv).2
    (f_extend_injective s t hh)

theorem f_signs_disjoint {d:ℕ}{s:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(u v:Fin (jM s t)→ℕ):
    fExtend s t (tFreq u)≠ -fExtend s t (tFreq v):=by
  intro h
  rw [←f_extend_neg] at h
  exact t_freq_sign_disjoint hm u v (f_extend_injective s t h)

theorem f_critical_integral {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{k:Fin (jM s t)→ℤ}(hk:k≠0):
    zI (vBasis (fExtend s t k))=0:=by
  rw [z_mode_integral,if_neg (f_extend_nonzero hk)]

/-- Math Workspace anchor: h-4d911a918bf7a048
实际临界正层向量总和L+1，频率在临界方向为2^(ℓ−1)，平滑方向为0；仅零层可响应平滑方向，非零临界差值对应坐标子集，全部真子集满足加权预算，全集超出预算，真实加权组合求积对该正负模式均为(−1)^(m+1)，真实积分为0。 -/
theorem f_mode_complete {d L:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}
    (hm:0<jM s t)(hw:jWeights s t w)(u:Fin (jM s t)→ℕ)(hu:u∈tPos (jM s t) L):
    (∀ i:↥(jCritical s t),fExtend s t (tFreq u) i=((2^(u (lCritEquiv s t i)-1):ℕ):ℤ)) ∧
    (∀ i:↥(jSmooth s t),fExtend s t (tFreq u) i=0) ∧
    (∀ S:Finset (Fin (jM s t)),mD (cEmbed s t (tSelect u S)) (vBasis (fExtend s t (tFreq u)))=(-1:ℂ)^S.card) ∧
    (∀ p:Fin d→ℕ,mD p (vBasis (fExtend s t (tFreq u)))≠0→
      ∃ S:Finset (Fin (jM s t)),p=cEmbed s t (tSelect u S)) ∧
    (∀ S:Finset (Fin (jM s t)),cEmbed s t (tSelect u S)∈jIndex w L↔S≠Finset.univ) ∧
    jRule w L (vBasis (fExtend s t (tFreq u)))=(-1:ℂ)^(jM s t+1) ∧
    zI (vBasis (fExtend s t (tFreq u)))=0 ∧
    jRule w L (vBasis (-fExtend s t (tFreq u)))=(-1:ℂ)^(jM s t+1) ∧
    zI (vBasis (-fExtend s t (tFreq u)))=0:=by
  obtain ⟨hSelect,hOut,hProper,hMode,_,hNeg,_⟩:=t_freq_mode_values hm u hu
  have hk:tFreq u≠0:=by
    intro h
    exact (t_freq_positive u ⟨0,hm⟩).ne' (congrFun h ⟨0,hm⟩)
  refine ⟨fun i=>by rw [f_extend_crit,tFreq],f_extend_smooth s t _,?_,?_,
    fun S=>(f_embed_mem hw L _).trans (hProper S),?_,f_critical_integral hk,?_,?_⟩
  · intro S
    rw [mD_basis,f_embed_response,←mD_basis]
    exact hSelect S
  · intro p hp
    have hR:mResponse p (fExtend s t (tFreq u))≠0:=by simpa only [mD_basis] using hp
    have hE:=f_embed_actual s t p (tFreq u) hR
    have hNZ:mD (lCrit s t p) (vBasis (tFreq u))≠0:=by
      intro hz
      apply hR
      rw [←hE,f_embed_response,←mD_basis,hz]
    have hselect:∀ i,lCrit s t p i=0∨lCrit s t p i=u i:=by
      by_contra h
      exact hNZ (hOut _ h)
    obtain ⟨S,hS⟩:=t_support_select u (lCrit s t p) hselect
    exact ⟨S,hE.symm.trans (congrArg (cEmbed s t) hS)⟩
  · rw [f_rule_restrict hw,hMode]
  · rw [←f_extend_neg,f_rule_restrict hw,hNeg]
  · rw [←f_extend_neg]
    exact f_critical_integral (neg_ne_zero.mpr hk)

end
end MathLibrary.ApproximationTheory.AnisotropicCriticalMode
