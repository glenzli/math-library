import MathLibrary.ApproximationTheory.AnisotropicMixedDifference
import MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
import MathLibrary.ApproximationTheory.AnisotropicRealTail
import Mathlib.Data.Fintype.EquivFin

namespace MathLibrary.ApproximationTheory.AnisotropicCriticalGrouping
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.AnisotropicMixedDifference
open MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
open MathLibrary.ApproximationTheory.AnisotropicRealTail
open Set Function
open scoped BigOperators Classical
noncomputable section

def lCritEquiv {d:ℕ}(s:Fin d→ℝ)(t:ℝ):↥(jCritical s t)≃Fin (jM s t):=
  Fintype.equivFinOfCardEq (Fintype.card_coe (jCritical s t))

def lSmooth {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(l:Fin d→ℕ):(↥(jSmooth s t)→ℕ):=
  fun i=>l i

def lCrit {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(l:Fin d→ℕ):(Fin (jM s t)→ℕ):=
  fun i=>l ((lCritEquiv s t).symm i:Fin d)

def lFill {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(v:↥(jSmooth s t)→ℕ)(u:Fin (jM s t)→ℕ):Fin d→ℕ:=
  fun i=>if hi:i∈jCritical s t then u (lCritEquiv s t ⟨i,hi⟩)
    else v ⟨i,(j_smooth_mem s t i).mpr (fun h=>hi ((j_critical_mem s t i).mpr h))⟩

theorem l_fill_crit_at {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(v:↥(jSmooth s t)→ℕ)(u:Fin (jM s t)→ℕ)
    (i:↥(jCritical s t)):lFill s t v u i=u (lCritEquiv s t i):=by
  unfold lFill
  rw [dif_pos i.property]

theorem l_fill_smooth_at {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(v:↥(jSmooth s t)→ℕ)(u:Fin (jM s t)→ℕ)
    (i:↥(jSmooth s t)):lFill s t v u i=v i:=by
  unfold lFill
  have hi: (i:Fin d)∉jCritical s t:=fun h=>
    ((j_smooth_mem s t i).mp i.property) ((j_critical_mem s t i).mp h)
  rw [dif_neg hi]

theorem l_smooth_fill {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(v:↥(jSmooth s t)→ℕ)(u:Fin (jM s t)→ℕ):
    lSmooth s t (lFill s t v u)=v:=funext (l_fill_smooth_at s t v u)

theorem l_crit_fill {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(v:↥(jSmooth s t)→ℕ)(u:Fin (jM s t)→ℕ):
    lCrit s t (lFill s t v u)=u:=by
  funext i
  unfold lCrit
  rw [l_fill_crit_at,Equiv.apply_symm_apply]

theorem l_fill_project {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(l:Fin d→ℕ):
    lFill s t (lSmooth s t l) (lCrit s t l)=l:=by
  funext i
  by_cases hi:i∈jCritical s t
  · rw [lFill,dif_pos hi,lCrit,Equiv.symm_apply_apply]
  · rw [lFill,dif_neg hi,lSmooth]

def lSplit {d:ℕ}(s:Fin d→ℝ)(t:ℝ):((↥(jSmooth s t)→ℕ)×(Fin (jM s t)→ℕ))≃(Fin d→ℕ) where
  toFun p:=lFill s t p.1 p.2
  invFun l:=(lSmooth s t l,lCrit s t l)
  left_inv p:=Prod.ext (l_smooth_fill s t p.1 p.2) (l_crit_fill s t p.1 p.2)
  right_inv:=l_fill_project s t

def lA {d:ℕ}{s:Fin d→ℝ}{t:ℝ}(w:Fin d→ℝ)(v:↥(jSmooth s t)→ℕ):ℝ:=
  ∑ i:↥(jSmooth s t),w i*(v i:ℝ)

def lSmoothDecay {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(v:↥(jSmooth s t)→ℕ):ℝ:=
  (2:ℝ)^(-∑ i:↥(jSmooth s t),s i*(v i:ℝ))

theorem l_sum_split {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(g:Fin d→ℝ):
    (∑ i,g i)=(∑ i:↥(jCritical s t),g i)+(∑ i:↥(jSmooth s t),g i):=by
  calc
    _=∑ i∈jCritical s t∪jSmooth s t,g i:=by rw [(j_partition s t).2]
    _=(∑ i∈jCritical s t,g i)+(∑ i∈jSmooth s t,g i):=Finset.sum_union (j_partition s t).1
    _=_:=by
      change _=(∑ i∈(jCritical s t).attach,g i)+(∑ i∈(jSmooth s t).attach,g i)
      rw [Finset.sum_attach,Finset.sum_attach]

theorem l_crit_level {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(l:Fin d→ℕ):
    (∑ i:↥(jCritical s t),(l i:ℝ))=(mLevel (lCrit s t l):ℝ):=by
  unfold mLevel
  rw [Nat.cast_sum]
  exact Fintype.sum_equiv (lCritEquiv s t) _ _ (fun i=>by rw [lCrit,Equiv.symm_apply_apply])

theorem l_a_nonneg {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}(hw:jWeights s t w)(v:↥(jSmooth s t)→ℕ):
    0≤lA w v:=by
  unfold lA
  exact Finset.sum_nonneg (fun i _=>mul_nonneg (le_trans (by norm_num) (j_weight_ge_one hw i)) (Nat.cast_nonneg _))

theorem l_cost_split {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}(hw:jWeights s t w)(l:Fin d→ℕ):
    jCost w l=(mLevel (lCrit s t l):ℝ)+lA w (lSmooth s t l):=by
  unfold jCost
  rw [l_sum_split s t]
  have he:(∑ i:↥(jCritical s t), w i*(l i:ℝ))=(∑ i:↥(jCritical s t),(l i:ℝ)):=by
    apply Finset.sum_congr rfl
    intro i _
    rw [hw.1 i i.property,one_mul]
  rw [he,l_crit_level s t l]
  rfl

theorem l_decay_split {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(l:Fin d→ℕ):
    hDecay s l=lSmoothDecay s t (lSmooth s t l)*mDecay t (mLevel (lCrit s t l)):=by
  unfold hDecay lSmoothDecay mDecay
  rw [l_sum_split s t]
  have he:(∑ i:↥(jCritical s t),s i*(l i:ℝ))=t*(mLevel (lCrit s t l):ℝ):=by
    rw [←l_crit_level s t l,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(j_critical_mem s t i).mp i.property]
  rw [he]
  rw [←Real.rpow_add (by norm_num:0<(2:ℝ))]
  congr 1
  change -(t*(mLevel (lCrit s t l):ℝ)+∑ i:↥(jSmooth s t),s i*(l i:ℝ))=
    -(∑ i:↥(jSmooth s t),s i*(l i:ℝ)) + -t*(mLevel (lCrit s t l):ℝ)
  ring

def lRest {d:ℕ}(w:Fin d→ℝ)(L:ℕ):Set (Fin d→ℕ):={l|l∉jIndex w L}

def lMask {d:ℕ}(s w:Fin d→ℝ)(L:ℕ)(l:Fin d→ℕ):ℝ:=
  if (L:ℝ)<jCost w l then hDecay s l else 0

def lInner {m:ℕ}(t T:ℝ)(u:Fin m→ℕ):ℝ:=
  if T<(mLevel u:ℝ) then mDecay t (mLevel u) else 0

theorem l_mask_nonneg {d:ℕ}(s w:Fin d→ℝ)(L:ℕ)(l:Fin d→ℕ):0≤lMask s w L l:=by
  unfold lMask
  split_ifs
  · unfold hDecay;positivity
  · exact le_rfl

theorem l_mask_le {d:ℕ}(s w:Fin d→ℝ)(L:ℕ)(l:Fin d→ℕ):lMask s w L l≤hDecay s l:=by
  unfold lMask
  split_ifs
  · exact le_rfl
  · unfold hDecay;positivity

theorem l_mask_summable {d:ℕ}{s:Fin d→ℝ}(hs:∀ i,1<s i)(w:Fin d→ℝ)(L:ℕ):Summable (lMask s w L):=
  Summable.of_nonneg_of_le (l_mask_nonneg s w L) (l_mask_le s w L) (h_decay_summable hs)

theorem l_inner_summable {m:ℕ}{t:ℝ}(ht:1<t)(T:ℝ):
    Summable (lInner (m:=m) t T):=by
  apply Summable.of_nonneg_of_le (fun u=>?_) (fun u=>?_) (m_decay_level_summable (d:=m) ht)
  · unfold lInner
    split_ifs
    · exact m_decay_nonneg t _
    · exact le_rfl
  · unfold lInner
    split_ifs
    · exact le_rfl
    · exact m_decay_nonneg t _

theorem l_inner_fiber {m:ℕ}(hm:0<m)(t T:ℝ)(n:ℕ):
    (∑' u:oLayer m n,lInner t T (u:Fin m→ℕ))=
      if T<(n:ℝ) then kKernel m t n else 0:=by
  have he:(fun u:oLayer m n=>lInner t T (u:Fin m→ℕ))=
      (fun _=>if T<(n:ℝ) then mDecay t n else 0):=by
    funext u
    unfold lInner
    rw [u.property]
  rw [he,o_const_layer hm]
  unfold kKernel
  split_ifs <;> ring

theorem l_inner_total {m:ℕ}{t:ℝ}(hm:0<m)(ht:1<t)(T:ℝ):
    (∑' u:Fin m→ℕ,lInner t T u)=kH m t T:=by
  have H:HasSum (fun n:ℕ=>∑' u:oLayer m n,lInner t T (u:Fin m→ℕ))
      (∑' u:Fin m→ℕ,lInner t T u):=
    (l_inner_summable (m:=m) ht T).hasSum.tsum_fiberwise (mLevel (d:=m))
  simp_rw [l_inner_fiber hm] at H
  calc
    _=∑' n:ℕ,if T<(n:ℝ) then kKernel m t n else 0:=H.tsum_eq.symm
    _=_:=by
      unfold kH
      change _ = ∑' n:↥({n:ℕ|T<(n:ℝ)}:Set ℕ),kKernel m t (n:ℕ)
      rw [tsum_subtype ({n:ℕ|T<(n:ℝ)}:Set ℕ) (kKernel m t)]
      rfl

theorem l_mask_factor {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}(hw:jWeights s t w)(L:ℕ)(l:Fin d→ℕ):
    lMask s w L l=lSmoothDecay s t (lSmooth s t l)*
      lInner t ((L:ℝ)-lA w (lSmooth s t l)) (lCrit s t l):=by
  unfold lMask lInner
  rw [l_cost_split hw,l_decay_split s t l]
  by_cases h: (L:ℝ)-lA w (lSmooth s t l)<(mLevel (lCrit s t l):ℝ)
  · rw [if_pos (show (L:ℝ)<(mLevel (lCrit s t l):ℝ)+lA w (lSmooth s t l) by linarith),if_pos h]
  · rw [if_neg (show ¬(L:ℝ)<(mLevel (lCrit s t l):ℝ)+lA w (lSmooth s t l) by intro h';apply h;linarith),if_neg h,mul_zero]

theorem l_mask_regroup {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}
    (hm:0<jM s t)(ht:1<t)(hs:∀ i,1<s i)(hw:jWeights s t w)(L:ℕ):
    HasSum (fun v:↥(jSmooth s t)→ℕ=>lSmoothDecay s t v*kH (jM s t) t ((L:ℝ)-lA w v))
      (∑' l:Fin d→ℕ,lMask s w L l):=by
  let F:((↥(jSmooth s t)→ℕ)×(Fin (jM s t)→ℕ))→ℝ:=fun p=>lMask s w L (lSplit s t p)
  have hF:Summable F:=(lSplit s t).summable_iff.mpr (l_mask_summable hs w L)
  have HF:HasSum (fun v:↥(jSmooth s t)→ℕ=>∑' u:Fin (jM s t)→ℕ,F (v,u)) (∑' p,F p):=
    hF.hasSum.prod_fiberwise (fun v=>(hF.prod_factor v).hasSum)
  have hEq:(fun v:↥(jSmooth s t)→ℕ=>∑' u:Fin (jM s t)→ℕ,F (v,u))=
      (fun v=>lSmoothDecay s t v*kH (jM s t) t ((L:ℝ)-lA w v)):=by
    funext v
    have he:∀ u:Fin (jM s t)→ℕ,F (v,u)=lSmoothDecay s t v*lInner t ((L:ℝ)-lA w v) u:=by
      intro u
      change lMask s w L (lFill s t v u)=_
      rw [l_mask_factor hw,l_smooth_fill,l_crit_fill]
    simp_rw [he]
    rw [tsum_mul_left,l_inner_total hm ht]
  rw [hEq] at HF
  have he:(∑' p,F p)=(∑' l:Fin d→ℕ,lMask s w L l):=(lSplit s t).tsum_eq (lMask s w L)
  rw [he] at HF
  exact HF

theorem l_rest_total {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}
    (hm:0<jM s t)(ht:1<t)(hs:∀ i,1<s i)(hw:jWeights s t w)(L:ℕ):
    HasSum (fun v:↥(jSmooth s t)→ℕ=>lSmoothDecay s t v*kH (jM s t) t ((L:ℝ)-lA w v))
      (∑' l:↥(lRest w L),hDecay s (l:Fin d→ℕ)):=by
  have H:=l_mask_regroup hm ht hs hw L
  rw [tsum_subtype (lRest w L) (hDecay s)]
  have he:(fun l:Fin d→ℕ=>lMask s w L l)=(lRest w L).indicator (hDecay s):=by
    funext l
    have hh:l∈lRest w L↔(L:ℝ)<jCost w l:=by
      simp only [lRest,Set.mem_setOf_eq,j_index_mem (j_weight_ge_one hw),not_le]
    unfold lMask
    rw [Set.indicator_apply]
    by_cases hl:(L:ℝ)<jCost w l
    · rw [if_pos hl,if_pos (hh.mpr hl)]
    · rw [if_neg hl,if_neg (fun h=>hl (hh.mp h))]
  rw [he] at H
  exact H

theorem l_weighted_diff {d:ℕ}{M:ℝ}{s w:Fin d→ℝ}(hM:0≤M)(hs:∀ i,1<s i)
    (c:(Fin d→ℤ)→ℂ)(hc:hClass M s c)(L:ℕ):
    zI (zFun c)-jRule w L (zFun c)=∑' l:↥(lRest w L),mD l (zFun c):=by
  have H:Summable (fun l:Fin d→ℕ=>mD l (zFun c)):=(hD_absolute_summable hM hs c hc).of_norm
  have he:=H.sum_add_tsum_subtype_compl (jIndex w L)
  rw [(hD_integral_sum hM hs c hc).tsum_eq] at he
  unfold jRule
  rw [←he,add_sub_cancel_left]
  rfl

theorem l_weighted_error {d:ℕ}{M:ℝ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}
    (hm:0<jM s t)(ht:1<t)(hM:0≤M)(hs:∀ i,1<s i)(hw:jWeights s t w)
    (c:(Fin d→ℤ)→ℂ)(hc:hClass M s c)(L:ℕ):
    ‖zI (zFun c)-jRule w L (zFun c)‖≤M*hConst s*
      ∑' v:↥(jSmooth s t)→ℕ,lSmoothDecay s t v*kH (jM s t) t ((L:ℝ)-lA w v):=by
  let S:Set (Fin d→ℕ):=lRest w L
  have hS:Summable (fun l:↥S=>‖mD l (zFun c)‖):=(hD_absolute_summable hM hs c hc).subtype S
  have hD:Summable (fun l:↥S=>hDecay s (l:Fin d→ℕ)):=(h_decay_summable hs).subtype S
  rw [l_weighted_diff hM hs c hc L]
  calc
    _≤∑' l:↥S,‖mD l (zFun c)‖:=norm_tsum_le_tsum_norm hS
    _≤∑' l:↥S,M*hConst s*hDecay s (l:Fin d→ℕ):=
      hS.tsum_le_tsum (fun l=>hD_exp_bound hM hs c hc l) (hD.mul_left _)
    _=_:=by rw [tsum_mul_left];exact congrArg (fun x:ℝ=>M*hConst s*x) (l_rest_total hm ht hs hw L).tsum_eq.symm

/-- Math Workspace anchor: h-e448353575686d7a
实际各向异性完整 Fourier 混合差值和等于积分并绝对可和；真实临界坐标有限等价 Fin m 和其余高平滑坐标分割、无遗漏无重复参数化；临界层 n 的实际组合数，a(v) 非负，真实加权层级成本 n+a(v)，指数衰减拆分；真实遗漏层级掩码双重可和及精确 H(L−a(v)) 分组和；证明真实有限带权求积的误差≤M C_s Σ_v 2^(−Σ_S s_i v_i) H(L−a(v))。 -/
theorem l_critical_grouping {d:ℕ}(hd:0<d){M:ℝ}{s w:Fin d→ℝ}(hM:0≤M)
    (hs:∀ i,1<s i)(hw:jWeights s (jMinimum hd s) w)(c:(Fin d→ℤ)→ℂ)(hc:hClass M s c):
    Summable (fun l:Fin d→ℕ=>‖mD l (zFun c)‖) ∧
    HasSum (fun l:Fin d→ℕ=>mD l (zFun c)) (zI (zFun c)) ∧
    (∀ v:↥(jSmooth s (jMinimum hd s))→ℕ,0≤lA w v) ∧
    (∀ l:Fin d→ℕ,jCost w l=(mLevel (lCrit s (jMinimum hd s) l):ℝ)+lA w (lSmooth s (jMinimum hd s) l)) ∧
    (∀ L:ℕ,HasSum (fun v:↥(jSmooth s (jMinimum hd s))→ℕ=>
      lSmoothDecay s (jMinimum hd s) v*kH (jM s (jMinimum hd s)) (jMinimum hd s) ((L:ℝ)-lA w v))
      (∑' l:↥(lRest w L),hDecay s (l:Fin d→ℕ))) ∧
    (∀ L:ℕ,‖zI (zFun c)-jRule w L (zFun c)‖≤M*hConst s*
      ∑' v:↥(jSmooth s (jMinimum hd s))→ℕ,
        lSmoothDecay s (jMinimum hd s) v*kH (jM s (jMinimum hd s)) (jMinimum hd s) ((L:ℝ)-lA w v)):=by
  have hm:0<jM s (jMinimum hd s):=j_m_pos hd s
  have ht:=j_min_gt_one hd hs
  exact ⟨hD_absolute_summable hM hs c hc,hD_integral_sum hM hs c hc,l_a_nonneg hw,l_cost_split hw,
    l_rest_total hm ht hs hw,fun L=>l_weighted_error hm ht hM hs hw c hc L⟩

end
end MathLibrary.ApproximationTheory.AnisotropicCriticalGrouping
