-- Static candidate: Ch73.4 128–133 actual critical real cosine lower bound.
import MathLibrary.ApproximationTheory.AnisotropicCriticalMode
import MathLibrary.ApproximationTheory.SparseCosLower

namespace MathLibrary.ApproximationTheory.AnisotropicCriticalCos
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open MathLibrary.ApproximationTheory.TensorStripSeries
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SparseHighMode
open MathLibrary.ApproximationTheory.SparseCosLower
open MathLibrary.ApproximationTheory.AnisotropicMixedDifference
open MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
open MathLibrary.ApproximationTheory.AnisotropicCriticalGrouping
open MathLibrary.ApproximationTheory.AnisotropicGeometricRate
open MathLibrary.ApproximationTheory.AnisotropicCriticalMode
open Set Function Filter
open scoped BigOperators Classical Topology
noncomputable section

def gFreq {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(u:Fin (jM s t)→ℕ):Fin d→ℤ:=fExtend s t (tFreq u)
def gPositive {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(L:ℕ):Finset (Fin d→ℤ):=(tPos (jM s t) L).image (gFreq s t)
def gNegative {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(L:ℕ):Finset (Fin d→ℤ):=
  (tPos (jM s t) L).image (fun u=>-gFreq s t u)
def gModes {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(L:ℕ):Finset (Fin d→ℤ):=gPositive s t L∪gNegative s t L
def gCoeff {d:ℕ}(M:ℝ)(s:Fin d→ℝ)(t:ℝ)(L:ℕ)(k:Fin d→ℤ):ℂ:=
  if k∈gModes s t L then ((M*hMajor s k:ℝ):ℂ) else 0
def gCos {d:ℕ}(M:ℝ)(s:Fin d→ℝ)(t:ℝ)(L:ℕ)(x:Fin d→ℝ):ℝ:=
  2*M*∑ u∈tPos (jM s t) L,zMajor t (tFreq u)*Real.cos (wPhase (gFreq s t u) x)

theorem g_pos_inj {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(L:ℕ):
    Set.InjOn (gFreq s t) (↑(tPos (jM s t) L):Set (Fin (jM s t)→ℕ)):=
  f_critical_freq_injective s t L

theorem g_neg_inj {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(L:ℕ):
    Set.InjOn (fun u=>-gFreq s t u) (↑(tPos (jM s t) L):Set (Fin (jM s t)→ℕ)):=by
  intro a ha b hb hh
  exact g_pos_inj s t L ha hb (neg_injective hh)

theorem g_disjoint {d:ℕ}{s:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(L:ℕ):
    Disjoint (gPositive s t L) (gNegative s t L):=by
  apply Finset.disjoint_left.mpr
  intro k h1 h2
  obtain ⟨a,_,ha⟩:=Finset.mem_image.mp h1
  obtain ⟨b,_,hb⟩:=Finset.mem_image.mp h2
  exact f_signs_disjoint hm a b (ha.trans hb.symm)

theorem g_modes_card {d L:ℕ}{s:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hL:jM s t-1≤L):
    (gModes s t L).card=2*L.choose (jM s t-1):=by
  rw [gModes,Finset.card_union_of_disjoint (g_disjoint hm L),gPositive,gNegative,
    Finset.card_image_of_injOn (g_pos_inj s t L),Finset.card_image_of_injOn (g_neg_inj s t L),
    t_pos_card hm hL]
  omega

theorem g_major_nonneg {d:ℕ}(s:Fin d→ℝ)(k:Fin d→ℤ):0≤hMajor s k:=by
  unfold hMajor
  exact Finset.prod_nonneg (fun i _=>z_weight_nonneg (s i) (k i))

theorem g_major_neg {d:ℕ}(s:Fin d→ℝ)(k:Fin d→ℤ):hMajor s (-k)=hMajor s k:=by
  unfold hMajor zW
  simp only [Pi.neg_apply,Int.natAbs_neg]

theorem g_major_extend {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(k:Fin (jM s t)→ℤ):
    hMajor s (fExtend s t k)=zMajor t k:=by
  unfold hMajor zMajor
  rw [f_product_split s t]
  have hc:(∏ i:↥(jCritical s t),zW (s i) (fExtend s t k i))=∏ j,zW t (k j):=by
    apply Fintype.prod_equiv (lCritEquiv s t)
    intro i
    rw [(j_critical_mem s t i).mp i.property,f_extend_crit]
  have hs:(∏ i:↥(jSmooth s t),zW (s i) (fExtend s t k i))=1:=by
    apply Finset.prod_eq_one
    intro i _
    rw [f_extend_smooth]
    simp [zW]
  rw [hc,hs,mul_one]

theorem g_coeff_class {d:ℕ}{M:ℝ}(hM:0≤M)(s:Fin d→ℝ)(t:ℝ)(L:ℕ):
    hClass M s (gCoeff M s t L):=by
  intro k
  have h0:0≤M*hMajor s k:=mul_nonneg hM (g_major_nonneg s k)
  unfold gCoeff
  split_ifs
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0]
  · rw [norm_zero]
    exact h0

theorem g_coeff_pos {d L:ℕ}(M:ℝ)(s:Fin d→ℝ)(t:ℝ)(u:Fin (jM s t)→ℕ)(hu:u∈tPos (jM s t) L):
    gCoeff M s t L (gFreq s t u)=((M*zMajor t (tFreq u):ℝ):ℂ):=by
  have hm:gFreq s t u∈gModes s t L:=Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨u,hu,rfl⟩))
  rw [gCoeff,if_pos hm,gFreq,g_major_extend]

theorem g_coeff_neg {d L:ℕ}(M:ℝ)(s:Fin d→ℝ)(t:ℝ)(u:Fin (jM s t)→ℕ)(hu:u∈tPos (jM s t) L):
    gCoeff M s t L (-gFreq s t u)=((M*zMajor t (tFreq u):ℝ):ℂ):=by
  have hm:(-gFreq s t u)∈gModes s t L:=Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨u,hu,rfl⟩))
  rw [gCoeff,if_pos hm,g_major_neg,gFreq,g_major_extend]

theorem g_coeff_off {d L:ℕ}(M:ℝ)(s:Fin d→ℝ)(t:ℝ)(k:Fin d→ℤ)(hk:k∉gModes s t L):
    gCoeff M s t L k=0:=by rw [gCoeff,if_neg hk]

theorem g_freq_nonzero {d:ℕ}{s:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(u:Fin (jM s t)→ℕ):
    gFreq s t u≠0:=by
  apply f_extend_nonzero
  intro hh
  exact (t_freq_positive u ⟨0,hm⟩).ne' (congrFun hh ⟨0,hm⟩)

theorem g_zero_off {d:ℕ}{s:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(L:ℕ):
    (0:Fin d→ℤ)∉gModes s t L:=by
  intro h
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨u,_,hu⟩:=Finset.mem_image.mp h
    exact g_freq_nonzero hm u hu
  · obtain ⟨u,_,hu⟩:=Finset.mem_image.mp h
    exact (neg_ne_zero.mpr (g_freq_nonzero hm u)) hu

theorem g_fourier_finite {d:ℕ}(M:ℝ)(s:Fin d→ℝ)(t:ℝ)(L:ℕ)(x:Fin d→ℝ):
    zFun (gCoeff M s t L) x=∑ k∈gModes s t L,gCoeff M s t L k*vBasis k x:=by
  unfold zFun zTerm
  exact tsum_eq_sum (s:=gModes s t L) (fun k hk=>by rw [g_coeff_off M s t k hk,zero_mul])

theorem g_cos_real {d:ℕ}{s:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(M:ℝ)(L:ℕ)(x:Fin d→ℝ):
    zFun (gCoeff M s t L) x=(gCos M s t L x:ℂ):=by
  rw [g_fourier_finite,gModes,Finset.sum_union (g_disjoint hm L),gPositive,gNegative,
    Finset.sum_image (g_pos_inj s t L),Finset.sum_image (g_neg_inj s t L)]
  have hp:(∑ u∈tPos (jM s t) L,gCoeff M s t L (gFreq s t u)*vBasis (gFreq s t u) x)=
      ∑ u∈tPos (jM s t) L,((M*zMajor t (tFreq u):ℝ):ℂ)*vBasis (gFreq s t u) x:=
    Finset.sum_congr rfl (fun u hu=>by rw [g_coeff_pos M s t u hu])
  have hn:(∑ u∈tPos (jM s t) L,gCoeff M s t L (-gFreq s t u)*vBasis (-gFreq s t u) x)=
      ∑ u∈tPos (jM s t) L,((M*zMajor t (tFreq u):ℝ):ℂ)*vBasis (-gFreq s t u) x:=
    Finset.sum_congr rfl (fun u hu=>by rw [g_coeff_neg M s t u hu])
  rw [hp,hn,←Finset.sum_add_distrib]
  unfold gCos
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [←mul_add,w_pair_cos,Complex.ofReal_cos]
  ring

theorem g_coeff_recover {d:ℕ}{M:ℝ}{s:Fin d→ℝ}(hs:∀ i,1<s i)
    (c:(Fin d→ℤ)→ℂ)(hc:hClass M s c)(k:Fin d→ℤ):zCoeff (zFun c) k=c k:=by
  let F:(Fin d→ℤ)→(Fin d→ℝ)→ℂ:=fun l x=>c l*vBasis (l-k) x
  have hC:∀ l,Continuous (F l):=fun l=>continuous_const.mul (z_basis_continuous (l-k))
  have hnorm:∀ l x,‖F l x‖=‖c l‖:=by intro l x;unfold F;rw [norm_mul,v_basis_norm,mul_one]
  have he:∀ x,zFun c x*vBasis (-k) x=∑' l,F l x:=by
    intro x
    have hS:Summable (fun l=>zTerm c l x):=(h_series hs c hc x).summable
    rw [zFun,←hS.tsum_mul_right]
    apply tsum_congr
    intro l
    unfold F
    rw [zTerm,mul_assoc,z_basis_add,sub_eq_add_neg]
  unfold zCoeff
  simp_rw [he,z_I_sum F _ hC hnorm (h_coeff_summable hs c hc)]
  rw [tsum_eq_single k]
  · unfold F
    rw [sub_self,z_I_mul,z_mode_integral,if_pos rfl,mul_one]
  · intro l hl
    unfold F
    rw [z_I_mul,z_mode_integral,if_neg (sub_ne_zero.mpr hl),mul_zero]

theorem g_cos_coeff {d:ℕ}{M:ℝ}{s:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hM:0≤M)(hs:∀ i,1<s i)(L:ℕ)(k:Fin d→ℤ):
    zCoeff (fun x=>(gCos M s t L x:ℂ)) k=gCoeff M s t L k:=by
  have H:(fun x:Fin d→ℝ=>(gCos M s t L x:ℂ))=zFun (gCoeff M s t L):=
    funext (fun x=>(g_cos_real hm M L x).symm)
  rw [H,g_coeff_recover hs _ (g_coeff_class hM s t L)]

theorem g_cos_integral {d:ℕ}{M:ℝ}{s:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hM:0≤M)(hs:∀ i,1<s i)(L:ℕ):
    zI (fun x=>(gCos M s t L x:ℂ))=0:=by
  have H:(fun x:Fin d→ℝ=>(gCos M s t L x:ℂ))=zFun (gCoeff M s t L):=
    funext (fun x=>(g_cos_real hm M L x).symm)
  rw [H,h_integral hs _ (g_coeff_class hM s t L),g_coeff_off M s t _ (g_zero_off hm L)]

theorem g_mode_eval {d L:ℕ}{s w:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hw:jWeights s t w)(k:Fin d→ℤ)(hk:k∈gModes s t L):
    jRule w L (vBasis k)=(-1:ℂ)^(jM s t+1):=by
  rcases Finset.mem_union.mp hk with hk|hk
  · obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hk
    obtain ⟨_,_,_,_,_,h,_,_,_⟩:=f_mode_complete hm hw u hu
    exact h
  · obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hk
    obtain ⟨_,_,_,_,_,_,_,h,_⟩:=f_mode_complete hm hw u hu
    exact h

theorem g_rule_fourier {d:ℕ}{M:ℝ}{s w:Fin d→ℝ}{t:ℝ}(hM:0≤M)(hs:∀ i,1<s i)(L:ℕ):
    jRule w L (zFun (gCoeff M s t L))=
      ∑ k∈gModes s t L,gCoeff M s t L k*jRule w L (vBasis k):=by
  let c:(Fin d→ℤ)→ℂ:=gCoeff M s t L
  have H:HasSum (fun k=>∑ l∈jIndex w L,c k*mResponse l k)
      (∑ l∈jIndex w L,mD l (zFun c)):=
    hasSum_sum (fun l _=>hD_series hs c (g_coeff_class hM s t L) l)
  simp_rw [←Finset.mul_sum,←mD_basis] at H
  change HasSum (fun k=>c k*jRule w L (vBasis k)) (jRule w L (zFun c)) at H
  change jRule w L (zFun c)=_
  rw [←H.tsum_eq]
  exact tsum_eq_sum (s:=gModes s t L) (fun k hk=>by unfold c;rw [g_coeff_off M s t k hk,zero_mul])

theorem g_rule_exact {d:ℕ}{M:ℝ}{s w:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hM:0≤M)(hs:∀ i,1<s i)
    (hw:jWeights s t w)(L:ℕ):
    jRule w L (fun x=>(gCos M s t L x:ℂ))=
      ((∑ k∈gModes s t L,M*hMajor s k:ℝ):ℂ)*(-1:ℂ)^(jM s t+1):=by
  have H:(fun x:Fin d→ℝ=>(gCos M s t L x:ℂ))=zFun (gCoeff M s t L):=
    funext (fun x=>(g_cos_real hm M L x).symm)
  rw [H,g_rule_fourier hM hs L,Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [gCoeff,if_pos hk,g_mode_eval hm hw k hk]

theorem g_error_exact {d:ℕ}{M:ℝ}{s w:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hM:0≤M)(hs:∀ i,1<s i)
    (hw:jWeights s t w)(L:ℕ):
    ‖zI (fun x=>(gCos M s t L x:ℂ))-jRule w L (fun x=>(gCos M s t L x:ℂ))‖=
      ∑ k∈gModes s t L,M*hMajor s k:=by
  rw [g_cos_integral hm hM hs L,g_rule_exact hm hM hs hw L,zero_sub,norm_neg,norm_mul,norm_pow,
    norm_neg,norm_one,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact Finset.sum_nonneg (fun k _=>mul_nonneg hM (g_major_nonneg s k))

theorem g_member_lower {d L:ℕ}{s:Fin d→ℝ}{t:ℝ}(ht:1<t)(k:Fin d→ℤ)(hk:k∈gModes s t L):
    mDecay t (L+1)≤hMajor s k:=by
  rcases Finset.mem_union.mp hk with hk|hk
  · obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hk
    rw [gFreq,g_major_extend]
    exact w_major_lower ht u hu
  · obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hk
    rw [g_major_neg,gFreq,g_major_extend]
    exact w_major_lower ht u hu

theorem g_lower {d L:ℕ}{M:ℝ}{s w:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hL:jM s t-1≤L)(hM:0≤M)
    (ht:1<t)(hs:∀ i,1<s i)(hw:jWeights s t w):
    2*M*(L.choose (jM s t-1):ℝ)*mDecay t (L+1)≤
      ‖zI (fun x=>(gCos M s t L x:ℂ))-jRule w L (fun x=>(gCos M s t L x:ℂ))‖:=by
  rw [g_error_exact hm hM hs hw L]
  calc
    _=(∑ _∈gModes s t L,M*mDecay t (L+1)):=by
      rw [Finset.sum_const,g_modes_card hm hL,nsmul_eq_mul,Nat.cast_mul,Nat.cast_two]
      ring
    _≤_:=Finset.sum_le_sum (fun k hk=>mul_le_mul_of_nonneg_left (g_member_lower ht k hk) hM)

def gErrors {d:ℕ}(M:ℝ)(s w:Fin d→ℝ)(L:ℕ):Set ℝ:=
  {e | ∃ c:(Fin d→ℤ)→ℂ,hClass M s c ∧ e=‖zI (zFun c)-jRule w L (zFun c)‖}

theorem g_errors_bdd {d:ℕ}{M:ℝ}{s w:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hM:0≤M)(ht:1<t)
    (hs:∀ i,1<s i)(hw:jWeights s t w)(L:ℕ):BddAbove (gErrors M s w L):=by
  refine ⟨M*qConstant s t w*(1+(L:ℝ))^(jM s t-1)*(2:ℝ)^(-t*(L:ℝ)),?_⟩
  rintro e ⟨c,hc,rfl⟩
  exact q_bound hm ht hM hs hw c hc L

theorem g_worst_lower {d L:ℕ}{M:ℝ}{s w:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hL:jM s t-1≤L)(hM:0≤M)
    (ht:1<t)(hs:∀ i,1<s i)(hw:jWeights s t w):
    2*M*(L.choose (jM s t-1):ℝ)*mDecay t (L+1)≤sSup (gErrors M s w L):=by
  have H:(fun x:Fin d→ℝ=>(gCos M s t L x:ℂ))=zFun (gCoeff M s t L):=
    funext (fun x=>(g_cos_real hm M L x).symm)
  have hl:=g_lower hm hL hM ht hs hw
  rw [H] at hl
  exact hl.trans (le_csSup (g_errors_bdd hm hM ht hs hw L) ⟨gCoeff M s t L,g_coeff_class hM s t L,rfl⟩)

/-- Math Workspace anchor: h-f5e9d2684348b74a
实际临界正负频率有限实余弦，频率配对互斥且恰2 binom(L,m−1)个；每个允许系数恰M hMajor，平滑零频因子恰1；精确恢复真实 Fourier 系数，实际积分为零，同号加权求积，误差为幅值和，故实际系数类最坏误差 sSup≥2M binom(L,m−1)2^(−s(L+1))。 -/
theorem g_cosine_complete {d L:ℕ}(hd:0<d){M:ℝ}{s w:Fin d→ℝ}(hM:0≤M)
    (hs:∀ i,1<s i)(hw:jWeights s (jMinimum hd s) w)(hL:jM s (jMinimum hd s)-1≤L):
    let t:=jMinimum hd s
    (gModes s t L).card=2*L.choose (jM s t-1) ∧
    hClass M s (gCoeff M s t L) ∧
    (∀ x,zFun (gCoeff M s t L) x=(gCos M s t L x:ℂ)) ∧
    (∀ k,zCoeff (fun x=>(gCos M s t L x:ℂ)) k=if k∈gModes s t L then ((M*hMajor s k:ℝ):ℂ) else 0) ∧
    zI (fun x=>(gCos M s t L x:ℂ))=0 ∧
    jRule w L (fun x=>(gCos M s t L x:ℂ))=((∑ k∈gModes s t L,M*hMajor s k:ℝ):ℂ)*(-1:ℂ)^(jM s t+1) ∧
    2*M*(L.choose (jM s t-1):ℝ)*mDecay t (L+1)≤sSup (gErrors M s w L):=by
  dsimp only
  have hm:0<jM s (jMinimum hd s):=j_m_pos hd s
  have ht:=j_min_gt_one hd hs
  exact ⟨g_modes_card hm hL,g_coeff_class hM s _ L,g_cos_real hm M L,
    g_cos_coeff hm hM hs L,g_cos_integral hm hM hs L,g_rule_exact hm hM hs hw L,
    g_worst_lower hm hL hM ht hs hw⟩

end
end MathLibrary.ApproximationTheory.AnisotropicCriticalCos
