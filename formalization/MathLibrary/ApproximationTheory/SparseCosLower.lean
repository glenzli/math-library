import MathLibrary.ApproximationTheory.SparseHighMode
import Mathlib.Analysis.Complex.Trigonometric

namespace MathLibrary.ApproximationTheory.SparseCosLower
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open MathLibrary.ApproximationTheory.TensorStripSeries
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakRectangle
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SparseHighMode
open Set Function Filter
open scoped BigOperators Classical Topology
noncomputable section

def wPositive (d L:ℕ):Finset (Fin d→ℤ):=(tPos d L).image tFreq
def wNegative (d L:ℕ):Finset (Fin d→ℤ):=(tPos d L).image (fun l=>-tFreq l)
def wModes (d L:ℕ):Finset (Fin d→ℤ):=wPositive d L ∪ wNegative d L
def wCoeff {d:ℕ}(M s:ℝ)(L:ℕ)(k:Fin d→ℤ):ℂ:=if k∈wModes d L then ((M*zMajor s k:ℝ):ℂ) else 0
def wPhase {d:ℕ}(k:Fin d→ℤ)(x:Fin d→ℝ):ℝ:=∑ i,(k i:ℝ)*x i
def wCos {d:ℕ}(M s:ℝ)(L:ℕ)(x:Fin d→ℝ):ℝ:=
  2*M*∑ ell∈tPos d L,zMajor s (tFreq ell)*Real.cos (wPhase (tFreq ell) x)

theorem w_pos_inj (d L:ℕ):Set.InjOn (tFreq (d:=d)) (↑(tPos d L):Set (Fin d→ℕ)):=by
  intro a ha b hb h
  exact t_freq_injective ((t_pos_mem a).mp ha).2 ((t_pos_mem b).mp hb).2 h

theorem w_neg_inj (d L:ℕ):Set.InjOn (fun l:Fin d→ℕ=>-tFreq l) (↑(tPos d L):Set (Fin d→ℕ)):=by
  intro a ha b hb hh
  exact w_pos_inj d L ha hb (neg_injective hh)

theorem w_modes_disjoint {d:ℕ}(hd:0<d)(L:ℕ):Disjoint (wPositive d L) (wNegative d L):=by
  apply Finset.disjoint_left.mpr
  intro k h1 h2
  obtain ⟨a,_,ha⟩:=Finset.mem_image.mp h1
  obtain ⟨b,_,hb⟩:=Finset.mem_image.mp h2
  exact t_freq_sign_disjoint hd a b (ha.trans hb.symm)

theorem w_modes_card {d L:ℕ}(hd:0<d)(hL:d-1≤L):(wModes d L).card=2*L.choose (d-1):=by
  rw [wModes,Finset.card_union_of_disjoint (w_modes_disjoint hd L),wPositive,wNegative,
    Finset.card_image_of_injOn (w_pos_inj d L),Finset.card_image_of_injOn (w_neg_inj d L),
    t_pos_card hd hL]
  omega

theorem w_major_nonneg {d:ℕ}(s:ℝ)(k:Fin d→ℤ):0≤zMajor s k:=by
  unfold zMajor
  exact Finset.prod_nonneg (fun i _=>z_weight_nonneg s (k i))

theorem w_major_neg {d:ℕ}(s:ℝ)(k:Fin d→ℤ):zMajor s (-k)=zMajor s k:=by
  unfold zMajor zW
  simp only [Pi.neg_apply,Int.natAbs_neg]

theorem w_coeff_class {d:ℕ}{M s:ℝ}(hM:0≤M)(L:ℕ):zClass M s (wCoeff (d:=d) M s L):=by
  intro k
  have h0:0≤M*zMajor s k:=mul_nonneg hM (w_major_nonneg s k)
  unfold wCoeff
  split_ifs
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0]
  · rw [norm_zero]
    exact h0

theorem w_coeff_pos {d L:ℕ}(M s:ℝ)(ell:Fin d→ℕ)(hl:ell∈tPos d L):
    wCoeff M s L (tFreq ell)=((M*zMajor s (tFreq ell):ℝ):ℂ):=by
  have hm:tFreq ell∈wModes d L:=Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨ell,hl,rfl⟩))
  rw [wCoeff,if_pos hm]

theorem w_coeff_neg {d L:ℕ}(M s:ℝ)(ell:Fin d→ℕ)(hl:ell∈tPos d L):
    wCoeff M s L (-tFreq ell)=((M*zMajor s (tFreq ell):ℝ):ℂ):=by
  have hm:(-tFreq ell)∈wModes d L:=Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨ell,hl,rfl⟩))
  rw [wCoeff,if_pos hm,w_major_neg]

theorem w_coeff_off {d L:ℕ}(M s:ℝ)(k:Fin d→ℤ)(hk:k∉wModes d L):wCoeff M s L k=0:=by
  rw [wCoeff,if_neg hk]

theorem w_zero_off {d:ℕ}(hd:0<d)(L:ℕ):(0:Fin d→ℤ)∉wModes d L:=by
  intro h
  let i:Fin d:=⟨0,hd⟩
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨ell,_,he⟩:=Finset.mem_image.mp h
    have hh:=congrFun he i
    change tFreq ell i=0 at hh
    exact (t_freq_positive ell i).ne' hh
  · obtain ⟨ell,_,he⟩:=Finset.mem_image.mp h
    have hh:=congrFun he i
    change -(tFreq ell i)=0 at hh
    exact (neg_ne_zero.mpr (t_freq_positive ell i).ne') hh

theorem w_basis_exp {d:ℕ}(k:Fin d→ℤ)(x:Fin d→ℝ):
    vBasis k x=Complex.exp ((wPhase k x:ℂ)*Complex.I):=by
  unfold vBasis pExp wPhase
  rw [←Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _=>by ring)

theorem w_phase_neg {d:ℕ}(k:Fin d→ℤ)(x:Fin d→ℝ):wPhase (-k) x= -wPhase k x:=by
  unfold wPhase
  simp only [Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]

theorem w_pair_cos {d:ℕ}(k:Fin d→ℤ)(x:Fin d→ℝ):
    vBasis k x+vBasis (-k) x=2*(Real.cos (wPhase k x):ℂ):=by
  rw [w_basis_exp,w_basis_exp,w_phase_neg,Complex.ofReal_cos,Complex.cos,Complex.ofReal_neg]
  ring

theorem w_fourier_finite {d:ℕ}(M s:ℝ)(L:ℕ)(x:Fin d→ℝ):
    zFun (wCoeff M s L) x=∑ k∈wModes d L,wCoeff M s L k*vBasis k x:=by
  unfold zFun zTerm
  exact tsum_eq_sum (s:=wModes d L) (fun k hk=>by rw [w_coeff_off M s k hk,zero_mul])

theorem w_cos_real {d:ℕ}(hd:0<d)(M s:ℝ)(L:ℕ)(x:Fin d→ℝ):
    zFun (wCoeff M s L) x=(wCos M s L x:ℂ):=by
  rw [w_fourier_finite,wModes,Finset.sum_union (w_modes_disjoint hd L),wPositive,wNegative,
    Finset.sum_image (w_pos_inj d L),Finset.sum_image (w_neg_inj d L)]
  have hp:(∑ ell∈tPos d L,wCoeff M s L (tFreq ell)*vBasis (tFreq ell) x)=
      ∑ ell∈tPos d L,((M*zMajor s (tFreq ell):ℝ):ℂ)*vBasis (tFreq ell) x:=
    Finset.sum_congr rfl (fun ell he=>by rw [w_coeff_pos M s ell he])
  have hn:(∑ ell∈tPos d L,wCoeff M s L (-tFreq ell)*vBasis (-tFreq ell) x)=
      ∑ ell∈tPos d L,((M*zMajor s (tFreq ell):ℝ):ℂ)*vBasis (-tFreq ell) x:=
    Finset.sum_congr rfl (fun ell he=>by rw [w_coeff_neg M s ell he])
  rw [hp,hn,←Finset.sum_add_distrib]
  unfold wCos
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ell _
  rw [←mul_add,w_pair_cos,Complex.ofReal_cos]
  ring

theorem w_coeff_recovered {d:ℕ}{M s:ℝ}(hd:0<d)(hM:0≤M)(hs:1<s)(L:ℕ)(k:Fin d→ℤ):
    zCoeff (fun x:Fin d→ℝ=>(wCos M s L x:ℂ)) k=wCoeff M s L k:=by
  have H:(fun x:Fin d→ℝ=>(wCos M s L x:ℂ))=zFun (wCoeff M s L):=
    funext (fun x=>(w_cos_real hd M s L x).symm)
  rw [H,z_coeff_recover hs _ (w_coeff_class hM L)]

theorem w_cos_integral {d:ℕ}{M s:ℝ}(hd:0<d)(hM:0≤M)(hs:1<s)(L:ℕ):
    zI (fun x:Fin d→ℝ=>(wCos M s L x:ℂ))=0:=by
  have H:(fun x:Fin d→ℝ=>(wCos M s L x:ℂ))=zFun (wCoeff M s L):=
    funext (fun x=>(w_cos_real hd M s L x).symm)
  rw [H,z_integral hs _ (w_coeff_class hM L),w_coeff_off M s _ (w_zero_off hd L)]

theorem w_mode_eval {d L:ℕ}(hd:0<d)(k:Fin d→ℤ)(hk:k∈wModes d L):
    oA L (vBasis k)=(-1:ℂ)^(d+1):=by
  rcases Finset.mem_union.mp hk with hk|hk
  · obtain ⟨ell,he,rfl⟩:=Finset.mem_image.mp hk
    exact (t_freq_mode_values hd ell he).2.2.2.1
  · obtain ⟨ell,he,rfl⟩:=Finset.mem_image.mp hk
    exact (t_freq_mode_values hd ell he).2.2.2.2.2.1

theorem w_A_fourier {d:ℕ}{M s:ℝ}(hM:0≤M)(hs:1<s)(L:ℕ):
    oA L (zFun (wCoeff (d:=d) M s L))=
      ∑ k∈wModes d L,wCoeff M s L k*oA L (vBasis k):=by
  let c:(Fin d→ℤ)→ℂ:=wCoeff M s L
  have H:HasSum (fun k=>∑ l∈oSparse d L,c k*mResponse l k)
      (∑ l∈oSparse d L,mD l (zFun c)):=
    hasSum_sum (fun l _=>mD_series hs c (w_coeff_class hM L) l)
  simp_rw [←Finset.mul_sum,←mD_basis] at H
  change HasSum (fun k=>c k*oA L (vBasis k)) (oA L (zFun c)) at H
  change oA L (zFun c)=_
  rw [←H.tsum_eq]
  exact tsum_eq_sum (s:=wModes d L) (fun k hk=>by unfold c;rw [w_coeff_off M s k hk,zero_mul])

theorem w_A_exact {d:ℕ}{M s:ℝ}(hd:0<d)(hM:0≤M)(hs:1<s)(L:ℕ):
    oA L (fun x:Fin d→ℝ=>(wCos M s L x:ℂ))=
      ((∑ k∈wModes d L,M*zMajor s k:ℝ):ℂ)*(-1:ℂ)^(d+1):=by
  have H:(fun x:Fin d→ℝ=>(wCos M s L x:ℂ))=zFun (wCoeff M s L):=
    funext (fun x=>(w_cos_real hd M s L x).symm)
  rw [H,w_A_fourier hM hs L,Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [wCoeff,if_pos hk,w_mode_eval hd k hk]

theorem w_cos_error_exact {d:ℕ}{M s:ℝ}(hd:0<d)(hM:0≤M)(hs:1<s)(L:ℕ):
    ‖zI (fun x:Fin d→ℝ=>(wCos M s L x:ℂ))-oA L (fun x:Fin d→ℝ=>(wCos M s L x:ℂ))‖=
      ∑ k∈wModes d L,M*zMajor s k:=by
  rw [w_cos_integral hd hM hs L,w_A_exact hd hM hs L,zero_sub,norm_neg,norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact Finset.sum_nonneg (fun k _=>mul_nonneg hM (w_major_nonneg s k))

theorem w_pow_ge_one {l:ℕ}(hl:0<l):1+2^(l-1)≤(2:ℕ)^l:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hl.ne'
  rw [Nat.succ_sub_one,pow_succ]
  have h:0<(2:ℕ)^j:=by positivity
  omega

theorem w_single_lower {d:ℕ}{s:ℝ}(hs:1<s)(ell:Fin d→ℕ)(i:Fin d)(hp:0<ell i):
    mDecay s (ell i)≤zW s (tFreq ell i):=by
  have h: (1:ℝ)+((2^(ell i-1):ℕ):ℝ)≤((2^ell i:ℕ):ℝ):=by exact_mod_cast w_pow_ge_one hp
  unfold zW tFreq mDecay
  rw [Int.natAbs_natCast]
  have H:=Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<1+((2^(ell i-1):ℕ):ℝ) by positivity) h
    (show -s≤0 by linarith)
  calc
    _=((2^ell i:ℕ):ℝ)^(-s):=by
      rw [Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
      congr 1
      ring
    _≤_:=H

theorem w_major_lower {d L:ℕ}{s:ℝ}(hs:1<s)(ell:Fin d→ℕ)(he:ell∈tPos d L):
    mDecay s (L+1)≤zMajor s (tFreq ell):=by
  obtain ⟨hE,hp⟩:=(t_pos_mem ell).mp he
  rw [←hE,←m_decay_product]
  exact Finset.prod_le_prod (fun i _=>m_decay_nonneg s _) (fun i _=>w_single_lower hs ell i (hp i))

theorem w_member_lower {d L:ℕ}{s:ℝ}(hs:1<s)(k:Fin d→ℤ)(hk:k∈wModes d L):
    mDecay s (L+1)≤zMajor s k:=by
  rcases Finset.mem_union.mp hk with hk|hk
  · obtain ⟨ell,he,rfl⟩:=Finset.mem_image.mp hk
    exact w_major_lower hs ell he
  · obtain ⟨ell,he,rfl⟩:=Finset.mem_image.mp hk
    rw [w_major_neg]
    exact w_major_lower hs ell he

theorem w_lower {d L:ℕ}{M s:ℝ}(hd:0<d)(hL:d-1≤L)(hM:0≤M)(hs:1<s):
    2*M*(L.choose (d-1):ℝ)*mDecay s (L+1)≤
      ‖zI (fun x:Fin d→ℝ=>(wCos M s L x:ℂ))-oA L (fun x:Fin d→ℝ=>(wCos M s L x:ℂ))‖:=by
  rw [w_cos_error_exact hd hM hs L]
  calc
    _=(∑ _∈wModes d L,M*mDecay s (L+1)):=by
      rw [Finset.sum_const,w_modes_card hd hL,nsmul_eq_mul,Nat.cast_mul,Nat.cast_two]
      ring
    _≤_:=Finset.sum_le_sum (fun k hk=>mul_le_mul_of_nonneg_left (w_member_lower hs k hk) hM)

/-- Math Workspace anchor: h-f73827733d19dcd7
实际有限实余弦叠加 f_L=2MΣ zMajor(k)cos(k·x)，非重叠正负频率支持且 Fourier 系数恰为允许上限 M zMajor、其余零；真实函数系数恢复、类成员、真实积分零、稀疏误差同号，精确误差为全部正负频率幅值和且 ≥2M binom(L,d−1)2^(−s(L+1))。 -/
theorem w_real_class_lower {d L:ℕ}{M s:ℝ}(hd:0<d)(hL:d-1≤L)(hM:0≤M)(hs:1<s):
    zClass M s (wCoeff (d:=d) M s L) ∧
    (∀ x:Fin d→ℝ,zFun (wCoeff M s L) x=(wCos M s L x:ℂ)) ∧
    (∀ k:Fin d→ℤ,zCoeff (fun x:Fin d→ℝ=>(wCos M s L x:ℂ)) k=
      if k∈wModes d L then ((M*zMajor s k:ℝ):ℂ) else 0) ∧
    zI (fun x:Fin d→ℝ=>(wCos M s L x:ℂ))=0 ∧
    2*M*(L.choose (d-1):ℝ)*mDecay s (L+1)≤
      ‖zI (fun x:Fin d→ℝ=>(wCos M s L x:ℂ))-oA L (fun x:Fin d→ℝ=>(wCos M s L x:ℂ))‖:=
  ⟨w_coeff_class hM L,w_cos_real hd M s L,w_coeff_recovered hd hM hs L,
    w_cos_integral hd hM hs L,w_lower hd hL hM hs⟩

/-- Math Workspace anchor: h-5dcc2b07bf3019c2
完整习题1配答：真实正层数、实际坐标子集及其精确符号、唯全层遗漏及正负模式误差同号；实际实余弦构造、精确 Fourier 系数与类，逐项幂下界和完整累加锐下界。 -/
theorem w_ex1 {d L:ℕ}{M s:ℝ}(hd:0<d)(hL:d-1≤L)(hM:0≤M)(hs:1<s):
    (tPos d L).card=L.choose (d-1) ∧ (wModes d L).card=2*L.choose (d-1) ∧
    (∀ ell∈tPos d L,(∀ S:Finset (Fin d),mD (tSelect ell S) (vBasis (tFreq ell))=(-1:ℂ)^S.card) ∧
      (∀ S:Finset (Fin d),tSelect ell S∈oSparse d L↔S≠Finset.univ) ∧
      oA L (vBasis (tFreq ell))=(-1:ℂ)^(d+1) ∧ zI (vBasis (tFreq ell))=0 ∧
      oA L (vBasis (-tFreq ell))=(-1:ℂ)^(d+1) ∧ zI (vBasis (-tFreq ell))=0) ∧
    zClass M s (wCoeff (d:=d) M s L) ∧
    (∀ x:Fin d→ℝ,zFun (wCoeff M s L) x=(wCos M s L x:ℂ)) ∧
    (∀ k:Fin d→ℤ,zCoeff (fun x:Fin d→ℝ=>(wCos M s L x:ℂ)) k=
      if k∈wModes d L then ((M*zMajor s k:ℝ):ℂ) else 0) ∧
    2*M*(L.choose (d-1):ℝ)*mDecay s (L+1)≤
      ‖zI (fun x:Fin d→ℝ=>(wCos M s L x:ℂ))-oA L (fun x:Fin d→ℝ=>(wCos M s L x:ℂ))‖:=by
  refine ⟨t_pos_card hd hL,w_modes_card hd hL,?_,w_coeff_class hM L,w_cos_real hd M s L,
    w_coeff_recovered hd hM hs L,w_lower hd hL hM hs⟩
  intro ell he
  have H:=t_freq_mode_values hd ell he
  exact ⟨H.1,H.2.2⟩

end
end MathLibrary.ApproximationTheory.SparseCosLower
