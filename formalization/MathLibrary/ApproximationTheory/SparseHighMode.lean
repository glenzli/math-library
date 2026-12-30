import MathLibrary.ApproximationTheory.SmolyakGridLower
import MathLibrary.ApproximationTheory.SmolyakModeExact

namespace MathLibrary.ApproximationTheory.SparseHighMode
open MathLibrary.ApproximationTheory.TensorStripSeries
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakRectangle
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakGridLower
open MathLibrary.ApproximationTheory.SmolyakModeExact
open Set Function
open scoped BigOperators Classical
noncomputable section

def tPos (d L:ℕ):Finset (Fin d→ℕ):=sPositive d (L+1)
def tFreq {d:ℕ}(ell:Fin d→ℕ):Fin d→ℤ:=fun i=>((2^(ell i-1):ℕ):ℤ)
def tSelect {d:ℕ}(ell:Fin d→ℕ)(S:Finset (Fin d)):Fin d→ℕ:=fun i=>if i∈S then ell i else 0

theorem t_pos_mem {d L:ℕ}(ell:Fin d→ℕ):ell∈tPos d L↔mLevel ell=L+1 ∧ ∀ i,0<ell i:=
  s_positive_mem ell

theorem t_pos_card {d L:ℕ}(hd:0<d)(hL:d-1≤L):(tPos d L).card=L.choose (d-1):=by
  unfold tPos
  rw [s_positive_card hd (by omega),Nat.add_sub_cancel]

theorem t_freq_positive {d:ℕ}(ell:Fin d→ℕ)(i:Fin d):0<tFreq ell i:=by unfold tFreq;positivity

theorem t_freq_j {d:ℕ}(ell:Fin d→ℕ)(hp:∀ i,0<ell i)(i:Fin d):
    uJ (tFreq ell i)=ell i:=by
  unfold uJ xV tFreq
  rw [Int.natAbs_natCast,padicValNat_base_pow (by decide:1<2)]
  have :=hp i
  omega

theorem t_freq_j_neg {d:ℕ}(ell:Fin d→ℕ)(hp:∀ i,0<ell i)(i:Fin d):
    uJ ((-tFreq ell) i)=ell i:=by
  change uJ (-(tFreq ell i))=ell i
  unfold uJ xV
  rw [Int.natAbs_neg]
  exact t_freq_j ell hp i

theorem t_freq_injective {d:ℕ}:Set.InjOn (tFreq (d:=d)) {ell|∀ i,0<ell i}:=by
  intro a ha b hb h
  funext i
  rw [←t_freq_j a ha i,←t_freq_j b hb i,h]

theorem t_freq_sign_disjoint {d:ℕ}(hd:0<d)(a b:Fin d→ℕ):tFreq a≠ -tFreq b:=by
  intro h
  let i:Fin d:=⟨0,hd⟩
  have hh:=congrFun h i
  change tFreq a i= -(tFreq b i) at hh
  linarith [t_freq_positive a i,t_freq_positive b i]

theorem t_response_prod {d:ℕ}(k:Fin d→ℤ)(ell:Fin d→ℕ)(hk:∀ i,k i≠0)
    (hj:∀ i,uJ (k i)=ell i)(p:Fin d→ℕ):
    mResponse p k=∏ i,(uE 0 (p i)-uE (ell i) (p i)):=by
  unfold mResponse
  exact Finset.prod_congr rfl (fun i _=>by rw [u_delta_nonzero (hk i),hj i])

theorem t_response_select {d:ℕ}(k:Fin d→ℤ)(ell:Fin d→ℕ)(hp:∀ i,0<ell i)
    (hk:∀ i,k i≠0)(hj:∀ i,uJ (k i)=ell i)(S:Finset (Fin d)):
    mResponse (tSelect ell S) k=(-1:ℂ)^S.card:=by
  rw [t_response_prod k ell hk hj]
  calc
    _=(∏ i:Fin d,if i∈S then (-1:ℂ) else 1):=by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi:i∈S
      · simp [tSelect,hi,uE,(hp i).ne']
      · simp [tSelect,hi,uE,(hp i).ne]
    _=∏ i∈Finset.univ.filter (fun i:Fin d=>i∈S),(-1:ℂ):=
      (Finset.prod_filter _ _).symm
    _=_:=by
      rw [show Finset.univ.filter (fun i:Fin d=>i∈S)=S by ext i;simp,Finset.prod_const]

theorem t_response_outside {d:ℕ}(k:Fin d→ℤ)(ell:Fin d→ℕ)
    (hk:∀ i,k i≠0)(hj:∀ i,uJ (k i)=ell i)(p:Fin d→ℕ)
    (hout:¬∀ i,p i=0∨p i=ell i):mResponse p k=0:=by
  push Not at hout
  obtain ⟨i,h0,h1⟩:=hout
  rw [t_response_prod k ell hk hj]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [uE,h0,h1])

theorem t_support_select {d:ℕ}(ell p:Fin d→ℕ)(hs:∀ i,p i=0∨p i=ell i):
    ∃ S:Finset (Fin d),p=tSelect ell S:=by
  refine ⟨Finset.univ.filter (fun i=>p i=ell i),?_⟩
  funext i
  simp only [tSelect,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases hs i with h|h
  · rw [h];split_ifs with e
    · exact e
    · rfl
  · rw [if_pos h,h]

theorem t_select_injective {d:ℕ}(ell:Fin d→ℕ)(hp:∀ i,0<ell i):Injective (tSelect ell):=by
  intro S T h
  ext i
  have he:=congrFun h i
  unfold tSelect at he
  by_cases hS:i∈S <;> by_cases hT:i∈T
  · simp only [hS,hT]
  · simp only [if_pos hS,if_neg hT] at he
    exact False.elim ((hp i).ne' he)
  · simp only [if_neg hS,if_pos hT] at he
    exact False.elim ((hp i).ne he)
  · simp only [hS,hT]

theorem t_support_proper {d L:ℕ}(ell p:Fin d→ℕ)(he:mLevel ell=L+1)
    (hs:∀ i,p i=0∨p i=ell i)(hne:p≠ell):mLevel p≤L:=by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hne
  have hle:∀ j,p j≤ell j:=fun j=>(hs j).elim (fun h=>h.symm ▸ Nat.zero_le _) (fun h=>h.le)
  have hlt:p i<ell i:=lt_of_le_of_ne (hle i) hi
  have H:mLevel p<mLevel ell:=Finset.sum_lt_sum (fun j _=>hle j) ⟨i,Finset.mem_univ i,hlt⟩
  omega

theorem t_select_proper {d L:ℕ}(ell:Fin d→ℕ)(he:mLevel ell=L+1)(hp:∀ i,0<ell i)(S:Finset (Fin d)):
    tSelect ell S∈oSparse d L↔S≠Finset.univ:=by
  rw [o_sparse_mem]
  have hu:tSelect ell Finset.univ=ell:=by funext i;simp [tSelect]
  constructor
  · intro h hS
    rw [hS,hu,he] at h
    omega
  · intro h
    apply t_support_proper ell _ he
    · intro i;unfold tSelect;split_ifs <;> simp
    · intro hh
      apply h
      exact t_select_injective ell hp (hh.trans hu.symm)

theorem t_response_full {d:ℕ}(k:Fin d→ℤ)(ell:Fin d→ℕ)(hp:∀ i,0<ell i)
    (hk:∀ i,k i≠0)(hj:∀ i,uJ (k i)=ell i):mResponse ell k=(-1:ℂ)^d:=by
  have he:tSelect ell Finset.univ=ell:=by funext i;simp [tSelect]
  have H:=t_response_select k ell hp hk hj (Finset.univ:Finset (Fin d))
  rw [he,Finset.card_univ,Fintype.card_fin] at H
  exact H

theorem t_grid_mode_zero {d L:ℕ}(hd:0<d)(k:Fin d→ℤ)(ell:Fin d→ℕ)(hE:mLevel ell=L+1)
    (hk:∀ i,k i≠0)(hj:∀ i,uJ (k i)=ell i):nResponse (L+1) k=0:=by
  let i:Fin d:=⟨0,hd⟩
  have h1:ell i≤L+1:=(o_level_coordinate ell i).trans_eq hE
  have h2:xV (k i)<L+1:=by
    have H:=hj i
    unfold uJ at H
    omega
  have H:xQ (L+1) (xMode (k i))=0:=by
    rw [x_orth,if_neg (fun h=>h2.not_ge ((x_dvd_valuation (hk i) (L+1)).mp h))]
  unfold nResponse
  exact Finset.prod_eq_zero (Finset.mem_univ i) H

theorem t_sparse_mode {d L:ℕ}(hd:0<d)(k:Fin d→ℤ)(ell:Fin d→ℕ)(hE:mLevel ell=L+1)
    (hp:∀ i,0<ell i)(hk:∀ i,k i≠0)(hj:∀ i,uJ (k i)=ell i):
    oA L (vBasis k)=(-1:ℂ)^(d+1):=by
  have hsum:(∑ p∈nRect d (L+1),mD p (vBasis k))=0:=by
    rw [n_rectangle_identity,nQ_basis,t_grid_mode_zero hd k ell hE hk hj]
  have hell:ell∉oSparse d L:=by
    rw [o_sparse_mem,hE]
    omega
  have hSub:insert ell (oSparse d L)⊆nRect d (L+1):=by
    intro p hp'
    apply (n_rect_mem p).mpr
    intro i
    rcases Finset.mem_insert.mp hp' with heq|hmem
    · rw [heq]
      exact (o_level_coordinate ell i).trans_eq hE
    · exact (o_level_coordinate p i).trans (((o_sparse_mem p).mp hmem).trans (Nat.le_succ _))
  have hsum':(∑ p∈insert ell (oSparse d L),mD p (vBasis k))=(∑ p∈nRect d (L+1),mD p (vBasis k)):=
    Finset.sum_subset hSub (by
      intro p _ hnot
      rw [mD_basis]
      apply t_response_outside k ell hk hj p
      intro H
      have hn:p≠ell:=fun eq=>hnot (Finset.mem_insert.mpr (Or.inl eq))
      have hl:=t_support_proper ell p hE H hn
      exact hnot (Finset.mem_insert.mpr (Or.inr ((o_sparse_mem p).mpr hl))))
  rw [hsum,Finset.sum_insert hell,mD_basis,t_response_full k ell hp hk hj] at hsum'
  change (-1:ℂ)^d+oA L (vBasis k)=0 at hsum'
  rw [pow_succ]
  linear_combination hsum'

theorem t_integral_mode_zero {d:ℕ}(hd:0<d)(k:Fin d→ℤ)(hk:∀ i,k i≠0):zI (vBasis k)=0:=by
  have h:k≠0:=fun he=>hk ⟨0,hd⟩ (by rw [he];rfl)
  rw [z_mode_integral,if_neg h]

theorem t_freq_mode_values {d L:ℕ}(hd:0<d)(ell:Fin d→ℕ)(h:ell∈tPos d L):
    (∀ S:Finset (Fin d),mD (tSelect ell S) (vBasis (tFreq ell))=(-1:ℂ)^S.card) ∧
    (∀ p:Fin d→ℕ,(¬∀ i,p i=0∨p i=ell i)→mD p (vBasis (tFreq ell))=0) ∧
    (∀ S:Finset (Fin d),tSelect ell S∈oSparse d L↔S≠Finset.univ) ∧
    oA L (vBasis (tFreq ell))=(-1:ℂ)^(d+1) ∧ zI (vBasis (tFreq ell))=0 ∧
    oA L (vBasis (-tFreq ell))=(-1:ℂ)^(d+1) ∧ zI (vBasis (-tFreq ell))=0:=by
  obtain ⟨hE,hp⟩:=(t_pos_mem ell).mp h
  have hk:∀ i,tFreq ell i≠0:=fun i=>(t_freq_positive ell i).ne'
  have hj:∀ i,uJ (tFreq ell i)=ell i:=t_freq_j ell hp
  have hkn:∀ i,(-tFreq ell) i≠0:=fun i=>neg_ne_zero.mpr (hk i)
  have hjn:∀ i,uJ ((-tFreq ell) i)=ell i:=t_freq_j_neg ell hp
  refine ⟨fun S=>?_,fun p hn=>?_,t_select_proper ell hE hp,t_sparse_mode hd _ ell hE hp hk hj,
    t_integral_mode_zero hd _ hk,t_sparse_mode hd _ ell hE hp hkn hjn,t_integral_mode_zero hd _ hkn⟩
  · rw [mD_basis,t_response_select _ ell hp hk hj]
  · rw [mD_basis,t_response_outside _ ell hk hj p hn]

/-- Math Workspace anchor: h-10361860c1b5df6a
总层级 L+1 的全部正整数多指标精确基数 binom(L,d−1)，实际正频率 k_i=2^(ell_i−1) 互异且和负频率不重叠；真实 dyadic 层差响应的坐标子集选择，符号 (−1)^|S|，其余模式差层为零，全部真子集恰进入稀疏截取；真实 A_L 模式及共轭皆为 (−1)^(d+1)，归一实际盒积分均为零。 -/
theorem t_high_modes {d L:ℕ}(hd:0<d)(hL:d-1≤L):
    (tPos d L).card=L.choose (d-1) ∧
    Set.InjOn (tFreq (d:=d)) (↑(tPos d L):Set (Fin d→ℕ)) ∧
    (∀ a b:Fin d→ℕ,tFreq a≠ -tFreq b) ∧
    (∀ ell∈tPos d L,(∀ i,0<tFreq ell i ∧ uJ (tFreq ell i)=ell i) ∧
      (∀ S:Finset (Fin d),mD (tSelect ell S) (vBasis (tFreq ell))=(-1:ℂ)^S.card) ∧
      (∀ p:Fin d→ℕ,(¬∀ i,p i=0∨p i=ell i)→mD p (vBasis (tFreq ell))=0) ∧
      (∀ S:Finset (Fin d),tSelect ell S∈oSparse d L↔S≠Finset.univ) ∧
      oA L (vBasis (tFreq ell))=(-1:ℂ)^(d+1) ∧ zI (vBasis (tFreq ell))=0 ∧
      oA L (vBasis (-tFreq ell))=(-1:ℂ)^(d+1) ∧ zI (vBasis (-tFreq ell))=0):=by
  refine ⟨t_pos_card hd hL,?_,t_freq_sign_disjoint hd,?_⟩
  · intro a ha b hb h
    exact t_freq_injective ((t_pos_mem a).mp ha).2 ((t_pos_mem b).mp hb).2 h
  · intro ell he
    exact ⟨fun i=>⟨t_freq_positive ell i,t_freq_j ell ((t_pos_mem ell).mp he).2 i⟩,
      t_freq_mode_values hd ell he⟩

end
end MathLibrary.ApproximationTheory.SparseHighMode
