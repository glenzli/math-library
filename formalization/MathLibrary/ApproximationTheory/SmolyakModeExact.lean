import MathLibrary.ApproximationTheory.SmolyakTail

namespace MathLibrary.ApproximationTheory.SmolyakModeExact
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open MathLibrary.ApproximationTheory.TensorStripSeries
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakTail
open Set Function
open scoped BigOperators Classical
noncomputable section

def uE (a l:ℕ):ℂ:=if l=a then 1 else 0
def uJ (k:ℤ):ℕ:=xV k+1
def uPair (a b:ℕ)(l:Fin 2→ℕ):ℂ:=uE a (l 0)*uE b (l 1)

theorem u_j_pos (k:ℤ):0<uJ k:=by unfold uJ;omega

theorem u_basis_exp (k:Fin 2→ℤ)(x:Fin 2→ℝ):
    vBasis k x=Complex.exp (Complex.I*((k 0:ℂ)*(x 0:ℂ)+(k 1:ℂ)*(x 1:ℂ))):=by
  rw [vBasis,Fin.prod_univ_two,pExp,pExp,←Complex.exp_add]
  congr 1
  ring

theorem u_delta_nonzero {k:ℤ}(hk:k≠0)(l:ℕ):
    xDelta l (xMode k)=uE 0 l-uE (uJ k) l:=by
  by_cases h:l=0
  · subst l
    simp [x_delta_zero,uE,(u_j_pos k).ne]
  · have hp:0<l:=Nat.pos_of_ne_zero h
    rw [x_delta_positive hk hp]
    unfold uE uJ
    rw [if_neg h]
    split_ifs <;> ring

theorem u_delta_zero (l:ℕ):xDelta l (xMode 0)=uE 0 l:=by
  cases l with
  | zero=>simp [x_delta_zero,uE]
  | succ l=>simp [x_delta_zero_frequency,uE]

theorem u_pair_indicator (a b:ℕ)(l:Fin 2→ℕ):
    uPair a b l=if l=![a,b] then 1 else 0:=by
  by_cases h:l=![a,b]
  · subst l
    simp [uPair,uE]
  · rw [if_neg h]
    by_cases ha:l 0=a
    · have hb:l 1≠b:=by
        intro hb
        apply h
        funext i
        fin_cases i <;> simp [ha,hb]
      simp [uPair,uE,hb]
    · simp [uPair,uE,ha]

theorem u_pair_sum (L a b:ℕ):
    (∑ l∈oSparse 2 L,uPair a b l)=if a+b≤L then 1 else 0:=by
  simp_rw [u_pair_indicator]
  rw [Finset.sum_ite_eq']
  have hh:(![a,b]:Fin 2→ℕ)∈oSparse 2 L↔a+b≤L:=by
    rw [o_sparse_mem]
    simp [mLevel,Fin.sum_univ_two]
  by_cases H:a+b≤L
  · rw [if_pos (hh.mpr H),if_pos H]
  · rw [if_neg (fun h=>H (hh.mp h)),if_neg H]

theorem u_response_both (k:Fin 2→ℤ)(h0:k 0≠0)(h1:k 1≠0)(l:Fin 2→ℕ):
    mResponse l k=uPair 0 0 l-uPair (uJ (k 0)) 0 l-uPair 0 (uJ (k 1)) l+
      uPair (uJ (k 0)) (uJ (k 1)) l:=by
  unfold mResponse
  rw [Fin.prod_univ_two,u_delta_nonzero h0,u_delta_nonzero h1]
  unfold uPair
  ring

theorem u_both_values (k:Fin 2→ℤ)(h0:k 0≠0)(h1:k 1≠0):
    mResponse ![0,0] k=1 ∧
    mResponse ![uJ (k 0),0] k= -1 ∧
    mResponse ![0,uJ (k 1)] k= -1 ∧
    mResponse ![uJ (k 0),uJ (k 1)] k=1 ∧
    (∀ l:Fin 2→ℕ,l≠![0,0]→l≠![uJ (k 0),0]→l≠![0,uJ (k 1)]→
      l≠![uJ (k 0),uJ (k 1)]→mResponse l k=0):=by
  have hj0:uJ (k 0)≠0:=(u_j_pos _).ne'
  have hj1:uJ (k 1)≠0:=(u_j_pos _).ne'
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [u_response_both k h0 h1]
    simp [uPair,uE,hj0.symm,hj1.symm]
  · rw [u_response_both k h0 h1]
    simp [uPair,uE,hj0,hj1.symm]
  · rw [u_response_both k h0 h1]
    simp [uPair,uE,hj0.symm,hj1]
  · rw [u_response_both k h0 h1]
    simp [uPair,uE,hj0,hj1]
  · intro l h00 h10 h01 h11
    rw [u_response_both k h0 h1]
    simp only [u_pair_indicator,if_neg h00,if_neg h10,if_neg h01,if_neg h11,sub_zero,add_zero]

theorem u_both_formula (k:Fin 2→ℤ)(h0:k 0≠0)(h1:k 1≠0)(L:ℕ):
    oA L (vBasis k)=1-(if uJ (k 0)≤L then 1 else 0)-(if uJ (k 1)≤L then 1 else 0)+
      (if uJ (k 0)+uJ (k 1)≤L then 1 else 0):=by
  unfold oA
  simp only [mD_basis,u_response_both k h0 h1,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    u_pair_sum,zero_add,add_zero,Nat.zero_le,if_true]

theorem u_integral_nonzero {k:Fin 2→ℤ}(h:k 0≠0∨k 1≠0):zI (vBasis k)=0:=by
  have hk:k≠0:=by
    intro he
    subst k
    simp at h
  rw [z_mode_integral,if_neg hk]

theorem u_both_exact (k:Fin 2→ℤ)(h0:k 0≠0)(h1:k 1≠0)(L:ℕ)(hL:xV (k 0)+xV (k 1)+2≤L):
    oA L (vBasis k)=zI (vBasis k):=by
  have hsum:uJ (k 0)+uJ (k 1)≤L:=by unfold uJ;omega
  have ha:uJ (k 0)≤L:=by omega
  have hb:uJ (k 1)≤L:=by omega
  rw [u_both_formula k h0 h1 L,u_integral_nonzero (Or.inl h0),if_pos ha,if_pos hb,if_pos hsum]
  ring

theorem u_first_formula (k:Fin 2→ℤ)(h0:k 0≠0)(h1:k 1=0)(L:ℕ):
    oA L (vBasis k)=1-(if uJ (k 0)≤L then 1 else 0):=by
  have H:∀ l:Fin 2→ℕ,mResponse l k=uPair 0 0 l-uPair (uJ (k 0)) 0 l:=by
    intro l
    unfold mResponse
    rw [Fin.prod_univ_two,u_delta_nonzero h0,h1,u_delta_zero]
    unfold uPair
    ring
  unfold oA
  simp only [mD_basis,H,Finset.sum_sub_distrib,u_pair_sum,add_zero,Nat.zero_le,if_true]

theorem u_second_formula (k:Fin 2→ℤ)(h0:k 0=0)(h1:k 1≠0)(L:ℕ):
    oA L (vBasis k)=1-(if uJ (k 1)≤L then 1 else 0):=by
  have H:∀ l:Fin 2→ℕ,mResponse l k=uPair 0 0 l-uPair 0 (uJ (k 1)) l:=by
    intro l
    unfold mResponse
    rw [Fin.prod_univ_two,u_delta_nonzero h1,h0,u_delta_zero]
    unfold uPair
    ring
  unfold oA
  simp only [mD_basis,H,Finset.sum_sub_distrib,u_pair_sum,zero_add,add_zero,Nat.zero_le,if_true]

theorem u_first_exact_iff (k:Fin 2→ℤ)(h0:k 0≠0)(h1:k 1=0)(L:ℕ):
    (oA L (vBasis k)=zI (vBasis k)↔uJ (k 0)≤L) ∧
    (L<uJ (k 0)→ oA L (vBasis k)=1):=by
  rw [u_first_formula k h0 h1 L,u_integral_nonzero (Or.inl h0)]
  by_cases h:uJ (k 0)≤L
  · exact ⟨by simp [h],fun hlt=>(not_lt_of_ge h hlt).elim⟩
  · simp [h]

theorem u_second_exact_iff (k:Fin 2→ℤ)(h0:k 0=0)(h1:k 1≠0)(L:ℕ):
    (oA L (vBasis k)=zI (vBasis k)↔uJ (k 1)≤L) ∧
    (L<uJ (k 1)→ oA L (vBasis k)=1):=by
  rw [u_second_formula k h0 h1 L,u_integral_nonzero (Or.inr h1)]
  by_cases h:uJ (k 1)≤L
  · exact ⟨by simp [h],fun hlt=>(not_lt_of_ge h hlt).elim⟩
  · simp [h]

theorem u_zero_exact (L:ℕ):oA L (vBasis (0:Fin 2→ℤ))=1 ∧ zI (vBasis (0:Fin 2→ℤ))=1:=by
  have H:∀ l:Fin 2→ℕ,mResponse l (0:Fin 2→ℤ)=uPair 0 0 l:=by
    intro l
    unfold mResponse uPair
    rw [Fin.prod_univ_two]
    simp only [Pi.zero_apply,u_delta_zero]
  constructor
  · unfold oA
    simp only [mD_basis,H,u_pair_sum,zero_add,Nat.zero_le,if_true]
  · rw [z_mode_integral,if_pos rfl]

/-- Math Workspace anchor: h-38e7e2e2fa9c47f4
完整原习题5及配答：真实二维 Fourier 模式等于 exp(i(k1x1+k2x2))；双非零频率仅四层响应1,−1,−1,1、其它零，v2(|k1|)+v2(|k2|)+2≤L 时真实稀疏公式精确积分；单非零频率方向的阈值恰为 v2(|ki|)+1，未达时 A_L=1 而实际积分0；双零频总精确。 -/
theorem u_ex5 (k:Fin 2→ℤ):
    (∀ x,vBasis k x=Complex.exp (Complex.I*((k 0:ℂ)*(x 0:ℂ)+(k 1:ℂ)*(x 1:ℂ)))) ∧
    (k 0≠0→k 1≠0→
      mResponse ![0,0] k=1 ∧ mResponse ![uJ (k 0),0] k= -1 ∧
      mResponse ![0,uJ (k 1)] k= -1 ∧ mResponse ![uJ (k 0),uJ (k 1)] k=1 ∧
      (∀ l:Fin 2→ℕ,l≠![0,0]→l≠![uJ (k 0),0]→l≠![0,uJ (k 1)]→
        l≠![uJ (k 0),uJ (k 1)]→mResponse l k=0)) ∧
    (∀ L,k 0≠0→k 1≠0→xV (k 0)+xV (k 1)+2≤L→ oA L (vBasis k)=zI (vBasis k)) ∧
    (∀ L,k 0≠0→k 1=0→
      (oA L (vBasis k)=zI (vBasis k)↔uJ (k 0)≤L) ∧ (L<uJ (k 0)→ oA L (vBasis k)=1) ∧ zI (vBasis k)=0) ∧
    (∀ L,k 0=0→k 1≠0→
      (oA L (vBasis k)=zI (vBasis k)↔uJ (k 1)≤L) ∧ (L<uJ (k 1)→ oA L (vBasis k)=1) ∧ zI (vBasis k)=0) ∧
    (∀ L,k 0=0→k 1=0→ oA L (vBasis k)=1 ∧ zI (vBasis k)=1):=by
  refine ⟨u_basis_exp k,u_both_values k,fun L h0 h1 hL=>u_both_exact k h0 h1 L hL,?_,?_,?_⟩
  · intro L h0 h1
    exact ⟨(u_first_exact_iff k h0 h1 L).1,(u_first_exact_iff k h0 h1 L).2,u_integral_nonzero (Or.inl h0)⟩
  · intro L h0 h1
    exact ⟨(u_second_exact_iff k h0 h1 L).1,(u_second_exact_iff k h0 h1 L).2,u_integral_nonzero (Or.inr h1)⟩
  · intro L h0 h1
    have he:k=0:=by funext i;fin_cases i <;> simp [h0,h1]
    subst k
    exact u_zero_exact L

end
end MathLibrary.ApproximationTheory.SmolyakModeExact
