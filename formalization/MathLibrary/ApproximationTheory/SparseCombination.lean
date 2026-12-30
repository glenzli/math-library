import MathLibrary.ApproximationTheory.SparseWorstRate
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace MathLibrary.ApproximationTheory.SparseCombination
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakRectangle
open MathLibrary.ApproximationTheory.SmolyakTail
open Set Function
open scoped BigOperators Classical
noncomputable section

def yQ {d:ℕ}(j:Fin d→ℕ)(f:(Fin d→ℝ)→ℂ):ℂ:=
  ∑ x∈mGrid j,(∏ i,mQWeight (j i))*f x
def yPrev (l:ℕ)(x:ℝ):ℂ:=if l=0 then 0 else nQW (l-1) x
def yMinus {d:ℕ}(ell:Fin d→ℕ)(S:Finset (Fin d)):Fin d→ℕ:=fun i=>if i∈S then ell i-1 else ell i
def yPlus {d:ℕ}(j:Fin d→ℕ)(S:Finset (Fin d)):Fin d→ℕ:=fun i=>j i+if i∈S then 1 else 0
def yAllowed {d:ℕ}(ell:Fin d→ℕ):Finset (Finset (Fin d)):=
  (Finset.univ.filter (fun i=>0<ell i)).powerset
def yTake (d m:ℕ):Finset (Finset (Fin d)):=
  (Finset.univ:Finset (Fin d)).powerset.filter (fun S=>S.card≤m)
def yCoeff (d m:ℕ):ℂ:=∑ S∈yTake d m,(-1:ℂ)^S.card
def yShell (d L:ℕ):Finset (Fin d→ℕ):=(oSparse d L).filter (fun j=>L-mLevel j<d)

theorem y_allowed_mem {d:ℕ}(ell:Fin d→ℕ)(S:Finset (Fin d)):
    S∈yAllowed ell↔∀ i∈S,0<ell i:=by
  simp only [yAllowed,Finset.mem_powerset,Finset.subset_iff,Finset.mem_filter,Finset.mem_univ,true_and]

theorem y_take_mem {d m:ℕ}(S:Finset (Fin d)):S∈yTake d m↔S.card≤m:=by
  simp [yTake]

theorem y_prev_diff (l:ℕ)(x:ℝ):nDW l x=nQW l x-yPrev l x:=by
  cases l with
  | zero=>simp [nDW,yPrev]
  | succ l=>simp only [nDW,yPrev,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]

theorem y_minus_le {d:ℕ}(ell:Fin d→ℕ)(S:Finset (Fin d))(i:Fin d):yMinus ell S i≤ell i:=by
  unfold yMinus;split_ifs
  · exact Nat.sub_le _ _
  · rfl

theorem y_minus_plus {d:ℕ}(ell:Fin d→ℕ)(S:Finset (Fin d))(h:S∈yAllowed ell):
    yPlus (yMinus ell S) S=ell:=by
  funext i
  by_cases hi:i∈S
  · have hp:=((y_allowed_mem ell S).mp h) i hi
    simp only [yPlus,yMinus,if_pos hi]
    omega
  · simp [yPlus,yMinus,hi]

theorem y_plus_minus {d:ℕ}(j:Fin d→ℕ)(S:Finset (Fin d)):
    yMinus (yPlus j S) S=j:=by
  funext i
  by_cases hi:i∈S <;> simp [yMinus,yPlus,hi]

theorem y_plus_allowed {d:ℕ}(j:Fin d→ℕ)(S:Finset (Fin d)):S∈yAllowed (yPlus j S):=by
  apply (y_allowed_mem _ S).mpr
  intro i hi
  simp [yPlus,hi]

theorem y_level_plus {d:ℕ}(j:Fin d→ℕ)(S:Finset (Fin d)):
    mLevel (yPlus j S)=mLevel j+S.card:=by
  unfold mLevel yPlus
  rw [Finset.sum_add_distrib,←Finset.sum_filter]
  simp

theorem y_level_minus {d:ℕ}(ell:Fin d→ℕ)(S:Finset (Fin d))(h:S∈yAllowed ell):
    mLevel ell=mLevel (yMinus ell S)+S.card:=by
  rw [←y_level_plus,y_minus_plus ell S h]

theorem y_Q_on_rectangle {d R:ℕ}(j:Fin d→ℕ)(h:∀ i,j i≤R)(f:(Fin d→ℝ)→ℂ):
    yQ j f=∑ x∈mGrid (fun _=>R),(∏ i,nQW (j i) (x i))*f x:=by
  unfold yQ
  have hs:mGrid j⊆mGrid (fun _=>R):=Fintype.piFinset_subset _ _ (fun i=>n_grid_mono (h i))
  calc
    _=(∑ x∈mGrid j,(∏ i,nQW (j i) (x i))*f x):=by
      apply Finset.sum_congr rfl
      intro x hx
      congr 1
      exact Finset.prod_congr rfl (fun i _=>by rw [nQW,if_pos (Fintype.mem_piFinset.mp hx i)])
    _=_:=Finset.sum_subset hs (by
      intro x _ hx
      have hh:¬∀ i,x i∈xGrid (j i):=fun h=>hx (Fintype.mem_piFinset.mpr h)
      push Not at hh
      obtain ⟨i,hi⟩:=hh
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [nQW,if_neg hi]),zero_mul])

theorem y_prod_valid {d:ℕ}(ell:Fin d→ℕ)(S:Finset (Fin d))(h:S∈yAllowed ell)(x:Fin d→ℝ):
    ((∏ i∈Finset.univ\S,nQW (ell i) (x i))*(∏ i∈S,yPrev (ell i) (x i)))=
      ∏ i,nQW (yMinus ell S i) (x i):=by
  have h1:(∏ i∈Finset.univ\S,nQW (ell i) (x i))=
      ∏ i∈Finset.univ\S,nQW (yMinus ell S i) (x i):=by
    apply Finset.prod_congr rfl
    intro i hi
    rw [yMinus,if_neg (Finset.mem_sdiff.mp hi).2]
  have h2:(∏ i∈S,yPrev (ell i) (x i))=∏ i∈S,nQW (yMinus ell S i) (x i):=by
    apply Finset.prod_congr rfl
    intro i hi
    rw [yPrev,if_neg (((y_allowed_mem ell S).mp h) i hi).ne',yMinus,if_pos hi]
  rw [h1,h2,←Finset.prod_union Finset.sdiff_disjoint,Finset.sdiff_union_of_subset (Finset.subset_univ S)]

theorem y_prod_invalid {d:ℕ}(ell:Fin d→ℕ)(S:Finset (Fin d))(h:S∉yAllowed ell)(x:Fin d→ℝ):
    (∏ i∈S,yPrev (ell i) (x i))=0:=by
  have hh:¬∀ i∈S,0<ell i:=fun hp=>h ((y_allowed_mem ell S).mpr hp)
  push Not at hh
  obtain ⟨i,hi,hz⟩:=hh
  have hzero:ell i=0:=by omega
  exact Finset.prod_eq_zero hi (by rw [hzero,yPrev,if_pos rfl])

theorem y_weight_expansion {d:ℕ}(ell:Fin d→ℕ)(x:Fin d→ℝ):
    (∏ i,nDW (ell i) (x i))=
      ∑ S∈yAllowed ell,(-1:ℂ)^S.card*(∏ i,nQW (yMinus ell S i) (x i)):=by
  simp only [y_prev_diff,Finset.prod_sub]
  have hs:yAllowed ell⊆(Finset.univ:Finset (Fin d)).powerset:=
    Finset.powerset_mono.mpr (Finset.filter_subset _ _)
  calc
    _=(∑ S∈yAllowed ell,(-1:ℂ)^S.card*(∏ i∈Finset.univ\S,nQW (ell i) (x i))*
        ∏ i∈S,yPrev (ell i) (x i)):=
      (Finset.sum_subset hs (fun S _ h=>by rw [y_prod_invalid ell S h x,mul_zero])).symm
    _=_:=Finset.sum_congr rfl (fun S h=>by rw [mul_assoc,y_prod_valid ell S h x])

theorem y_D_expansion {d R:ℕ}(ell:Fin d→ℕ)(h:∀ i,ell i≤R)(f:(Fin d→ℝ)→ℂ):
    mD ell f=∑ S∈yAllowed ell,(-1:ℂ)^S.card*yQ (yMinus ell S) f:=by
  rw [nD_expand ell h]
  simp_rw [y_weight_expansion,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  simp_rw [mul_assoc]
  rw [←Finset.mul_sum,y_Q_on_rectangle (yMinus ell S) (fun i=>(y_minus_le ell S i).trans (h i))]

def yLeft (d L:ℕ):Finset (Σ _ : Fin d→ℕ,Finset (Fin d)):=(oSparse d L).sigma yAllowed
def yRight (d L:ℕ):Finset (Σ _ : Fin d→ℕ,Finset (Fin d)):=
  (oSparse d L).sigma (fun j=>yTake d (L-mLevel j))

theorem y_left_mem {d L:ℕ}(p:Σ _ :Fin d→ℕ,Finset (Fin d)):
    p∈yLeft d L↔mLevel p.1≤L ∧ p.2∈yAllowed p.1:=by simp only [yLeft,Finset.mem_sigma,o_sparse_mem]

theorem y_right_mem {d L:ℕ}(p:Σ _ :Fin d→ℕ,Finset (Fin d)):
    p∈yRight d L↔mLevel p.1+p.2.card≤L:=by
  simp only [yRight,Finset.mem_sigma,o_sparse_mem,y_take_mem]
  omega

def yPairMinus {d:ℕ}(p:Σ _ :Fin d→ℕ,Finset (Fin d)):Σ _ :Fin d→ℕ,Finset (Fin d):=
  ⟨yMinus p.1 p.2,p.2⟩
def yPairPlus {d:ℕ}(p:Σ _ :Fin d→ℕ,Finset (Fin d)):Σ _ :Fin d→ℕ,Finset (Fin d):=
  ⟨yPlus p.1 p.2,p.2⟩

theorem y_pair_forward {d L:ℕ}(p:Σ _ :Fin d→ℕ,Finset (Fin d))(hp:p∈yLeft d L):
    yPairMinus p∈yRight d L:=by
  obtain ⟨hL,hA⟩:=(y_left_mem p).mp hp
  apply (y_right_mem _).mpr
  change mLevel (yMinus p.1 p.2)+p.2.card≤L
  rw [←y_level_minus p.1 p.2 hA]
  exact hL

theorem y_pair_backward {d L:ℕ}(p:Σ _ :Fin d→ℕ,Finset (Fin d))(hp:p∈yRight d L):
    yPairPlus p∈yLeft d L:=by
  have h: mLevel p.1+p.2.card≤L:=(y_right_mem p).mp hp
  apply (y_left_mem _).mpr
  exact ⟨by change mLevel (yPlus p.1 p.2)≤L;rw [y_level_plus];exact h,y_plus_allowed _ _⟩

theorem y_pair_inverse_left {d L:ℕ}(p:Σ _ :Fin d→ℕ,Finset (Fin d))(hp:p∈yLeft d L):
    yPairPlus (yPairMinus p)=p:=by
  obtain ⟨ell,S⟩:=p
  have h:S∈yAllowed ell:=((y_left_mem ⟨ell,S⟩).mp hp).2
  simp only [yPairPlus,yPairMinus,y_minus_plus ell S h]

theorem y_pair_inverse_right {d:ℕ}(p:Σ _ :Fin d→ℕ,Finset (Fin d)):
    yPairMinus (yPairPlus p)=p:=by
  obtain ⟨j,S⟩:=p
  simp only [yPairPlus,yPairMinus,y_plus_minus]

theorem y_pair_reindex {d L:ℕ}(f:(Fin d→ℝ)→ℂ):
    (∑ p∈yLeft d L,(-1:ℂ)^p.2.card*yQ (yMinus p.1 p.2) f)=
      ∑ p∈yRight d L,(-1:ℂ)^p.2.card*yQ p.1 f:=by
  exact Finset.sum_bij' (fun p _=>yPairMinus p) (fun p _=>yPairPlus p)
    y_pair_forward y_pair_backward
    (fun p hp=>y_pair_inverse_left p hp) (fun p _=>y_pair_inverse_right p) (fun p _=>rfl)

theorem y_regroup {d:ℕ}(L:ℕ)(f:(Fin d→ℝ)→ℂ):
    oA L f=∑ j∈oSparse d L,yCoeff d (L-mLevel j)*yQ j f:=by
  calc
    _=(∑ ell∈oSparse d L,∑ S∈yAllowed ell,(-1:ℂ)^S.card*yQ (yMinus ell S) f):=
      Finset.sum_congr rfl (fun ell he=>y_D_expansion (R:=L) ell
        (fun i=>(o_level_coordinate ell i).trans ((o_sparse_mem ell).mp he)) f)
    _=(∑ p∈yLeft d L,(-1:ℂ)^p.2.card*yQ (yMinus p.1 p.2) f):=
      Finset.sum_sigma' _ _ _
    _=(∑ p∈yRight d L,(-1:ℂ)^p.2.card*yQ p.1 f):=y_pair_reindex f
    _=(∑ j∈oSparse d L,∑ S∈yTake d (L-mLevel j),(-1:ℂ)^S.card*yQ j f):=
      Finset.sum_sigma _ _ _
    _=_:=Finset.sum_congr rfl (fun j _=>by rw [←Finset.sum_mul,yCoeff])

theorem y_card_fiber {d m r:ℕ}(hr:r≤m):
    (yTake d m).filter (fun S=>S.card=r)=(Finset.univ:Finset (Fin d)).powersetCard r:=by
  ext S
  simp only [Finset.mem_filter,y_take_mem,Finset.mem_powersetCard,Finset.subset_univ,true_and]
  exact ⟨And.right,fun he=>⟨he.symm ▸ hr,he⟩⟩

theorem y_coeff_group (d m:ℕ):
    yCoeff d m=∑ r∈Finset.range (min d m+1),(-1:ℂ)^r*(d.choose r:ℂ):=by
  have h:∀ S∈yTake d m,S.card∈Finset.range (min d m+1):=by
    intro S hS
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_iff.mpr (le_min (by simpa only [Fintype.card_fin] using Finset.card_le_univ S)
      ((y_take_mem S).mp hS))
  unfold yCoeff
  calc
    _=(∑ r∈Finset.range (min d m+1),∑ S∈(yTake d m).filter (fun S=>S.card=r),(-1:ℂ)^r):=
      (Finset.sum_fiberwise_of_maps_to' h (fun r=>(-1:ℂ)^r)).symm
    _=_:=by
      apply Finset.sum_congr rfl
      intro r hr
      have hm:r≤m:=(Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans (min_le_right d m)
      rw [y_card_fiber hm,Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

theorem y_coeff_closed {d:ℕ}(hd:0<d)(m:ℕ):
    yCoeff d m=if m<d then (-1:ℂ)^m*((d-1).choose m:ℂ) else 0:=by
  rw [y_coeff_group]
  by_cases hm:m<d
  · rw [if_pos hm,min_eq_right hm.le]
    have H:=congrArg (fun x:ℤ=>(x:ℂ)) (Int.alternating_sum_range_choose_eq_choose (n:=d-1) (m:=m))
    rw [show d-1+1=d by omega] at H
    push_cast at H
    exact H
  · rw [if_neg hm,min_eq_left (Nat.le_of_not_gt hm)]
    have H:=congrArg (fun x:ℤ=>(x:ℂ)) (Int.alternating_sum_range_choose_of_ne (n:=d) hd.ne')
    push_cast at H
    exact H

theorem y_shell_mem {d L:ℕ}(j:Fin d→ℕ):j∈yShell d L↔L+1-d≤mLevel j ∧ mLevel j≤L:=by
  simp only [yShell,Finset.mem_filter,o_sparse_mem]
  omega

theorem y_combination {d:ℕ}(hd:0<d)(L:ℕ)(f:(Fin d→ℝ)→ℂ):
    oA L f=∑ j∈yShell d L,(-1:ℂ)^(L-mLevel j)*((d-1).choose (L-mLevel j):ℂ)*yQ j f:=by
  rw [y_regroup]
  have hs:yShell d L⊆oSparse d L:=Finset.filter_subset _ _
  calc
    _=(∑ j∈yShell d L,yCoeff d (L-mLevel j)*yQ j f):=
      (Finset.sum_subset hs (fun j hj hnot=>by
        have h:¬L-mLevel j<d:=fun hlt=>hnot (Finset.mem_filter.mpr ⟨hj,hlt⟩)
        rw [y_coeff_closed hd,if_neg h,zero_mul])).symm
    _=_:=Finset.sum_congr rfl (fun j hj=>by rw [y_coeff_closed hd,if_pos (Finset.mem_filter.mp hj).2])

/-- Math Workspace anchor: h-b24c3bcc3cfaf789
真实任意逐坐标张量梯形 Q_j，零以下层权重为零；实际差值张量逐坐标展开为合法坐标子集符号项；实际有限双层总和按 j=ell−ε、ε子集的双射精确重组；取 |ε|≤L−|j|，真实 yCoeff 的基数分组等于截断交错二项式，正维下 m<d 时为 (−1)^m binom(d−1,m) 否则零；得到原最外至多 d 壳层真实组合式。 -/
theorem y_true_combination {d:ℕ}(hd:0<d):
    (∀ (ell:Fin d→ℕ) (f:(Fin d→ℝ)→ℂ),mD ell f=∑ S∈yAllowed ell,(-1:ℂ)^S.card*yQ (yMinus ell S) f) ∧
    (∀ L (f:(Fin d→ℝ)→ℂ),oA L f=∑ j∈oSparse d L,yCoeff d (L-mLevel j)*yQ j f) ∧
    (∀ m,yCoeff d m=∑ r∈Finset.range (min d m+1),(-1:ℂ)^r*(d.choose r:ℂ)) ∧
    (∀ m,yCoeff d m=if m<d then (-1:ℂ)^m*((d-1).choose m:ℂ) else 0) ∧
    (∀ L (j:Fin d→ℕ),j∈yShell d L↔L+1-d≤mLevel j ∧ mLevel j≤L) ∧
    (∀ L (f:(Fin d→ℝ)→ℂ),oA L f=∑ j∈yShell d L,(-1:ℂ)^(L-mLevel j)*((d-1).choose (L-mLevel j):ℂ)*yQ j f):=
  ⟨fun ell f=>y_D_expansion (R:=mLevel ell) ell (o_level_coordinate ell) f,
    y_regroup,y_coeff_group d,y_coeff_closed hd,fun _ j=>y_shell_mem j,y_combination hd⟩

end
end MathLibrary.ApproximationTheory.SparseCombination
