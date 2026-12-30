import MathLibrary.ApproximationTheory.SparseCombination

namespace MathLibrary.ApproximationTheory.SparseCombinationExample
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open MathLibrary.ApproximationTheory.TensorStripSeries
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakRectangle
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SmolyakGridLower
open MathLibrary.ApproximationTheory.SmolyakModeExact
open MathLibrary.ApproximationTheory.SparseCombination
open Set Function
open scoped BigOperators Classical
noncomputable section

theorem e_shell_count (d L:ℕ):((yShell d L).image mLevel).card≤d:=by
  have h:(yShell d L).image mLevel⊆Finset.Icc (L+1-d) L:=by
    intro r hr
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hr
    exact Finset.mem_Icc.mpr ((y_shell_mem j).mp hj)
  exact (Finset.card_le_card h).trans (by rw [Nat.card_Icc];omega)

theorem e_Q_basis {d:ℕ}(j:Fin d→ℕ)(k:Fin d→ℤ):
    yQ j (vBasis k)=∏ i,xQ (j i) (xMode (k i)):=by
  unfold yQ mGrid vBasis
  simp_rw [←Finset.prod_mul_distrib]
  rw [←Finset.prod_univ_sum (fun i=>xGrid (j i)) (fun i x=>mQWeight (j i)*pExp (k i) (x:ℂ))]
  apply Finset.prod_congr rfl
  intro i _
  unfold mQWeight
  rw [x_grid_sum,Finset.mul_sum]
  rfl

theorem e_Q_const {d:ℕ}(j:Fin d→ℕ):yQ j (fun _=>1)=1:=by
  have h:vBasis (0:Fin d→ℤ)=(fun _=>1):=funext z_basis_zero
  rw [←h,e_Q_basis]
  simp only [Pi.zero_apply,x_orth,dvd_zero,if_true,Finset.prod_const_one]

theorem e_D_const {d:ℕ}(l:Fin d→ℕ):mD l (fun _=>1)=if l=0 then 1 else 0:=by
  have h:vBasis (0:Fin d→ℤ)=(fun _=>1):=funext z_basis_zero
  rw [←h,mD_basis]
  unfold mResponse
  by_cases hl:l=0
  · subst l
    simp only [Pi.zero_apply,x_delta_zero,if_true,Finset.prod_const_one]
  · rw [if_neg hl]
    obtain ⟨i,hi⟩:=Function.ne_iff.mp hl
    have h':l i≠0:=hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [Pi.zero_apply,u_delta_zero,uE,if_neg h'])

theorem e_A_const {d:ℕ}(L:ℕ):oA L (fun _ :Fin d→ℝ=>1)=1:=by
  unfold oA
  simp_rw [e_D_const]
  rw [Finset.sum_ite_eq']
  have h:(0:Fin d→ℕ)∈oSparse d L:=by rw [o_sparse_mem];simp [mLevel]
  rw [if_pos h]

theorem e_layer_weight_2 {L n:ℕ}(hn:n≤L)(x:Fin 2→ℝ):
    (∑ l∈rLayerFin 2 L n,∏ i,nDW (l i) (x i))=
      ∑ a∈Finset.range (n+1),nDW a (x 0)*nDW (n-a) (x 1):=by
  refine Finset.sum_bij' (fun l _=>l 0) (fun a _=>![a,n-a]) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    have h: l 0+l 1=n:=by simpa only [mLevel,Fin.sum_univ_two] using (r_layer_fin_mem hn l).mp hl
    exact Finset.mem_range.mpr (by change l 0<n+1;omega)
  · intro a ha
    apply (r_layer_fin_mem hn _).mpr
    simp only [mLevel,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    have :=Finset.mem_range.mp ha
    omega
  · intro l hl
    have h:l 0+l 1=n:=by simpa only [mLevel,Fin.sum_univ_two] using (r_layer_fin_mem hn l).mp hl
    funext i
    fin_cases i
    · rfl
    · change n-l 0=l 1;omega
  · intro a ha;rfl
  · intro l hl
    rw [Fin.prod_univ_two]
    have h:l 0+l 1=n:=by simpa only [mLevel,Fin.sum_univ_two] using (r_layer_fin_mem hn l).mp hl
    rw [show n-l 0=l 1 by omega]

theorem e_weight_two_formula (L:ℕ)(x:Fin 2→ℝ):
    sWeight L x=∑ n∈Finset.range (L+1),∑ a∈Finset.range (n+1),nDW a (x 0)*nDW (n-a) (x 1):=by
  have hm:∀ l∈oSparse 2 L,mLevel l∈Finset.range (L+1):=fun l hl=>
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ((o_sparse_mem l).mp hl))
  rw [sWeight,←Finset.sum_fiberwise_of_maps_to hm]
  exact Finset.sum_congr rfl (fun n hn=>e_layer_weight_2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) x)

theorem e_negative_merged:(0:Fin 2→ℝ)∈rGrid 2 2 ∧ sWeight 2 (0:Fin 2→ℝ)=(-1:ℂ)/4:=by
  constructor
  · apply (r_grid_mem _).mpr
    refine ⟨0,?_,fun _=>?_⟩
    · simp [mLevel]
    · exact s_zero_grid 0
  · rw [e_weight_two_formula]
    norm_num [Finset.sum_range_succ,Pi.zero_apply,nDW,nQW,mQWeight,s_zero_grid]

/-- Math Workspace anchor: h-0e0b4bdd07c11c09
真实组合壳层像集基数≤d；任意实际张量梯形 Q_j 常数1响应1，每个差值张量常数响应只在全零层为1，A_L1=1；正负组合并不确保实际合并权重均非负，二维L=2原点属于真实网格、真实合并权重−1/4。 -/
theorem e_constant_shells (d:ℕ):
    (∀ L,((yShell d L).image mLevel).card≤d) ∧
    (∀ j:Fin d→ℕ,yQ j (fun _=>1)=1) ∧
    (∀ l:Fin d→ℕ,mD l (fun _=>1)=if l=0 then 1 else 0) ∧
    (∀ L,oA L (fun _ :Fin d→ℝ=>1)=1) ∧
    ((0:Fin 2→ℝ)∈rGrid 2 2 ∧ sWeight 2 (0:Fin 2→ℝ)=(-1:ℂ)/4):=
  ⟨e_shell_count d,e_Q_const,e_D_const,e_A_const,e_negative_merged⟩

theorem e_sparse_three_one:oSparse 3 1=({![0,0,0],![1,0,0],![0,1,0],![0,0,1]}:Finset (Fin 3→ℕ)):=by
  ext l
  simp only [o_sparse_mem,mLevel,Fin.sum_univ_three,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    have H:(l 0=0 ∧ l 1=0 ∧ l 2=0)∨(l 0=1 ∧ l 1=0 ∧ l 2=0)∨
      (l 0=0 ∧ l 1=1 ∧ l 2=0)∨(l 0=0 ∧ l 1=0 ∧ l 2=1):=by omega
    rcases H with ⟨h0,h1,h2⟩|⟨h0,h1,h2⟩|⟨h0,h1,h2⟩|⟨h0,h1,h2⟩
    · left;funext i;fin_cases i <;> simp [h0,h1,h2]
    · right;left;funext i;fin_cases i <;> simp [h0,h1,h2]
    · right;right;left;funext i;fin_cases i <;> simp [h0,h1,h2]
    · right;right;right;funext i;fin_cases i <;> simp [h0,h1,h2]
  · rintro (rfl|rfl|rfl|rfl)
    · change 0+0+0≤1;decide
    · change 1+0+0≤1;decide
    · change 0+1+0≤1;decide
    · change 0+0+1≤1;decide

theorem e_shell_three_one:yShell 3 1=oSparse 3 1:=by
  ext j
  simp [y_shell_mem,o_sparse_mem]

theorem e_combination_three_one (f:(Fin 3→ℝ)→ℂ):
    oA 1 f=yQ ![1,0,0] f+yQ ![0,1,0] f+yQ ![0,0,1] f-2*yQ ![0,0,0] f:=by
  have h01:(![0,0,0]:Fin 3→ℕ)≠![1,0,0]:=by intro h;have H:=congrFun h 0;norm_num at H
  have h02:(![0,0,0]:Fin 3→ℕ)≠![0,1,0]:=by intro h;have H:=congrFun h 1;norm_num at H
  have h03:(![0,0,0]:Fin 3→ℕ)≠![0,0,1]:=by intro h;have H:=congrFun h 2;change (0:ℕ)=1 at H;omega
  have h12:(![1,0,0]:Fin 3→ℕ)≠![0,1,0]:=by intro h;have H:=congrFun h 0;norm_num at H
  have h13:(![1,0,0]:Fin 3→ℕ)≠![0,0,1]:=by intro h;have H:=congrFun h 0;norm_num at H
  have h23:(![0,1,0]:Fin 3→ℕ)≠![0,0,1]:=by intro h;have H:=congrFun h 1;norm_num at H
  rw [y_combination (d:=3) (by decide) 1 f,e_shell_three_one,e_sparse_three_one,
    Finset.sum_insert (by simp [h01,h02,h03]),Finset.sum_insert (by simp [h12,h13]),
    Finset.sum_insert (by simp [h23]),Finset.sum_singleton]
  have H0:mLevel (![0,0,0]:Fin 3→ℕ)=0:=by rw [mLevel,Fin.sum_univ_three];rfl
  have H1:mLevel (![1,0,0]:Fin 3→ℕ)=1:=by rw [mLevel,Fin.sum_univ_three];rfl
  have H2:mLevel (![0,1,0]:Fin 3→ℕ)=1:=by rw [mLevel,Fin.sum_univ_three];rfl
  have H3:mLevel (![0,0,1]:Fin 3→ℕ)=1:=by rw [mLevel,Fin.sum_univ_three];rfl
  norm_num [H0,H1,H2,H3]
  ring

theorem e_three_const:
    oA 1 (fun _ :Fin 3→ℝ=>1)=1 ∧
    yQ ![1,0,0] (fun _=>1)+yQ ![0,1,0] (fun _=>1)+yQ ![0,0,1] (fun _=>1)-
      2*yQ ![0,0,0] (fun _=>1)=1:=by
  refine ⟨e_A_const 1,?_⟩
  simp only [e_Q_const]
  norm_num

/-- Math Workspace anchor: h-ea9395a48bcb5393
完整配答：对任意函数真实差值张量展开，合法坐标子集与正负符号、|ell|=|j|+|epsilon|、实际重组和系数截断，m<0 排除、m≥d系数0，m<d交错二项式，准确壳层式；真实三维 L=1 的三个单位层张量减去2倍零层张量，常数响应3−2=1。 -/
theorem e_ex2 {d:ℕ}(hd:0<d):
    (∀ (ell:Fin d→ℕ) (f:(Fin d→ℝ)→ℂ),mD ell f=
      ∑ S∈yAllowed ell,(-1:ℂ)^S.card*yQ (yMinus ell S) f) ∧
    (∀ (j:Fin d→ℕ) (S:Finset (Fin d)),mLevel (yPlus j S)=mLevel j+S.card) ∧
    (∀ L (f:(Fin d→ℝ)→ℂ),oA L f=∑ j∈oSparse d L,yCoeff d (L-mLevel j)*yQ j f) ∧
    (∀ L (j:Fin d→ℕ),L<mLevel j→ j∉oSparse d L) ∧
    (∀ m,yCoeff d m=∑ r∈Finset.range (min d m+1),(-1:ℂ)^r*(d.choose r:ℂ)) ∧
    (∀ m,yCoeff d m=if m<d then (-1:ℂ)^m*((d-1).choose m:ℂ) else 0) ∧
    (∀ L (j:Fin d→ℕ),j∈yShell d L↔L+1-d≤mLevel j ∧ mLevel j≤L) ∧
    (∀ L (f:(Fin d→ℝ)→ℂ),oA L f=∑ j∈yShell d L,(-1:ℂ)^(L-mLevel j)*((d-1).choose (L-mLevel j):ℂ)*yQ j f) ∧
    (∀ f:(Fin 3→ℝ)→ℂ,oA 1 f=yQ ![1,0,0] f+yQ ![0,1,0] f+yQ ![0,0,1] f-2*yQ ![0,0,0] f) ∧
    (oA 1 (fun _ :Fin 3→ℝ=>1)=1 ∧
    yQ ![1,0,0] (fun _=>1)+yQ ![0,1,0] (fun _=>1)+yQ ![0,0,1] (fun _=>1)-
      2*yQ ![0,0,0] (fun _=>1)=1):=
  ⟨fun ell f=>y_D_expansion (R:=mLevel ell) ell (o_level_coordinate ell) f,y_level_plus,y_regroup,
    fun L j h=>fun hmem=>h.not_ge ((o_sparse_mem (L:=L) j).mp hmem),y_coeff_group d,y_coeff_closed hd,
    fun _ j=>y_shell_mem j,y_combination hd,e_combination_three_one,e_three_const⟩

end
end MathLibrary.ApproximationTheory.SparseCombinationExample
