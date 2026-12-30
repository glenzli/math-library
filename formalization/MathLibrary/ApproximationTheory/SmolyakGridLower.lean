import MathLibrary.ApproximationTheory.SmolyakGrid
import Mathlib.Data.Nat.Choose.Bounds

namespace MathLibrary.ApproximationTheory.SmolyakGridLower
open MathLibrary.ApproximationTheory.PeriodicTrapezoid
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakRectangle
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakGrid
open Set Function Filter
open scoped BigOperators Classical Topology
noncomputable section

def sPositive (d L:ℕ):Finset (Fin d→ℕ):=(rLayerFin d L L).filter (fun l=>∀ i,0<l i)
def sLo (d:ℕ):ℝ:=1/((2:ℝ)^d*(2:ℝ)^(d-1)*((d-1).factorial:ℝ))
def sHi (d:ℕ):ℝ:=2*(d:ℝ)^(d-1)/((d-1).factorial:ℝ)

theorem s_positive_mem {d L:ℕ}(l:Fin d→ℕ):
    l∈sPositive d L↔mLevel l=L ∧ ∀ i,0<l i:=by
  simp only [sPositive,Finset.mem_filter,r_layer_fin_mem (le_rfl : L≤L)]

theorem s_positive_subset (d L:ℕ):sPositive d L⊆oSparse d L:=by
  intro l hl
  exact (o_sparse_mem l).mpr ((s_positive_mem l).mp hl).1.le

theorem s_level_plus {d:ℕ}(l:Fin d→ℕ):mLevel (fun i=>l i+1)=mLevel l+d:=by
  simp only [mLevel,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rfl

theorem s_level_pred {d:ℕ}(l:Fin d→ℕ)(h:∀ i,0<l i):
    mLevel (fun i=>l i-1)=mLevel l-d:=by
  have he:l=(fun i=>(l i-1)+1):=funext (fun i=>by have :=h i;omega)
  have hh:=s_level_plus (fun i=>l i-1)
  have h':mLevel l=mLevel (fun i=>l i-1)+d:=by
    rw [←hh,←he]
  omega

def sPosEquiv {d L:ℕ}(hL:d≤L):oLayer d (L-d)≃↥(sPositive d L) where
  toFun l:=⟨fun i=>(l:Fin d→ℕ) i+1,(s_positive_mem _).mpr ⟨by
    rw [s_level_plus,l.property];omega,fun _=>Nat.zero_lt_succ _⟩⟩
  invFun l:=⟨fun i=>(l:Fin d→ℕ) i-1,by
    have h: mLevel (l:Fin d→ℕ)=L ∧ ∀ i,0<(l:Fin d→ℕ) i:=(s_positive_mem _).mp l.property
    rw [s_level_pred _ h.2,h.1]⟩
  left_inv l:=by
    ext i
    change (l:Fin d→ℕ) i+1-1=(l:Fin d→ℕ) i
    omega
  right_inv l:=by
    ext i
    change ((l:Fin d→ℕ) i-1)+1=(l:Fin d→ℕ) i
    have h:0<(l:Fin d→ℕ) i:=((s_positive_mem _).mp l.property).2 i
    omega

theorem s_positive_card {d L:ℕ}(hd:0<d)(hL:d≤L):
    (sPositive d L).card=(L-1).choose (d-1):=by
  rw [←Fintype.card_coe]
  calc
    _=Fintype.card (oLayer d (L-d)):=Fintype.card_congr (sPosEquiv hL).symm
    _=oCount d (L-d):=o_layer_card hd _
    _=_:=by unfold oCount;rw [show L-d+d-1=L-1 by omega]

theorem s_Hn_positive {l:ℕ}(h:0<l):rHn l=2^(l-1):=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero h.ne'
  simp only [rHn,Nat.succ_sub_one]

theorem s_positive_tensor {d L:ℕ}(l:Fin d→ℕ)(hl:l∈sPositive d L):
    (∏ i,rHn (l i))=2^(L-d):=by
  obtain ⟨he,hp⟩:=(s_positive_mem l).mp hl
  calc
    _=∏ i,(2:ℕ)^(l i-1):=Finset.prod_congr rfl (fun i _=>s_Hn_positive (hp i))
    _=2^(mLevel (fun i=>l i-1)):=Finset.prod_pow_eq_pow_sum _ _ _
    _=_:=by rw [s_level_pred l hp,he]

theorem s_grid_lower {d L:ℕ}(hd:0<d)(hL:d≤L):2^(L-d)*(L-1).choose (d-1)≤rN d L:=by
  rw [r_grid_exact_count]
  calc
    _=∑ l∈sPositive d L,∏ i,rHn (l i):=by
      trans (sPositive d L).card*2^(L-d)
      · rw [s_positive_card hd hL,Nat.mul_comm]
      · exact (Finset.sum_const_nat (fun l hl=>s_positive_tensor l hl)).symm
    _≤_:=Finset.sum_le_sum_of_subset (s_positive_subset d L)

theorem s_lower_const_pos (d:ℕ):0<sLo d:=by unfold sLo;positivity
theorem s_upper_const_pos {d:ℕ}(hd:0<d):0<sHi d:=by
  unfold sHi
  have h:(0:ℝ)<d:=Nat.cast_pos.mpr hd
  positivity

theorem s_lower_choose {d L:ℕ}(hd:0<d)(hL:2*d≤L):
    (((L:ℝ)+1)/2)^(d-1)/((d-1).factorial:ℝ)≤((L-1).choose (d-1):ℝ):=by
  have hi:((L:ℝ)+1)/2≤((L-1+1-(d-1):ℕ):ℝ):=by
    have H: L+1≤2*(L-1+1-(d-1)):=by omega
    have h:((L:ℝ)+1)≤2*((L-1+1-(d-1):ℕ):ℝ):=by exact_mod_cast H
    linarith
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi _) (by positivity)).trans
    (Nat.pow_le_choose (d-1) (L-1))

theorem s_upper_choose {d L:ℕ}(hd:0<d):
    ((L+d-1).choose (d-1):ℝ)≤(d:ℝ)^(d-1)*((L:ℝ)+1)^(d-1)/((d-1).factorial:ℝ):=by
  have hh:((L+d-1:ℕ):ℝ)≤(d:ℝ)*((L:ℝ)+1):=by
    have h₁:1≤d:=hd
    have h₂:L≤d*L:=by simpa only [one_mul] using Nat.mul_le_mul_right L h₁
    have h₃:L+d-1≤d*(L+1):=by rw [Nat.mul_add,Nat.mul_one];omega
    exact_mod_cast h₃
  calc
    _≤((L+d-1:ℕ):ℝ)^(d-1)/((d-1).factorial:ℝ):=Nat.choose_le_pow_div _ _
    _≤((d:ℝ)*((L:ℝ)+1))^(d-1)/((d-1).factorial:ℝ):=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh _) (by positivity)
    _=_:=by rw [mul_pow]

theorem s_grid_asymp_lower {d L:ℕ}(hd:0<d)(hL:2*d≤L):
    sLo d*(2:ℝ)^L*((L:ℝ)+1)^(d-1)≤(rN d L:ℝ):=by
  have hLd:d≤L:=by omega
  have hpow:(2:ℝ)^L=(2:ℝ)^(L-d)*(2:ℝ)^d:=by
    rw [←pow_add,Nat.sub_add_cancel hLd]
  calc
    _=(2:ℝ)^(L-d)*((((L:ℝ)+1)/2)^(d-1)/((d-1).factorial:ℝ)):=by
      unfold sLo
      rw [hpow,div_pow]
      have h₂:(2:ℝ)^d≠0:=by positivity
      have h₃:(2:ℝ)^(d-1)≠0:=by positivity
      have h₄:((d-1).factorial:ℝ)≠0:=by positivity
      field_simp [h₂,h₃,h₄]
    _≤(2:ℝ)^(L-d)*((L-1).choose (d-1):ℝ):=
      mul_le_mul_of_nonneg_left (s_lower_choose hd hL) (by positivity)
    _≤_:=by exact_mod_cast s_grid_lower hd hLd

theorem s_grid_asymp_upper {d L:ℕ}(hd:0<d):
    (rN d L:ℝ)≤sHi d*(2:ℝ)^L*((L:ℝ)+1)^(d-1):=by
  have h:(rN d L:ℝ)≤(2:ℝ)^(L+1)*((L+d-1).choose (d-1):ℝ):=by
    have H: rN d L≤2^(L+1)*oCount d L:=(r_upper_sum hd).trans (r_sum_upper_strict hd).le
    change rN d L≤2^(L+1)*(L+d-1).choose (d-1) at H
    exact_mod_cast H
  calc
    _≤(2:ℝ)^(L+1)*((L+d-1).choose (d-1):ℝ):=h
    _≤(2:ℝ)^(L+1)*((d:ℝ)^(d-1)*((L:ℝ)+1)^(d-1)/((d-1).factorial:ℝ)):=
      mul_le_mul_of_nonneg_left (s_upper_choose hd) (by positivity)
    _=_:=by unfold sHi;rw [pow_succ];ring

theorem s_grid_asymptotic {d:ℕ}(hd:0<d):
    ∃ a b:ℝ,0<a ∧ 0<b ∧ ∀ L≥2*d,
      a*(2:ℝ)^L*((L:ℝ)+1)^(d-1)≤(rN d L:ℝ) ∧
      (rN d L:ℝ)≤b*(2:ℝ)^L*((L:ℝ)+1)^(d-1):=
  ⟨sLo d,sHi d,s_lower_const_pos d,s_upper_const_pos hd,
    fun _ hL=>⟨s_grid_asymp_lower hd hL,s_grid_asymp_upper hd⟩⟩

def sWeight {d:ℕ}(L:ℕ)(x:Fin d→ℝ):ℂ:=∑ l∈oSparse d L,∏ i,nDW (l i) (x i)

theorem s_weight_expand {d L:ℕ}(l:Fin d→ℕ)(hl:l∈oSparse d L)(f:(Fin d→ℝ)→ℂ):
    mD l f=∑ x∈rGrid d L,(∏ i,nDW (l i) (x i))*f x:=by
  have hSub:mGrid l⊆rGrid d L:=fun x hx=>Finset.mem_biUnion.mpr ⟨l,hl,hx⟩
  unfold mD
  calc
    _=(∑ x∈mGrid l,(∏ i,nDW (l i) (x i))*f x):=by
      apply Finset.sum_congr rfl
      intro x hx
      congr 1
      exact Finset.prod_congr rfl (fun i _=>(n_weight_inside (Fintype.mem_piFinset.mp hx i)).symm)
    _=_:=Finset.sum_subset hSub (by
      intro x _ hx
      have H:¬∀ i,x i∈xGrid (l i):=fun h=>hx (Fintype.mem_piFinset.mpr h)
      push Not at H
      obtain ⟨i,hi⟩:=H
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (n_weight_outside hi),zero_mul])

theorem s_merged_weights {d:ℕ}(L:ℕ)(f:(Fin d→ℝ)→ℂ):
    oA L f=∑ x∈rGrid d L,sWeight L x*f x:=by
  unfold oA
  calc
    _=(∑ l∈oSparse d L,∑ x∈rGrid d L,(∏ i,nDW (l i) (x i))*f x):=
      Finset.sum_congr rfl (fun l hl=>s_weight_expand l hl f)
    _=(∑ x∈rGrid d L,∑ l∈oSparse d L,(∏ i,nDW (l i) (x i))*f x):=Finset.sum_comm
    _=_:=Finset.sum_congr rfl (fun x _=>by rw [←Finset.sum_mul,sWeight])

theorem s_zero_grid (l:ℕ):(0:ℝ)∈xGrid l:=by
  unfold xGrid
  refine Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by positivity),?_⟩
  unfold qGrid
  simp

theorem s_sparse_one:(oSparse 2 1)=({![0,0],![1,0],![0,1]}:Finset (Fin 2→ℕ)):=by
  ext l
  simp only [o_sparse_mem,mLevel,Fin.sum_univ_two,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    have ha:l 0=0∨l 0=1:=by omega
    have hb:l 1=0∨l 1=1:=by omega
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · left;funext i;fin_cases i <;> simp [ha,hb]
    · right;right;funext i;fin_cases i <;> simp [ha,hb]
    · right;left;funext i;fin_cases i <;> simp [ha,hb]
    · omega
  · rintro (rfl|rfl|rfl) <;> norm_num

theorem s_zero_merged_weight:(0:Fin 2→ℝ)∈rGrid 2 1 ∧ sWeight 1 (0:Fin 2→ℝ)=0:=by
  constructor
  · apply (r_grid_mem _).mpr
    refine ⟨0,?_,fun i=>?_⟩
    · simp [mLevel]
    · exact s_zero_grid 0
  · have h01:(![0,0]:Fin 2→ℕ)≠![1,0]:=by intro h;have H:=congrFun h 0;norm_num at H
    have h02:(![0,0]:Fin 2→ℕ)≠![0,1]:=by intro h;have H:=congrFun h 1;norm_num at H
    have h12:(![1,0]:Fin 2→ℕ)≠![0,1]:=by intro h;have H:=congrFun h 0;norm_num at H
    rw [sWeight,s_sparse_one,Finset.sum_insert (by simp [h01,h02]),Finset.sum_insert (by simp [h12]),Finset.sum_singleton]
    norm_num [Fin.prod_univ_two,nDW,nQW,mQWeight,s_zero_grid]

/-- Math Workspace anchor: h-a9ace9163201bdbf
真实稀疏点数的全正层子类型与减一后的非负整数层精确等价，L≥d 时得 N_L≥2^(L−d) binom(L−1,d−1)；固定正维 d，L≥2d 有显式正双边常数 ×2^L(L+1)^(d−1)，证明原比较阶；合并权重的真实有限和及 d=2,L=1 采样零坐标点权重确为零。 -/
theorem s_lower_and_order {d:ℕ}(hd:0<d):
    (∀ L≥d,2^(L-d)*(L-1).choose (d-1)≤rN d L) ∧
    (∃ a b:ℝ,0<a ∧ 0<b ∧ ∀ L≥2*d,
      a*(2:ℝ)^L*((L:ℝ)+1)^(d-1)≤(rN d L:ℝ) ∧
      (rN d L:ℝ)≤b*(2:ℝ)^L*((L:ℝ)+1)^(d-1)) ∧
    (∀ (d L:ℕ) (f:(Fin d→ℝ)→ℂ),oA L f=∑ x∈rGrid d L,sWeight L x*f x) ∧
    ((0:Fin 2→ℝ)∈rGrid 2 1 ∧ sWeight 1 (0:Fin 2→ℝ)=0):=
  ⟨fun _ hL=>s_grid_lower hd hL,s_grid_asymptotic hd,fun _ L f=>s_merged_weights L f,s_zero_merged_weight⟩

def sTwoLevel (n:ℕ):ℕ:=∑ a∈Finset.range (n+1),rHn a*rHn (n-a)

theorem s_two_level_group {L n:ℕ}(hn:n≤L):
    (∑ l∈rLayerFin 2 L n,∏ i,rHn (l i))=sTwoLevel n:=by
  unfold sTwoLevel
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

theorem s_two_count (L:ℕ):rN 2 L=∑ n∈Finset.range (L+1),sTwoLevel n:=by
  have hm:∀ l∈oSparse 2 L,mLevel l∈Finset.range (L+1):=fun l hl=>
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ((o_sparse_mem l).mp hl))
  rw [r_grid_exact_count,←Finset.sum_fiberwise_of_maps_to hm]
  exact Finset.sum_congr rfl (fun n hn=>s_two_level_group (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))

theorem s_two_new_counts:sTwoLevel 0=1 ∧ sTwoLevel 1=2 ∧ sTwoLevel 2=5 ∧ sTwoLevel 3=12:=by
  norm_num [sTwoLevel,Finset.sum_range_succ,rHn]

theorem s_two_counts:rN 2 0=1 ∧ rN 2 1=3 ∧ rN 2 2=8 ∧ rN 2 3=20:=by
  simp only [s_two_count]
  norm_num [Finset.sum_range_succ,sTwoLevel,rHn]

/-- Math Workspace anchor: h-7aafecbb44d979f2
完整配答：真实差层唯一覆盖、不交张量和 h_l，N_L 的精确式、严格上界、正层精确计数与下界，以及二维逐层新增1,2,5,12和累积 N0=1,N1=3,N2=8,N3=20。 -/
theorem s_ex4 {d:ℕ}(hd:0<d):
    (∀ l x,x∈xGrid l→∃ j≤l,x∈rH j) ∧
    (∀ a b,a≠b→Disjoint (rH a) (rH b)) ∧
    rHn 0=1 ∧ (∀ l,rHn (l+1)=2^l) ∧ (∀ l,(rH l).card=rHn l) ∧
    (∀ L,rGrid d L=(oSparse d L).biUnion rHGrid) ∧
    (∀ (a b:Fin d→ℕ),a≠b→Disjoint (rHGrid a) (rHGrid b)) ∧
    (∀ L,rN d L=∑ l∈oSparse d L,∏ i,rHn (l i)) ∧
    (∀ L,rN d L≤∑ n∈Finset.range (L+1),2^n*(n+d-1).choose (d-1)) ∧
    (∀ L,(∑ n∈Finset.range (L+1),2^n*(n+d-1).choose (d-1))<2^(L+1)*(L+d-1).choose (d-1)) ∧
    (∀ L≥d,(sPositive d L).card=(L-1).choose (d-1) ∧ 2^(L-d)*(L-1).choose (d-1)≤rN d L) ∧
    (sTwoLevel 0=1 ∧ sTwoLevel 1=2 ∧ sTwoLevel 2=5 ∧ sTwoLevel 3=12) ∧
    (rN 2 0=1 ∧ rN 2 1=3 ∧ rN 2 2=8 ∧ rN 2 3=20):=
  ⟨fun l _ hx=>r_H_cover l hx,fun _ _ h=>r_H_disjoint h,rfl,fun _=>rfl,r_H_card,r_grid_disjoint_union d,
    fun _ _ h=>r_HGrid_disjoint h,r_grid_exact_count d,fun L=>r_upper_sum (L:=L) hd,
    fun L=>r_sum_upper_strict (L:=L) hd,fun _ hL=>⟨s_positive_card hd hL,s_grid_lower hd hL⟩,
    s_two_new_counts,s_two_counts⟩

end
end MathLibrary.ApproximationTheory.SmolyakGridLower
