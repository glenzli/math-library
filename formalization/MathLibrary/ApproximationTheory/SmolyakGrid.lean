import MathLibrary.ApproximationTheory.SmolyakRate
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakRectangle
open MathLibrary.ApproximationTheory.SmolyakTail
open Set Function
open scoped BigOperators Classical
noncomputable section

def rGrid (d L:ℕ):Finset (Fin d→ℝ):=(oSparse d L).biUnion mGrid
def rN (d L:ℕ):ℕ:=(rGrid d L).card
def rLayerFin (d L n:ℕ):Finset (Fin d→ℕ):=(oSparse d L).filter (fun l=>mLevel l=n)

theorem r_grid_mem {d L:ℕ}(x:Fin d→ℝ):x∈rGrid d L↔∃ l:Fin d→ℕ,mLevel l≤L ∧ ∀ i,x i∈xGrid (l i):=by
  simp only [rGrid,Finset.mem_biUnion,o_sparse_mem,mGrid,Fintype.mem_piFinset]

theorem r_tensor_card {d:ℕ}(l:Fin d→ℕ):(mGrid l).card=2^(mLevel l):=by
  unfold mGrid
  rw [Fintype.card_piFinset]
  simp only [x_grid_card,mLevel,Finset.prod_pow_eq_pow_sum]

theorem r_layer_fin_mem {d L n:ℕ}(hn:n≤L)(l:Fin d→ℕ):
    l∈rLayerFin d L n↔mLevel l=n:=by
  simp only [rLayerFin,Finset.mem_filter,o_sparse_mem]
  exact ⟨And.right,fun he=>⟨he.symm ▸ hn,he⟩⟩

def rLayerEquiv {d L n:ℕ}(hn:n≤L):↥(rLayerFin d L n) ≃ oLayer d n where
  toFun l:=⟨l,(r_layer_fin_mem hn (l:Fin d→ℕ)).mp l.property⟩
  invFun l:=⟨l,(r_layer_fin_mem hn (l:Fin d→ℕ)).mpr l.property⟩
  left_inv l:=by ext;rfl
  right_inv l:=by ext;rfl

theorem r_layer_fin_card {d L n:ℕ}(hd:0<d)(hn:n≤L):(rLayerFin d L n).card=oCount d n:=by
  rw [←Fintype.card_coe]
  exact (Fintype.card_congr (rLayerEquiv hn)).trans (o_layer_card hd n)

theorem r_sparse_group {d L:ℕ}(hd:0<d):
    (∑ l∈oSparse d L,2^(mLevel l))=∑ n∈Finset.range (L+1),2^n*oCount d n:=by
  have hm:∀ l∈oSparse d L,mLevel l∈Finset.range (L+1):=fun l hl=>
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ((o_sparse_mem l).mp hl))
  calc
    _=(∑ n∈Finset.range (L+1),∑ l∈(oSparse d L).filter (fun l=>mLevel l=n),2^n):=
      (Finset.sum_fiberwise_of_maps_to' hm (fun n=>2^n)).symm
    _=_:=by
      apply Finset.sum_congr rfl
      intro n hn
      change (∑ _∈rLayerFin d L n,2^n)=2^n*oCount d n
      rw [Finset.sum_const,r_layer_fin_card hd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)),nsmul_eq_mul,Nat.mul_comm]
      rfl

theorem r_count_mono (d:ℕ):Monotone (oCount d):=by
  intro a b hab
  unfold oCount
  exact Nat.choose_le_choose _ (by omega)

theorem r_count_pos {d:ℕ}(hd:0<d)(L:ℕ):0<oCount d L:=by
  unfold oCount
  exact Nat.choose_pos (by omega)

theorem r_geom_nat (L:ℕ):(∑ n∈Finset.range (L+1),(2:ℕ)^n)=2^(L+1)-1:=by
  induction L with
  | zero=>norm_num
  | succ L ih=>
    rw [Finset.sum_range_succ,ih,pow_succ (2:ℕ) (L+1)]
    have h:0<(2:ℕ)^(L+1):=by positivity
    omega

theorem r_upper_sum {d L:ℕ}(hd:0<d):rN d L≤∑ n∈Finset.range (L+1),2^n*oCount d n:=by
  calc
    _≤∑ l∈oSparse d L,(mGrid l).card:=Finset.card_biUnion_le
    _=∑ l∈oSparse d L,2^(mLevel l):=Finset.sum_congr rfl (fun l _=>r_tensor_card l)
    _=_:=r_sparse_group hd

theorem r_sum_upper_strict {d L:ℕ}(hd:0<d):
    (∑ n∈Finset.range (L+1),2^n*oCount d n)<2^(L+1)*oCount d L:=by
  calc
    _≤∑ n∈Finset.range (L+1),2^n*oCount d L:=Finset.sum_le_sum (fun n hn=>
      Nat.mul_le_mul_left _ (r_count_mono d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))))
    _=(2^(L+1)-1)*oCount d L:=by rw [←Finset.sum_mul,r_geom_nat]
    _<_:=Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) (by decide)) (r_count_pos hd L)

/-- Math Workspace anchor: h-53c3ad48642fcd1b
实际稀疏统一采样集合为嵌套梯形网格的有限并、点数 N_L；真实张量网格基数 2^|l|，准确纤维层数，未去重计数给二项几何有限和及严格上界 2^(L+1) binom(L+d−1,d−1)。 -/
theorem r_grid_upper {d:ℕ}(hd:0<d):
    (∀ (L:ℕ) (x:Fin d→ℝ),x∈rGrid d L↔∃ l:Fin d→ℕ,mLevel l≤L ∧ ∀ i,x i∈xGrid (l i)) ∧
    (∀ L,rN d L≤∑ n∈Finset.range (L+1),2^n*(n+d-1).choose (d-1)) ∧
    (∀ L,(∑ n∈Finset.range (L+1),2^n*(n+d-1).choose (d-1))<2^(L+1)*(L+d-1).choose (d-1)):=
  ⟨fun _ x=>r_grid_mem x,fun L=>r_upper_sum (L:=L) hd,fun L=>r_sum_upper_strict (L:=L) hd⟩

def rH:ℕ→Finset ℝ
  | 0=>xGrid 0
  | l+1=>xGrid (l+1)\xGrid l
def rHn:ℕ→ℕ
  | 0=>1
  | l+1=>2^l
def rHGrid {d:ℕ}(l:Fin d→ℕ):Finset (Fin d→ℝ):=Fintype.piFinset (fun i=>rH (l i))

theorem r_H_subset (l:ℕ):rH l⊆xGrid l:=by
  cases l with
  | zero=>exact Finset.Subset.refl _
  | succ l=>exact Finset.sdiff_subset

theorem r_H_card (l:ℕ):(rH l).card=rHn l:=by
  cases l with
  | zero=>simp only [rH,rHn,x_grid_card,pow_zero]
  | succ l=>
    rw [rH,rHn,Finset.card_sdiff_of_subset (x_grid_nested l),x_grid_card,x_grid_card,pow_succ]
    omega

theorem r_H_cover (l:ℕ){x:ℝ}(hx:x∈xGrid l):∃ j≤l,x∈rH j:=by
  induction l with
  | zero=>exact ⟨0,le_rfl,hx⟩
  | succ l ih=>
    by_cases h:x∈xGrid l
    · obtain ⟨j,hj,hxj⟩:=ih h
      exact ⟨j,hj.trans (Nat.le_succ _),hxj⟩
    · exact ⟨l+1,le_rfl,Finset.mem_sdiff.mpr ⟨hx,h⟩⟩

theorem r_H_disjoint_lt {a b:ℕ}(hab:a<b):Disjoint (rH a) (rH b):=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt hab).ne'
  apply Finset.disjoint_left.mpr
  intro x ha hb
  have hx:x∈xGrid j:=n_grid_mono (Nat.lt_succ_iff.mp hab) (r_H_subset a ha)
  change x∈xGrid (j+1)\xGrid j at hb
  exact (Finset.mem_sdiff.mp hb).2 hx

theorem r_H_disjoint {a b:ℕ}(h:a≠b):Disjoint (rH a) (rH b):=by
  rcases lt_or_gt_of_ne h with h|h
  · exact r_H_disjoint_lt h
  · exact (r_H_disjoint_lt h).symm

theorem r_H_unique {a b:ℕ}{x:ℝ}(ha:x∈rH a)(hb:x∈rH b):a=b:=by
  by_contra hab
  exact Finset.disjoint_left.mp (r_H_disjoint hab) ha hb

theorem r_HGrid_subset {d:ℕ}(l:Fin d→ℕ):rHGrid l⊆mGrid l:=
  Fintype.piFinset_subset _ _ (fun i=>r_H_subset (l i))

theorem r_HGrid_card {d:ℕ}(l:Fin d→ℕ):(rHGrid l).card=∏ i,rHn (l i):=by
  unfold rHGrid
  rw [Fintype.card_piFinset]
  simp_rw [r_H_card]

theorem r_HGrid_disjoint {d:ℕ}{a b:Fin d→ℕ}(h:a≠b):Disjoint (rHGrid a) (rHGrid b):=by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp h
  apply Finset.disjoint_left.mpr
  intro x ha hb
  exact Finset.disjoint_left.mp (r_H_disjoint hi)
    (Fintype.mem_piFinset.mp ha i) (Fintype.mem_piFinset.mp hb i)

theorem r_grid_disjoint_union (d L:ℕ):rGrid d L=(oSparse d L).biUnion rHGrid:=by
  ext x
  constructor
  · intro hx
    obtain ⟨l,hl,hx⟩:=(r_grid_mem x).mp hx
    choose j hj hjx using (fun i:Fin d=>r_H_cover (l i) (hx i))
    have hsum:mLevel j≤mLevel l:=Finset.sum_le_sum (fun i _=>hj i)
    exact Finset.mem_biUnion.mpr ⟨j,(o_sparse_mem j).mpr (hsum.trans hl),Fintype.mem_piFinset.mpr hjx⟩
  · intro hx
    obtain ⟨l,hl,hx⟩:=Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨l,hl,r_HGrid_subset l hx⟩

theorem r_grid_exact_count (d L:ℕ):rN d L=∑ l∈oSparse d L,∏ i,rHn (l i):=by
  unfold rN
  rw [r_grid_disjoint_union,Finset.card_biUnion (fun _ _ _ _ h=>r_HGrid_disjoint h)]
  exact Finset.sum_congr rfl (fun l _=>r_HGrid_card l)

/-- Math Workspace anchor: h-1cffc7595a949b6a
真正差层 H0=G0、H(l+1)=G(l+1)\G_l，基数 h0=1、h(l+1)=2^l，逐坐标存在唯一最小差层且不超过原层级；真实张量差层两两不交，统一采样集合恰为差层并，N_L 精确等于全部层级乘积基数之和。 -/
theorem r_difference_count:
    (∀ l,rH l⊆xGrid l) ∧ (∀ l,(rH l).card=rHn l) ∧ rHn 0=1 ∧
    (∀ l,rHn (l+1)=2^l) ∧
    (∀ l x,x∈xGrid l→∃ j≤l,x∈rH j) ∧ (∀ a b,a≠b→Disjoint (rH a) (rH b)) ∧
    (∀ d L,rGrid d L=(oSparse d L).biUnion rHGrid) ∧
    (∀ (d:ℕ) (a b:Fin d→ℕ),a≠b→Disjoint (rHGrid a) (rHGrid b)) ∧
    (∀ d L,rN d L=∑ l∈oSparse d L,∏ i,rHn (l i)):=
  ⟨r_H_subset,r_H_card,rfl,fun _=>rfl,fun l _ hx=>r_H_cover l hx,
    fun _ _ h=>r_H_disjoint h,r_grid_disjoint_union,fun _ _ _ h=>r_HGrid_disjoint h,r_grid_exact_count⟩

end
end MathLibrary.ApproximationTheory.SmolyakGrid
