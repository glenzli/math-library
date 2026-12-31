-- Source: Ch73.3 lines86–91 independent exact weighted union count.
import MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
import MathLibrary.ApproximationTheory.SmolyakGrid

namespace MathLibrary.ApproximationTheory.AnisotropicWeightedGrid
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
open Set Function
open scoped BigOperators Classical
noncomputable section

def aGrid {d:ℕ}(w:Fin d→ℝ)(L:ℕ):Finset (Fin d→ℝ):=(jIndex w L).biUnion mGrid

def aN {d:ℕ}(w:Fin d→ℝ)(L:ℕ):ℕ:=(aGrid w L).card

theorem a_grid_mem {d:ℕ}{w:Fin d→ℝ}(hw:∀ i,1≤w i)(L:ℕ)(x:Fin d→ℝ):
    x∈aGrid w L↔∃ l:Fin d→ℕ,jCost w l≤(L:ℝ) ∧ ∀ i,x i∈xGrid (l i):=by
  simp only [aGrid,Finset.mem_biUnion,j_index_mem hw,mGrid,Fintype.mem_piFinset]

theorem a_grid_difference_partition {d:ℕ}{w:Fin d→ℝ}(hw:∀ i,1≤w i)(L:ℕ):
    aGrid w L=(jIndex w L).biUnion rHGrid:=by
  ext x
  constructor
  · intro hx
    obtain ⟨l,hl,hx⟩:=(a_grid_mem hw L x).mp hx
    choose j hj hjx using (fun i:Fin d=>r_H_cover (l i) (hx i))
    have hl':l∈jIndex w L:=(j_index_mem hw L l).mpr hl
    have hj':j∈jIndex w L:=j_index_downward hw hl' hj
    exact Finset.mem_biUnion.mpr ⟨j,hj',Fintype.mem_piFinset.mpr hjx⟩
  · intro hx
    obtain ⟨l,hl,hx⟩:=Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨l,hl,r_HGrid_subset l hx⟩

theorem a_grid_exact_count {d:ℕ}{w:Fin d→ℝ}(hw:∀ i,1≤w i)(L:ℕ):
    aN w L=∑ l∈jIndex w L,∏ i,rHn (l i):=by
  unfold aN
  rw [a_grid_difference_partition hw,Finset.card_biUnion (fun _ _ _ _ h=>r_HGrid_disjoint h)]
  exact Finset.sum_congr rfl (fun l _=>r_HGrid_card l)

theorem a_grid_nondecreasing {d:ℕ}{w:Fin d→ℝ}(hw:∀ i,1≤w i){L K:ℕ}(h:L≤K):
    aGrid w L⊆aGrid w K:=by
  intro x hx
  obtain ⟨l,hl,hx⟩:=Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨l,j_index_nested hw h hl,hx⟩

theorem a_grid_ones (d L:ℕ):aGrid (fun _:Fin d=>1) L=rGrid d L:=by
  rw [aGrid,j_ones_index,rGrid]

theorem a_card_ones (d L:ℕ):aN (fun _:Fin d=>1) L=rN d L:=by
  rw [aN,a_grid_ones,rN]

-- Useful premise for the next grouped upper bound, not counted as whole source93–109.
theorem a_grid_unmerged_upper {d:ℕ}(w:Fin d→ℝ)(L:ℕ):
    aN w L≤∑ l∈jIndex w L,2^(mLevel l):=by
  calc
    _≤∑ l∈jIndex w L,(mGrid l).card:=Finset.card_biUnion_le
    _=_:=Finset.sum_congr rfl (fun l _=>r_tensor_card l)

-- Complete 86–91. Ex3 is not complete until weighted upper/lower rates and both gaps.
/-- Math Workspace anchor: h-9889d44627442305
实际带权预算索引 jIndex 对应的真实张量 dyadic 网格并及点数；正权重保证向下封闭，每个实际采样点按逐坐标最小差层重标仍在预算；真实差层张量互斥且覆盖完整网格，精确 N_L^w=Σ_{l∈I_L}∏ h_{l_i}，h_0=1,h_l=2^(l−1)；附单调及等权退化、未去重上界。 -/
theorem a_weighted_difference_count {d:ℕ}{s w:Fin d→ℝ}{t:ℝ}(hw:jWeights s t w):
    (∀ L(l:Fin d→ℕ),l∈jIndex w L↔jCost w l≤(L:ℝ)) ∧
    (∀ L(a b:Fin d→ℕ),b∈jIndex w L→(∀ i,a i≤b i)→a∈jIndex w L) ∧
    (∀ L(x:Fin d→ℝ),x∈aGrid w L↔∃ l:Fin d→ℕ,jCost w l≤(L:ℝ) ∧ ∀ i,x i∈xGrid (l i)) ∧
    (∀ L,aGrid w L=(jIndex w L).biUnion rHGrid) ∧
    (∀ a b:Fin d→ℕ,a≠b→Disjoint (rHGrid a) (rHGrid b)) ∧
    (∀ n,(rH n).card=rHn n) ∧ rHn 0=1 ∧
    (∀ n:ℕ,0<n → rHn n=2^(n-1)) ∧
    (∀ L,aN w L=∑ l∈jIndex w L,∏ i,rHn (l i)) ∧
    (∀ L,aN w L≤∑ l∈jIndex w L,2^(mLevel l)):=by
  have h:=j_weight_ge_one hw
  refine ⟨j_index_mem h,fun _ _ _ hb hab=>j_index_downward h hb hab,a_grid_mem h,
    a_grid_difference_partition h,fun _ _ hn=>r_HGrid_disjoint hn,r_H_card,rfl,?_,
    a_grid_exact_count h,a_grid_unmerged_upper w⟩
  intro n hn
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [rHn,Nat.succ_sub_one]

end
end MathLibrary.ApproximationTheory.AnisotropicWeightedGrid
