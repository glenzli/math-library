import MathLibrary.ApproximationTheory.WeightedSparseCombination

namespace MathLibrary.ApproximationTheory.WeightedSparseTwoDimension
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakRectangle
open MathLibrary.ApproximationTheory.SparseCombination
open MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
open MathLibrary.ApproximationTheory.WeightedSparseCombination
open Set Function
open scoped BigOperators Classical
noncomputable section

def tW (a:ℝ):Fin 2→ℝ:=![1,a]
def tPair (i j:ℕ):Fin 2→ℕ:=![i,j]
def tJ (a L:ℝ):ℕ:=⌊L/a⌋₊
def tI (a L:ℝ)(j:ℕ):ℕ:=⌊L-a*(j:ℝ)⌋₊
def tFibres (a L:ℝ):Finset (Σ _:ℕ,ℕ):=
  (Finset.range (tJ a L+1)).sigma (fun j=>Finset.range (tI a L j+1))

def tMixed (i:ℕ) : ℕ→((Fin 2→ℝ)→ℂ)→ℂ
  | 0,f=>yQ (tPair i 0) f
  | j+1,f=>yQ (tPair i (j+1)) f-yQ (tPair i j) f

theorem t_positive {a:ℝ}(ha:1<a):∀ i,0<tW a i:=by
  intro i
  fin_cases i
  · simp [tW]
  · simpa [tW] using (show 0<a by linarith)

theorem t_pair_eta (l:Fin 2→ℕ):tPair (l 0) (l 1)=l:=by
  funext i
  fin_cases i <;> simp [tPair]

theorem t_cost (a:ℝ)(l:Fin 2→ℕ):
    jCost (tW a) l=(l 0:ℝ)+a*(l 1:ℝ):=by
  simp [jCost,Fin.sum_univ_two,tW]

theorem t_j_le {a L:ℝ}(ha:1<a)(hL:0≤L)(j:ℕ):
    j≤tJ a L↔a*(j:ℝ)≤L:=by
  have hp:0<a:=by linarith
  rw [tJ,Nat.le_floor_iff (div_nonneg hL hp.le),le_div_iff₀ hp,mul_comm]

theorem t_i_le {a L:ℝ}(ha:1<a)(hL:0≤L)(j:ℕ)(hj:j≤tJ a L)(i:ℕ):
    i≤tI a L j↔(i:ℝ)+a*(j:ℝ)≤L:=by
  have hR:0≤L-a*(j:ℝ):=sub_nonneg.mpr ((t_j_le ha hL j).mp hj)
  rw [tI,Nat.le_floor_iff hR]
  exact le_sub_iff_add_le

theorem t_fibre_mem {a L:ℝ}(ha:1<a)(hL:0≤L)(i j:ℕ):
    (⟨j,i⟩ : Σ _:ℕ,ℕ)∈tFibres a L↔tPair i j∈uIndex (tW a) L:=by
  rw [u_index_mem (t_positive ha) hL,t_cost]
  simp only [tPair,Matrix.cons_val_zero,Matrix.cons_val_one]
  simp only [tFibres,Finset.mem_sigma,Finset.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨hj,hi⟩
    exact (t_i_le ha hL j hj i).mp hi
  · intro h
    have hj:j≤tJ a L:=(t_j_le ha hL j).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) i])
    exact ⟨hj,(t_i_le ha hL j hj i).mpr h⟩

theorem t_sum_fibres {a L:ℝ}(ha:1<a)(hL:0≤L)(f:(Fin 2→ℝ)→ℂ):
    uRule (tW a) L f=
      ∑ j∈Finset.range (tJ a L+1),∑ i∈Finset.range (tI a L j+1),mD (tPair i j) f:=by
  unfold uRule
  calc
    _=∑ p∈tFibres a L,mD (tPair p.2 p.1) f:=by
      refine Finset.sum_bij' (fun l _=>(⟨l 1,l 0⟩:Σ _:ℕ,ℕ)) (fun p _=>tPair p.2 p.1) ?_ ?_ ?_ ?_ ?_
      · intro l hl
        exact (t_fibre_mem ha hL (l 0) (l 1)).mpr (by rwa [t_pair_eta])
      · intro p hp
        exact (t_fibre_mem ha hL p.2 p.1).mp hp
      · intro l _
        exact t_pair_eta l
      · intro p _
        rcases p with ⟨j,i⟩
        simp [tPair]
      · intro l _
        rw [t_pair_eta]
    _=_:=Finset.sum_sigma _ _ _

theorem t_pair_bound (i j R:ℕ)(hi:i≤R)(hj:j≤R):∀ k,tPair i j k≤R:=by
  intro k
  fin_cases k
  · simpa [tPair] using hi
  · simpa [tPair] using hj

theorem t_mixed_rectangle (i j R:ℕ)(hi:i≤R)(hj:j≤R)(f:(Fin 2→ℝ)→ℂ):
    tMixed i j f=∑ x∈mGrid (fun _:Fin 2=>R),nQW i (x 0)*nDW j (x 1)*f x:=by
  cases j with
  | zero=>
    rw [tMixed,y_Q_on_rectangle (tPair i 0) (t_pair_bound i 0 R hi hj)]
    simp [Fin.prod_univ_two,tPair,nDW]
  | succ j=>
    rw [tMixed,y_Q_on_rectangle (tPair i (j+1)) (t_pair_bound i (j+1) R hi hj),
      y_Q_on_rectangle (tPair i j) (t_pair_bound i j R hi (by omega)),←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Fin.prod_univ_two,tPair,Matrix.cons_val_zero,Matrix.cons_val_one,nDW]
    ring

theorem t_first_telescope (I j:ℕ)(f:(Fin 2→ℝ)→ℂ):
    (∑ i∈Finset.range (I+1),mD (tPair i j) f)=tMixed I j f:=by
  let R:=I+j
  have hI:I≤R:=by dsimp [R];omega
  have hj:j≤R:=by dsimp [R];omega
  calc
    _=∑ i∈Finset.range (I+1),∑ x∈mGrid (fun _:Fin 2=>R),nDW i (x 0)*nDW j (x 1)*f x:=by
      apply Finset.sum_congr rfl
      intro i hi
      have h':i≤I:=by simpa using hi
      rw [nD_expand (tPair i j) (t_pair_bound i j R (h'.trans hI) hj)]
      simp [Fin.prod_univ_two,tPair]
    _=∑ x∈mGrid (fun _:Fin 2=>R),∑ i∈Finset.range (I+1),nDW i (x 0)*nDW j (x 1)*f x:=Finset.sum_comm
    _=tMixed I j f:=by
      rw [t_mixed_rectangle I j R hI hj f]
      apply Finset.sum_congr rfl
      intro x _
      rw [←Finset.sum_mul,←Finset.sum_mul,n_weights_telescope]

theorem t_first_formula {a L:ℝ}(ha:1<a)(hL:0≤L)(f:(Fin 2→ℝ)→ℂ):
    uRule (tW a) L f=∑ j∈Finset.range (tJ a L+1),tMixed (tI a L j) j f:=by
  rw [t_sum_fibres ha hL f]
  exact Finset.sum_congr rfl (fun j _=>t_first_telescope (tI a L j) j f)

theorem t_second_formula {a L:ℝ}(ha:1<a)(hL:0≤L)(f:(Fin 2→ℝ)→ℂ):
    uRule (tW a) L f=
      yQ (tPair ⌊L⌋₊ 0) f+
      ∑ j∈Finset.range (tJ a L),
        (yQ (tPair (tI a L (j+1)) (j+1)) f-yQ (tPair (tI a L (j+1)) j) f):=by
  rw [t_first_formula ha hL f,Finset.sum_range_succ']
  simp [tMixed,tI,add_comm]

/-- Math Workspace anchor: h-cbbd57c769e35024
任意实数a>1及L≥0的真实二维权重(1,a)，逐第二方向层j=0至floor(L/a)，第一方向层i的真实索引恰截至floor(L−aj)，第一方向差值实际望远镜；真实张量Q_i⊗Δ_j为公共矩形上的实际归一Q权重乘有符号差值权重，规则同时等于两种原文组合展开。 -/
theorem t_two_dimensional_complete {a L:ℝ}(ha:1<a)(hL:0≤L)(f:(Fin 2→ℝ)→ℂ):
    (∀ j i:ℕ, (⟨j,i⟩:Σ _:ℕ,ℕ)∈tFibres a L↔tPair i j∈uIndex (tW a) L) ∧
    (∀ i j R:ℕ,i≤R→j≤R→tMixed i j f=
      ∑ x∈mGrid (fun _:Fin 2=>R),nQW i (x 0)*nDW j (x 1)*f x) ∧
    uRule (tW a) L f=(∑ j∈Finset.range (tJ a L+1),tMixed (tI a L j) j f) ∧
    uRule (tW a) L f=
      yQ (tPair ⌊L⌋₊ 0) f+
      ∑ j∈Finset.range (tJ a L),
        (yQ (tPair (tI a L (j+1)) (j+1)) f-yQ (tPair (tI a L (j+1)) j) f):=
  ⟨(fun j i=>t_fibre_mem ha hL i j),(fun i j R hi hj=>t_mixed_rectangle i j R hi hj f),t_first_formula ha hL f,t_second_formula ha hL f⟩

end
end MathLibrary.ApproximationTheory.WeightedSparseTwoDimension
