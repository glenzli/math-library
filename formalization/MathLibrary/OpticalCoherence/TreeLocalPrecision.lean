import MathLibrary.OpticalCoherence.TreeMaximumDeterminant

open Matrix SimpleGraph Set
open scoped Matrix ComplexConjugate ComplexOrder BigOperators
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-5dc9e8b58e1c53c8。真实有限抽象树路径矩阵的局部稀疏逆矩阵。 -/
def treeLocalGap {ι:Type*} (r:ι→ι→ℂ) (i j:ι) : ℂ := ((1-Complex.normSq (r i j):ℝ):ℂ)

/-- Math Workspace anchor: h-5dc9e8b58e1c53c8。真实有限抽象树路径矩阵的局部稀疏逆矩阵。 -/
def treeLocalWeight {ι:Type*} (r:ι→ι→ℂ) (i j:ι) : ℂ := (Complex.normSq (r i j):ℂ)/treeLocalGap r i j

/-- Math Workspace anchor: h-5dc9e8b58e1c53c8。真实有限抽象树路径矩阵的局部稀疏逆矩阵。 -/
theorem tree_local_gap_pos {ι:Type*} (r:ι→ι→ℂ) (i j:ι) (h:‖r i j‖<1) :
    0<treeLocalGap r i j := by
  rw [treeLocalGap,Complex.pos_iff,Complex.ofReal_re,Complex.ofReal_im,Complex.normSq_eq_norm_sq]
  exact ⟨by nlinarith [norm_nonneg (r i j)],rfl⟩

/-- Math Workspace anchor: h-5dc9e8b58e1c53c8。真实有限抽象树路径矩阵的局部稀疏逆矩阵。 -/
theorem tree_local_conj_normSq {ι:Type*} (G:SimpleGraph ι) (r:ι→ι→ℂ)
    (hr:∀ i j,G.Adj i j → r j i=conj (r i j)) {i j:ι} (h:G.Adj i j) :
    Complex.normSq (r j i)=Complex.normSq (r i j) := by
  rw [hr i j h]
  simp

/-- Math Workspace anchor: h-5dc9e8b58e1c53c8。真实有限抽象树路径矩阵的局部稀疏逆矩阵。 -/
theorem tree_local_gap_symm {ι:Type*} (G:SimpleGraph ι) (r:ι→ι→ℂ)
    (hr:∀ i j,G.Adj i j → r j i=conj (r i j)) {i j:ι} (h:G.Adj i j) :
    treeLocalGap r j i=treeLocalGap r i j := by
  rw [treeLocalGap,treeLocalGap,tree_local_conj_normSq G r hr h]

/-- Math Workspace anchor: h-5dc9e8b58e1c53c8。真实有限抽象树路径矩阵的局部稀疏逆矩阵。 -/
theorem tree_path_product_concat {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree) (r:ι→ι→ℂ)
    {i j k:ι} (h:G.Adj j k) (hk:k∉(coherenceTreePath G hG i j).support) :
    treePathMatrix G hG r i k=treePathMatrix G hG r i j*r j k := by
  let p:=coherenceTreePath G hG i j
  have hp:p.IsPath:=coherence_tree_path_isPath G hG i j
  have he:coherenceTreePath G hG i k=p.concat h:=
    (hG.existsUnique_path i k).unique (coherence_tree_path_isPath G hG i k) (hp.concat hk h)
  change treeEdgeProduct r (coherenceTreePath G hG i k)=treeEdgeProduct r p*r j k
  rw [he,SimpleGraph.Walk.concat_eq_append,tree_edge_product_append]
  simp [treeEdgeProduct]

/-- Math Workspace anchor: h-5dc9e8b58e1c53c8。真实有限抽象树路径矩阵的局部稀疏逆矩阵。 -/
theorem tree_path_product_predecessor {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree) (r:ι→ι→ℂ)
    {i j:ι} (hne:i≠j) :
    let q:=coherenceTreePath G hG i j
    let p:=q.penultimate
    G.Adj p j ∧ treePathMatrix G hG r i j=treePathMatrix G hG r i p*r p j ∧
    ∀ k,G.Adj j k→k≠p→treePathMatrix G hG r i k=treePathMatrix G hG r i j*r j k := by
  dsimp only
  let q:=coherenceTreePath G hG i j
  let p:=q.penultimate
  have hq:q.IsPath:=coherence_tree_path_isPath G hG i j
  have hqnil:¬q.Nil:=SimpleGraph.Walk.not_nil_of_ne hne
  have hp:G.Adj p j:=q.adj_penultimate hqnil
  have hps:p∈q.support:=q.getVert_mem_support (q.length-1)
  have hpPath:=(coherence_tree_path_isPath G hG i p)
  have hconcat:q=(coherenceTreePath G hG i p).concat hp:=hG.isAcyclic.path_concat hpPath hq hp hps
  refine ⟨hp,?_,?_⟩
  · change treeEdgeProduct r q=treeEdgeProduct r (coherenceTreePath G hG i p)*r p j
    rw [hconcat,SimpleGraph.Walk.concat_eq_append,tree_edge_product_append]
    simp [treeEdgeProduct]
  · intro k hkj hkp
    have hk:k∉q.support:=by
      intro hk
      have he:q=(coherenceTreePath G hG i k).concat hkj.symm:=
        hG.isAcyclic.path_concat (coherence_tree_path_isPath G hG i k) hq hkj.symm hk
      have he':q.penultimate=k:=by rw [he,SimpleGraph.Walk.penultimate_concat]
      exact hkp he'.symm
    exact tree_path_product_concat G hG r hkj hk

/-- Math Workspace anchor: h-5dc9e8b58e1c53c8。真实有限抽象树路径矩阵的局部稀疏逆矩阵。 -/
def treePrecisionDiag {ι:Type*} [Fintype ι] (G:SimpleGraph ι) (r:ι→ι→ℂ) (j:ι) : ℂ :=
  1+∑ k,if G.Adj j k then treeLocalWeight r j k else 0

/-- Math Workspace anchor: h-5dc9e8b58e1c53c8。真实有限抽象树路径矩阵的局部稀疏逆矩阵。 -/
def treePrecisionOff {ι:Type*} (G:SimpleGraph ι) (r:ι→ι→ℂ) : Matrix ι ι ℂ :=
  fun i j=>if G.Adj i j then r i j/treeLocalGap r i j else 0

/-- Math Workspace anchor: h-5dc9e8b58e1c53c8。真实有限抽象树路径矩阵的局部稀疏逆矩阵。 -/
def treePrecisionMatrix {ι:Type*} [Fintype ι] (G:SimpleGraph ι) (r:ι→ι→ℂ) : Matrix ι ι ℂ :=
  Matrix.diagonal (treePrecisionDiag G r)-treePrecisionOff G r

/-- Math Workspace anchor: h-5dc9e8b58e1c53c8。真实有限抽象树路径矩阵的局部稀疏逆矩阵。 -/
def treePrecisionCorrection {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree) (r:ι→ι→ℂ)
    (i j k:ι) : ℂ :=
  if G.Adj j k then
    treePathMatrix G hG r i j*treeLocalWeight r j k -
    treePathMatrix G hG r i k*(r k j/treeLocalGap r j k)
  else 0

/-- Math Workspace anchor: h-5dc9e8b58e1c53c8。真实有限抽象树路径矩阵的局部稀疏逆矩阵。 -/
theorem tree_precision_mul_entry {ι:Type*} [Fintype ι] (G:SimpleGraph ι) (hG:G.IsTree)
    (r:ι→ι→ℂ) (hr:∀ i j,G.Adj i j → r j i=conj (r i j)) (i j:ι) :
    (treePathMatrix G hG r*treePrecisionMatrix G r) i j=
      treePathMatrix G hG r i j+∑ k,treePrecisionCorrection G hG r i j k := by
  unfold treePrecisionMatrix
  rw [Matrix.mul_sub,Matrix.sub_apply,Matrix.mul_diagonal,treePrecisionDiag,mul_add,mul_one,Finset.mul_sum,Matrix.mul_apply]
  have he:(∑ k,treePrecisionCorrection G hG r i j k)=
      (∑ k,treePathMatrix G hG r i j*(if G.Adj j k then treeLocalWeight r j k else 0))-
      ∑ k,treePathMatrix G hG r i k*treePrecisionOff G r k j:=by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk:G.Adj j k
    · simp [treePrecisionCorrection,treePrecisionOff,hk,hk.symm,tree_local_gap_symm G r hr hk]
    · have hk':¬G.Adj k j:=fun h=>hk h.symm
      simp [treePrecisionCorrection,treePrecisionOff,hk,hk']
  rw [he]
  ring

/-- Math Workspace anchor: h-5dc9e8b58e1c53c8。真实有限抽象树路径矩阵的局部稀疏逆矩阵。 -/
theorem tree_precision_correction_formula {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree)
    (r:ι→ι→ℂ) (hr:∀ i j,G.Adj i j → r j i=conj (r i j))
    (i j k:ι) (hk:G.Adj j k) :
    treePrecisionCorrection G hG r i j k=
      (treePathMatrix G hG r i j*(r j k*r k j)-treePathMatrix G hG r i k*r k j)/treeLocalGap r j k := by
  rw [treePrecisionCorrection,if_pos hk,treeLocalWeight,hr j k hk,Complex.mul_conj]
  -- The denominator is identical on the two actual orientations.
  ring

/-- Math Workspace anchor: h-5dc9e8b58e1c53c8。真实有限抽象树路径矩阵的局部稀疏逆矩阵。 -/
theorem tree_precision_correction_diag {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree) (r:ι→ι→ℂ)
    (hr:∀ i j,G.Adj i j → r j i=conj (r i j)) (j k:ι) :
    treePrecisionCorrection G hG r j j k=0 := by
  by_cases h:G.Adj j k
  · rw [tree_precision_correction_formula G hG r hr j j k h,tree_path_diagonal G hG r,
      tree_path_edge G hG r h,one_mul,sub_self,zero_div]
  · simp [treePrecisionCorrection,h]

/-- Math Workspace anchor: h-5dc9e8b58e1c53c8。真实有限抽象树路径矩阵的局部稀疏逆矩阵。 -/
theorem tree_precision_correction_other {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree) (r:ι→ι→ℂ)
    (hr:∀ i j,G.Adj i j → r j i=conj (r i j))
    {i j:ι} (hne:i≠j) {k:ι} (hkp:k≠(coherenceTreePath G hG i j).penultimate) :
    treePrecisionCorrection G hG r i j k=0 := by
  by_cases h:G.Adj j k
  · have hp:treePathMatrix G hG r i k=treePathMatrix G hG r i j*r j k:=
      (tree_path_product_predecessor G hG r hne).2.2 k h hkp
    rw [tree_precision_correction_formula G hG r hr i j k h,hp,mul_assoc,sub_self,zero_div]
  · simp [treePrecisionCorrection,h]

/-- Math Workspace anchor: h-5dc9e8b58e1c53c8。真实有限抽象树路径矩阵的局部稀疏逆矩阵。 -/
theorem tree_precision_correction_predecessor {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree) (r:ι→ι→ℂ)
    (hr:∀ i j,G.Adj i j → r j i=conj (r i j))
    (hn:∀ i j,G.Adj i j→‖r i j‖<1) {i j:ι} (hne:i≠j) :
    let p:=(coherenceTreePath G hG i j).penultimate
    treePrecisionCorrection G hG r i j p= -treePathMatrix G hG r i j := by
  dsimp only
  let p:=(coherenceTreePath G hG i j).penultimate
  obtain ⟨hp,hpath,_⟩:=tree_path_product_predecessor G hG r hne
  change G.Adj p j at hp
  change treePathMatrix G hG r i j=treePathMatrix G hG r i p*r p j at hpath
  change treePrecisionCorrection G hG r i j p=_
  rw [tree_precision_correction_formula G hG r hr i j p hp.symm]
  have hg:treeLocalGap r j p≠0:=ne_of_gt (tree_local_gap_pos r j p (hn j p hp.symm))
  apply (div_eq_iff hg).mpr
  rw [←hpath,hr j p hp.symm,Complex.mul_conj,treeLocalGap,Complex.ofReal_sub,Complex.ofReal_one]
  ring

/-- Math Workspace anchor: h-5dc9e8b58e1c53c8。真实有限抽象树路径矩阵的局部稀疏逆矩阵。 -/
theorem tree_precision_actual_right_inverse {ι:Type*} [Fintype ι] (G:SimpleGraph ι) (hG:G.IsTree)
    (r:ι→ι→ℂ) (hr:∀ i j,G.Adj i j → r j i=conj (r i j))
    (hn:∀ i j,G.Adj i j→‖r i j‖<1) :
    treePathMatrix G hG r*treePrecisionMatrix G r=1 := by
  ext i j
  rw [tree_precision_mul_entry G hG r hr]
  by_cases h:i=j
  · subst j
    simp [tree_precision_correction_diag G hG r hr,tree_path_diagonal G hG r]
  · rw [Matrix.one_apply_ne h]
    let p:=(coherenceTreePath G hG i j).penultimate
    rw [Finset.sum_eq_single p]
    · change treePathMatrix G hG r i j+treePrecisionCorrection G hG r i j p=0
      rw [tree_precision_correction_predecessor G hG r hr hn h,add_neg_cancel]
    · intro k hk hkp
      exact tree_precision_correction_other G hG r hr h hkp
    · simp

/-- Math Workspace anchor: h-5dc9e8b58e1c53c8。真实有限抽象树路径矩阵的局部稀疏逆矩阵。 -/
theorem tree_precision_actual_inverse {ι:Type*} [Fintype ι] (G:SimpleGraph ι) (hG:G.IsTree)
    (r:ι→ι→ℂ) (hr:∀ i j,G.Adj i j → r j i=conj (r i j))
    (hn:∀ i j,G.Adj i j→‖r i j‖<1) :
    (treePathMatrix G hG r)⁻¹=treePrecisionMatrix G r := by
  let T:=treePathMatrix G hG r
  let J:=treePrecisionMatrix G r
  have hP:T.PosDef:=(tree_path_maximum_determinant G hG r hr hn).1
  have hu:IsUnit T.det:=isUnit_iff_ne_zero.mpr (ne_of_gt hP.det_pos)
  have hMul:T*J=1:=tree_precision_actual_right_inverse G hG r hr hn
  calc
    T⁻¹=T⁻¹*1:=by simp
    _=T⁻¹*(T*J):=by rw [hMul]
    _=J:=Matrix.nonsing_inv_mul_cancel_left T J hu

/-- Math Workspace anchor: h-5dc9e8b58e1c53c8。真实有限抽象树路径矩阵的局部稀疏逆矩阵。 -/
theorem tree_precision_entries {ι:Type*} [Fintype ι] (G:SimpleGraph ι) (hG:G.IsTree)
    (r:ι→ι→ℂ) (hr:∀ i j,G.Adj i j → r j i=conj (r i j))
    (hn:∀ i j,G.Adj i j→‖r i j‖<1) :
    let J:=(treePathMatrix G hG r)⁻¹
    (∀ i j,G.Adj i j→J i j= -(r i j/treeLocalGap r i j)) ∧
    (∀ i j,i≠j→¬G.Adj i j→J i j=0) ∧
    (∀ j,J j j=((1+∑ k∈G.neighborFinset j,Complex.normSq (r j k)/(1-Complex.normSq (r j k)):ℝ):ℂ)) := by
  dsimp only
  rw [tree_precision_actual_inverse G hG r hr hn]
  refine ⟨?_,?_,?_⟩
  · intro i j h
    simp [treePrecisionMatrix,treePrecisionOff,h.ne,h]
  · intro i j hne h
    simp [treePrecisionMatrix,treePrecisionOff,hne,h]
  · intro j
    simp [treePrecisionMatrix,treePrecisionOff,treePrecisionDiag,treeLocalWeight,treeLocalGap,
      SimpleGraph.neighborFinset_eq_filter,Finset.sum_filter,Complex.ofReal_sum ]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h:G.Adj j k <;> simp [h]

end MathLibrary.OpticalCoherence
