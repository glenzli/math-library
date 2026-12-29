import MathLibrary.OpticalCoherence.TreePathMatrixGaugeAndSplit
import MathLibrary.OpticalCoherence.SchurMaximumCompletion
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

open Matrix SimpleGraph Set
open scoped Matrix ComplexConjugate ComplexOrder BigOperators
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
def leafIdentity (J:Type*) : Matrix J J ℂ := (@Matrix.one J ℂ (Classical.decEq J) _ _).one

section LeafAlgebra
variable {S J:Type*} [Fintype S] [Fintype J] [Unique J]

/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
def leafSelector (p:S) (c:ℂ) : Matrix S J ℂ := fun i _=>if i=p then c else 0

/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
def leafCenter (A:Matrix S S ℂ) (p:S) (c:ℂ) : Matrix S J ℂ :=
  A*leafSelector p c

omit [Fintype J] [Unique J] in
/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem leaf_center_entry (A:Matrix S S ℂ) (p:S) (c:ℂ) (i:S) (j:J) :
    leafCenter A p c i j=A i p*c := by
  simp [leafCenter,leafSelector,Matrix.mul_apply,Finset.sum_ite_eq']

omit [Fintype J] [Unique J] in
/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem leaf_selector_conj_mul (B:Matrix S J ℂ) (p:S) (c:ℂ) (i j:J) :
    ((leafSelector p c)ᴴ*B) i j=conj c*B p j := by
  simp only [leafSelector,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single p]
  · simp
  · intro i hi hn
    simp [hn]
  · simp

omit [Fintype J] in
/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem leaf_selector_quadratic (A:Matrix S S ℂ) (p:S) (c:ℂ) (hpp:A p p=1) :
    (leafSelector (J:=J) p c)ᴴ*A*leafSelector p c=Matrix.diagonal fun _=>((Complex.normSq c):ℂ) := by
  rw [Matrix.mul_assoc]
  ext i j
  rw [leaf_selector_conj_mul]
  change conj c*leafCenter A p c p j=_
  rw [leaf_center_entry,hpp,one_mul,mul_comm,Complex.mul_conj]
  simp [Subsingleton.elim i j]

omit [Fintype J] [Unique J] in
/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem leaf_selector_orthogonal (Q:Matrix S J ℂ) (p:S) (c:ℂ) (hQ:∀ j,Q p j=0) :
    (leafSelector (J:=J) p c)ᴴ*Q=0 ∧ Qᴴ*leafSelector (J:=J) p c=0 := by
  have h:(leafSelector (J:=J) p c)ᴴ*Q=0:=by
    ext i j
    rw [leaf_selector_conj_mul,hQ,mul_zero,Matrix.zero_apply]
  refine ⟨h,?_⟩
  have he:=congrArg Matrix.conjTranspose h
  simpa [Matrix.conjTranspose_mul] using he

omit [Fintype J] in
/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem leaf_schur_decomposition (A:Matrix S S ℂ) (hA:A.PosDef) (p:S) (c:ℂ) (hpp:A p p=1)
    (B:Matrix S J ℂ) (hB:∀ j,B p j=c) :
    let Q:=B-leafCenter A p c
    schurResidual A B 1=Matrix.diagonal (fun _=>((1-Complex.normSq c:ℝ):ℂ))-Qᴴ*A⁻¹*Q := by
  dsimp only
  let C:Matrix S J ℂ:=leafSelector p c
  let Q:=B-A*C
  have hQ:∀ j,Q p j=0:=by
    intro j
    change B p j-leafCenter A p c p j=0
    rw [hB,leaf_center_entry,hpp,one_mul,sub_self]
  obtain ⟨hCQ,hQC⟩:=leaf_selector_orthogonal Q p c hQ
  have hInv:IsUnit A.det:=isUnit_iff_ne_zero.mpr (ne_of_gt hA.det_pos)
  have hL:A*A⁻¹=1:=Matrix.mul_nonsing_inv A hInv
  have hR:A⁻¹*A=1:=Matrix.nonsing_inv_mul A hInv
  have he:B=A*C+Q:=by dsimp [Q];abel
  have hz:Bᴴ*A⁻¹*B=Cᴴ*A*C+Qᴴ*A⁻¹*Q:=by
    rw [he,Matrix.conjTranspose_add,Matrix.conjTranspose_mul,hA.isHermitian.eq]
    have h₁:Cᴴ*A*A⁻¹=Cᴴ:=by rw [Matrix.mul_assoc,hL,Matrix.mul_one]
    have h₂:Qᴴ*A⁻¹*(A*C)=Qᴴ*C:=by rw [←Matrix.mul_assoc (Qᴴ*A⁻¹) A C,Matrix.mul_assoc Qᴴ A⁻¹ A,hR,Matrix.mul_one]
    rw [Matrix.add_mul,h₁,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,hCQ,h₂,hQC]
    simp [Matrix.mul_assoc]
  unfold schurResidual
  rw [hz,leaf_selector_quadratic A p c hpp]
  change (1:Matrix J J ℂ)-(Matrix.diagonal (fun _=>((Complex.normSq c):ℂ))+Qᴴ*A⁻¹*Q)=_
  have hd:(1:Matrix J J ℂ)-Matrix.diagonal (fun _=>((Complex.normSq c):ℂ))=
      Matrix.diagonal (fun _=>((1-Complex.normSq c:ℝ):ℂ)):=by
    ext i j
    simp [Subsingleton.elim i j]
  rw [←hd]
  abel

omit [Fintype J] in
/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem leaf_center_schur (A:Matrix S S ℂ) (hA:A.PosDef) (p:S) (c:ℂ) (hpp:A p p=1) :
    schurResidual A (leafCenter (J:=J) A p c) 1=
      Matrix.diagonal (fun _=>((1-Complex.normSq c:ℝ):ℂ)) := by
  rw [leaf_schur_decomposition A hA p c hpp _ (fun j=>by rw [leaf_center_entry,hpp,one_mul])]
  simp

/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem leaf_center_positive (A:Matrix S S ℂ) (hA:A.PosDef) (p:S) (c:ℂ) (hpp:A p p=1)
    (hc:‖c‖<1) : (Matrix.fromBlocks A (leafCenter (J:=J) A p c) (leafCenter A p c)ᴴ 1).PosDef := by
  apply schur_block_posdef A _ 1 hA
  rw [leaf_center_schur A hA p c hpp,Matrix.posDef_diagonal_iff]
  intro j
  rw [Complex.pos_iff,Complex.ofReal_re,Complex.ofReal_im,Complex.normSq_eq_norm_sq]
  exact ⟨by nlinarith [norm_nonneg c],rfl⟩

/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem leaf_center_determinant (A:Matrix S S ℂ) (hA:A.PosDef) (p:S) (c:ℂ) (hpp:A p p=1) :
    (Matrix.fromBlocks A (leafCenter (J:=J) A p c) (leafCenter A p c)ᴴ 1).det=
      A.det*((1-Complex.normSq c:ℝ):ℂ) := by
  rw [schur_det_actual A _ _ hA,leaf_center_schur A hA p c hpp]
  have he:(Matrix.diagonal (fun _ : J=>((1-Complex.normSq c:ℝ):ℂ))).det=((1-Complex.normSq c:ℝ):ℂ):=by
    rw [Matrix.det_unique]
    simp
  rw [he]

/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem leaf_det_bound_unique (A:Matrix S S ℂ) (hA:A.PosDef) (p:S) (c:ℂ) (hpp:A p p=1)
    (hc:‖c‖<1) (B:Matrix S J ℂ) (hB:∀ j,B p j=c)
    (hR:(Matrix.fromBlocks A B Bᴴ 1).PosSemidef) :
    (Matrix.fromBlocks A B Bᴴ 1).det.re≤A.det.re*(1-Complex.normSq c) ∧
    ((Matrix.fromBlocks A B Bᴴ 1).det.re=A.det.re*(1-Complex.normSq c) ↔ B=leafCenter A p c) := by
  let Q:=B-leafCenter A p c
  let D:Matrix J J ℂ:=Matrix.diagonal (fun _=>((1-Complex.normSq c:ℝ):ℂ))
  let T:=schurResidual A B 1
  have hT:T.PosSemidef:=(schur_psd_iff_actual A B 1 hA).mp hR
  have hD:D.PosDef:=by
    rw [show D=Matrix.diagonal (fun _=>((1-Complex.normSq c:ℝ):ℂ)) by rfl,Matrix.posDef_diagonal_iff]
    intro j
    rw [Complex.pos_iff,Complex.ofReal_re,Complex.ofReal_im,Complex.normSq_eq_norm_sq]
    exact ⟨by nlinarith [norm_nonneg c],rfl⟩
  have hTq:T=D-Qᴴ*A⁻¹*Q:=leaf_schur_decomposition A hA p c hpp B hB
  have hDT:(D-T).PosSemidef:=by
    rw [hTq,sub_sub_cancel]
    exact hA.inv.posSemidef.conjTranspose_mul_mul_same Q
  have hdet:=matrix_psd_det_order D T hD hT hDT
  have hd:D.det=((1-Complex.normSq c:ℝ):ℂ):=by
    rw [Matrix.det_unique]
    simp [D]
  rw [hd,Complex.ofReal_re] at hdet
  have hApos:0<A.det.re:=(Complex.pos_iff.mp hA.det_pos).1
  have hAim:A.det.im=0:=(Complex.pos_iff.mp hA.det_pos).2.symm
  rw [schur_det_actual A B 1 hA]
  change (A.det*T.det).re≤_ ∧ ((A.det*T.det).re=_ ↔ _)
  rw [Complex.mul_re,hAim,zero_mul,sub_zero]
  refine ⟨mul_le_mul_of_nonneg_left hdet.1 hApos.le,?_⟩
  rw [mul_right_inj' hApos.ne',hdet.2,hTq,sub_eq_self]
  constructor
  · intro hz
    exact sub_eq_zero.mp (positive_definite_quadratic_zero_matrix _ _ hA.inv hz)
  · intro hB'
    simp [Q,hB']

end LeafAlgebra


/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem tree_edge_product_map_hom {ι κ:Type*} {G:SimpleGraph ι} {H:SimpleGraph κ}
    (f:H→g G) (r:ι→ι→ℂ) {i j:κ} (p:H.Walk i j) :
    treeEdgeProduct r (p.map f)=treeEdgeProduct (fun i j=>r (f i) (f j)) p := by
  induction p with
  | nil=>rfl
  | @cons u v w h p ih =>
    change r (f u) (f v)*treeEdgeProduct r (p.map f)=
      r (f u) (f v)*treeEdgeProduct (fun i j=>r (f i) (f j)) p
    rw [ih]

/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem tree_induced_path_matrix {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree)
    (s:Set ι) (hH:(G.induce s).IsTree) (r:ι→ι→ℂ) (i j:s) :
    treePathMatrix G hG r i j=
      treePathMatrix (G.induce s) hH (fun x y=>r x y) i j := by
  let f: G.induce s→g G := (SimpleGraph.Embedding.induce s).toHom
  let p:=coherenceTreePath (G.induce s) hH i j
  have hf:Function.Injective f:=(SimpleGraph.Embedding.induce (G:=G) s).injective
  have hp:p.IsPath:=coherence_tree_path_isPath _ hH i j
  have hm:(p.map f).IsPath:=(SimpleGraph.Walk.map_isPath_iff_of_injective hf).mpr hp
  have he:coherenceTreePath G hG (i:ι) (j:ι)=p.map f:=
    (hG.existsUnique_path i j).unique (coherence_tree_path_isPath G hG i j) hm
  rw [treePathMatrix,he]
  exact tree_edge_product_map_hom f r p

/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem tree_induced_path_to_leaf {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree)
    (r:ι→ι→ℂ) (l:ι) (hH:(G.induce ({l}ᶜ:Set ι)).IsTree)
    (i p:({l}ᶜ:Set ι)) (hp:G.Adj (p:ι) l) :
    treePathMatrix G hG r i l=
      treePathMatrix (G.induce ({l}ᶜ:Set ι)) hH (fun x y=>r x y) i p*r p l := by
  let f:G.induce ({l}ᶜ:Set ι)→g G:=(SimpleGraph.Embedding.induce _).toHom
  let q:=coherenceTreePath (G.induce ({l}ᶜ:Set ι)) hH i p
  have hf:Function.Injective f:=(SimpleGraph.Embedding.induce (G:=G) ({l}ᶜ:Set ι)).injective
  have hq:q.IsPath:=coherence_tree_path_isPath _ hH i p
  have hm:(q.map f).IsPath:=(SimpleGraph.Walk.map_isPath_iff_of_injective hf).mpr hq
  have hl:l∉(q.map f).support:=by
    rw [SimpleGraph.Walk.support_map]
    intro hh
    obtain ⟨v,hv,he⟩:=List.mem_map.mp hh
    exact v.property (by simpa [f] using he)
  have hpath:((q.map f).concat hp).IsPath:=hm.concat hl hp
  have he:coherenceTreePath G hG (i:ι) l=(q.map f).concat hp:=
    (hG.existsUnique_path i l).unique (coherence_tree_path_isPath G hG i l) hpath
  rw [treePathMatrix,he,SimpleGraph.Walk.concat_eq_append]
  calc
    _=treeEdgeProduct r (q.map f)*treeEdgeProduct r (.cons hp .nil):=
      tree_edge_product_append r (q.map f) _
    _=treeEdgeProduct (fun i j=>r (f i) (f j)) q*(r p l*1):=by rw [tree_edge_product_map_hom f r q];rfl
    _=_:=by rw [mul_one];rfl

/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
def leafSubmatrix {ι:Type*} (l:ι) (R:Matrix ι ι ℂ) : Matrix ({l}ᶜ:Set ι) ({l}ᶜ:Set ι) ℂ :=
  R.submatrix Subtype.val Subtype.val

/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
def leafColumn {ι:Type*} (l:ι) (R:Matrix ι ι ℂ) :
    Matrix ({l}ᶜ:Set ι) {i:ι//¬i∈({l}ᶜ:Set ι)} ℂ :=
  fun i j=>R i j

/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
@[reducible] def leaf_unique_type {ι:Type*} (l:ι) : Unique {i:ι//¬i∈({l}ᶜ:Set ι)} where
  default:=⟨l,by simp⟩
  uniq j:=Subtype.ext (by simpa using j.property)

/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem leaf_block_reindex {ι:Type*} [Fintype ι] (l:ι) (R:Matrix ι ι ℂ)
    (hR:R.IsHermitian) (hd:∀ i,R i i=1) :
    let e:({l}ᶜ:Set ι) ⊕ {i:ι//¬i∈({l}ᶜ:Set ι)} ≃ ι := Equiv.sumCompl (·∈({l}ᶜ:Set ι))
    R.submatrix e e=Matrix.fromBlocks (leafSubmatrix l R) (leafColumn l R) (leafColumn l R)ᴴ (leafIdentity {i:ι//¬i∈({l}ᶜ:Set ι)}) := by
  dsimp only
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · rfl
  · rfl
  · exact (hR.apply _ _).symm
  · have hi:(i:ι)=l:=by simpa using i.property
    have hj:(j:ι)=l:=by simpa using j.property
    have he:i=j:=Subtype.ext (hi.trans hj.symm)
    simp [Matrix.submatrix_apply,Equiv.sumCompl_apply_inr,he,hd,leafIdentity]
    exact (@Matrix.one_apply_eq _ ℂ (Classical.decEq _) _ _ j).symm

/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem leaf_block_det_eq {ι:Type*} [Fintype ι] (l:ι) (R:Matrix ι ι ℂ)
    (hR:R.IsHermitian) (hd:∀ i,R i i=1) :
    R.det=(Matrix.fromBlocks (leafSubmatrix l R) (leafColumn l R) (leafColumn l R)ᴴ (leafIdentity {i:ι//¬i∈({l}ᶜ:Set ι)})).det := by
  let e:({l}ᶜ:Set ι) ⊕ {i:ι//¬i∈({l}ᶜ:Set ι)} ≃ ι :=Equiv.sumCompl (·∈({l}ᶜ:Set ι))
  rw [←Matrix.det_reindex_self e.symm R]
  exact congrArg Matrix.det (leaf_block_reindex l R hR hd)

/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem leaf_block_psd_iff {ι:Type*} [Fintype ι] (l:ι) (R:Matrix ι ι ℂ)
    (hR:R.IsHermitian) (hd:∀ i,R i i=1) :
    R.PosSemidef ↔ (Matrix.fromBlocks (leafSubmatrix l R) (leafColumn l R) (leafColumn l R)ᴴ (leafIdentity {i:ι//¬i∈({l}ᶜ:Set ι)})).PosSemidef := by
  let e:({l}ᶜ:Set ι) ⊕ {i:ι//¬i∈({l}ᶜ:Set ι)} ≃ ι :=Equiv.sumCompl (·∈({l}ᶜ:Set ι))
  rw [←leaf_block_reindex l R hR hd]
  exact (Matrix.posSemidef_submatrix_equiv e).symm

/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem leaf_block_eq_of_components {ι:Type*} [Fintype ι] (l:ι) (R Q:Matrix ι ι ℂ)
    (hR:R.IsHermitian) (hQ:Q.IsHermitian) (hdR:∀ i,R i i=1) (hdQ:∀ i,Q i i=1)
    (hA:leafSubmatrix l R=leafSubmatrix l Q) (hB:leafColumn l R=leafColumn l Q) : R=Q := by
  let e:({l}ᶜ:Set ι) ⊕ {i:ι//¬i∈({l}ᶜ:Set ι)} ≃ ι :=Equiv.sumCompl (·∈({l}ᶜ:Set ι))
  have he:R.submatrix e e=Q.submatrix e e:=by
    rw [leaf_block_reindex l R hR hdR,leaf_block_reindex l Q hQ hdQ,hA,hB]
  ext i j
  have h:=congrArg (fun M:Matrix _ _ ℂ=>M (e.symm i) (e.symm j)) he
  simpa [Matrix.submatrix_apply] using h


/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem leaf_induced_edge_finset {ι:Type*} [Fintype ι] (G:SimpleGraph ι)
    {l p:ι} (hu:∀ x,G.Adj l x→x=p) :
    (G.induce ({l}ᶜ:Set ι)).edgeFinset.map (Function.Embedding.subtype (·∈({l}ᶜ:Set ι))).sym2Map=
      G.edgeFinset.erase s(l,p) := by
  rw [SimpleGraph.map_edgeFinset_induce]
  ext e
  refine Sym2.inductionOn e ?_
  intro x y
  simp only [Finset.mem_inter,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,Finset.mk_mem_sym2_iff,
    Set.mem_toFinset,Set.mem_compl_iff,Set.mem_singleton_iff,Finset.mem_erase]
  constructor
  · rintro ⟨hxy,hx,hy⟩
    refine ⟨?_,hxy⟩
    intro he
    rcases Sym2.eq_iff.mp he with h₁|h₂
    · exact hx h₁.1
    · exact hy h₂.2
  · rintro ⟨hne,hxy⟩
    refine ⟨hxy,?_,?_⟩
    · intro he
      subst x
      exact hne (Sym2.eq_iff.mpr (Or.inl ⟨rfl,hu y hxy⟩))
    · intro he
      subst y
      exact hne (Sym2.eq_iff.mpr (Or.inr ⟨hu x hxy.symm,rfl⟩))

/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem leaf_induced_defect_product {ι:Type*} [Fintype ι] (G:SimpleGraph ι) (r:ι→ι→ℂ)
    (hr:∀ i j,G.Adj i j → r j i=conj (r i j)) {l p:ι}
    (h:G.Adj l p) (hu:∀ x,G.Adj l x→x=p) :
    let H:=G.induce ({l}ᶜ:Set ι)
    let rs:({l}ᶜ:Set ι)→({l}ᶜ:Set ι)→ℂ:=fun i j=>r i j
    let hrs:∀ i j,H.Adj i j → rs j i = conj (rs i j):=fun i j hij=>hr i j hij
    (∏ e∈G.edgeFinset,treeEdgeDefect G r hr e)=
      (∏ e∈H.edgeFinset,treeEdgeDefect H rs hrs e)*(1-Complex.normSq (r p l)) := by
  dsimp only
  let H:=G.induce ({l}ᶜ:Set ι)
  let rs:({l}ᶜ:Set ι)→({l}ᶜ:Set ι)→ℂ:=fun i j=>r i j
  let hrs:∀ i j,H.Adj i j → rs j i = conj (rs i j):=fun i j hij=>hr i j hij
  let f:({l}ᶜ:Set ι)↪ι:=Function.Embedding.subtype (·∈({l}ᶜ:Set ι))
  have hProd:(∏ e∈H.edgeFinset,treeEdgeDefect H rs hrs e)=
      ∏ e∈H.edgeFinset.map f.sym2Map,treeEdgeDefect G r hr e:=by
    rw [Finset.prod_map]
    apply Finset.prod_congr rfl
    intro e he
    revert he
    refine Sym2.inductionOn e ?_
    intro i j he
    have hadj:H.Adj i j:=SimpleGraph.mem_edgeFinset.mp he
    rw [tree_edge_defect_val H rs hrs hadj]
    change 1-‖r i j‖^2=treeEdgeDefect G r hr s((i:ι),(j:ι))
    have hadjG:G.Adj (i:ι) (j:ι):=hadj
    rw [tree_edge_defect_val G r hr hadjG]
  rw [hProd,leaf_induced_edge_finset G hu]
  have hmem:s(l,p)∈G.edgeFinset:=SimpleGraph.mem_edgeFinset.mpr h
  have he:=Finset.prod_erase_mul G.edgeFinset (treeEdgeDefect G r hr) hmem
  rw [tree_edge_defect_val G r hr h] at he
  rw [Complex.normSq_eq_norm_sq,hr l p h,Complex.norm_conj]
  exact he.symm

/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem tree_path_completion_of_posdef {ι:Type*} [Fintype ι] (G:SimpleGraph ι)
    (hG:G.IsTree) (r:ι→ι→ℂ) (hPD:(treePathMatrix G hG r).PosDef) :
    treePathMatrix G hG r∈treeCompletionSet G r :=
  ⟨hPD.posSemidef,tree_path_diagonal G hG r,fun _ _ h=>tree_path_edge G hG r h⟩

/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem tree_leaf_submatrix_path {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree) (r:ι→ι→ℂ)
    (l:ι) (hH:(G.induce ({l}ᶜ:Set ι)).IsTree) :
    leafSubmatrix l (treePathMatrix G hG r)=
      treePathMatrix (G.induce ({l}ᶜ:Set ι)) hH (fun i j=>r i j) := by
  ext i j
  exact tree_induced_path_matrix G hG _ hH r i j

/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem tree_leaf_column_path {ι:Type*} [Fintype ι] (G:SimpleGraph ι) (hG:G.IsTree)
    (r:ι→ι→ℂ) (l:ι) (hH:(G.induce ({l}ᶜ:Set ι)).IsTree) (p:({l}ᶜ:Set ι))
    (hp:G.Adj (p:ι) l) :
    leafColumn l (treePathMatrix G hG r)=
      leafCenter (treePathMatrix (G.induce ({l}ᶜ:Set ι)) hH (fun i j=>r i j)) p (r p l) := by
  ext i j
  have hj:(j:ι)=l:=by simpa using j.property
  change treePathMatrix G hG r i j=_
  rw [hj,tree_induced_path_to_leaf G hG r l hH i p hp,leaf_center_entry]

/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem tree_leaf_restrict_completion {ι:Type*} [Fintype ι] (G:SimpleGraph ι)
    (r:ι→ι→ℂ) (l:ι) (R:Matrix ι ι ℂ) (hR:R∈treeCompletionSet G r) :
    leafSubmatrix l R∈treeCompletionSet (G.induce ({l}ᶜ:Set ι)) (fun i j=>r i j) :=
  ⟨hR.1.submatrix _,fun i=>hR.2.1 i,fun i j h=>hR.2.2 i j h⟩


universe u

/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
def treeMaximumProperty {ι:Type*} [Fintype ι] (G:SimpleGraph ι) (hG:G.IsTree) (r:ι→ι→ℂ)
    (hr:∀ i j,G.Adj i j → r j i = conj (r i j)) : Prop :=
  let T:=treePathMatrix G hG r
  T.PosDef ∧ T∈treeCompletionSet G r ∧ T.det=((∏ e∈G.edgeFinset,treeEdgeDefect G r hr e:ℝ):ℂ) ∧
    ∀ R∈treeCompletionSet G r,R.det.re≤T.det.re ∧ (R.det.re=T.det.re ↔ R=T)

set_option maxHeartbeats 1500000 in
/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem tree_path_maximum_aux (n:ℕ) : ∀ (ι:Type u) [Fintype ι]
    (G:SimpleGraph ι) (hG:G.IsTree) (r:ι→ι→ℂ)
    (hr:∀ i j,G.Adj i j → r j i = conj (r i j))
    (_hn:∀ i j,G.Adj i j→‖r i j‖<1),Fintype.card ι=n→treeMaximumProperty G hG r hr := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ι inst G hG r hr hn hc
    let T:=treePathMatrix G hG r
    by_cases hsmall:Fintype.card ι≤1
    · letI:Subsingleton ι:=(Fintype.card_le_one_iff_subsingleton).mp hsmall
      have hT:T=1:=by
        ext i j
        have he:i=j:=Subsingleton.elim _ _
        subst j
        exact (tree_path_diagonal G hG r i).trans (Matrix.one_apply_eq i).symm
      have hPD:T.PosDef:=by rw [hT];exact Matrix.PosDef.one
      have hE:G.edgeFinset=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e
        refine Sym2.inductionOn e ?_
        intro i j he
        have hh:G.Adj i j:=SimpleGraph.mem_edgeFinset.mp he
        exact hh.ne (Subsingleton.elim _ _)
      refine ⟨hPD,tree_path_completion_of_posdef G hG r hPD,?_,?_⟩
      · change T.det=_
        rw [hT,hE,Matrix.det_one,Finset.prod_empty,Complex.ofReal_one]
      · intro R hR
        have he:R=T:=by
          rw [hT]
          ext i j
          have h:i=j:=Subsingleton.elim _ _
          subst j
          exact (hR.2.1 i).trans (Matrix.one_apply_eq i).symm
        change R.det.re≤T.det.re ∧ (R.det.re=T.det.re ↔ R=T)
        rw [he]
        exact ⟨le_rfl,⟨fun _=>rfl,fun _=>rfl⟩⟩
    · letI:Nontrivial ι:=(Fintype.one_lt_card_iff_nontrivial).mp (by omega)
      letI:DecidableRel G.Adj:=Classical.decRel _
      obtain ⟨l,hl⟩:=hG.exists_vert_degree_one_of_nontrivial
      obtain ⟨p,hp,hu⟩:=degree_eq_one_iff_existsUnique_adj.mp hl
      let S:=({l}ᶜ:Set ι)
      letI:DecidableEq S:=Classical.decEq S
      let H:=G.induce S
      have hH:H.IsTree:=⟨hG.connected.induce_compl_singleton_of_degree_eq_one hl,hG.isAcyclic.induce _⟩
      let pp:S:=⟨p,by simpa [S] using hp.ne.symm⟩
      let rs:S→S→ℂ:=fun i j=>r i j
      have hrs:∀ i j,H.Adj i j → rs j i = conj (rs i j):=fun i j h=>hr i j h
      have hns:∀ i j,H.Adj i j→‖rs i j‖<1:=fun i j h=>hn i j h
      have hcard:Fintype.card S<n:=by
        have hlt:Fintype.card S<Fintype.card ι:=Fintype.card_subtype_lt (x:=l) (by simp [S])
        omega
      have hIH:treeMaximumProperty H hH rs hrs:=ih (Fintype.card S) hcard S H hH rs hrs hns rfl
      dsimp only [treeMaximumProperty] at hIH
      obtain ⟨hA,hAmem,hAdet,hAmax⟩:=hIH
      let A:=treePathMatrix H hH rs
      let c:=r p l
      have hcn:‖c‖<1:=hn p l hp.symm
      have hgap:0<1-Complex.normSq c:=by rw [Complex.normSq_eq_norm_sq];nlinarith [norm_nonneg c]
      let J:={i:ι//¬i∈S}
      letI:Unique J:=leaf_unique_type l
      letI:DecidableEq J:=Classical.decEq J
      have hApp:A pp pp=1:=tree_path_diagonal H hH rs pp
      have hTA:leafSubmatrix l T=A:=tree_leaf_submatrix_path G hG r l hH
      have hTB:leafColumn l T=leafCenter A pp c:=tree_leaf_column_path G hG r l hH pp hp.symm
      have hTH:T.IsHermitian:=tree_path_matrix_hermitian G hG r hr
      have hTd:∀ i,T i i=1:=tree_path_diagonal G hG r
      have hblock:(Matrix.fromBlocks A (leafCenter (J:=J) A pp c) (leafCenter A pp c)ᴴ (leafIdentity J)).PosDef:=
        leaf_center_positive (J:=J) A hA pp c hApp hcn
      have hTpsd:T.PosSemidef:=by
        apply (leaf_block_psd_iff l T hTH hTd).mpr
        rw [hTA,hTB]
        exact hblock.posSemidef
      have hTdet_blk:T.det=(Matrix.fromBlocks A (leafCenter (J:=J) A pp c) (leafCenter A pp c)ᴴ (leafIdentity J)).det:=by
        rw [leaf_block_det_eq l T hTH hTd,hTA,hTB]
        exact det_decEq_independent _ _ _
      have hTpd:T.PosDef:=psd_nonzero_det_posdef T hTpsd (by rw [hTdet_blk];exact ne_of_gt hblock.det_pos)
      have hTdet:T.det=A.det*((1-Complex.normSq c:ℝ):ℂ):=hTdet_blk.trans (leaf_center_determinant (J:=J) A hA pp c hApp)
      have hAim:A.det.im=0:=(Complex.pos_iff.mp hA.det_pos).2.symm
      have hTre:T.det.re=A.det.re*(1-Complex.normSq c):=by rw [hTdet];simp [Complex.mul_re,hAim]
      have hTexact:T.det=((∏ e∈G.edgeFinset,treeEdgeDefect G r hr e:ℝ):ℂ):=by
        rw [hTdet]
        rw [show A.det=(↑(∏ e∈H.edgeFinset,treeEdgeDefect H rs hrs e):ℂ) from hAdet,←Complex.ofReal_mul]
        exact_mod_cast (leaf_induced_defect_product G r hr hp hu).symm
      refine ⟨hTpd,tree_path_completion_of_posdef G hG r hTpd,hTexact,?_⟩
      intro R hR
      have hTpos:0<T.det.re:=(Complex.pos_iff.mp hTpd.det_pos).1
      by_cases hz:R.det=0
      · refine ⟨?_,?_⟩
        · rw [hz,Complex.zero_re];exact hTpos.le
        · constructor
          · intro he
            rw [hz,Complex.zero_re] at he
            linarith
          · intro he
            rw [he]
      · have hRP:R.PosDef:=psd_nonzero_det_posdef R hR.1 hz
        let A':Matrix S S ℂ:=leafSubmatrix l R
        let B':Matrix S J ℂ:=leafColumn l R
        have hA' : A'.PosDef:=positive_definite_principal R hRP Subtype.val Subtype.val_injective
        have hA'mem:A'∈treeCompletionSet H rs:=tree_leaf_restrict_completion G r l R hR
        have hA'pp:A' pp pp=1:=hR.2.1 p
        have hB'pp:∀ j,B' pp j=c:=by
          intro j
          have hj:(j:ι)=l:=by simpa [S] using j.property
          change R p j=r p l
          rw [hj,hR.2.2 p l hp.symm]
        have hA'bound:A'.det.re≤A.det.re ∧ (A'.det.re=A.det.re↔A'=A):=hAmax A' hA'mem
        have hRblk:(Matrix.fromBlocks A' B' B'ᴴ (leafIdentity J)).PosSemidef:=
          (leaf_block_psd_iff l R hR.1.isHermitian hR.2.1).mp hR.1
        have hRdet:(Matrix.fromBlocks A' B' B'ᴴ (leafIdentity J)).det=R.det:=by
          rw [leaf_block_det_eq l R hR.1.isHermitian hR.2.1]
          exact det_decEq_independent _ _ _
        obtain ⟨hbnd,heq⟩:=leaf_det_bound_unique A' hA' pp c hA'pp hcn B' hB'pp hRblk
        change (Matrix.fromBlocks A' B' B'ᴴ (leafIdentity J)).det.re≤A'.det.re*(1-Complex.normSq c) at hbnd
        change ((Matrix.fromBlocks A' B' B'ᴴ (leafIdentity J)).det.re=A'.det.re*(1-Complex.normSq c) ↔ B'=leafCenter A' pp c) at heq
        rw [hRdet] at hbnd heq
        change R.det.re≤T.det.re ∧ (R.det.re=T.det.re ↔ R=T)
        have hbound:A'.det.re*(1-Complex.normSq c)≤A.det.re*(1-Complex.normSq c):=
          mul_le_mul_of_nonneg_right hA'bound.1 hgap.le
        refine ⟨?_,?_⟩
        · rw [hTre]
          exact hbnd.trans hbound
        · constructor
          · intro he
            rw [hTre] at he
            have hae:A'.det.re=A.det.re:=by
              by_contra hne
              have hlt:=mul_lt_mul_of_pos_right (lt_of_le_of_ne hA'bound.1 hne) hgap
              linarith
            have hAA:A'=A:=hA'bound.2.mp hae
            have hBB:B'=leafCenter A' pp c:=heq.mp (by rw [hae];exact he)
            apply leaf_block_eq_of_components l R T hR.1.isHermitian hTH hR.2.1 hTd
            · exact hAA.trans hTA.symm
            · exact hBB.trans (by rw [hAA,hTB])
          · rintro rfl
            rfl

/-- Math Workspace anchor: h-e7b04fe5ea99a243。真实任意有限树路径正定补全实际最大行列式及唯一性。 -/
theorem tree_path_maximum_determinant {ι:Type*} [Fintype ι]
    (G:SimpleGraph ι) (hG:G.IsTree) (r:ι→ι→ℂ)
    (hr:∀ i j,G.Adj i j → r j i = conj (r i j))
    (hn:∀ i j,G.Adj i j→‖r i j‖<1) : treeMaximumProperty G hG r hr :=
  tree_path_maximum_aux (Fintype.card ι) ι G hG r hr hn rfl

end MathLibrary.OpticalCoherence
