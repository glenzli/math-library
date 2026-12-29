import MathLibrary.OpticalCoherence.TemporalPhaseAndWidthExercises
import MathLibrary.OpticalCoherence.TreePhaseNormalization
import Mathlib.LinearAlgebra.Matrix.Block

open MeasureTheory ProbabilityTheory Matrix SimpleGraph Set
open scoped Matrix ComplexConjugate ComplexOrder BigOperators
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
def treeEdgeProduct {ι:Type*} {G:SimpleGraph ι} (r:ι→ι→ℂ) :
    {i j:ι}→G.Walk i j→ℂ
  | _,_,.nil=>1
  | i,_,@SimpleGraph.Walk.cons _ _ _ v _ _ p=>r i v*treeEdgeProduct r p

/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
def treePathMatrix {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree) (r:ι→ι→ℂ) : Matrix ι ι ℂ :=
  fun i j=>treeEdgeProduct r (coherenceTreePath G hG i j)

/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_path_diagonal {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree) (r:ι→ι→ℂ) (i:ι) :
    treePathMatrix G hG r i i=1 := by
  have he:coherenceTreePath G hG i i=SimpleGraph.Walk.nil:=
    (hG.existsUnique_path i i).unique (coherence_tree_path_isPath G hG i i) (by simp)
  simp [treePathMatrix,he,treeEdgeProduct]

/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_path_edge {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree) (r:ι→ι→ℂ) {i j:ι} (h:G.Adj i j) :
    treePathMatrix G hG r i j=r i j := by
  have hp:(SimpleGraph.Walk.cons h .nil).IsPath:=by simp [h.ne]
  have he:coherenceTreePath G hG i j=SimpleGraph.Walk.cons h .nil:=
    (hG.existsUnique_path i j).unique (coherence_tree_path_isPath G hG i j) hp
  simp [treePathMatrix,he,treeEdgeProduct]

/-- Math Workspace anchor: h-6eba7bbb91f56f25。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
def treeEdgeGauge {ι:Type*} (d:ι→ℂ) (r:ι→ι→ℂ) (i j:ι) : ℂ :=
  conj (d i)*r i j*d j

/-- Math Workspace anchor: h-6eba7bbb91f56f25。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_gauge_unit_products {ι:Type*} (d:ι→ℂ) (hd:∀ i,‖d i‖=1) (i:ι) :
    d i*conj (d i)=1 ∧ conj (d i)*d i=1 := by
  have h:d i*conj (d i)=1:=by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hd i];norm_num
  exact ⟨h,by rw [mul_comm,h]⟩

/-- Math Workspace anchor: h-6eba7bbb91f56f25。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_gauge_walk_product {ι:Type*} {G:SimpleGraph ι} (r:ι→ι→ℂ)
    (d:ι→ℂ) (hd:∀ i,‖d i‖=1) {i j:ι} (p:G.Walk i j) :
    treeEdgeProduct (treeEdgeGauge d r) p=conj (d i)*treeEdgeProduct r p*d j := by
  induction p with
  | nil => simp [treeEdgeProduct,(tree_gauge_unit_products d hd _).2]
  | @cons u v w h p ih =>
    change treeEdgeGauge d r u v*treeEdgeProduct (treeEdgeGauge d r) p=
      conj (d u)*(r u v*treeEdgeProduct r p)*d w
    rw [ih,treeEdgeGauge]
    calc
      _=(conj (d u)*(r u v*treeEdgeProduct r p)*d w)*(d v*conj (d v)):=by ring
      _=_:=by rw [(tree_gauge_unit_products d hd v).1,mul_one]

/-- Math Workspace anchor: h-6eba7bbb91f56f25。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_gauge_path_matrix {ι:Type*} [Fintype ι] [DecidableEq ι] (G:SimpleGraph ι)
    (hG:G.IsTree) (r:ι→ι→ℂ) (d:ι→ℂ) (hd:∀ i,‖d i‖=1) :
    treePathMatrix G hG (treeEdgeGauge d r)=finiteDiagonalGauge d (treePathMatrix G hG r) := by
  ext i j
  rw [finite_diagonal_gauge_entry]
  exact tree_gauge_walk_product r d hd _

/-- Math Workspace anchor: h-6eba7bbb91f56f25。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_gauge_det {ι:Type*} [Fintype ι] [DecidableEq ι] (R:Matrix ι ι ℂ)
    (d:ι→ℂ) (hd:∀ i,‖d i‖=1) :
    (finiteDiagonalGauge d R).det=R.det := by
  let D:=Matrix.diagonal d
  let C:=Matrix.diagonal (fun i=>conj (d i))
  have hDC:D*C=1:=by
    rw [show D*C=Matrix.diagonal (fun i=>d i*conj (d i)) from Matrix.diagonal_mul_diagonal _ _]
    have he:(fun i=>d i*conj (d i))=fun _=>1:=funext fun i=>(tree_gauge_unit_products d hd i).1
    rw [he,Matrix.diagonal_one]
  change (C*R*D).det=_
  rw [Matrix.det_mul,Matrix.det_mul,mul_comm C.det R.det,mul_assoc,mul_comm C.det D.det,
    ←Matrix.det_mul,hDC,Matrix.det_one,mul_one]

/-- Math Workspace anchor: h-6eba7bbb91f56f25。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
def treeCompletionSet {ι:Type*} [Fintype ι] (G:SimpleGraph ι) (r:ι→ι→ℂ) : Set (Matrix ι ι ℂ) :=
  {R|R.PosSemidef ∧ (∀ i,R i i=1) ∧ ∀ i j,G.Adj i j→R i j=r i j}

/-- Math Workspace anchor: h-6eba7bbb91f56f25。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_gauge_completion {ι:Type*} [Fintype ι] [DecidableEq ι] (G:SimpleGraph ι)
    (r:ι→ι→ℂ) (d:ι→ℂ) (hd:∀ i,‖d i‖=1) (R:Matrix ι ι ℂ) (hR:R∈treeCompletionSet G r) :
    finiteDiagonalGauge d R∈treeCompletionSet G (treeEdgeGauge d r) := by
  refine ⟨finite_diagonal_gauge_posSemidef R hR.1 d,?_,?_⟩
  · intro i
    rw [finite_diagonal_gauge_entry,hR.2.1,mul_one,(tree_gauge_unit_products d hd i).2]
  · intro i j h
    rw [finite_diagonal_gauge_entry,hR.2.2 _ _ h,treeEdgeGauge]

/-- Math Workspace anchor: h-6eba7bbb91f56f25。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_gauge_edge_norm {ι:Type*} (r:ι→ι→ℂ) (d:ι→ℂ) (hd:∀ i,‖d i‖=1) (i j:ι) :
    ‖treeEdgeGauge d r i j‖=‖r i j‖ := by simp [treeEdgeGauge,hd]

/-- Math Workspace anchor: h-6eba7bbb91f56f25。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_gauge_completion_inverse {ι:Type*} [Fintype ι] [DecidableEq ι] (G:SimpleGraph ι)
    (r:ι→ι→ℂ) (d:ι→ℂ) (hd:∀ i,‖d i‖=1) (Q:Matrix ι ι ℂ)
    (hQ:Q∈treeCompletionSet G (treeEdgeGauge d r)) :
    finiteDiagonalGauge (fun i=>conj (d i)) Q∈treeCompletionSet G r := by
  have hg:=tree_gauge_completion G (treeEdgeGauge d r) (fun i=>conj (d i)) (by simpa [Complex.norm_conj] using hd) Q hQ
  have he:treeEdgeGauge (fun i=>conj (d i)) (treeEdgeGauge d r)=r:=by
    funext i j
    unfold treeEdgeGauge
    simp only [starRingEnd_self_apply]
    calc
      _=(d i*conj (d i))*r i j*(d j*conj (d j)):=by ring
      _=_:=by rw [(tree_gauge_unit_products d hd i).1,(tree_gauge_unit_products d hd j).1,one_mul,mul_one]
  rwa [he] at hg

/-- Math Workspace anchor: h-6eba7bbb91f56f25。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_gauge_completion_det_values {ι:Type*} [Fintype ι] [DecidableEq ι] (G:SimpleGraph ι)
    (r:ι→ι→ℂ) (d:ι→ℂ) (hd:∀ i,‖d i‖=1) :
    (fun R:Matrix ι ι ℂ=>R.det.re) '' treeCompletionSet G (treeEdgeGauge d r)=
      (fun R:Matrix ι ι ℂ=>R.det.re) '' treeCompletionSet G r := by
  ext x
  constructor
  · rintro ⟨Q,hQ,rfl⟩
    refine ⟨finiteDiagonalGauge (fun i=>conj (d i)) Q,tree_gauge_completion_inverse G r d hd Q hQ,?_⟩
    dsimp only
    rw [tree_gauge_det Q _ (by simpa [Complex.norm_conj] using hd)]
  · rintro ⟨R,hR,rfl⟩
    refine ⟨finiteDiagonalGauge d R,tree_gauge_completion G r d hd R hR,?_⟩
    dsimp only
    rw [tree_gauge_det R d hd]

/-- Math Workspace anchor: h-6eba7bbb91f56f25。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_gauge_maximum_invariant {ι:Type*} [Fintype ι] [DecidableEq ι]
    (G:SimpleGraph ι) (hG:G.IsTree) (r:ι→ι→ℂ) (d:ι→ℂ) (hd:∀ i,‖d i‖=1) (m:ℝ) :
    (treePathMatrix G hG (treeEdgeGauge d r)).det=(treePathMatrix G hG r).det ∧
    (IsGreatest ((fun R:Matrix ι ι ℂ=>R.det.re) '' treeCompletionSet G (treeEdgeGauge d r)) m ↔
      IsGreatest ((fun R:Matrix ι ι ℂ=>R.det.re) '' treeCompletionSet G r) m) := by
  rw [tree_gauge_path_matrix G hG r d hd,tree_gauge_det _ d hd,tree_gauge_completion_det_values G r d hd]
  exact ⟨rfl,Iff.rfl⟩

/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
def treeDeletedEdgeGraph {ι:Type*} (G:SimpleGraph ι) (u v:ι) : SimpleGraph ι :=
  G \ SimpleGraph.fromEdgeSet {s(u,v)}

/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_deleted_edge_separates {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree)
    {u v:ι} (h:G.Adj u v) : ¬(treeDeletedEdgeGraph G u v).Reachable u v :=
  (isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic) h)).2

/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_deleted_edge_adj {ι:Type*} (G:SimpleGraph ι) {u v i j:ι}
    (h:G.Adj i j) (hne:s(i,j)≠s(u,v)) : (treeDeletedEdgeGraph G u v).Adj i j := by
  simp [treeDeletedEdgeGraph,SimpleGraph.sdiff_adj,h,SimpleGraph.fromEdgeSet_adj,hne]

/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_deleted_walk_reach_union {ι:Type*} (G:SimpleGraph ι) (u v:ι) {i j:ι}
    (p:G.Walk i j) (hi:(treeDeletedEdgeGraph G u v).Reachable u i ∨
      (treeDeletedEdgeGraph G u v).Reachable v i) :
    (treeDeletedEdgeGraph G u v).Reachable u j ∨ (treeDeletedEdgeGraph G u v).Reachable v j := by
  induction p with
  | nil => exact hi
  | @cons x y z h p ih =>
    apply ih
    by_cases he:s(x,y)=s(u,v)
    · rcases Sym2.eq_iff.mp he with h₁|h₂
      · right; rw [h₁.2]
      · left; rw [h₂.2]
    · have hy:=tree_deleted_edge_adj G h he
      exact hi.elim (fun hr=>Or.inl (hr.trans hy.reachable)) (fun hr=>Or.inr (hr.trans hy.reachable))

/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_deleted_two_components {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree) {u v:ι}
    (h:G.Adj u v) :
    let H:=treeDeletedEdgeGraph G u v
    (∀ x,H.Reachable u x ∨ H.Reachable v x) ∧
    (∀ x,¬(H.Reachable u x ∧ H.Reachable v x)) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro x
    obtain ⟨p⟩:=hG.connected.preconnected u x
    exact tree_deleted_walk_reach_union G u v p (Or.inl .rfl)
  · rintro x ⟨hu,hv⟩
    exact tree_deleted_edge_separates G hG h (hu.trans hv.symm)

/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_edge_product_zero_at_edge {ι:Type*} {G:SimpleGraph ι} (r:ι→ι→ℂ)
    (u v:ι) (h₁:r u v=0) (h₂:r v u=0) {i j:ι} (p:G.Walk i j)
    (he:s(u,v)∈p.edges) : treeEdgeProduct r p=0 := by
  induction p with
  | nil=>simp at he
  | @cons x y z h p ih =>
    change r x y*treeEdgeProduct r p=0
    simp only [SimpleGraph.Walk.edges_cons,List.mem_cons] at he
    rcases he with he|he
    · rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩|⟨hx,hy⟩
      · have hr:r x y=0:=by simpa only [hx,hy] using h₁
        rw [hr,zero_mul]
      · have hr:r x y=0:=by simpa only [hx,hy] using h₂
        rw [hr,zero_mul]
    · rw [ih he,mul_zero]

/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_path_zero_cross {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree)
    (r:ι→ι→ℂ) {u v i j:ι} (h₁:r u v=0) (h₂:r v u=0)
    (hij:¬(treeDeletedEdgeGraph G u v).Reachable i j) :
    treePathMatrix G hG r i j=0 := by
  have he:s(u,v)∈(coherenceTreePath G hG i j).edges:=by
    by_contra hn
    exact hij ((reachable_delete_edges_iff_exists_walk).mpr ⟨_,hn⟩)
  exact tree_edge_product_zero_at_edge r u v h₁ h₂ _ he

/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_product_map_of_le {ι:Type*} {H G:SimpleGraph ι} (hle:H≤G)
    (r:ι→ι→ℂ) {i j:ι} (p:H.Walk i j) :
    treeEdgeProduct r (p.map (SimpleGraph.Hom.ofLE hle))=treeEdgeProduct r p := by
  induction p with
  | nil=>rfl
  | @cons u v w h p ih=>
    change r u v*treeEdgeProduct r (p.map (SimpleGraph.Hom.ofLE hle))=r u v*treeEdgeProduct r p
    congr 1

/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_path_internal_component {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree)
    (r:ι→ι→ℂ) {u v i j:ι}
    (hij:(treeDeletedEdgeGraph G u v).Reachable i j) :
    ∃ p:(treeDeletedEdgeGraph G u v).Walk i j,p.IsPath ∧ treePathMatrix G hG r i j=treeEdgeProduct r p := by
  let H:=treeDeletedEdgeGraph G u v
  have hle:H≤G:=sdiff_le
  obtain ⟨w⟩:=hij
  let p:H.Walk i j:=w.toPath
  have hp:p.IsPath:=w.toPath.property
  have hmp:(p.map (SimpleGraph.Hom.ofLE hle)).IsPath:=
    (SimpleGraph.Walk.map_isPath_iff_of_injective (f:=SimpleGraph.Hom.ofLE hle) (fun _ _ h=>h)).mpr hp
  have he:coherenceTreePath G hG i j=p.map (SimpleGraph.Hom.ofLE hle):=
    (hG.existsUnique_path i j).unique (coherence_tree_path_isPath G hG i j) hmp
  refine ⟨p,hp,?_⟩
  rw [treePathMatrix,he]
  exact tree_product_map_of_le hle r p

/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_zero_edge_blocks_det {ι:Type*} [Fintype ι] [DecidableEq ι]
    (G:SimpleGraph ι) (hG:G.IsTree) (r:ι→ι→ℂ) {u v:ι} (h:G.Adj u v)
    (h₁:r u v=0) (h₂:r v u=0) :
    let P:=fun i=>(treeDeletedEdgeGraph G u v).Reachable u i
    let R:=treePathMatrix G hG r
    (∀ x,P x ∨ (treeDeletedEdgeGraph G u v).Reachable v x) ∧
    (∀ x,¬(P x ∧ (treeDeletedEdgeGraph G u v).Reachable v x)) ∧
    (∀ i j,P i→¬P j→R i j=0 ∧ R j i=0) ∧
    R.det=(R.toSquareBlockProp P).det*(R.toSquareBlockProp fun i=>¬P i).det := by
  dsimp only
  let P:=fun i=>(treeDeletedEdgeGraph G u v).Reachable u i
  let R:=treePathMatrix G hG r
  have hc:∀ i j,P i→¬P j→R i j=0 ∧ R j i=0:=by
    intro i j hi hj
    have hnot:¬(treeDeletedEdgeGraph G u v).Reachable i j:=fun hh=>hj (hi.trans hh)
    exact ⟨tree_path_zero_cross G hG r h₁ h₂ hnot,
      tree_path_zero_cross G hG r h₁ h₂ (fun hh=>hnot hh.symm)⟩
  obtain ⟨hu,hd⟩:=tree_deleted_two_components G hG h
  refine ⟨hu,hd,hc,?_⟩
  exact Matrix.twoBlockTriangular_det R P (fun i hi j hj=>(hc j i hj hi).2)


/-- Math Workspace anchor: h-6eba7bbb91f56f25。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_phase_actual_path_gauge {ι:Type*} [Fintype ι] [DecidableEq ι] (G:SimpleGraph ι)
    (hG:G.IsTree) (r:ι→ι→ℂ) (θ:ι→ℝ) :
    let d:=fun i=>phase (θ i)
    (∀ i j,treePathMatrix G hG (treeEdgeGauge d r) i j=phase (θ j-θ i)*treePathMatrix G hG r i j) ∧
    (∀ i j,‖treeEdgeGauge d r i j‖=‖r i j‖) ∧
    (treePathMatrix G hG (treeEdgeGauge d r)).det=(treePathMatrix G hG r).det ∧
    (∀ m:ℝ,IsGreatest ((fun R:Matrix ι ι ℂ=>R.det.re) '' treeCompletionSet G (treeEdgeGauge d r)) m ↔
      IsGreatest ((fun R:Matrix ι ι ℂ=>R.det.re) '' treeCompletionSet G r) m) := by
  dsimp only
  let d:=fun i=>phase (θ i)
  have hd:∀ i,‖d i‖=1:=fun i=>norm_phase _
  refine ⟨?_,tree_gauge_edge_norm r d hd,
    (tree_gauge_maximum_invariant G hG r d hd 0).1,fun m=>(tree_gauge_maximum_invariant G hG r d hd m).2⟩
  intro i j
  change treePathMatrix G hG (treeEdgeGauge d r) i j=_
  rw [tree_gauge_path_matrix G hG r d hd,finite_diagonal_gauge_entry]
  calc
    _=(conj (d i)*d j)*treePathMatrix G hG r i j:=by ring
    _=_:=by rw [show conj (d i)*d j=phase (θ j-θ i) from temporal_phase_difference _ _]

/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_zero_edge_split_complete {ι:Type*} [Fintype ι] [DecidableEq ι] (G:SimpleGraph ι)
    (hG:G.IsTree) (r:ι→ι→ℂ) (hr:∀ i j, G.Adj i j → r j i = conj (r i j))
    {u v:ι} (h:G.Adj u v) (hz:r u v=0) :
    let H:=treeDeletedEdgeGraph G u v
    let P:=fun i=>H.Reachable u i
    let R:=treePathMatrix G hG r
    (∀ x,P x∨H.Reachable v x) ∧ (∀ x,¬(P x ∧ H.Reachable v x)) ∧
    (∀ i j,P i→¬P j→R i j=0 ∧ R j i=0) ∧
    (∀ i j,(P i ∧ P j ∨ ¬P i ∧ ¬P j)→
      ∃ p:H.Walk i j,p.IsPath ∧ R i j=treeEdgeProduct r p) ∧
    R.det=(R.toSquareBlockProp P).det*(R.toSquareBlockProp fun i=>¬P i).det := by
  dsimp only
  have hz':r v u=0:=by rw [hr u v h,hz,map_zero]
  obtain ⟨hcover,hdisjoint,hcross,hdet⟩:=tree_zero_edge_blocks_det G hG r h hz hz'
  refine ⟨hcover,hdisjoint,hcross,?_,hdet⟩
  intro i j hij
  apply tree_path_internal_component G hG r
  rcases hij with ⟨hi,hj⟩|⟨hi,hj⟩
  · exact hi.symm.trans hj
  · exact ((hcover i).resolve_left hi).symm.trans ((hcover j).resolve_left hj)


/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_zero_edge_actual_block_diag {ι:Type*} [Fintype ι] [DecidableEq ι] (G:SimpleGraph ι)
    (hG:G.IsTree) (r:ι→ι→ℂ) (hr:∀ i j, G.Adj i j → r j i = conj (r i j))
    {u v:ι} (h:G.Adj u v) (hz:r u v=0) :
    let P:=fun i=>(treeDeletedEdgeGraph G u v).Reachable u i
    let R:=treePathMatrix G hG r
    Matrix.reindex (Equiv.sumCompl P).symm (Equiv.sumCompl P).symm R=
      Matrix.fromBlocks (R.toSquareBlockProp P) 0 0 (R.toSquareBlockProp fun i=>¬P i) := by
  dsimp only
  let P:=fun i=>(treeDeletedEdgeGraph G u v).Reachable u i
  let R:=treePathMatrix G hG r
  have hc:∀ i j,P i→¬P j→R i j=0 ∧ R j i=0:=(tree_zero_edge_split_complete G hG r hr h hz).2.2.1
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · simp [Matrix.reindex_apply,Matrix.toSquareBlockProp,Matrix.toBlock]
  · simp [Matrix.reindex_apply]
    exact (hc i j i.property j.property).1
  · simp [Matrix.reindex_apply]
    exact (hc j i j.property i.property).2
  · simp [Matrix.reindex_apply,Matrix.toSquareBlockProp,Matrix.toBlock]

/-- Math Workspace anchor: h-6eba7bbb91f56f25。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_gauge_supremum_invariant {ι:Type*} [Fintype ι] [DecidableEq ι]
    (G:SimpleGraph ι) (r:ι→ι→ℂ) (θ:ι→ℝ) :
    sSup ((fun R:Matrix ι ι ℂ=>R.det.re) '' treeCompletionSet G (treeEdgeGauge (fun i=>phase (θ i)) r))=
      sSup ((fun R:Matrix ι ι ℂ=>R.det.re) '' treeCompletionSet G r) := by
  rw [tree_gauge_completion_det_values G r _ (fun i=>norm_phase _)]


/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_deleted_component_unique_path_product {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree)
    (r:ι→ι→ℂ) {u v i j:ι} (hij:(treeDeletedEdgeGraph G u v).Reachable i j) :
    let H:=treeDeletedEdgeGraph G u v
    ∃! p:H.Path i j,treePathMatrix G hG r i j=treeEdgeProduct r p.1 := by
  dsimp only
  obtain ⟨p,hp,he⟩:=tree_path_internal_component G hG r hij
  have hacyc:(treeDeletedEdgeGraph G u v).IsAcyclic:=IsAcyclic.anti sdiff_le hG.isAcyclic
  exact ⟨⟨p,hp⟩,he,fun q _=>hacyc.path_unique q _⟩

/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_deleted_path_stays_component {ι:Type*} (G:SimpleGraph ι) (u v a i j:ι)
    (p:(treeDeletedEdgeGraph G u v).Walk i j) (hi:(treeDeletedEdgeGraph G u v).Reachable a i)
    (x:ι) (hx:x∈p.support) : (treeDeletedEdgeGraph G u v).Reachable a x :=
  hi.trans (p.takeUntil x hx).reachable


/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_edge_product_append {ι:Type*} {G:SimpleGraph ι} (r:ι→ι→ℂ)
    {i j k:ι} (p:G.Walk i j) (q:G.Walk j k) :
    treeEdgeProduct r (p.append q)=treeEdgeProduct r p*treeEdgeProduct r q := by
  induction p with
  | nil=>simp [treeEdgeProduct]
  | @cons u v w h p ih=> simp [SimpleGraph.Walk.cons_append,treeEdgeProduct,ih,mul_assoc]

/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_edge_product_reverse {ι:Type*} {G:SimpleGraph ι} (r:ι→ι→ℂ)
    (hr:∀ i j, G.Adj i j → r j i = conj (r i j)) {i j:ι} (p:G.Walk i j) :
    treeEdgeProduct r p.reverse=conj (treeEdgeProduct r p) := by
  induction p with
  | nil=>simp [treeEdgeProduct]
  | @cons u v w h p ih=>
    rw [SimpleGraph.Walk.reverse_cons,tree_edge_product_append,ih]
    change conj (treeEdgeProduct r p)*(r v u * 1)=conj (r u v*treeEdgeProduct r p)
    rw [hr u v h,mul_one,map_mul,mul_comm]

/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_path_matrix_hermitian {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree) (r:ι→ι→ℂ)
    (hr:∀ i j, G.Adj i j → r j i = conj (r i j)) : (treePathMatrix G hG r).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  have he:coherenceTreePath G hG i j=(coherenceTreePath G hG j i).reverse:=
    (hG.existsUnique_path i j).unique (coherence_tree_path_isPath G hG i j)
      (coherence_tree_path_isPath G hG j i).reverse
  change conj (treeEdgeProduct r (coherenceTreePath G hG j i))=treeEdgeProduct r (coherenceTreePath G hG i j)
  rw [he,tree_edge_product_reverse r hr]

/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
def treeEdgeDefect {ι:Type*} (G:SimpleGraph ι) (r:ι→ι→ℂ)
    (hr:∀ i j, G.Adj i j → r j i = conj (r i j)) : Sym2 ι→ℝ :=
  Sym2.lift ⟨fun i j=>if G.Adj i j then 1-‖r i j‖^2 else 1,by
    intro i j
    by_cases h:G.Adj i j
    · simp [h,h.symm,hr i j h]
    · have h':¬G.Adj j i:=fun hj=>h hj.symm
      simp [h,h']⟩

/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_edge_defect_val {ι:Type*} (G:SimpleGraph ι) (r:ι→ι→ℂ)
    (hr:∀ i j, G.Adj i j → r j i = conj (r i j)) {i j:ι} (h:G.Adj i j) :
    treeEdgeDefect G r hr s(i,j)=1-‖r i j‖^2 := by
  unfold treeEdgeDefect
  rw [Sym2.lift_mk]
  simp [h]

/-- Math Workspace anchor: h-6eba7bbb91f56f25。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_gauge_edge_defects {ι:Type*} (G:SimpleGraph ι) (r:ι→ι→ℂ)
    (hr:∀ i j, G.Adj i j → r j i = conj (r i j))
    (d:ι→ℂ) (hd:∀ i,‖d i‖=1)
    (hr':∀ i j,G.Adj i j→treeEdgeGauge d r j i=conj (treeEdgeGauge d r i j)) :
    treeEdgeDefect G (treeEdgeGauge d r) hr'=treeEdgeDefect G r hr := by
  funext e
  refine Sym2.inductionOn e ?_
  intro i j
  by_cases h:G.Adj i j
  · rw [tree_edge_defect_val G _ hr' h,tree_edge_defect_val G _ hr h,tree_gauge_edge_norm r d hd]
  · simp [treeEdgeDefect,Sym2.lift_mk,h]

/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_zero_edge_factor_erase {ι:Type*} [Fintype ι] (G:SimpleGraph ι) (r:ι→ι→ℂ)
    (hr:∀ i j, G.Adj i j → r j i = conj (r i j)) {u v:ι} (h:G.Adj u v) (hz:r u v=0) :
    (∏ e ∈ G.edgeFinset.erase s(u,v),treeEdgeDefect G r hr e)=
      ∏ e ∈ G.edgeFinset,treeEdgeDefect G r hr e := by
  apply Finset.prod_erase
  simp [tree_edge_defect_val G r hr h,hz]


/-- Math Workspace anchor: h-6eba7bbb91f56f25。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_gauge_reversal {ι:Type*} (G:SimpleGraph ι) (r:ι→ι→ℂ)
    (hr:∀ i j, G.Adj i j → r j i = conj (r i j))
    (d:ι→ℂ) (i j:ι) (h:G.Adj i j) :
    treeEdgeGauge d r j i=conj (treeEdgeGauge d r i j) := by
  unfold treeEdgeGauge
  rw [hr i j h,map_mul,map_mul,starRingEnd_self_apply]
  ring

/-- Math Workspace anchor: h-6eba7bbb91f56f25。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_gauge_edge_defect_product {ι:Type*} [Fintype ι]
    (G:SimpleGraph ι) (r:ι→ι→ℂ) (hr:∀ i j, G.Adj i j → r j i = conj (r i j))
    (θ:ι→ℝ) :
    let d:=fun i=>phase (θ i)
    (∏ e ∈ G.edgeFinset,treeEdgeDefect G (treeEdgeGauge d r) (tree_gauge_reversal G r hr d) e)=
      ∏ e ∈ G.edgeFinset,treeEdgeDefect G r hr e := by
  dsimp only
  rw [tree_gauge_edge_defects _ _ _ _ (fun _=>norm_phase _) _]


/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_deleted_edge_finset {ι:Type*} [Fintype ι] (G:SimpleGraph ι)
    {u v:ι} (h:G.Adj u v) :
    (treeDeletedEdgeGraph G u v).edgeFinset=G.edgeFinset.erase s(u,v) := by
  ext e
  rw [Finset.mem_erase,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeFinset,
    treeDeletedEdgeGraph,SimpleGraph.edgeSet_sdiff,SimpleGraph.edgeSet_fromEdgeSet]
  simp only [Set.mem_diff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨he,hn⟩
    refine ⟨?_,he⟩
    intro heq
    apply hn
    refine ⟨heq,?_⟩
    rw [heq]
    simpa using h.ne
  · rintro ⟨hne,he⟩
    exact ⟨he,fun hn=>hne hn.1⟩

/-- Math Workspace anchor: h-154d6b53298190b0。真实有限抽象树、路径积、删边分块及顶点相位合同。 -/
theorem tree_zero_edge_deleted_product {ι:Type*} [Fintype ι] (G:SimpleGraph ι) (r:ι→ι→ℂ)
    (hr:∀ i j, G.Adj i j → r j i = conj (r i j)) {u v:ι} (h:G.Adj u v) (hz:r u v=0) :
    (∏ e ∈ (treeDeletedEdgeGraph G u v).edgeFinset,treeEdgeDefect G r hr e)=
      ∏ e ∈ G.edgeFinset,treeEdgeDefect G r hr e := by
  rw [tree_deleted_edge_finset G h,tree_zero_edge_factor_erase G r hr h hz]

end MathLibrary.OpticalCoherence
