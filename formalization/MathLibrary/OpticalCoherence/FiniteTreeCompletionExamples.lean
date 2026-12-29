import MathLibrary.OpticalCoherence.TreeLocalPrecision
import MathLibrary.OpticalCoherence.TrianglePSDExamples
import Mathlib.Combinatorics.SimpleGraph.Hasse

open Matrix SimpleGraph Set
open scoped Matrix ComplexConjugate ComplexOrder BigOperators
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

local instance (priority := high) treeExamplesFin4DecEq : DecidableEq (Fin 4) := Classical.decEq _

/-- Math Workspace anchor: h-6f819d8d7c6a1169。真实有限复Hermitian矩阵链的精确原文数值结论。 -/
theorem tree_example_two_step {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree) (r:ι→ι→ℂ)
    {i j k:ι} (hij:G.Adj i j) (hjk:G.Adj j k) (hik:i≠k) :
    treePathMatrix G hG r i k=r i j*r j k := by
  let p:G.Walk i k:=.cons hij (.cons hjk .nil)
  have hp:p.IsPath:=by simp [p,SimpleGraph.Walk.cons_isPath_iff,hij.ne,hjk.ne,hik]
  have he:coherenceTreePath G hG i k=p:=
    (hG.existsUnique_path i k).unique (coherence_tree_path_isPath G hG i k) hp
  rw [treePathMatrix,he]
  simp [p,treeEdgeProduct]

/-- Math Workspace anchor: h-6f819d8d7c6a1169。真实有限复Hermitian矩阵链的精确原文数值结论。 -/
theorem tree_example_three_step {ι:Type*} (G:SimpleGraph ι) (hG:G.IsTree) (r:ι→ι→ℂ)
    {i j k l:ι} (hij:G.Adj i j) (hjk:G.Adj j k) (hkl:G.Adj k l)
    (hik:i≠k) (hil:i≠l) (hjl:j≠l) :
    treePathMatrix G hG r i l=r i j*r j k*r k l := by
  let p:G.Walk i l:=.cons hij (.cons hjk (.cons hkl .nil))
  have hp:p.IsPath:=by simp [p,SimpleGraph.Walk.cons_isPath_iff,hij.ne,hjk.ne,hkl.ne,hik,hil,hjl]
  have he:coherenceTreePath G hG i l=p:=
    (hG.existsUnique_path i l).unique (coherence_tree_path_isPath G hG i l) hp
  rw [treePathMatrix,he]
  simp [p,treeEdgeProduct,mul_assoc]

/-- Math Workspace anchor: h-6f819d8d7c6a1169。真实有限复Hermitian矩阵链的精确原文数值结论。 -/
def fourChain : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4

/-- Math Workspace anchor: h-6f819d8d7c6a1169。真实有限复Hermitian矩阵链的精确原文数值结论。 -/
theorem four_chain_edges :
    fourChain.edgeFinset=({s((0:Fin 4),1),s((1:Fin 4),2),s((2:Fin 4),3)}:Finset (Sym2 (Fin 4))) := by
  ext e
  refine Sym2.inductionOn e ?_
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fourChain,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,SimpleGraph.pathGraph_adj,Sym2.eq_iff,Fin.ext_iff]

/-- Math Workspace anchor: h-6f819d8d7c6a1169。真实有限复Hermitian矩阵链的精确原文数值结论。 -/
theorem four_chain_is_tree : fourChain.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.pathGraph_connected 3,?_⟩
  rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card,four_chain_edges,Nat.card_eq_fintype_card]
  simp [Finset.card_insert_of_notMem,Fin.ext_iff,-Fin.val_eq_zero_iff]

/-- Math Workspace anchor: h-6f819d8d7c6a1169。真实有限复Hermitian矩阵链的精确原文数值结论。 -/
def fourChainData : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,1/2,0,0;1/2,1,Complex.I/3,0;0,-Complex.I/3,1,-1/4;0,0,-1/4,1]

/-- Math Workspace anchor: h-6f819d8d7c6a1169。真实有限复Hermitian矩阵链的精确原文数值结论。 -/
theorem four_chain_data_conj (i j:Fin 4) (h:fourChain.Adj i j) :
    fourChainData j i=conj (fourChainData i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [fourChain,SimpleGraph.pathGraph_adj] at h
  all_goals apply Complex.ext <;> norm_num [fourChainData,Matrix.cons_val_two,Matrix.cons_val_three,Complex.div_re,Complex.div_im,Complex.conj_re,Complex.conj_im,Complex.mul_re,Complex.mul_im]

/-- Math Workspace anchor: h-6f819d8d7c6a1169。真实有限复Hermitian矩阵链的精确原文数值结论。 -/
theorem four_chain_data_norm (i j:Fin 4) (h:fourChain.Adj i j) :
    ‖fourChainData i j‖<1 := by
  fin_cases i <;> fin_cases j <;>
    simp [fourChain,SimpleGraph.pathGraph_adj] at h
  all_goals norm_num [fourChainData,Matrix.cons_val_two,Matrix.cons_val_three,norm_div]

/-- Math Workspace anchor: h-6f819d8d7c6a1169。真实有限复Hermitian矩阵链的精确原文数值结论。 -/
def fourChainPath : Matrix (Fin 4) (Fin 4) ℂ :=
  treePathMatrix fourChain four_chain_is_tree fourChainData

/-- Math Workspace anchor: h-6f819d8d7c6a1169。真实有限复Hermitian矩阵链的精确原文数值结论。 -/
theorem four_chain_path_entries :
    fourChainPath 0 2=Complex.I/6 ∧
    fourChainPath 1 3= -Complex.I/12 ∧
    fourChainPath 0 3= -Complex.I/24 := by
  have h01:fourChain.Adj 0 1:=by norm_num [fourChain,SimpleGraph.pathGraph_adj]
  have h12:fourChain.Adj 1 2:=by norm_num [fourChain,SimpleGraph.pathGraph_adj]
  have h23:fourChain.Adj 2 3:=by norm_num [fourChain,SimpleGraph.pathGraph_adj]
  refine ⟨?_,?_,?_⟩
  · unfold fourChainPath
    rw [tree_example_two_step fourChain four_chain_is_tree fourChainData h01 h12 (by norm_num [Fin.ext_iff,-Fin.val_eq_zero_iff])]
    norm_num [fourChainData,Matrix.cons_val_two,Matrix.cons_val_three]
    ring
  · unfold fourChainPath
    rw [tree_example_two_step fourChain four_chain_is_tree fourChainData h12 h23 (by norm_num [Fin.ext_iff,-Fin.val_eq_zero_iff])]
    norm_num [fourChainData,Matrix.cons_val_two,Matrix.cons_val_three]
    ring
  · unfold fourChainPath
    rw [tree_example_three_step fourChain four_chain_is_tree fourChainData h01 h12 h23 (by norm_num [Fin.ext_iff,-Fin.val_eq_zero_iff]) (by norm_num [Fin.ext_iff,-Fin.val_eq_zero_iff]) (by norm_num [Fin.ext_iff,-Fin.val_eq_zero_iff])]
    norm_num [fourChainData,Matrix.cons_val_two,Matrix.cons_val_three]
    ring

/-- Math Workspace anchor: h-6f819d8d7c6a1169。真实有限复Hermitian矩阵链的精确原文数值结论。 -/
theorem four_chain_actual_maximum : fourChainPath.PosDef ∧ fourChainPath∈treeCompletionSet fourChain fourChainData ∧
    fourChainPath.det=5/8 ∧
    ∀ R∈treeCompletionSet fourChain fourChainData,R.det.re≤(5:ℝ)/8 ∧ (R.det.re=5/8 ↔ R=fourChainPath) := by
  obtain ⟨hP,hmem,hdet,hmax⟩:=tree_path_maximum_determinant fourChain four_chain_is_tree fourChainData
    four_chain_data_conj four_chain_data_norm
  change fourChainPath.det=_ at hdet
  have hE:fourChainPath.det=5/8:=by
    rw [hdet,four_chain_edges]
    norm_num [Finset.prod_insert,Sym2.eq_iff,Fin.ext_iff,-Fin.val_eq_zero_iff]
    rw [tree_edge_defect_val fourChain fourChainData four_chain_data_conj (by norm_num [fourChain,SimpleGraph.pathGraph_adj] : fourChain.Adj 0 1),
      tree_edge_defect_val fourChain fourChainData four_chain_data_conj (by norm_num [fourChain,SimpleGraph.pathGraph_adj] : fourChain.Adj 1 2),
      tree_edge_defect_val fourChain fourChainData four_chain_data_conj (by norm_num [fourChain,SimpleGraph.pathGraph_adj] : fourChain.Adj 2 3)]
    norm_num [fourChainData,Matrix.cons_val_two,Matrix.cons_val_three,Complex.normSq_apply,Complex.div_re,Complex.div_im]
  refine ⟨hP,hmem,hE,?_⟩
  intro R hR
  have h:=hmax R hR
  change R.det.re≤fourChainPath.det.re ∧ (R.det.re=fourChainPath.det.re↔R=fourChainPath) at h
  rw [hE] at h
  simpa using h

/-- Math Workspace anchor: h-00bf5caff6482c03。真实有限复Hermitian矩阵链的精确原文数值结论。 -/
def fourChainInverseExpected : Matrix (Fin 4) (Fin 4) ℂ :=
  !![4/3,-2/3,0,0;-2/3,35/24,-3*Complex.I/8,0;0,3*Complex.I/8,143/120,4/15;0,0,4/15,16/15]

/-- Math Workspace anchor: h-00bf5caff6482c03。真实有限复Hermitian矩阵链的精确原文数值结论。 -/
theorem four_chain_actual_inverse :
    fourChainPath⁻¹=fourChainInverseExpected := by
  unfold fourChainPath
  rw [tree_precision_actual_inverse fourChain four_chain_is_tree fourChainData four_chain_data_conj four_chain_data_norm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [treePrecisionMatrix,treePrecisionDiag,treePrecisionOff,treeLocalWeight,treeLocalGap,
      fourChainInverseExpected,fourChainData,fourChain,SimpleGraph.pathGraph_adj,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,-Fin.val_eq_zero_iff,
      Complex.normSq_apply,Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im]

/-- Math Workspace anchor: h-6f819d8d7c6a1169。真实有限复Hermitian矩阵链的精确原文数值结论。 -/
theorem four_chain_source_example :
    fourChainPath 0 2=Complex.I/6 ∧ fourChainPath 1 3= -Complex.I/12 ∧ fourChainPath 0 3= -Complex.I/24 ∧
    fourChainPath.det=5/8 ∧ fourChainPath⁻¹ 0 2=0 ∧ fourChainPath⁻¹ 1 3=0 ∧
    fourChainPath⁻¹ 0 3=0 ∧ fourChainPath⁻¹ 1 2= -3*Complex.I/8 := by
  obtain ⟨h1,h2,h3⟩:=four_chain_path_entries
  rw [four_chain_actual_inverse]
  exact ⟨h1,h2,h3,four_chain_actual_maximum.2.2.1,rfl,rfl,rfl,rfl⟩


/-- Math Workspace anchor: h-e4534637e24d1d45。真实有限复Hermitian矩阵链的精确原文数值结论。 -/
theorem three_chain_half_psd (c:ℝ) :
    (triangleMatrix (1/2) (1/2) (c:ℂ)).PosSemidef ↔ -(1/2:ℝ)≤c ∧ c≤1 := by
  rw [triangle_psd_disk]
  have hc:(c:ℂ)-(1/2)*(1/2)=((c-1/4:ℝ):ℂ):=by push_cast;ring
  rw [hc,Complex.norm_real,Real.norm_eq_abs]
  have hn:‖(1/2:ℂ)‖=1/2:=by norm_num [norm_div]
  rw [hn]
  have hs:Real.sqrt ((1-(1/2:ℝ)^2)*(1-(1/2:ℝ)^2))=3/4:=by
    rw [show (1-(1/2:ℝ)^2)*(1-(1/2:ℝ)^2)=(3/4:ℝ)^2 by norm_num,Real.sqrt_sq_eq_abs]
    norm_num
  rw [hs,abs_le]
  norm_num
  intro h
  constructor <;> intro hh <;> linarith

/-- Math Workspace anchor: h-e4534637e24d1d45。真实有限复Hermitian矩阵链的精确原文数值结论。 -/
theorem three_chain_half_determinant (c:ℂ) :
    (triangleMatrix (1/2) (1/2) c).det=((9/16-Complex.normSq (c-1/4):ℝ):ℂ) := by
  rw [triangle_det_residual_identity]
  have h:Complex.normSq (1/2:ℂ)=1/4:=by norm_num [Complex.normSq_apply,Complex.div_re,Complex.div_im]
  rw [h,show (1/2:ℂ)*(1/2)=1/4 by norm_num]
  norm_num

/-- Math Workspace anchor: h-e4534637e24d1d45。真实有限复Hermitian矩阵链的精确原文数值结论。 -/
theorem three_chain_half_maximum_unique :
    (triangleMatrix (1/2) (1/2) (1/4)).PosDef ∧
    (∀ c:ℂ,(triangleMatrix (1/2) (1/2) c).det.re≤9/16) ∧
    (∀ c:ℂ,(triangleMatrix (1/2) (1/2) c).det.re=9/16 ↔ c=1/4) := by
  have hn:‖(1/2:ℂ)‖<1:=by norm_num [norm_div]
  obtain ⟨hp,hd,hb,he⟩:=triangle_determinant_max_unique (1/2) (1/2) hn hn
  have hnSq:Complex.normSq (1/2:ℂ)=1/4:=by norm_num [Complex.normSq_apply,Complex.div_re,Complex.div_im]
  rw [hnSq] at hb he
  norm_num at hp hb he
  exact ⟨hp,hb,he⟩

/-- Math Workspace anchor: h-e4534637e24d1d45。真实有限复Hermitian矩阵链的精确原文数值结论。 -/
theorem three_chain_half_source_exercise :
    (triangleMatrix (1/2) (1/2) 0).PosSemidef ∧
    (triangleMatrix (1/2) (1/2) (1/4)).PosSemidef ∧
    (triangleMatrix (1/2) (1/2) 1).PosSemidef ∧
    (triangleMatrix (1/2) (1/2) 0).det=1/2 ∧
    (triangleMatrix (1/2) (1/2) (1/4)).det=9/16 ∧
    (triangleMatrix (1/2) (1/2) 1).det=0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa using (three_chain_half_psd 0).mpr (by norm_num)
  · exact three_chain_half_maximum_unique.1.posSemidef
  · simpa using (three_chain_half_psd 1).mpr (by norm_num)
  all_goals rw [three_chain_half_determinant]
  all_goals norm_num [Complex.normSq_apply,Complex.div_re,Complex.div_im,Complex.sub_re,Complex.sub_im]

end MathLibrary.OpticalCoherence
