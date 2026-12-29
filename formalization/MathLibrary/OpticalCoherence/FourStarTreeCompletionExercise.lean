import MathLibrary.OpticalCoherence.FiniteTreeCompletionExamples
open Matrix SimpleGraph Set
open scoped Matrix ComplexConjugate ComplexOrder BigOperators
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

local instance (priority := high) treeStarFin4DecEq : DecidableEq (Fin 4) := Classical.decEq _

/-- Math Workspace anchor: h-897765fe7b719b63。真实四点星形树矩阵的精确原文习题及配答。 -/
def fourStar : SimpleGraph (Fin 4) where
  Adj i j := (i.val=0 ∧ j.val≠0) ∨ (j.val=0 ∧ i.val≠0)
  symm := by intro i j h;exact h.elim (fun h=>Or.inr h) (fun h=>Or.inl h)
  loopless := ⟨fun i h=>h.elim (fun h=>h.2 h.1) (fun h=>h.2 h.1)⟩

/-- Math Workspace anchor: h-897765fe7b719b63。真实四点星形树矩阵的精确原文习题及配答。 -/
theorem four_star_edges :
    fourStar.edgeFinset=({s((0:Fin 4),1),s((0:Fin 4),2),s((0:Fin 4),3)}:Finset (Sym2 (Fin 4))) := by
  ext e
  refine Sym2.inductionOn e ?_
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fourStar,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,Sym2.eq_iff,Fin.ext_iff,-Fin.val_eq_zero_iff]

/-- Math Workspace anchor: h-897765fe7b719b63。真实四点星形树矩阵的精确原文习题及配答。 -/
theorem four_star_connected : fourStar.Connected := by
  refine ⟨?_⟩
  intro i j
  have hc:∀ k:Fin 4,fourStar.Reachable 0 k:=by
    intro k
    by_cases h:k=0
    · subst k;exact .rfl
    · exact (show fourStar.Adj 0 k from Or.inl ⟨rfl,fun hk=>h (Fin.ext hk)⟩).reachable
  exact (hc i).symm.trans (hc j)

/-- Math Workspace anchor: h-897765fe7b719b63。真实四点星形树矩阵的精确原文习题及配答。 -/
theorem four_star_is_tree : fourStar.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨four_star_connected,?_⟩
  rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card,four_star_edges,Nat.card_eq_fintype_card]
  simp [Finset.card_insert_of_notMem,Fin.ext_iff,-Fin.val_eq_zero_iff]

/-- Math Workspace anchor: h-897765fe7b719b63。真实四点星形树矩阵的精确原文习题及配答。 -/
def fourStarData : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,1/2,Complex.I/2,-1/3;1/2,1,0,0;-Complex.I/2,0,1,0;-1/3,0,0,1]

/-- Math Workspace anchor: h-897765fe7b719b63。真实四点星形树矩阵的精确原文习题及配答。 -/
theorem four_star_data_conj (i j:Fin 4) (h:fourStar.Adj i j) :
    fourStarData j i=conj (fourStarData i j) := by
  have hne:=h.ne
  fin_cases i <;> fin_cases j
  all_goals first | exact False.elim (hne rfl) | skip
  all_goals apply Complex.ext <;> norm_num [fourStarData,Matrix.cons_val_two,Matrix.cons_val_three,Complex.div_re,Complex.div_im,Complex.conj_re,Complex.conj_im,Complex.mul_re,Complex.mul_im]

/-- Math Workspace anchor: h-897765fe7b719b63。真实四点星形树矩阵的精确原文习题及配答。 -/
theorem four_star_data_norm (i j:Fin 4) (h:fourStar.Adj i j) :
    ‖fourStarData i j‖<1 := by
  have hne:=h.ne
  fin_cases i <;> fin_cases j
  all_goals first | exact False.elim (hne rfl) | skip
  all_goals norm_num [fourStarData,Matrix.cons_val_two,Matrix.cons_val_three,norm_div]

/-- Math Workspace anchor: h-897765fe7b719b63。真实四点星形树矩阵的精确原文习题及配答。 -/
def fourStarPath : Matrix (Fin 4) (Fin 4) ℂ :=
  treePathMatrix fourStar four_star_is_tree fourStarData

/-- Math Workspace anchor: h-897765fe7b719b63。真实四点星形树矩阵的精确原文习题及配答。 -/
theorem four_star_path_entries :
    fourStarPath 1 2=Complex.I/4 ∧ fourStarPath 1 3= -1/6 ∧ fourStarPath 2 3=Complex.I/6 := by
  have h01:fourStar.Adj 0 1:=Or.inl ⟨rfl,by change (1:ℕ)≠0; decide⟩
  have h02:fourStar.Adj 0 2:=Or.inl ⟨rfl,by change (2:ℕ)≠0; decide⟩
  have h03:fourStar.Adj 0 3:=Or.inl ⟨rfl,by change (3:ℕ)≠0; decide⟩
  refine ⟨?_,?_,?_⟩
  · unfold fourStarPath
    rw [tree_example_two_step fourStar four_star_is_tree fourStarData h01.symm h02 (by norm_num [Fin.ext_iff,-Fin.val_eq_zero_iff])]
    norm_num [fourStarData,Matrix.cons_val_two,Matrix.cons_val_three]
    all_goals ring
  · unfold fourStarPath
    rw [tree_example_two_step fourStar four_star_is_tree fourStarData h01.symm h03 (by norm_num [Fin.ext_iff,-Fin.val_eq_zero_iff])]
    norm_num [fourStarData,Matrix.cons_val_two,Matrix.cons_val_three]
  · unfold fourStarPath
    rw [tree_example_two_step fourStar four_star_is_tree fourStarData h02.symm h03 (by norm_num [Fin.ext_iff,-Fin.val_eq_zero_iff])]
    norm_num [fourStarData,Matrix.cons_val_two,Matrix.cons_val_three]
    all_goals ring

/-- Math Workspace anchor: h-897765fe7b719b63。真实四点星形树矩阵的精确原文习题及配答。 -/
theorem four_star_actual_maximum : fourStarPath.PosDef ∧ fourStarPath∈treeCompletionSet fourStar fourStarData ∧
    fourStarPath.det=1/2 ∧
    ∀ R∈treeCompletionSet fourStar fourStarData,R.det.re≤(1:ℝ)/2 ∧ (R.det.re=1/2 ↔ R=fourStarPath) := by
  obtain ⟨hP,hmem,hdet,hmax⟩:=tree_path_maximum_determinant fourStar four_star_is_tree fourStarData
    four_star_data_conj four_star_data_norm
  change fourStarPath.det=_ at hdet
  have hE:fourStarPath.det=1/2:=by
    rw [hdet,four_star_edges]
    norm_num [Finset.prod_insert,Sym2.eq_iff,Fin.ext_iff,-Fin.val_eq_zero_iff]
    rw [tree_edge_defect_val fourStar fourStarData four_star_data_conj (Or.inl ⟨rfl,by change (1:ℕ)≠0; decide⟩ : fourStar.Adj 0 1),
      tree_edge_defect_val fourStar fourStarData four_star_data_conj (Or.inl ⟨rfl,by change (2:ℕ)≠0; decide⟩ : fourStar.Adj 0 2),
      tree_edge_defect_val fourStar fourStarData four_star_data_conj (Or.inl ⟨rfl,by change (3:ℕ)≠0; decide⟩ : fourStar.Adj 0 3)]
    norm_num [fourStarData,Matrix.cons_val_two,Matrix.cons_val_three,Complex.normSq_apply,Complex.div_re,Complex.div_im]
  refine ⟨hP,hmem,hE,?_⟩
  intro R hR
  have h:=hmax R hR
  change R.det.re≤fourStarPath.det.re ∧ (R.det.re=fourStarPath.det.re↔R=fourStarPath) at h
  rw [hE] at h
  simpa using h

/-- Math Workspace anchor: h-897765fe7b719b63。真实四点星形树矩阵的精确原文习题及配答。 -/
theorem four_star_source_exercise :
    fourStarPath 1 2=Complex.I/4 ∧ fourStarPath 1 3= -1/6 ∧
    fourStarPath 2 3=Complex.I/6 ∧ fourStarPath.IsHermitian ∧ fourStarPath.PosDef ∧
    fourStarPath∈treeCompletionSet fourStar fourStarData ∧ fourStarPath.det=1/2 ∧
    ∀ R∈treeCompletionSet fourStar fourStarData,
      R.det.re≤(1:ℝ)/2 ∧ (R.det.re=1/2 ↔ R=fourStarPath) := by
  obtain ⟨h1,h2,h3⟩:=four_star_path_entries
  obtain ⟨hP,hMem,hDet,hMax⟩:=four_star_actual_maximum
  exact ⟨h1,h2,h3,hP.isHermitian,hP,hMem,hDet,hMax⟩

end MathLibrary.OpticalCoherence
