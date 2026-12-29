import MathLibrary.OpticalCoherence.ComplexDiskIntersection
import MathLibrary.OpticalCoherence.SchurMaximumCompletion
import MathLibrary.OpticalCoherence.TrianglePSD

open Matrix Complex
open scoped ComplexConjugate ComplexOrder Matrix
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
def fourCycleMatrix (a b c d x y:ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,a,x,conj d;conj a,1,b,y;conj x,conj b,1,c;d,conj y,conj c,1]

/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
def fourCycleA (x:ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1,x;conj x,1]
/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
def fourCycleB (a b:ℂ) : Matrix (Fin 2) (Fin 1) ℂ := !![a;conj b]
/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
def fourCycleC (c d:ℂ) : Matrix (Fin 2) (Fin 1) ℂ := !![conj d;c]
/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
def fourCycleD : Matrix (Fin 1) (Fin 1) ℂ := !![1]

/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
def fourCycleIndex : Fin 2 ⊕ (Fin 1 ⊕ Fin 1) ≃ Fin 4 where
  toFun:=Sum.elim ![0,2] (Sum.elim ![1] ![3])
  invFun:=![Sum.inl 0,Sum.inr (Sum.inl 0),Sum.inl 1,Sum.inr (Sum.inr 0)]
  left_inv:=by
    intro i
    rcases i with i|i
    · fin_cases i <;> rfl
    · rcases i with i|i <;> fin_cases i <;> rfl
  right_inv:=by intro i;fin_cases i <;> rfl

/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
def fourCycleTriIndex : Fin 2 ⊕ Fin 1 ≃ Fin 3 where
  toFun:=Sum.elim ![0,2] ![1]
  invFun:=![Sum.inl 0,Sum.inr 0,Sum.inl 1]
  left_inv:=by
    intro i
    rcases i with i|i <;> fin_cases i <;> rfl
  right_inv:=by intro i;fin_cases i <;> rfl

/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
theorem four_cycle_block_reindex (a b c d x y:ℂ) :
    (fourCycleMatrix a b c d x y).submatrix fourCycleIndex fourCycleIndex =
      threeBlockMatrix (fourCycleA x) (fourCycleB a b) (fourCycleC c d) fourCycleD fourCycleD (!![y]) := by
  ext i j
  rcases i with i|(i|i) <;> rcases j with j|(j|j) <;> fin_cases i <;> fin_cases j <;>
    simp [fourCycleMatrix,fourCycleA,fourCycleB,fourCycleC,fourCycleD,threeBlockMatrix,fourCycleIndex,
      Matrix.submatrix,Matrix.conjTranspose_apply]

/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
theorem four_cycle_left_reindex (a b x:ℂ) :
    (triangleMatrix a b x).submatrix fourCycleTriIndex fourCycleTriIndex =
      Matrix.fromBlocks (fourCycleA x) (fourCycleB a b) (fourCycleB a b)ᴴ fourCycleD := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp [triangleMatrix,fourCycleA,fourCycleB,fourCycleD,fourCycleTriIndex,
      Matrix.submatrix,Matrix.conjTranspose_apply]

/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
theorem four_cycle_right_reindex (c d x:ℂ) :
    (triangleMatrix (conj d) (conj c) x).submatrix fourCycleTriIndex fourCycleTriIndex =
      Matrix.fromBlocks (fourCycleA x) (fourCycleC c d) (fourCycleC c d)ᴴ fourCycleD := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp [triangleMatrix,fourCycleA,fourCycleC,fourCycleD,fourCycleTriIndex,
      Matrix.submatrix,Matrix.conjTranspose_apply]

/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
theorem four_cycle_left_triangle (a b c d x y:ℂ) :
    (fourCycleMatrix a b c d x y).submatrix (![0,1,2]:Fin 3→Fin 4) ![0,1,2] =
      triangleMatrix a b x := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
theorem four_cycle_right_triangle (a b c d x y:ℂ) :
    (fourCycleMatrix a b c d x y).submatrix (![0,3,2]:Fin 3→Fin 4) ![0,3,2] =
      triangleMatrix (conj d) (conj c) x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fourCycleMatrix,triangleMatrix,Matrix.submatrix]

/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
theorem four_cycle_pd_reindex {I J:Type*} [Fintype I] [Fintype J]
    (M:Matrix I I ℂ) (e:J ≃ I) : (M.submatrix e e).PosDef↔M.PosDef := by
  constructor
  · intro h
    have hh:=positive_definite_principal _ h e.symm e.symm.injective
    simpa [Matrix.submatrix_submatrix,Function.comp_def] using hh
  · intro h
    exact positive_definite_principal _ h e e.injective

/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
theorem four_cycle_fixed_x_psd (a b c d x:ℂ) :
    (∃ y:ℂ,(fourCycleMatrix a b c d x y).PosSemidef) ↔
      (triangleMatrix a b x).PosSemidef ∧ (triangleMatrix (conj d) (conj c) x).PosSemidef := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨?_,?_⟩
    · rw [←four_cycle_left_triangle a b c d x y]
      exact hy.submatrix _
    · rw [←four_cycle_right_triangle a b c d x y]
      exact hy.submatrix _
  · rintro ⟨hl,hr⟩
    have hleft:=hl.submatrix fourCycleTriIndex
    have hright:=hr.submatrix fourCycleTriIndex
    rw [four_cycle_left_reindex] at hleft
    rw [four_cycle_right_reindex] at hright
    obtain ⟨F',hF⟩:=glue_psd_three_block _ _ _ _ _ hleft hright
    let y:=F' 0 0
    have he : F'=!![y] := by
      ext i j
      fin_cases i
      fin_cases j
      rfl
    refine ⟨y,(Matrix.posSemidef_submatrix_equiv fourCycleIndex).mp ?_⟩
    rw [four_cycle_block_reindex,←he]
    exact hF

/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
theorem four_cycle_fixed_x_pd (a b c d x:ℂ) :
    (∃ y:ℂ,(fourCycleMatrix a b c d x y).PosDef) ↔
      (triangleMatrix a b x).PosDef ∧ (triangleMatrix (conj d) (conj c) x).PosDef := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨?_,?_⟩
    · rw [←four_cycle_left_triangle a b c d x y]
      exact positive_definite_principal _ hy _ (by decide)
    · rw [←four_cycle_right_triangle a b c d x y]
      exact positive_definite_principal _ hy _ (by decide)
  · rintro ⟨hl,hr⟩
    have hleft:=positive_definite_principal _ hl fourCycleTriIndex fourCycleTriIndex.injective
    have hright:=positive_definite_principal _ hr fourCycleTriIndex fourCycleTriIndex.injective
    rw [four_cycle_left_reindex] at hleft
    rw [four_cycle_right_reindex] at hright
    let F':=schurCenter (fourCycleA x) (fourCycleB a b) (fourCycleC c d)
    have hF:=schur_center_posdef _ _ _ _ _ hleft hright
    let y:=F' 0 0
    have he : F'=!![y] := by
      ext i j
      fin_cases i
      fin_cases j
      rfl
    refine ⟨y,(four_cycle_pd_reindex _ fourCycleIndex).mp ?_⟩
    rw [four_cycle_block_reindex,←he]
    exact hF

/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
def fourCycleRadius (a b:ℂ) : ℝ := Real.sqrt ((1-‖a‖^2)*(1-‖b‖^2))

/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
theorem four_cycle_psd_disks (a b c d x:ℂ) (ha:‖a‖≤1) (hb:‖b‖≤1) (hc:‖c‖≤1) (hd:‖d‖≤1) :
    (∃ y:ℂ,(fourCycleMatrix a b c d x y).PosSemidef) ↔
      ‖x-a*b‖≤fourCycleRadius a b ∧ ‖x-conj (c*d)‖≤fourCycleRadius c d := by
  rw [four_cycle_fixed_x_psd,triangle_psd_disk,triangle_psd_disk]
  simp [fourCycleRadius,ha,hb,hc,hd,map_mul,mul_comm (1-‖d‖^2) (1-‖c‖^2),mul_comm (conj d) (conj c)]

/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
theorem four_cycle_pd_disks (a b c d x:ℂ) (ha:‖a‖<1) (hb:‖b‖<1) (hc:‖c‖<1) (hd:‖d‖<1) :
    (∃ y:ℂ,(fourCycleMatrix a b c d x y).PosDef) ↔
      ‖x-a*b‖<fourCycleRadius a b ∧ ‖x-conj (c*d)‖<fourCycleRadius c d := by
  rw [four_cycle_fixed_x_pd,triangle_posdef_disk _ _ _ ha hb,
    triangle_posdef_disk _ _ _ (by simpa using hd) (by simpa using hc)]
  simp [fourCycleRadius,map_mul,mul_comm (1-‖d‖^2) (1-‖c‖^2),mul_comm (conj d) (conj c)]

/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
theorem four_cycle_psd_iff_center_distance (a b c d:ℂ) (ha:‖a‖≤1) (hb:‖b‖≤1) (hc:‖c‖≤1) (hd:‖d‖≤1) :
    (∃ x y:ℂ,(fourCycleMatrix a b c d x y).PosSemidef) ↔
      ‖a*b-conj (c*d)‖≤fourCycleRadius a b+fourCycleRadius c d := by
  simp only [four_cycle_psd_disks _ _ _ _ _ ha hb hc hd]
  exact complex_disk_intersection_closed _ _ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
theorem four_cycle_pd_iff_center_distance (a b c d:ℂ) (ha:‖a‖<1) (hb:‖b‖<1) (hc:‖c‖<1) (hd:‖d‖<1) :
    (∃ x y:ℂ,(fourCycleMatrix a b c d x y).PosDef) ↔
      ‖a*b-conj (c*d)‖<fourCycleRadius a b+fourCycleRadius c d := by
  have hp:0<fourCycleRadius a b := by
    unfold fourCycleRadius
    apply Real.sqrt_pos_of_pos
    apply mul_pos <;> nlinarith [norm_nonneg a,norm_nonneg b]
  have hq:0<fourCycleRadius c d := by
    unfold fourCycleRadius
    apply Real.sqrt_pos_of_pos
    apply mul_pos <;> nlinarith [norm_nonneg c,norm_nonneg d]
  simp only [four_cycle_pd_disks _ _ _ _ _ ha hb hc hd]
  exact complex_disk_intersection_open _ _ _ _ hp hq

/-- Math Workspace anchor: h-5fc1a5c29a20aae1。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
theorem four_cycle_psd_edges_bound (a b c d x y:ℂ) (h:(fourCycleMatrix a b c d x y).PosSemidef) :
    ‖a‖≤1 ∧ ‖b‖≤1 ∧ ‖c‖≤1 ∧ ‖d‖≤1 := by
  have hs:=(four_cycle_fixed_x_psd a b c d x).mp ⟨y,h⟩
  have hl:=(triangle_psd_disk a b x).mp hs.1
  have hr:=(triangle_psd_disk (conj d) (conj c) x).mp hs.2
  exact ⟨hl.1,hl.2.1,by simpa using hr.2.1,by simpa using hr.1⟩

/-- Math Workspace anchor: h-d4140fbd7964c01c。实际有限四阶复 Hermitian 矩阵及复圆盘。 -/
theorem four_cycle_tangent (a b c d:ℂ) (ha:‖a‖<1) (hb:‖b‖<1) (hc:‖c‖<1) (hd:‖d‖<1)
    (ht:‖a*b-conj (c*d)‖=fourCycleRadius a b+fourCycleRadius c d) :
    (∃! x:ℂ, ∃ y:ℂ,(fourCycleMatrix a b c d x y).PosSemidef) ∧
      ∀ x y:ℂ, (fourCycleMatrix a b c d x y).PosSemidef →
        (triangleMatrix a b x).det=0 ∧ (triangleMatrix (conj d) (conj c) x).det=0 ∧
        (fourCycleMatrix a b c d x y).det=0 := by
  have hp:0<fourCycleRadius a b := by
    unfold fourCycleRadius
    apply Real.sqrt_pos_of_pos
    apply mul_pos <;> nlinarith [norm_nonneg a,norm_nonneg b]
  have hq:0<fourCycleRadius c d := by
    unfold fourCycleRadius
    apply Real.sqrt_pos_of_pos
    apply mul_pos <;> nlinarith [norm_nonneg c,norm_nonneg d]
  refine ⟨?_,?_⟩
  · simpa only [four_cycle_psd_disks _ _ _ _ _ ha.le hb.le hc.le hd.le] using
      complex_disk_tangent_unique (a*b) (conj (c*d)) _ _ hp hq ht
  · intro x y hR
    have hdisks:=(four_cycle_psd_disks a b c d x ha.le hb.le hc.le hd.le).mp ⟨y,hR⟩
    have hh:=norm_add_le (a*b-x) (x-conj (c*d))
    rw [sub_add_sub_cancel,norm_sub_rev (a*b) x,ht] at hh
    have h1:‖x-a*b‖=fourCycleRadius a b:=le_antisymm hdisks.1 (by linarith [hdisks.2])
    have h2:‖x-conj (c*d)‖=fourCycleRadius c d:=le_antisymm hdisks.2 (by linarith [hdisks.1])
    have htri:=(four_cycle_fixed_x_psd a b c d x).mp ⟨y,hR⟩
    have hn1:¬(triangleMatrix a b x).PosDef := by
      rw [triangle_posdef_disk _ _ _ ha hb,←fourCycleRadius,h1]
      exact lt_irrefl _
    have hn2:¬(triangleMatrix (conj d) (conj c) x).PosDef := by
      rw [triangle_posdef_disk _ _ _ (by simpa using hd) (by simpa using hc)]
      have he:‖x-conj d*conj c‖=Real.sqrt ((1-‖conj d‖^2)*(1-‖conj c‖^2)) := by
        simpa [fourCycleRadius,map_mul,mul_comm (conj d) (conj c),mul_comm (1-‖d‖^2) (1-‖c‖^2)] using h2
      exact not_lt_of_ge he.ge
    have hn3:¬(fourCycleMatrix a b c d x y).PosDef := by
      intro hpR
      have hh:=(four_cycle_pd_iff_center_distance a b c d ha hb hc hd).mp ⟨x,y,hpR⟩
      rw [ht] at hh
      exact lt_irrefl _ hh
    have hz {J:Type} [Fintype J] (R:Matrix J J ℂ) (h:R.PosSemidef) (hn:¬R.PosDef) : R.det=0 := by
      by_contra hne
      exact hn (psd_nonzero_det_posdef _ h hne)
    refine ⟨?_,?_,?_⟩
    · exact (det_decEq_independent _ _ _).trans (hz _ htri.1 hn1)
    · exact (det_decEq_independent _ _ _).trans (hz _ htri.2 hn2)
    · exact (det_decEq_independent _ _ _).trans (hz _ hR hn3)

end MathLibrary.OpticalCoherence
