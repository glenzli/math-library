import MathLibrary.OpticalCoherence.PSDDeterminantOrder

open Matrix Complex
open scoped ComplexConjugate ComplexOrder Matrix
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

variable {S U V:Type*} [Fintype S] [Fintype U] [Fintype V]

/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
def schurResidual (A:Matrix S S ℂ) (B:Matrix S U ℂ) (D:Matrix U U ℂ) :=
  D-Bᴴ*A⁻¹*B

omit [Fintype S] [Fintype U] in
/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_positive_principal (A:Matrix S S ℂ) (B:Matrix S U ℂ) (D:Matrix U U ℂ)
    (h:(Matrix.fromBlocks A B Bᴴ D).PosDef) : A.PosDef := by
  exact positive_definite_principal _ h Sum.inl Sum.inl_injective

/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_psd_iff_actual (A:Matrix S S ℂ) (B:Matrix S U ℂ) (D:Matrix U U ℂ) (hA:A.PosDef) :
    (Matrix.fromBlocks A B Bᴴ D).PosSemidef ↔ (schurResidual A B D).PosSemidef := by
  classical
  letI := hA.isUnit.invertible
  exact Matrix.PosDef.fromBlocks₁₁ B D hA

/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_det_actual (A:Matrix S S ℂ) (B:Matrix S U ℂ) (D:Matrix U U ℂ) (hA:A.PosDef) :
    (Matrix.fromBlocks A B Bᴴ D).det=A.det*(schurResidual A B D).det := by
  classical
  letI:=hA.isUnit.invertible
  rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv]
  rfl

/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_residual_positive (A:Matrix S S ℂ) (B:Matrix S U ℂ) (D:Matrix U U ℂ)
    (h:(Matrix.fromBlocks A B Bᴴ D).PosDef) : (schurResidual A B D).PosDef := by
  have hA:=schur_positive_principal A B D h
  have hp := (schur_psd_iff_actual A B D hA).mp h.posSemidef
  apply psd_nonzero_det_posdef _ hp
  intro hz
  have hdet:=schur_det_actual A B D hA
  rw [hz,mul_zero] at hdet
  exact (ne_of_gt h.det_pos) hdet

/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
def schurCenter (A:Matrix S S ℂ) (B:Matrix S U ℂ) (C:Matrix S V ℂ) : Matrix U V ℂ :=
  Bᴴ*A⁻¹*C

/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
def schurCross (A:Matrix S S ℂ) (B:Matrix S U ℂ) (C:Matrix S V ℂ) (F':Matrix U V ℂ) :=
  F'-schurCenter A B C

omit [Fintype U] [Fintype V] in
/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_three_block_residual (A:Matrix S S ℂ) (B:Matrix S U ℂ) (C:Matrix S V ℂ)
    (D:Matrix U U ℂ) (E':Matrix V V ℂ) (F':Matrix U V ℂ) (hA:A.PosDef) :
    schurResidual A (Matrix.fromCols B C) (Matrix.fromBlocks D F' F'ᴴ E') =
      Matrix.fromBlocks (schurResidual A B D) (schurCross A B C F')
        (schurCross A B C F')ᴴ (schurResidual A C E') := by
  classical
  unfold schurResidual schurCross schurCenter
  rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromRows_mul,
    Matrix.fromRows_mul_fromCols,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul,hA.isHermitian.inv.eq,Matrix.conjTranspose_conjTranspose]
  rw [Matrix.mul_assoc Cᴴ A⁻¹ B]
  ext i j
  cases i <;> cases j <;> rfl

/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
def secondSchurResidual (A:Matrix S S ℂ) (B:Matrix S U ℂ) (C:Matrix S V ℂ)
    (D:Matrix U U ℂ) (E':Matrix V V ℂ) (F':Matrix U V ℂ) : Matrix V V ℂ :=
  schurResidual (schurResidual A B D) (schurCross A B C F') (schurResidual A C E')

/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_three_psd_iff (A:Matrix S S ℂ) (B:Matrix S U ℂ) (C:Matrix S V ℂ)
    (D:Matrix U U ℂ) (E':Matrix V V ℂ) (F':Matrix U V ℂ)
    (hA:A.PosDef) (hP:(schurResidual A B D).PosDef) :
    (threeBlockMatrix A B C D E' F').PosSemidef ↔
      (secondSchurResidual A B C D E' F').PosSemidef := by
  unfold threeBlockMatrix secondSchurResidual
  rw [schur_psd_iff_actual _ _ _ hA,schur_three_block_residual _ _ _ _ _ _ hA,
    schur_psd_iff_actual _ _ _ hP]

/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem det_decEq_independent {J:Type*} [Fintype J] (M:Matrix J J ℂ)
    (d d' : DecidableEq J) : @Matrix.det J d _ ℂ _ M = @Matrix.det J d' _ ℂ _ M :=
  congrArg (fun e=>@Matrix.det J e _ ℂ _ M) (Subsingleton.elim d d')

/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_three_det (A:Matrix S S ℂ) (B:Matrix S U ℂ) (C:Matrix S V ℂ)
    (D:Matrix U U ℂ) (E':Matrix V V ℂ) (F':Matrix U V ℂ)
    (hA:A.PosDef) (hP:(schurResidual A B D).PosDef) :
    (threeBlockMatrix A B C D E' F').det =
      A.det*(schurResidual A B D).det*(secondSchurResidual A B C D E' F').det := by
  let M:=Matrix.fromBlocks A (Matrix.fromCols B C) (Matrix.fromCols B C)ᴴ
    (Matrix.fromBlocks D F' F'ᴴ E')
  let W:=schurResidual A (Matrix.fromCols B C) (Matrix.fromBlocks D F' F'ᴴ E')
  have hdet1:=schur_det_actual A (Matrix.fromCols B C) (Matrix.fromBlocks D F' F'ᴴ E') hA
  have hdet2:=schur_det_actual (schurResidual A B D) (schurCross A B C F') (schurResidual A C E') hP
  calc
    _ = @Matrix.det (S ⊕ (U ⊕ V)) (@instDecidableEqSum S (U ⊕ V) (Classical.decEq S) (Classical.decEq (U ⊕ V))) _ ℂ _ M :=
      det_decEq_independent M _ _
    _ = A.det * @Matrix.det (U ⊕ V) (Classical.decEq (U ⊕ V)) _ ℂ _ W := hdet1
    _ = A.det * W.det := congrArg (A.det * ·) (det_decEq_independent W _ _)
    _ = _ := by
      unfold W secondSchurResidual
      rw [schur_three_block_residual A B C D E' F' hA,hdet2]
      ring

omit [Fintype V] in
/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem second_schur_center_residual (A:Matrix S S ℂ) (B:Matrix S U ℂ) (C:Matrix S V ℂ)
    (D:Matrix U U ℂ) (E':Matrix V V ℂ) :
    secondSchurResidual A B C D E' (schurCenter A B C)=schurResidual A C E' := by
  unfold secondSchurResidual schurResidual schurCross
  simp only [sub_self,Matrix.conjTranspose_zero,Matrix.zero_mul,sub_zero]

/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem second_schur_order (A:Matrix S S ℂ) (B:Matrix S U ℂ) (C:Matrix S V ℂ)
    (D:Matrix U U ℂ) (E':Matrix V V ℂ) (F':Matrix U V ℂ)
    (hP:(schurResidual A B D).PosDef) :
    (schurResidual A C E'-secondSchurResidual A B C D E' F').PosSemidef := by
  unfold secondSchurResidual
  unfold schurResidual
  rw [sub_sub_cancel]
  exact (hP.inv.posSemidef).conjTranspose_mul_mul_same _

omit [Fintype V] in
/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem second_schur_eq_iff_center (A:Matrix S S ℂ) (B:Matrix S U ℂ) (C:Matrix S V ℂ)
    (D:Matrix U U ℂ) (E':Matrix V V ℂ) (F':Matrix U V ℂ)
    (hP:(schurResidual A B D).PosDef) :
    secondSchurResidual A B C D E' F'=schurResidual A C E' ↔ F'=schurCenter A B C := by
  constructor
  · intro he
    have hz : (schurCross A B C F')ᴴ * (schurResidual A B D)⁻¹ * (schurCross A B C F')=0 := by
      unfold secondSchurResidual schurResidual at he
      apply (sub_eq_self.mp he)
    have hzero:=positive_definite_quadratic_zero_matrix (schurResidual A B D)⁻¹
      (schurCross A B C F') hP.inv hz
    exact sub_eq_zero.mp hzero
  · rintro rfl
    exact second_schur_center_residual A B C D E'

/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_center_posdef (A:Matrix S S ℂ) (B:Matrix S U ℂ) (C:Matrix S V ℂ)
    (D:Matrix U U ℂ) (E':Matrix V V ℂ)
    (hleft:(Matrix.fromBlocks A B Bᴴ D).PosDef) (hright:(Matrix.fromBlocks A C Cᴴ E').PosDef) :
    (threeBlockMatrix A B C D E' (schurCenter A B C)).PosDef := by
  have hA:=schur_positive_principal A B D hleft
  have hP:=schur_residual_positive A B D hleft
  have hQ:=schur_residual_positive A C E' hright
  have hp := (schur_three_psd_iff A B C D E' (schurCenter A B C) hA hP).mpr (by
    rw [second_schur_center_residual];exact hQ.posSemidef)
  apply psd_nonzero_det_posdef _ hp
  have hd:=schur_three_det A B C D E' (schurCenter A B C) hA hP
  rw [second_schur_center_residual] at hd
  intro hz
  have he : (threeBlockMatrix A B C D E' (schurCenter A B C)).det = 0 :=
    (det_decEq_independent _ _ _).trans hz
  exact mul_ne_zero (mul_ne_zero (ne_of_gt hA.det_pos) (ne_of_gt hP.det_pos)) (ne_of_gt hQ.det_pos) (hd.symm.trans he)

/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_center_det_formula (A:Matrix S S ℂ) (B:Matrix S U ℂ) (C:Matrix S V ℂ)
    (D:Matrix U U ℂ) (E':Matrix V V ℂ)
    (hleft:(Matrix.fromBlocks A B Bᴴ D).PosDef) :
    (threeBlockMatrix A B C D E' (schurCenter A B C)).det =
      (Matrix.fromBlocks A B Bᴴ D).det*(Matrix.fromBlocks A C Cᴴ E').det/A.det := by
  have hA:=schur_positive_principal A B D hleft
  have hP:=schur_residual_positive A B D hleft
  rw [schur_three_det A B C D E' (schurCenter A B C) hA hP,second_schur_center_residual,
    schur_det_actual A B D hA,schur_det_actual A C E' hA]
  field_simp [ne_of_gt hA.det_pos]

/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_maximum_det (A:Matrix S S ℂ) (B:Matrix S U ℂ) (C:Matrix S V ℂ)
    (D:Matrix U U ℂ) (E':Matrix V V ℂ)
    (hleft:(Matrix.fromBlocks A B Bᴴ D).PosDef) (hright:(Matrix.fromBlocks A C Cᴴ E').PosDef) :
    ∀ F':Matrix U V ℂ, (threeBlockMatrix A B C D E' F').PosSemidef →
      (threeBlockMatrix A B C D E' F').det.re ≤
        (threeBlockMatrix A B C D E' (schurCenter A B C)).det.re ∧
      ((threeBlockMatrix A B C D E' F').det.re =
        (threeBlockMatrix A B C D E' (schurCenter A B C)).det.re ↔ F'=schurCenter A B C) := by
  intro F' hR
  have hA:=schur_positive_principal A B D hleft
  have hP:=schur_residual_positive A B D hleft
  have hQ:=schur_residual_positive A C E' hright
  have hT:=(schur_three_psd_iff A B C D E' F' hA hP).mp hR
  have hsub:=second_schur_order A B C D E' F' hP
  have hdet:=matrix_psd_det_order _ _ hQ hT hsub
  have hApos : 0<A.det.re:= (Complex.pos_iff.mp hA.det_pos).1
  have hPpos : 0<(schurResidual A B D).det.re:= (Complex.pos_iff.mp hP.det_pos).1
  have hAim : A.det.im=0:=(Complex.pos_iff.mp hA.det_pos).2.symm
  have hPim : (schurResidual A B D).det.im=0:=(Complex.pos_iff.mp hP.det_pos).2.symm
  have hreal (Z:Matrix V V ℂ) :
      (A.det*(schurResidual A B D).det*Z.det).re =
        A.det.re*(schurResidual A B D).det.re*Z.det.re := by
    simp [Complex.mul_re,Complex.mul_im,hAim,hPim]
  rw [schur_three_det A B C D E' F' hA hP,schur_three_det A B C D E' (schurCenter A B C) hA hP,
    second_schur_center_residual,hreal,hreal]
  have hp : 0<A.det.re*(schurResidual A B D).det.re := mul_pos hApos hPpos
  refine ⟨mul_le_mul_of_nonneg_left hdet.1 hp.le,?_⟩
  rw [mul_right_inj' hp.ne',hdet.2,second_schur_eq_iff_center _ _ _ _ _ _ hP]

/-- Math Workspace anchor: h-91581ea7d1c01c04。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_block_posdef (A:Matrix S S ℂ) (B:Matrix S U ℂ) (D:Matrix U U ℂ)
    (hA:A.PosDef) (hP:(schurResidual A B D).PosDef) : (Matrix.fromBlocks A B Bᴴ D).PosDef := by
  apply psd_nonzero_det_posdef _ ((schur_psd_iff_actual A B D hA).mpr hP.posSemidef)
  intro hz
  have hd:=schur_det_actual A B D hA
  have he:(Matrix.fromBlocks A B Bᴴ D).det=0 := (det_decEq_independent _ _ _).trans hz
  exact mul_ne_zero (ne_of_gt hA.det_pos) (ne_of_gt hP.det_pos) (hd.symm.trans he)

/-- Math Workspace anchor: h-cd90dab79af84b8b。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem det_fin_two_classical (A:Matrix (Fin 2) (Fin 2) ℂ) :
    @Matrix.det (Fin 2) (Classical.decEq _) _ ℂ _ A=A 0 0*A 1 1-A 0 1*A 1 0 :=
  (det_decEq_independent A _ _).trans (Matrix.det_fin_two A)

/-- Math Workspace anchor: h-cd90dab79af84b8b。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem det_fin_one_classical (a:ℂ) : @Matrix.det (Fin 1) (Classical.decEq _) _ ℂ _ (!![a])=a :=
  (det_decEq_independent (!![a]) _ _).trans (Matrix.det_fin_one_of a)

section Examples

/-- Local classical equality, matching the generic matrix determinant. -/
local instance (priority := high) schurExFin2DecEq : DecidableEq (Fin 2) := Classical.decEq _
/-- Local classical equality, matching the generic matrix determinant. -/
local instance (priority := high) schurExFin1DecEq : DecidableEq (Fin 1) := Classical.decEq _

/-- Math Workspace anchor: h-cd90dab79af84b8b。实际有限复 Hermitian Schur 余项及行列式。 -/
def schurExA : Matrix (Fin 2) (Fin 2) ℂ := !![1,1/2;1/2,1]
/-- Math Workspace anchor: h-cd90dab79af84b8b。实际有限复 Hermitian Schur 余项及行列式。 -/
def schurExB : Matrix (Fin 2) (Fin 1) ℂ := !![1/2;0]
/-- Math Workspace anchor: h-cd90dab79af84b8b。实际有限复 Hermitian Schur 余项及行列式。 -/
def schurExC : Matrix (Fin 2) (Fin 1) ℂ := !![0;1/2]
/-- Math Workspace anchor: h-cd90dab79af84b8b。实际有限复 Hermitian Schur 余项及行列式。 -/
def schurExD : Matrix (Fin 1) (Fin 1) ℂ := !![1]

/-- Math Workspace anchor: h-cd90dab79af84b8b。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_exA_inv : schurExA⁻¹=!![4/3,-2/3;-2/3,4/3] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [schurExA,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

/-- Math Workspace anchor: h-cd90dab79af84b8b。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_exA_det : schurExA.det=3/4 := by
  norm_num [schurExA,det_fin_two_classical]

/-- Math Workspace anchor: h-cd90dab79af84b8b。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_exA_pd : schurExA.PosDef := by
  let L:Matrix (Fin 2) (Fin 2) ℂ:=!![1,0;1/2,1]
  let d:Fin 2→ℂ:=![1,3/4]
  have hl:IsUnit L := (Matrix.isUnit_iff_isUnit_det _).mpr (by norm_num [L,det_fin_two_classical])
  have hdiag:(Matrix.diagonal d).PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    fin_cases i <;> norm_num [d,Complex.pos_iff]
  have he: L*(Matrix.diagonal d)*Lᴴ=schurExA := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [L,d,schurExA,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.diagonal_apply,Matrix.conjTranspose_apply,Matrix.vecMul_diagonal,map_ofNat]
  rw [←he]
  exact hl.posDef_star_right_conjugate_iff.mpr hdiag

/-- Math Workspace anchor: h-cd90dab79af84b8b。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_ex_residuals :
    schurResidual schurExA schurExB schurExD=!![2/3] ∧
    schurResidual schurExA schurExC schurExD=!![2/3] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [schurResidual,schur_exA_inv,schurExD,schurExB,schurExC,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.conjTranspose_apply,map_ofNat]

/-- Math Workspace anchor: h-cd90dab79af84b8b。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_ex_center : schurCenter schurExA schurExB schurExC=!![-1/6] := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [schurCenter,schur_exA_inv,schurExB,schurExC,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.conjTranspose_apply,map_ofNat]

/-- Math Workspace anchor: h-cd90dab79af84b8b。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_ex_local_pd : (Matrix.fromBlocks schurExA schurExB schurExBᴴ schurExD).PosDef ∧
    (Matrix.fromBlocks schurExA schurExC schurExCᴴ schurExD).PosDef := by
  have hg : (!![2/3]:Matrix (Fin 1) (Fin 1) ℂ).PosDef := by
    rw [show (!![2/3]:Matrix (Fin 1) (Fin 1) ℂ)=Matrix.diagonal (fun _=>2/3) by
      ext i j;fin_cases i;fin_cases j;norm_num]
    apply Matrix.PosDef.diagonal
    intro i
    norm_num [Complex.pos_iff]
  exact ⟨schur_block_posdef _ _ _ schur_exA_pd (schur_ex_residuals.1 ▸ hg),
    schur_block_posdef _ _ _ schur_exA_pd (schur_ex_residuals.2 ▸ hg)⟩

set_option maxHeartbeats 500000 in
/-- Math Workspace anchor: h-cd90dab79af84b8b。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_source_ex01:
    let center:=schurCenter schurExA schurExB schurExC
    let R:=threeBlockMatrix schurExA schurExB schurExC schurExD schurExD center
    center=!![-1/6] ∧ R.PosDef ∧ R.det=1/3 ∧
    (∀ f:Matrix (Fin 1) (Fin 1) ℂ,
      (threeBlockMatrix schurExA schurExB schurExC schurExD schurExD f).PosSemidef →
      (threeBlockMatrix schurExA schurExB schurExC schurExD schurExD f).det.re ≤ R.det.re ∧
      ((threeBlockMatrix schurExA schurExB schurExC schurExD schurExD f).det.re = R.det.re ↔ f=center)) := by
  dsimp only
  refine ⟨schur_ex_center,schur_center_posdef _ _ _ _ _ schur_ex_local_pd.1 schur_ex_local_pd.2,?_,
    schur_maximum_det _ _ _ _ _ schur_ex_local_pd.1 schur_ex_local_pd.2⟩
  rw [schur_three_det _ _ _ _ _ _ schur_exA_pd (schur_residual_positive _ _ _ schur_ex_local_pd.1),
    second_schur_center_residual,schur_ex_residuals.1,schur_ex_residuals.2,schur_exA_det,
    det_fin_one_classical]
  norm_num

/-- Math Workspace anchor: h-208fe270a9f01f99。实际有限复 Hermitian Schur 余项及行列式。 -/
def schurZeroResidual : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  Matrix.fromBlocks !![2/3] !![1/6] !![1/6] !![2/3]

/-- Math Workspace anchor: h-208fe270a9f01f99。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_zero_cross : schurCross schurExA schurExB schurExC 0=!![1/6] := by
  rw [schurCross,schur_ex_center]
  ext i j
  fin_cases i
  fin_cases j
  norm_num

/-- Math Workspace anchor: h-208fe270a9f01f99。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_zero_residual_matrix :
    schurResidual schurExA (Matrix.fromCols schurExB schurExC) (Matrix.fromBlocks schurExD 0 0 schurExD) =
      schurZeroResidual := by
  have h := schur_three_block_residual schurExA schurExB schurExC schurExD schurExD 0 schur_exA_pd
  rw [schur_ex_residuals.1,schur_ex_residuals.2,schur_zero_cross,Matrix.conjTranspose_zero] at h
  rw [h,schurZeroResidual]
  congr 1
  ext i j
  fin_cases i
  fin_cases j
  norm_num [Matrix.conjTranspose_apply,map_ofNat]

/-- Math Workspace anchor: h-208fe270a9f01f99。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_zero_spectrum (z:ℂ) :
    (∃ x:Fin 1 ⊕ Fin 1→ℂ,x≠0 ∧ schurZeroResidual *ᵥ x=z•x) ↔ z=5/6 ∨ z=1/2 := by
  constructor
  · rintro ⟨x,hx,h⟩
    have h0:=congrFun h (Sum.inl (0:Fin 1))
    have h1:=congrFun h (Sum.inr (0:Fin 1))
    simp [schurZeroResidual,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Pi.smul_apply] at h0 h1
    by_contra hz
    push Not at hz
    have hp:(z-5/6)*(x (Sum.inl 0)+x (Sum.inr 0))=0 := by linear_combination -h0-h1
    have hm:(z-1/2)*(x (Sum.inl 0)-x (Sum.inr 0))=0 := by linear_combination -h0+h1
    have hs:= (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hz.1)
    have hd:= (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hz.2)
    apply hx
    funext j
    cases j with
    | inl i => fin_cases i; change x (Sum.inl 0)=0; linear_combination (hs+hd)/2
    | inr i => fin_cases i; change x (Sum.inr 0)=0; linear_combination (hs-hd)/2
  · rintro (rfl|rfl)
    · refine ⟨fun _=>1,?_,?_⟩
      · intro h; have h0:=congrFun h (Sum.inl (0:Fin 1)); norm_num at h0
      · funext j
        cases j <;> simp [schurZeroResidual,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Pi.smul_apply] <;> norm_num
    · refine ⟨Sum.elim (fun _=>1) (fun _=>-1),?_,?_⟩
      · intro h; have h0:=congrFun h (Sum.inl (0:Fin 1)); norm_num at h0
      · funext j
        cases j <;> simp [schurZeroResidual,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Pi.smul_apply] <;> norm_num

/-- Math Workspace anchor: h-208fe270a9f01f99。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_zero_second_residual :
    secondSchurResidual schurExA schurExB schurExC schurExD schurExD 0=!![5/8] := by
  unfold secondSchurResidual
  rw [schur_ex_residuals.1,schur_ex_residuals.2,schur_zero_cross]
  have hinv : (!![2/3]:Matrix (Fin 1) (Fin 1) ℂ)⁻¹=!![3/2] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply,Fin.sum_univ_one]
  unfold schurResidual
  rw [hinv]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [Matrix.mul_apply,Fin.sum_univ_one,Matrix.conjTranspose_apply,map_ofNat]

set_option maxHeartbeats 500000 in
/-- Math Workspace anchor: h-208fe270a9f01f99。实际有限复 Hermitian Schur 余项及行列式。 -/
theorem schur_source_ex03 :
    let R:=threeBlockMatrix schurExA schurExB schurExC schurExD schurExD 0
    R.PosDef ∧ R.det=5/16 ∧ R.det.re<1/3 ∧ 1/3-R.det.re=1/48 := by
  dsimp only
  have hP:=schur_residual_positive _ _ _ schur_ex_local_pd.1
  have hT:(secondSchurResidual schurExA schurExB schurExC schurExD schurExD 0).PosDef := by
    rw [schur_zero_second_residual,show (!![5/8]:Matrix (Fin 1) (Fin 1) ℂ)=Matrix.diagonal (fun _=>5/8) by
      ext i j;fin_cases i;fin_cases j;norm_num]
    apply Matrix.PosDef.diagonal
    intro i
    norm_num [Complex.pos_iff]
  have hp: (threeBlockMatrix schurExA schurExB schurExC schurExD schurExD 0).PosSemidef :=
    (schur_three_psd_iff _ _ _ _ _ _ schur_exA_pd hP).mpr hT.posSemidef
  have hd: (threeBlockMatrix schurExA schurExB schurExC schurExD schurExD 0).det=5/16 := by
    rw [schur_three_det _ _ _ _ _ _ schur_exA_pd hP,schur_exA_det,schur_ex_residuals.1,
      schur_zero_second_residual,det_fin_one_classical,det_fin_one_classical]
    norm_num
  refine ⟨?_,hd,?_,?_⟩
  · apply psd_nonzero_det_posdef _ hp
    intro hz
    have hf: (threeBlockMatrix schurExA schurExB schurExC schurExD schurExD 0).det=0 :=
      (det_decEq_independent _ _ _).trans hz
    rw [hd] at hf
    norm_num at hf
  · rw [hd];norm_num [Complex.div_re]
  · rw [hd];norm_num [Complex.div_re]

end Examples

end MathLibrary.OpticalCoherence
