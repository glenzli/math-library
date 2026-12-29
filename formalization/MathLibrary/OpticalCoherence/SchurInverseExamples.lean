import MathLibrary.OpticalCoherence.SchurInverseQuadratic

open Matrix Complex
open scoped ComplexConjugate ComplexOrder Matrix
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Local classical equality, matching the generic matrix determinant. -/
local instance (priority := high) schurEx2Fin1DecEq : DecidableEq (Fin 1) := Classical.decEq _

/-- Math Workspace anchor: h-3f5388df452ed445。实际复 Hermitian Schur 逆及完整二次型。 -/
def schurEx2A : Matrix (Fin 1) (Fin 1) ℂ := !![1]
/-- Math Workspace anchor: h-3f5388df452ed445。实际复 Hermitian Schur 逆及完整二次型。 -/
def schurEx2B : Matrix (Fin 1) (Fin 1) ℂ := !![Complex.I/3]
/-- Math Workspace anchor: h-3f5388df452ed445。实际复 Hermitian Schur 逆及完整二次型。 -/
def schurEx2C : Matrix (Fin 1) (Fin 1) ℂ := !![1/2]

/-- Math Workspace anchor: h-3f5388df452ed445。实际复 Hermitian Schur 逆及完整二次型。 -/
theorem schur_ex2A_one : schurEx2A=1 := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [schurEx2A]

/-- Math Workspace anchor: h-3f5388df452ed445。实际复 Hermitian Schur 逆及完整二次型。 -/
theorem schur_ex2A_inv : schurEx2A⁻¹=schurEx2A := by rw [schur_ex2A_one,inv_one]

/-- Math Workspace anchor: h-3f5388df452ed445。实际复 Hermitian Schur 逆及完整二次型。 -/
theorem schur_ex2A_pd : schurEx2A.PosDef := by
  rw [schur_ex2A_one]
  exact Matrix.PosDef.one

/-- Math Workspace anchor: h-3f5388df452ed445。实际复 Hermitian Schur 逆及完整二次型。 -/
theorem schur_ex2_center : schurCenter schurEx2A schurEx2B schurEx2C=!![-Complex.I/6] := by
  unfold schurCenter
  rw [schur_ex2A_inv]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [schurEx2A,schurEx2B,schurEx2C,Matrix.mul_apply,Fin.sum_univ_one,
    Matrix.conjTranspose_apply,map_ofNat,Complex.conj_I]
  ring

/-- Math Workspace anchor: h-3f5388df452ed445。实际复 Hermitian Schur 逆及完整二次型。 -/
theorem schur_ex2_residuals :
    schurResidual schurEx2A schurEx2B schurEx2A=!![8/9] ∧
    schurResidual schurEx2A schurEx2C schurEx2A=!![3/4] := by
  unfold schurResidual
  rw [schur_ex2A_inv]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [schurEx2A,schurEx2B,schurEx2C,Matrix.mul_apply,Fin.sum_univ_one,
      Matrix.conjTranspose_apply,map_ofNat,Complex.conj_I,Complex.I_mul_I]
  ring_nf
  norm_num [Complex.I_sq]

/-- Math Workspace anchor: h-3f5388df452ed445。实际复 Hermitian Schur 逆及完整二次型。 -/
theorem schur_ex2_local_pd : (Matrix.fromBlocks schurEx2A schurEx2B schurEx2Bᴴ schurEx2A).PosDef ∧
    (Matrix.fromBlocks schurEx2A schurEx2C schurEx2Cᴴ schurEx2A).PosDef := by
  have hs (r:ℂ) (hr:0<r): (!![r]:Matrix (Fin 1) (Fin 1) ℂ).PosDef := by
    rw [show (!![r]:Matrix (Fin 1) (Fin 1) ℂ)=Matrix.diagonal (fun _:Fin 1=>r) by
      ext i j;fin_cases i;fin_cases j;norm_num]
    apply Matrix.PosDef.diagonal
    intro i
    exact hr
  have hP:(schurResidual schurEx2A schurEx2B schurEx2A).PosDef := by
    rw [schur_ex2_residuals.1]
    exact hs (8/9) (by norm_num [Complex.pos_iff])
  have hQ:(schurResidual schurEx2A schurEx2C schurEx2A).PosDef := by
    rw [schur_ex2_residuals.2]
    exact hs (3/4) (by norm_num [Complex.pos_iff])
  exact ⟨schur_block_posdef _ _ _ schur_ex2A_pd hP,schur_block_posdef _ _ _ schur_ex2A_pd hQ⟩

set_option maxHeartbeats 500000 in
/-- Math Workspace anchor: h-3f5388df452ed445。实际复 Hermitian Schur 逆及完整二次型。 -/
theorem schur_source_ex02 :
    let F':=schurCenter schurEx2A schurEx2B schurEx2C
    let R:=threeBlockMatrix schurEx2A schurEx2B schurEx2C schurEx2A schurEx2A F'
    F'=!![-Complex.I/6] ∧ R.PosDef ∧ R.det=2/3 ∧
    R⁻¹ (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr 0))=0 ∧
    (∀ f:Matrix (Fin 1) (Fin 1) ℂ,
      (threeBlockMatrix schurEx2A schurEx2B schurEx2C schurEx2A schurEx2A f).PosSemidef →
      (threeBlockMatrix schurEx2A schurEx2B schurEx2C schurEx2A schurEx2A f).det.re≤R.det.re ∧
      ((threeBlockMatrix schurEx2A schurEx2B schurEx2C schurEx2A schurEx2A f).det.re=R.det.re ↔ f=F')) := by
  dsimp only
  refine ⟨schur_ex2_center,schur_center_posdef _ _ _ _ _ schur_ex2_local_pd.1 schur_ex2_local_pd.2,?_,?_,
    schur_maximum_det _ _ _ _ _ schur_ex2_local_pd.1 schur_ex2_local_pd.2⟩
  · rw [schur_three_det _ _ _ _ _ _ schur_ex2A_pd (schur_residual_positive _ _ _ schur_ex2_local_pd.1),
      second_schur_center_residual,schur_ex2_residuals.1,schur_ex2_residuals.2,schurEx2A,
      det_fin_one_classical,det_fin_one_classical,det_fin_one_classical]
    norm_num
  · exact schur_center_inverse_cross_zero _ _ _ _ _ schur_ex2_local_pd.1 schur_ex2_local_pd.2 0 0

end MathLibrary.OpticalCoherence
