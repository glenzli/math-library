import MathLibrary.OpticalCoherence.SchurMaximumCompletion

open Matrix Complex
open scoped ComplexConjugate ComplexOrder Matrix
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

variable {S U V:Type*} [Fintype S] [Fintype U] [Fintype V]

/-- Math Workspace anchor: h-72035e53dd2decaf。实际复 Hermitian Schur 逆及完整二次型。 -/
theorem matrix_inv_decEq_independent {J:Type*} [Fintype J] (M:Matrix J J ℂ)
    (d d':DecidableEq J) : @Inv.inv _ (@Matrix.inv J ℂ _ d _) M =
      @Inv.inv _ (@Matrix.inv J ℂ _ d' _) M := by
  rw [Subsingleton.elim d d']

/-- Math Workspace anchor: h-72035e53dd2decaf。实际复 Hermitian Schur 逆及完整二次型。 -/
theorem schur_inverse_two_blocks (A:Matrix S S ℂ) (B:Matrix S U ℂ) (D:Matrix U U ℂ)
    (hA:A.PosDef) (hP:(schurResidual A B D).PosDef) :
    let P:=schurResidual A B D
    (Matrix.fromBlocks A B Bᴴ D)⁻¹ =
      Matrix.fromBlocks (A⁻¹ + A⁻¹*B*P⁻¹*Bᴴ*A⁻¹) (-(A⁻¹*B*P⁻¹))
        (-(P⁻¹*Bᴴ*A⁻¹)) P⁻¹ := by
  dsimp only
  letI := hA.isUnit.invertible
  have hp' : (D-Bᴴ*⅟A*B).PosDef := by simpa only [Matrix.invOf_eq_nonsing_inv,schurResidual] using hP
  letI := hp'.isUnit.invertible
  letI := Matrix.fromBlocks₁₁Invertible A B Bᴴ D
  simpa only [Matrix.invOf_eq_nonsing_inv,schurResidual] using Matrix.invOf_fromBlocks₁₁_eq A B Bᴴ D

/-- Math Workspace anchor: h-72035e53dd2decaf。实际复 Hermitian Schur 逆及完整二次型。 -/
theorem schur_diag_inv (P:Matrix U U ℂ) (Q:Matrix V V ℂ) (hP:P.PosDef) (hQ:Q.PosDef) :
    (Matrix.fromBlocks P 0 0 Q)⁻¹=Matrix.fromBlocks P⁻¹ 0 0 Q⁻¹ := by
  rw [Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ ⟨fun _=>hQ.isUnit,fun _=>hP.isUnit⟩]
  simp

/-- Math Workspace anchor: h-72035e53dd2decaf。实际复 Hermitian Schur 逆及完整二次型。 -/
theorem schur_center_inverse_blocks (A:Matrix S S ℂ) (B:Matrix S U ℂ) (C:Matrix S V ℂ)
    (D:Matrix U U ℂ) (E':Matrix V V ℂ)
    (hleft:(Matrix.fromBlocks A B Bᴴ D).PosDef) (hright:(Matrix.fromBlocks A C Cᴴ E').PosDef) :
    let P:=schurResidual A B D
    let Q:=schurResidual A C E'
    (threeBlockMatrix A B C D E' (schurCenter A B C))⁻¹ =
      Matrix.fromBlocks (A⁻¹ + A⁻¹*B*P⁻¹*Bᴴ*A⁻¹ + A⁻¹*C*Q⁻¹*Cᴴ*A⁻¹)
        (Matrix.fromCols (-(A⁻¹*B*P⁻¹)) (-(A⁻¹*C*Q⁻¹)))
        (Matrix.fromRows (-(P⁻¹*Bᴴ*A⁻¹)) (-(Q⁻¹*Cᴴ*A⁻¹)))
        (Matrix.fromBlocks P⁻¹ 0 0 Q⁻¹) := by
  dsimp only
  let P:=schurResidual A B D
  let Q:=schurResidual A C E'
  let F':=schurCenter A B C
  have hA:=schur_positive_principal A B D hleft
  have hP:=schur_residual_positive A B D hleft
  have hQ:=schur_residual_positive A C E' hright
  have hres : schurResidual A (Matrix.fromCols B C) (Matrix.fromBlocks D F' F'ᴴ E') =
      Matrix.fromBlocks P 0 0 Q := by
    rw [schur_three_block_residual A B C D E' F' hA]
    simp [F',schurCross,P,Q]
  have hPD:(schurResidual A (Matrix.fromCols B C) (Matrix.fromBlocks D F' F'ᴴ E')).PosDef := by
    apply schur_residual_positive
    exact schur_center_posdef A B C D E' hleft hright
  have hh:=schur_inverse_two_blocks A (Matrix.fromCols B C) (Matrix.fromBlocks D F' F'ᴴ E') hA hPD
  simp only [hres] at hh
  have hpq : @Inv.inv _ (@Matrix.inv (U ⊕ V) ℂ _ (Classical.decEq _) _) (Matrix.fromBlocks P 0 0 Q) =
      Matrix.fromBlocks P⁻¹ 0 0 Q⁻¹ :=
    (matrix_inv_decEq_independent _ _ _).trans (schur_diag_inv P Q hP hQ)
  rw [hpq] at hh
  have hbase : (threeBlockMatrix A B C D E' F')⁻¹ =
      @Inv.inv _ (@Matrix.inv (S ⊕ (U ⊕ V)) ℂ _ (@instDecidableEqSum S (U ⊕ V) (Classical.decEq S) (Classical.decEq (U ⊕ V))) _)
        (Matrix.fromBlocks A (Matrix.fromCols B C) (Matrix.fromCols B C)ᴴ (Matrix.fromBlocks D F' F'ᴴ E')) :=
    matrix_inv_decEq_independent _ _ _
  rw [show (threeBlockMatrix A B C D E' (schurCenter A B C))⁻¹ = (threeBlockMatrix A B C D E' F')⁻¹ from rfl,hbase,hh]
  simp only [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.mul_fromCols,
    Matrix.fromCols_mul_fromBlocks,Matrix.fromCols_mul_fromRows,Matrix.fromRows_mul,
    Matrix.fromBlocks_mul_fromRows,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,add_mul]
  change Matrix.fromBlocks (A⁻¹ + (A⁻¹*B*P⁻¹*Bᴴ*A⁻¹ + A⁻¹*C*Q⁻¹*Cᴴ*A⁻¹)) _ _ _ = _
  rw [←add_assoc]
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · rfl
  · cases j <;> rfl
  · cases i <;> rfl
  · rfl

/-- Math Workspace anchor: h-72035e53dd2decaf。实际复 Hermitian Schur 逆及完整二次型。 -/
def schurQuad {J:Type*} [Fintype J] (A:Matrix J J ℂ) (x:J→ℂ) : ℂ := star x ⬝ᵥ A *ᵥ x

/-- Math Workspace anchor: h-72035e53dd2decaf。实际复 Hermitian Schur 逆及完整二次型。 -/
theorem schur_center_inverse_quad (A:Matrix S S ℂ) (B:Matrix S U ℂ) (C:Matrix S V ℂ)
    (D:Matrix U U ℂ) (E':Matrix V V ℂ)
    (hleft:(Matrix.fromBlocks A B Bᴴ D).PosDef) (hright:(Matrix.fromBlocks A C Cᴴ E').PosDef)
    (x:S→ℂ) (y:U→ℂ) (z:V→ℂ) :
    schurQuad (threeBlockMatrix A B C D E' (schurCenter A B C))⁻¹ (Sum.elim x (Sum.elim y z)) =
      schurQuad (Matrix.fromBlocks A B Bᴴ D)⁻¹ (Sum.elim x y) +
      schurQuad (Matrix.fromBlocks A C Cᴴ E')⁻¹ (Sum.elim x z)-schurQuad A⁻¹ x := by
  have hA:=schur_positive_principal A B D hleft
  have hP:=schur_residual_positive A B D hleft
  have hQ:=schur_residual_positive A C E' hright
  rw [schur_center_inverse_blocks A B C D E' hleft hright,schur_inverse_two_blocks A B D hA hP,
    schur_inverse_two_blocks A C E' hA hQ]
  simp only [Matrix.fromCols_mulVec_sumElim,Matrix.fromRows_mulVec,
    Matrix.fromBlocks_mulVec,Function.comp_def,Sum.elim_inl,Sum.elim_inr,Matrix.zero_mulVec,add_zero,
    zero_add,Function.star_sumElim,sumElim_dotProduct_sumElim,Matrix.add_mulVec,dotProduct_add,schurQuad]
  ring

/-- Math Workspace anchor: h-72035e53dd2decaf。实际复 Hermitian Schur 逆及完整二次型。 -/
theorem schur_center_inverse_quad_all (A:Matrix S S ℂ) (B:Matrix S U ℂ) (C:Matrix S V ℂ)
    (D:Matrix U U ℂ) (E':Matrix V V ℂ)
    (hleft:(Matrix.fromBlocks A B Bᴴ D).PosDef) (hright:(Matrix.fromBlocks A C Cᴴ E').PosDef)
    (x:S ⊕ (U ⊕ V)→ℂ) :
    let xS:=x ∘ Sum.inl
    let xU:=x ∘ Sum.inr ∘ Sum.inl
    let xV:=x ∘ Sum.inr ∘ Sum.inr
    schurQuad (threeBlockMatrix A B C D E' (schurCenter A B C))⁻¹ x =
      schurQuad (Matrix.fromBlocks A B Bᴴ D)⁻¹ (Sum.elim xS xU) +
      schurQuad (Matrix.fromBlocks A C Cᴴ E')⁻¹ (Sum.elim xS xV)-schurQuad A⁻¹ xS := by
  dsimp only
  have he:Sum.elim (x ∘ Sum.inl) (Sum.elim (x ∘ Sum.inr ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inr))=x := by
    funext j
    rcases j with j|j
    · rfl
    · cases j <;> rfl
  have hh:=schur_center_inverse_quad A B C D E' hleft hright (x ∘ Sum.inl)
    (x ∘ Sum.inr ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inr)
  rw [he] at hh
  exact hh

/-- Math Workspace anchor: h-72035e53dd2decaf。实际复 Hermitian Schur 逆及完整二次型。 -/
theorem schur_center_inverse_cross_zero (A:Matrix S S ℂ) (B:Matrix S U ℂ) (C:Matrix S V ℂ)
    (D:Matrix U U ℂ) (E':Matrix V V ℂ)
    (hleft:(Matrix.fromBlocks A B Bᴴ D).PosDef) (hright:(Matrix.fromBlocks A C Cᴴ E').PosDef)
    (i:U) (j:V) :
    (threeBlockMatrix A B C D E' (schurCenter A B C))⁻¹ (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j))=0 := by
  rw [schur_center_inverse_blocks A B C D E' hleft hright]
  rfl

end MathLibrary.OpticalCoherence
