import MathLibrary.LinearAlgebra.ReversedCompanionPencilKernel

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace MathLibrary.LinearAlgebra

open Matrix
open scoped BigOperators Polynomial

variable {R : Type*} [CommRing R] {ι : Type*} {d : ℕ}

private def reverseBlockOrder (m : ℕ) :
    (Fin m → ι → R) ≃ₗ[R] (Fin m → ι → R) where
  toFun u i := u i.rev
  invFun u i := u i.rev
  left_inv u := funext fun i => congrArg u (Fin.rev_rev i)
  right_inv u := funext fun i => congrArg u (Fin.rev_rev i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem companionInput_zero (w : R) (p : (ι → R) × (Fin d → ι → R)) :
    companionPencilInputTransform w p 0 = p.1 := rfl

private theorem companionInput_succ (w : R) (p : (ι → R) × (Fin d → ι → R)) (i : Fin d) :
    companionPencilInputTransform w p i.succ =
      w • companionPencilInputTransform w p i.castSucc + p.2 i := by
  change Fin.induction (motive := fun _ => ι → R) p.1 (fun j v => w • v + p.2 j) i.succ =
    w • Fin.induction (motive := fun _ => ι → R) p.1 (fun j v => w • v + p.2 j) i.castSucc + p.2 i
  rw [Fin.induction_succ]

/-- Math Workspace anchor: h-24331462f21b4d30
Reconstruct the original coordinates from the last block and the backward differences. -/
def reversedCompanionInputTransform (w : R) :
    ((ι → R) × (Fin d → ι → R)) ≃ₗ[R] (Fin (d + 1) → ι → R) :=
  ((LinearEquiv.refl R (ι → R)).prodCongr (reverseBlockOrder d)).trans
    ((companionPencilInputTransform w).trans (reverseBlockOrder (d + 1)))

private theorem reversedInput_last (w : R) (p : (ι → R) × (Fin d → ι → R)) :
    reversedCompanionInputTransform w p (Fin.last d) = p.1 := by
  change companionPencilInputTransform w (p.1, fun j : Fin d => p.2 j.rev) (Fin.last d).rev = _
  rw [Fin.rev_last, companionInput_zero]

private theorem reversedInput_step (w : R) (p : (ι → R) × (Fin d → ι → R)) (i : Fin d) :
    reversedCompanionInputTransform w p i.castSucc =
      w • reversedCompanionInputTransform w p i.succ + p.2 i := by
  change companionPencilInputTransform w (p.1, fun j : Fin d => p.2 j.rev) i.castSucc.rev =
    w • companionPencilInputTransform w (p.1, fun j : Fin d => p.2 j.rev) i.succ.rev + p.2 i
  rw [Fin.rev_castSucc, Fin.rev_succ, companionInput_succ]
  simp only [Fin.rev_rev]

/-- Math Workspace anchor: h-24331462f21b4d30
The coordinate map reads the last block and the individual backward differences. -/
theorem reversedCompanionInputTransform_symm_apply (w : R) (u : Fin (d + 1) → ι → R) :
    (reversedCompanionInputTransform w).symm u =
      (u (Fin.last d), fun i => u i.castSucc - w • u i.succ) := by
  let T := reversedCompanionInputTransform (d := d) (ι := ι) w
  let p := T.symm u
  have hu : T p = u := T.apply_symm_apply u
  change p = _
  rw [← hu]
  apply Prod.ext
  · exact (reversedInput_last w p).symm
  · funext i
    change p.2 i = T p i.castSucc - w • T p i.succ
    rw [reversedInput_step]
    abel

private theorem upperIndices_castSucc (i : Fin d) :
    (Finset.univ.filter fun j : Fin d => i.castSucc.val ≤ j.val) =
      insert i (Finset.univ.filter fun j : Fin d => i.succ.val ≤ j.val) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.val_castSucc, Fin.val_succ]
  constructor
  · intro hj
    by_cases h : j.val = i.val
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (by omega)
  · rintro (rfl | h)
    · rfl
    · omega

/-- Math Workspace anchor: h-24331462f21b4d30
The textbook's inverse formula, including the empty sum in the last block. -/
theorem reversedCompanionInputTransform_apply (w : R) (p : (ι → R) × (Fin d → ι → R))
    (j : Fin (d + 1)) :
    reversedCompanionInputTransform w p j =
      w ^ (j.rev : ℕ) • p.1 +
        ∑ l ∈ Finset.univ.filter (fun l : Fin d => j.val ≤ l.val), w ^ (l.val - j.val) • p.2 l := by
  induction j using Fin.reverseInduction with
  | last =>
    have hempty : (Finset.univ.filter fun l : Fin d => (Fin.last d).val ≤ l.val) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun l hl => ?_
      exact (Nat.not_le_of_lt l.isLt) (Finset.mem_filter.mp hl).2
    rw [reversedInput_last, hempty]
    simp
  | cast i ih =>
    have hnot : i ∉ Finset.univ.filter (fun l : Fin d => i.succ.val ≤ l.val) := by
      simp
    rw [reversedInput_step, ih, smul_add, Finset.smul_sum, smul_smul,
      upperIndices_castSucc, Finset.sum_insert hnot]
    simp only [Fin.rev_castSucc, Fin.rev_succ, Fin.val_succ, Fin.val_castSucc, pow_succ',
      Nat.sub_self, pow_zero, one_smul]
    rw [add_assoc, add_comm _ (p.2 i)]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    have hle : i.val + 1 ≤ l.val := (Finset.mem_filter.mp hl).2
    have hexp : l.val - i.val = l.val - (i.val + 1) + 1 := by omega
    rw [hexp, pow_succ', smul_smul]

private def lastBlockFirst :
    (Fin (d + 1) → ι → R) ≃ₗ[R] ((ι → R) × (Fin d → ι → R)) where
  toFun u := (u (Fin.last d), fun i => u i.castSucc)
  invFun p := Fin.lastCases p.1 p.2
  left_inv u := by
    funext i
    cases i using Fin.lastCases <;> simp
  right_inv p := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype ι]

/-- Math Workspace anchor: h-24331462f21b4d30
The polynomial response in the last output block coming from the difference coordinates. -/
def reversedCompanionAuxiliaryResponse (A : Fin (d + 2) → Matrix ι ι R) (w : R) :
    (Fin d → ι → R) →ₗ[R] (ι → R) :=
  (LinearMap.proj (Fin.last d)).comp
    ((reversedCompanionPencilAction A w).comp
      ((reversedCompanionInputTransform w).toLinearMap.comp (LinearMap.inr R (ι → R) _)))

private def subtractReversedResponse (A : Fin (d + 2) → Matrix ι ι R) (w : R) :
    ((ι → R) × (Fin d → ι → R)) ≃ₗ[R] ((ι → R) × (Fin d → ι → R)) where
  toFun p := (p.1 - reversedCompanionAuxiliaryResponse A w p.2, p.2)
  invFun p := (p.1 + reversedCompanionAuxiliaryResponse A w p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' u v := by simp [sub_add_sub_comm]
  map_smul' c p := by simp [smul_sub]

/-- Math Workspace anchor: h-24331462f21b4d30
Move the last output first and subtract the difference response from it. -/
def reversedCompanionOutputTransform (A : Fin (d + 2) → Matrix ι ι R) (w : R) :
    (Fin (d + 1) → ι → R) ≃ₗ[R] ((ι → R) × (Fin d → ι → R)) :=
  lastBlockFirst.trans (subtractReversedResponse A w)

/-- Math Workspace anchor: h-24331462f21b4d30
The inverse output transform restores the response and the original block order. -/
theorem reversedCompanionOutputTransform_symm_apply (A : Fin (d + 2) → Matrix ι ι R)
    (w : R) (p : (ι → R) × (Fin d → ι → R)) :
    (reversedCompanionOutputTransform A w).symm p =
      Fin.lastCases (p.1 + reversedCompanionAuxiliaryResponse A w p.2) p.2 := rfl

private theorem reversedLast_homogeneous (A : Fin (d + 2) → Matrix ι ι R) (w : R)
    (x : ι → R) :
    reversedCompanionPencilAction A w (fun j => w ^ (j.rev : ℕ) • x) (Fin.last d) =
      (reversedCompanionPolynomialValue A w).mulVec x := by
  rw [reversedCompanionPencil_last_apply, reversedCompanionPolynomialValue, Matrix.sum_mulVec,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.rev_last, Fin.val_zero, pow_zero, one_smul, Fin.rev_castSucc, Fin.val_succ,
    pow_succ', Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.mulVec_smul,
    smul_smul, add_assoc]
  simp only [pow_add, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ring

/-- Math Workspace anchor: h-24331462f21b4d30
The transformed reversed action is the reversed matrix polynomial and the auxiliary identity. -/
theorem reversedCompanion_block_reduction (A : Fin (d + 2) → Matrix ι ι R) (w : R)
    (p : (ι → R) × (Fin d → ι → R)) :
    reversedCompanionOutputTransform A w
      (reversedCompanionPencilAction A w (reversedCompanionInputTransform w p)) =
      ((reversedCompanionPolynomialValue A w).mulVec p.1, p.2) := by
  let T := reversedCompanionInputTransform (d := d) (ι := ι) w
  let L := reversedCompanionPencilAction A w
  have hAux : (fun i : Fin d => L (T p) i.castSucc) = p.2 := by
    funext i
    change reversedCompanionPencilAction A w (T p) i.castSucc = p.2 i
    rw [reversedCompanionPencil_aux_apply, reversedInput_step]
    abel
  have hFirst : T (p.1, 0) = fun j => w ^ (j.rev : ℕ) • p.1 := by
    funext j
    simp [T, reversedCompanionInputTransform_apply]
  have hLast :
      L (T p) (Fin.last d) = (reversedCompanionPolynomialValue A w).mulVec p.1 +
        reversedCompanionAuxiliaryResponse A w p.2 := by
    let F := L.comp T.toLinearMap
    have hp : p = (p.1, 0) + (0, p.2) := by ext <;> simp
    have hSplit : F p (Fin.last d) = F (p.1, 0) (Fin.last d) + F (0, p.2) (Fin.last d) := by
      calc
        _ = F ((p.1, 0) + (0, p.2)) (Fin.last d) := congrArg (fun q => F q (Fin.last d)) hp
        _ = _ := by rw [map_add]; rfl
    change F p (Fin.last d) = _
    rw [hSplit]
    change L (T (p.1, 0)) (Fin.last d) + reversedCompanionAuxiliaryResponse A w p.2 = _
    rw [hFirst, reversedLast_homogeneous]
  apply Prod.ext
  · change (L (T p) (Fin.last d) - reversedCompanionAuxiliaryResponse A w
      (fun i => L (T p) i.castSucc)) = _
    rw [hAux, hLast, add_sub_cancel_right]
  · exact hAux

private def flattenedBlockBasis [DecidableEq ι] (m : ℕ) :
    Module.Basis (Fin m × ι) R (Fin m → ι → R) :=
  (Pi.basisFun R (Fin m × ι)).map
    ((LinearEquiv.piCongrLeft R (fun _ : Σ _ : Fin m, ι => R)
      (Equiv.sigmaEquivProd (Fin m) ι).symm).trans
        (LinearEquiv.piCurry R (fun (_ : Fin m) (_ : ι) => R)))

private theorem reversedAction_toMatrix [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι R) (w : R) :
    LinearMap.toMatrix (flattenedBlockBasis (ι := ι) (R := R) (d + 1))
      (flattenedBlockBasis (ι := ι) (R := R) (d + 1)) (reversedCompanionPencilAction A w) =
        reversedCompanionPencilMatrix A w := by
  rw [flattenedBlockBasis, LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right]
  apply Matrix.toLin'.injective
  rw [LinearMap.toMatrix_eq_toMatrix', Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro u
  funext a
  rcases a with ⟨j, i⟩
  change reversedCompanionPencilAction A w (fun b a => u (b, a)) j i =
    (reversedCompanionPencilMatrix A w).mulVec u (j, i)
  exact (reversedCompanionPencilMatrix_mulVec A w u j i).symm

private theorem inverseTransform_toMatrix
    {α β V W : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (b : Module.Basis α R V) (c : Module.Basis β R W) (E : V ≃ₗ[R] W) :
    LinearMap.toMatrix b c E.toLinearMap * LinearMap.toMatrix c b E.symm.toLinearMap = 1 := by
  rw [← LinearMap.toMatrix_comp c b c]
  have h : E.toLinearMap.comp E.symm.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    exact E.apply_symm_apply
  rw [h, LinearMap.toMatrix_id]

private theorem reversedCompanion_matrix_equivalence [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι R) (w : R) :
    ∃ (U : Matrix (ι ⊕ (Fin d × ι)) (Fin (d + 1) × ι) R)
      (T : Matrix (Fin (d + 1) × ι) (ι ⊕ (Fin d × ι)) R)
      (Uinv : Matrix (Fin (d + 1) × ι) (ι ⊕ (Fin d × ι)) R)
      (Tinv : Matrix (ι ⊕ (Fin d × ι)) (Fin (d + 1) × ι) R),
      U * Uinv = 1 ∧ Uinv * U = 1 ∧ T * Tinv = 1 ∧ Tinv * T = 1 ∧
        U * reversedCompanionPencilMatrix A w * T =
          Matrix.fromBlocks (reversedCompanionPolynomialValue A w)
            0 0 (1 : Matrix (Fin d × ι) (Fin d × ι) R) := by
  let b := flattenedBlockBasis (ι := ι) (R := R) (d + 1)
  let v := Pi.basisFun R ι
  let t := flattenedBlockBasis (ι := ι) (R := R) d
  let c := v.prod t
  let U := reversedCompanionOutputTransform A w
  let T := reversedCompanionInputTransform (d := d) (ι := ι) w
  let L := reversedCompanionPencilAction A w
  let P := (reversedCompanionPolynomialValue A w).mulVecLin
  let E := LinearMap.id (R := R) (M := Fin d → ι → R)
  refine ⟨LinearMap.toMatrix b c U.toLinearMap, LinearMap.toMatrix c b T.toLinearMap,
    LinearMap.toMatrix c b U.symm.toLinearMap, LinearMap.toMatrix b c T.symm.toLinearMap,
    inverseTransform_toMatrix b c U, inverseTransform_toMatrix c b U.symm,
    inverseTransform_toMatrix c b T, inverseTransform_toMatrix b c T.symm, ?_⟩
  have hL : reversedCompanionPencilMatrix A w = LinearMap.toMatrix b b L :=
    (reversedAction_toMatrix A w).symm
  have hReduction : U.toLinearMap.comp (L.comp T.toLinearMap) = LinearMap.prodMap P E := by
    apply LinearMap.ext
    exact reversedCompanion_block_reduction A w
  rw [hL, Matrix.mul_assoc, ← LinearMap.toMatrix_comp c b b,
    ← LinearMap.toMatrix_comp c b c, hReduction]
  change LinearMap.toMatrix (v.prod t) (v.prod t) (P.prodMap E) = _
  rw [LinearMap.toMatrix_prodMap, LinearMap.toMatrix_id]
  have hp : LinearMap.toMatrix v v P = reversedCompanionPolynomialValue A w :=
    LinearMap.toMatrix'_toLin' _
  rw [hp]

/-- Math Workspace anchor: h-24331462f21b4d30
The actual reversed pencil reduces to the polynomial block and identity over the polynomial
ring. Both changes of coordinates have two-sided polynomial matrix inverses. -/
theorem reversedCompanion_polynomial_matrix_equivalence [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι R) :
    ∃ (U : Matrix (ι ⊕ (Fin d × ι)) (Fin (d + 1) × ι) R[X])
      (T : Matrix (Fin (d + 1) × ι) (ι ⊕ (Fin d × ι)) R[X])
      (Uinv : Matrix (Fin (d + 1) × ι) (ι ⊕ (Fin d × ι)) R[X])
      (Tinv : Matrix (ι ⊕ (Fin d × ι)) (Fin (d + 1) × ι) R[X]),
      U * Uinv = 1 ∧ Uinv * U = 1 ∧ T * Tinv = 1 ∧ Tinv * T = 1 ∧
        U * reversedCompanionPencilMatrix (companionPolynomialCoefficients A) Polynomial.X * T =
          Matrix.fromBlocks (reversedCompanionPolynomialValue (companionPolynomialCoefficients A)
            Polynomial.X) 0 0 (1 : Matrix (Fin d × ι) (Fin d × ι) R[X]) :=
  reversedCompanion_matrix_equivalence (companionPolynomialCoefficients A) Polynomial.X


end MathLibrary.LinearAlgebra
