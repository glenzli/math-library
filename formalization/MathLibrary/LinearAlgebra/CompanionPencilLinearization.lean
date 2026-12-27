import MathLibrary.LinearAlgebra.CompanionPencilKernel
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Determinant
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Permutation

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix
open scoped BigOperators

variable {R : Type*} [CommRing R] {ι : Type*} {d : ℕ}

private def recoverBlocks (z : R) (v : Fin (d + 1) → ι → R) : Fin (d + 1) → ι → R :=
  fun i => Fin.induction (motive := fun _ => ι → R) (v 0) (fun j u => z • u + v j.succ) i

private theorem recoverBlocks_zero (z : R) (v : Fin (d + 1) → ι → R) :
    recoverBlocks z v 0 = v 0 := by
  simp [recoverBlocks]

private theorem recoverBlocks_succ (z : R) (v : Fin (d + 1) → ι → R) (j : Fin d) :
    recoverBlocks z v j.succ = z • recoverBlocks z v j.castSucc + v j.succ := by
  simp [recoverBlocks]

private def differenceBlocks (z : R) (u : Fin (d + 1) → ι → R) : Fin (d + 1) → ι → R :=
  Fin.cases (u 0) (fun j => u j.succ - z • u j.castSucc)

private def recoverBlocksEquiv (z : R) :
    (Fin (d + 1) → ι → R) ≃ₗ[R] (Fin (d + 1) → ι → R) where
  toFun := recoverBlocks z
  invFun := differenceBlocks z
  left_inv v := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [differenceBlocks, recoverBlocks_zero]
    · simp [differenceBlocks, recoverBlocks_succ, add_sub_cancel_left]
  right_inv u := by
    funext j
    induction j using Fin.induction with
    | zero => simp [recoverBlocks_zero, differenceBlocks]
    | succ i ih => simp [recoverBlocks_succ, differenceBlocks, ih]
  map_add' v w := by
    funext j
    induction j using Fin.induction with
    | zero => simp [recoverBlocks_zero]
    | succ i ih =>
      simp only [recoverBlocks_succ, ih, Pi.add_apply, smul_add]
      abel
  map_smul' c v := by
    funext j
    induction j using Fin.induction with
    | zero => simp [recoverBlocks_zero]
    | succ i ih => simp [recoverBlocks_succ, ih, smul_add, smul_comm z c]

private def splitInputBlocks :
    (Fin (d + 1) → ι → R) ≃ₗ[R] ((ι → R) × (Fin d → ι → R)) where
  toFun u := (u 0, fun j => u j.succ)
  invFun v := Fin.cons v.1 v.2
  left_inv u := by
    funext j
    cases j using Fin.cases <;> simp
  right_inv v := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def signedOutputBlocks :
    (Fin (d + 1) → ι → R) ≃ₗ[R] ((ι → R) × (Fin d → ι → R)) where
  toFun u := (u (Fin.last d), fun j => -u j.castSucc)
  invFun v := Fin.lastCases v.1 (fun j => -v.2 j)
  left_inv u := by
    funext j
    cases j using Fin.lastCases <;> simp
  right_inv v := by simp
  map_add' u v := by
    apply Prod.ext
    · rfl
    · funext j
      simp [add_comm]
  map_smul' c v := by
    apply Prod.ext
    · rfl
    · funext i
      simp [smul_neg]

variable [Fintype ι]

private def companionResponse (A : Fin (d + 2) → Matrix ι ι R) (z : R) :
    (Fin d → ι → R) →ₗ[R] (ι → R) :=
  (LinearMap.proj (Fin.last d)).comp
    ((companionPencilAction A z).comp
      ((recoverBlocksEquiv z).toLinearMap.comp
        (splitInputBlocks.symm.toLinearMap.comp (LinearMap.inr R (ι → R) _))))

private def removeCompanionResponse (A : Fin (d + 2) → Matrix ι ι R) (z : R) :
    ((ι → R) × (Fin d → ι → R)) ≃ₗ[R] ((ι → R) × (Fin d → ι → R)) where
  toFun v := (v.1 - companionResponse A z v.2, v.2)
  invFun v := (v.1 + companionResponse A z v.2, v.2)
  left_inv v := by simp
  right_inv v := by simp
  map_add' u v := by simp [sub_add_sub_comm]
  map_smul' c v := by simp [smul_sub]

/-- Math Workspace anchor: h-ea3bfdea2e967831
The invertible cumulative-sum transform on the companion input. -/
def companionPencilInputTransform (z : R) :
    ((ι → R) × (Fin d → ι → R)) ≃ₗ[R] (Fin (d + 1) → ι → R) :=
  splitInputBlocks.symm.trans (recoverBlocksEquiv z)

/-- Math Workspace anchor: h-ea3bfdea2e967831
The signed output rotation followed by elimination of the auxiliary response. -/
def companionPencilOutputTransform (A : Fin (d + 2) → Matrix ι ι R) (z : R) :
    (Fin (d + 1) → ι → R) ≃ₗ[R] ((ι → R) × (Fin d → ι → R)) :=
  signedOutputBlocks.trans (removeCompanionResponse A z)


private theorem companionPencil_aux_apply (A : Fin (d + 2) → Matrix ι ι R) (z : R)
    (u : Fin (d + 1) → ι → R) (j : Fin d) :
    companionPencilAction A z u j.castSucc = z • u j.castSucc - u j.succ := by
  change Fin.lastCases (motive := fun _ => ι → R) _ (fun i => z • u i.castSucc - u i.succ) j.castSucc = _
  rw [Fin.lastCases_castSucc]

private theorem companionPencil_last_geometric (A : Fin (d + 2) → Matrix ι ι R) (z : R)
    (x : ι → R) :
    companionPencilAction A z (fun j => z ^ (j : ℕ) • x) (Fin.last d) =
      (companionMatrixPolynomialValue A z).mulVec x := by
  change Fin.lastCases (motive := fun _ => ι → R)
    ((∑ j : Fin d, (A j.castSucc.castSucc).mulVec (z ^ (j : ℕ) • x)) +
      (A (Fin.last d).castSucc + z • A (Fin.last (d + 1))).mulVec (z ^ d • x))
    _ (Fin.last d) = _
  rw [Fin.lastCases_last, companionMatrixPolynomialValue, Matrix.sum_mulVec,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Matrix.mulVec_smul, Matrix.smul_mulVec,
    Matrix.add_mulVec, smul_add, smul_smul, pow_succ, add_assoc]

omit [Fintype ι] in
private theorem recoverBlocks_cons_zero (z : R) (x : ι → R) (j : Fin (d + 1)) :
    recoverBlocks z (Fin.cons x (0 : Fin d → ι → R)) j = z ^ (j : ℕ) • x := by
  induction j using Fin.induction with
  | zero => simp [recoverBlocks_zero]
  | succ i ih => simp [recoverBlocks_succ, ih, smul_smul, pow_succ']

private theorem companionTransformed_aux (A : Fin (d + 2) → Matrix ι ι R) (z : R)
    (p : (ι → R) × (Fin d → ι → R)) (j : Fin d) :
    -companionPencilAction A z (companionPencilInputTransform z p) j.castSucc = p.2 j := by
  rw [companionPencil_aux_apply]
  change -(z • recoverBlocks z (Fin.cons p.1 p.2) j.castSucc -
    recoverBlocks z (Fin.cons p.1 p.2) j.succ) = p.2 j
  rw [recoverBlocks_succ]
  simp

private theorem companionTransformed_last (A : Fin (d + 2) → Matrix ι ι R) (z : R)
    (p : (ι → R) × (Fin d → ι → R)) :
    companionPencilAction A z (companionPencilInputTransform z p) (Fin.last d) =
      (companionMatrixPolynomialValue A z).mulVec p.1 + companionResponse A z p.2 := by
  let F := (companionPencilAction A z).comp (companionPencilInputTransform (ι := ι) z).toLinearMap
  have hPair : p = (p.1, 0) + (0, p.2) := by
    apply Prod.ext <;> simp
  have hFirst : companionPencilInputTransform (d := d) z (p.1, 0) =
      fun (j : Fin (d + 1)) => z ^ (j : ℕ) • p.1 := funext (recoverBlocks_cons_zero z p.1)
  have hLast := congrFun (congrArg F hPair) (Fin.last d)
  change F p (Fin.last d) = _
  calc
    F p (Fin.last d) = F ((p.1, 0) + (0, p.2)) (Fin.last d) := hLast
    _ = F (p.1, 0) (Fin.last d) + F (0, p.2) (Fin.last d) := by rw [map_add]; rfl
    _ = (companionMatrixPolynomialValue A z).mulVec p.1 + companionResponse A z p.2 := by
      change companionPencilAction A z (companionPencilInputTransform z (p.1, 0)) (Fin.last d)
        + companionResponse A z p.2 = _
      rw [hFirst, companionPencil_last_geometric]

/-- Math Workspace anchor: h-ea3bfdea2e967831
The two linear equivalences reduce the pencil to the polynomial value and auxiliary identity. -/
theorem companionPencil_block_reduction (A : Fin (d + 2) → Matrix ι ι R) (z : R)
    (p : (ι → R) × (Fin d → ι → R)) :
    companionPencilOutputTransform A z
      (companionPencilAction A z (companionPencilInputTransform z p)) =
      ((companionMatrixPolynomialValue A z).mulVec p.1, p.2) := by
  have hAux := funext (companionTransformed_aux A z p)
  apply Prod.ext
  · change companionPencilAction A z (companionPencilInputTransform z p) (Fin.last d) -
        companionResponse A z (fun j =>
          -companionPencilAction A z (companionPencilInputTransform z p) j.castSucc) = _
    rw [hAux, companionTransformed_last, add_sub_cancel_right]
  · exact hAux


private def blockCurry {m : ℕ} :
    ((Fin m × ι) → R) ≃ₗ[R] (Fin m → ι → R) where
  toFun f i j := f (i, j)
  invFun f ij := f ij.1 ij.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def blockMatrix [DecidableEq ι] {m : ℕ}
    (F : (Fin m → ι → R) →ₗ[R] (Fin m → ι → R)) :
    Matrix (Fin m × ι) (Fin m × ι) R :=
  LinearMap.toMatrix' (blockCurry.symm.toLinearMap.comp (F.comp blockCurry.toLinearMap))

private theorem blockMatrix_det [DecidableEq ι] {m : ℕ}
    (F : (Fin m → ι → R) →ₗ[R] (Fin m → ι → R)) :
    (blockMatrix F).det = LinearMap.det F := by
  unfold blockMatrix
  rw [LinearMap.det_toMatrix']
  exact LinearMap.det_conj F blockCurry.symm

private theorem differenceBlocks_entry [DecidableEq ι] (z : R) (a b : Fin (d + 1) × ι) :
    blockMatrix (recoverBlocksEquiv z).symm.toLinearMap a b =
      (if a = b then 1 else 0) -
        (if (a.1 : ℕ) = (b.1 : ℕ) + 1 ∧ a.2 = b.2 then z else 0) := by
  rcases a with ⟨i, x⟩
  rcases b with ⟨j, y⟩
  cases i using Fin.cases with
  | zero =>
    simp [blockMatrix, blockCurry, recoverBlocksEquiv, differenceBlocks, Pi.single_apply, eq_comm]
  | succ i =>

    simp only [blockMatrix, blockCurry, LinearMap.toMatrix'_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_symm_mk, recoverBlocksEquiv, differenceBlocks,
      Fin.cases_succ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    let v : (Fin (d + 1) × ι) → R := Pi.single (j, y) 1
    change v (i.succ, x) - z * v (i.castSucc, x) = _
    have hshift : ((i : ℕ) = (j : ℕ) ∧ x = y) ↔ (i.castSucc, x) = (j, y) := by
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc]
    by_cases h : (i.castSucc, x) = (j, y)
    · have hj := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      change i.castSucc = j at hj
      change x = y at hy
      subst j
      subst y
      simp [v, Pi.single_apply]
    · have hh := hshift.not.mpr h
      simp [v, Pi.single_apply, h, hh]


private theorem differenceBlocks_det (z : R) :
    LinearMap.det ((recoverBlocksEquiv (ι := ι) (d := d) z).symm.toLinearMap) = 1 := by
  classical
  let M := blockMatrix ((recoverBlocksEquiv (ι := ι) (d := d) z).symm.toLinearMap)
  let tag : (Fin (d + 1) × ι) → (Fin (d + 1))ᵒᵈ := OrderDual.toDual ∘ Prod.fst
  have hTri : M.BlockTriangular tag := by
    intro a b h
    change a.1 < b.1 at h
    have hne : a ≠ b := fun e => (ne_of_lt h) (congrArg Prod.fst e)
    have hshift : ¬ ((a.1 : ℕ) = (b.1 : ℕ) + 1 ∧ a.2 = b.2) := by
      intro he
      have hnat : (a.1 : ℕ) < (b.1 : ℕ) := h
      omega
    change M a b = 0
    simp [M, differenceBlocks_entry, hne, hshift]
  have hBlock (k : (Fin (d + 1))ᵒᵈ) : M.toSquareBlock tag k = 1 := by
    ext a b
    have hEq : a.val.1 = b.val.1 := a.property.trans b.property.symm
    have hshift : ¬ ((a.val.1 : ℕ) = (b.val.1 : ℕ) + 1 ∧ a.val.2 = b.val.2) := by
      rw [hEq]
      omega
    change blockMatrix ((recoverBlocksEquiv z).symm.toLinearMap) a.val b.val = _
    rw [Matrix.one_apply, differenceBlocks_entry, if_neg hshift, sub_zero]
    by_cases hab : a = b
    · simp [hab]
    · have hv : a.val ≠ b.val := fun h => hab (Subtype.ext h)
      simp [hab, hv]
  rw [← blockMatrix_det]
  change M.det = 1
  rw [hTri.det_fintype]
  simp [hBlock]

private theorem recoverBlocks_det (z : R) :
    LinearMap.det ((recoverBlocksEquiv (ι := ι) (d := d) z).toLinearMap) = 1 := by
  let E := recoverBlocksEquiv (ι := ι) (d := d) z
  have h : E.symm.toLinearMap.comp E.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact E.symm_apply_apply v
  have hd := congrArg LinearMap.det h
  simpa only [LinearMap.det_comp, E, differenceBlocks_det, one_mul, LinearMap.det_id] using hd


private def signedScalarOutput (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  diagonal (Fin.cons 1 (fun _ : Fin d => -1)) * Equiv.Perm.permMatrix R (finRotate (d + 1)).symm

private theorem signedScalarOutput_apply (u : Fin (d + 1) → R) :
    (signedScalarOutput d).mulVec u = Fin.cons (u (Fin.last d)) (fun j => -u j.castSucc) := by
  rw [signedScalarOutput, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]
  funext j
  cases j using Fin.cases with
  | zero =>
    have hz : (finRotate (d + 1)).symm 0 = Fin.last d :=
      (Equiv.symm_apply_eq _).mpr (finRotate_last (n := d)).symm
    simp [Matrix.mulVec_diagonal, Function.comp_apply, hz]
  | succ i =>
    have hs : (finRotate (d + 1)).symm i.succ = i.castSucc := by
      rw [Equiv.symm_apply_eq]
      exact (finRotate_of_lt i.isLt).symm
    simp [Matrix.mulVec_diagonal, Function.comp_apply, hs]

private theorem signedScalarOutput_det (d : ℕ) : (signedScalarOutput (R := R) d).det = 1 := by
  rw [signedScalarOutput, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permutation,
    Equiv.Perm.sign_symm, sign_finRotate, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    one_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  rw [← pow_add, ← two_mul, pow_mul]
  simp

private def transposeBlocks :
    (Fin (d + 1) → ι → R) ≃ₗ[R] (ι → Fin (d + 1) → R) where
  toFun v i j := v j i
  invFun v i j := v j i
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem signedOutputBlocks_det :
    LinearMap.det ((splitInputBlocks (d := d) (ι := ι) (R := R)).symm.toLinearMap.comp
      signedOutputBlocks.toLinearMap) = 1 := by
  classical
  let S := transposeBlocks (d := d) (ι := ι) (R := R)
  let W := (splitInputBlocks (d := d) (ι := ι) (R := R)).symm.toLinearMap.comp
    signedOutputBlocks.toLinearMap
  let H : Module.End R (Fin (d + 1) → R) := Matrix.toLin' (signedScalarOutput d)
  have hConj : S.toLinearMap.comp (W.comp S.symm.toLinearMap) =
      LinearMap.pi (fun i : ι => H.comp (LinearMap.proj i)) := by
    apply LinearMap.ext
    intro f
    funext i j
    have h := congrFun (signedScalarOutput_apply (f i)) j
    cases j using Fin.cases <;> simpa [S, W, H, transposeBlocks, splitInputBlocks,
      signedOutputBlocks] using h.symm
  change LinearMap.det W = _
  rw [← LinearMap.det_conj W S]
  change LinearMap.det (S.toLinearMap.comp (W.comp S.symm.toLinearMap)) = 1
  rw [hConj, LinearMap.det_pi]
  simp [H, LinearMap.det_toLin', signedScalarOutput_det]


private theorem removeCompanionResponse_det (A : Fin (d + 2) → Matrix ι ι R) (z : R) :
    LinearMap.det (removeCompanionResponse A z).toLinearMap = 1 := by
  classical
  let b := Module.Free.chooseBasis R (ι → R)
  let c := Module.Free.chooseBasis R (Fin d → ι → R)
  let B := LinearMap.toMatrix c b (-(companionResponse A z))
  have hMatrix : LinearMap.toMatrix (b.prod c) (b.prod c) (removeCompanionResponse A z).toLinearMap =
      Matrix.fromBlocks 1 B 0 1 := by
    ext i j
    cases i <;> cases j
    · simp [LinearMap.toMatrix_apply, removeCompanionResponse, Matrix.one_apply, Finsupp.single_apply, eq_comm]
    · simp [B, LinearMap.toMatrix_apply, removeCompanionResponse]
    · simp [LinearMap.toMatrix_apply, removeCompanionResponse]
    · simp [LinearMap.toMatrix_apply, removeCompanionResponse, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [← LinearMap.det_toMatrix (b.prod c), hMatrix, Matrix.det_fromBlocks_zero₂₁]
  simp

/-- Math Workspace anchor: h-ea3bfdea2e967831
The actual companion pencil matrix in standard block coordinates. -/
noncomputable def companionPencilMatrix [DecidableEq ι] (A : Fin (d + 2) → Matrix ι ι R) (z : R) :
    Matrix (Fin (d + 1) × ι) (Fin (d + 1) × ι) R :=
  blockMatrix (companionPencilAction A z)

/-- Math Workspace anchor: h-ea3bfdea2e967831
The companion pencil and the polynomial value have identical actual determinants. -/
theorem companionPencil_det_eq_eval [DecidableEq ι] (A : Fin (d + 2) → Matrix ι ι R) (z : R) :
    (companionPencilMatrix A z).det = (companionMatrixPolynomialValue A z).det := by
  let S := splitInputBlocks (d := d) (ι := ι) (R := R)
  let L := companionPencilAction A z
  let T := (recoverBlocksEquiv (ι := ι) (d := d) z).toLinearMap
  let W := S.symm.toLinearMap.comp signedOutputBlocks.toLinearMap
  let U := (removeCompanionResponse A z).toLinearMap
  let P := (companionMatrixPolynomialValue A z).mulVecLin
  have hEq : U.comp (S.toLinearMap.comp ((W.comp (L.comp T)).comp S.symm.toLinearMap)) =
      LinearMap.prodMap P LinearMap.id := by
    apply LinearMap.ext
    intro p
    have hSW (v : Fin (d + 1) → ι → R) : S (W v) = signedOutputBlocks v :=
      S.apply_symm_apply _
    change U (S (W (L (T (S.symm p))))) = _
    rw [hSW]
    exact companionPencil_block_reduction A z p
  have hDet := congrArg LinearMap.det hEq
  rw [LinearMap.det_comp, LinearMap.det_conj] at hDet
  have hW : LinearMap.det W = 1 := signedOutputBlocks_det
  have hT : LinearMap.det T = 1 := recoverBlocks_det z
  have hU : LinearMap.det U = 1 := removeCompanionResponse_det A z
  have hP : LinearMap.det P = (companionMatrixPolynomialValue A z).det :=
    LinearMap.det_toLin' _
  have hLP : LinearMap.det L = (companionMatrixPolynomialValue A z).det := by
    simpa only [LinearMap.det_comp, hU, hW, hT, hP, LinearMap.det_prodMap,
      LinearMap.det_id, mul_one, one_mul] using hDet
  change (blockMatrix L).det = _
  rw [blockMatrix_det, hLP]


/-- Math Workspace anchor: h-ea3bfdea2e967831
The matrix acts by the original pencil formula on flattened vectors. -/
theorem companionPencilMatrix_mulVec [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι R) (z : R) (u : (Fin (d + 1) × ι) → R)
    (j : Fin (d + 1)) (i : ι) :
    ((companionPencilMatrix A z).mulVec u) (j, i) =
      companionPencilAction A z (fun b a => u (b, a)) j i := by
  rw [← Matrix.toLin'_apply, companionPencilMatrix, blockMatrix, Matrix.toLin'_toMatrix']
  rfl

open scoped Polynomial

/-- Math Workspace anchor: h-ea3bfdea2e967831
The coefficient matrices embed as constant matrices over the polynomial ring. -/
noncomputable def companionPolynomialCoefficients (A : Fin (d + 2) → Matrix ι ι R) :
    Fin (d + 2) → Matrix ι ι R[X] :=
  fun j => (A j).map Polynomial.C

/-- Math Workspace anchor: h-ea3bfdea2e967831
The determinant identity holds as an equality of the actual polynomials. -/
theorem companionPencil_equal_determinant_polynomials [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι R) :
    (companionPencilMatrix (companionPolynomialCoefficients A) Polynomial.X).det =
      (companionMatrixPolynomialValue (companionPolynomialCoefficients A) Polynomial.X).det :=
  companionPencil_det_eq_eval _ _

/-- Math Workspace anchor: h-ea3bfdea2e967831
The two determinant polynomials have the same root multiplicity at every center. -/
theorem companionPencil_equal_rootMultiplicity [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι R) (a : R) :
    Polynomial.rootMultiplicity a
      (companionPencilMatrix (companionPolynomialCoefficients A) Polynomial.X).det =
    Polynomial.rootMultiplicity a
      (companionMatrixPolynomialValue (companionPolynomialCoefficients A) Polynomial.X).det :=
  congrArg (Polynomial.rootMultiplicity a) (companionPencil_equal_determinant_polynomials A)


private noncomputable def companionBlockBasis [DecidableEq ι] (m : ℕ) :
    Module.Basis (Fin m × ι) R (Fin m → ι → R) :=
  (Pi.basisFun R (Fin m × ι)).map blockCurry

private theorem toMatrix_companionBlockBasis [DecidableEq ι] {m : ℕ}
    (L : (Fin m → ι → R) →ₗ[R] (Fin m → ι → R)) :
    LinearMap.toMatrix (companionBlockBasis m) (companionBlockBasis m) L = blockMatrix L := by
  rw [companionBlockBasis, LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right]
  rfl

private theorem toMatrix_equiv_mul_inverse {α β M N : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (b : Module.Basis α R M) (c : Module.Basis β R N)
    (E : M ≃ₗ[R] N) :
    LinearMap.toMatrix b c E.toLinearMap * LinearMap.toMatrix c b E.symm.toLinearMap = 1 := by
  rw [← LinearMap.toMatrix_comp c b c]
  have h : E.toLinearMap.comp E.symm.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    exact E.apply_symm_apply
  rw [h, LinearMap.toMatrix_id]


/-- Math Workspace anchor: h-ea3bfdea2e967831
Two invertible coordinate matrices reduce the pencil to the stated block diagonal form. -/
theorem companionPencil_matrix_equivalence [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι R) (z : R) :
    ∃ (U : Matrix (ι ⊕ (Fin d × ι)) (Fin (d + 1) × ι) R)
      (T : Matrix (Fin (d + 1) × ι) (ι ⊕ (Fin d × ι)) R)
      (Uinv : Matrix (Fin (d + 1) × ι) (ι ⊕ (Fin d × ι)) R)
      (Tinv : Matrix (ι ⊕ (Fin d × ι)) (Fin (d + 1) × ι) R),
      U * Uinv = 1 ∧ Uinv * U = 1 ∧ T * Tinv = 1 ∧ Tinv * T = 1 ∧
        U * companionPencilMatrix A z * T =
          Matrix.fromBlocks (companionMatrixPolynomialValue A z)
            0 0 (1 : Matrix (Fin d × ι) (Fin d × ι) R) := by
  let b := companionBlockBasis (ι := ι) (R := R) (d + 1)
  let v := Pi.basisFun R ι
  let t := companionBlockBasis (ι := ι) (R := R) d
  let c := v.prod t
  let U := companionPencilOutputTransform A z
  let T := companionPencilInputTransform (d := d) (ι := ι) z
  let L := companionPencilAction A z
  let P := (companionMatrixPolynomialValue A z).mulVecLin
  let E := LinearMap.id (R := R) (M := Fin d → ι → R)
  refine ⟨LinearMap.toMatrix b c U.toLinearMap, LinearMap.toMatrix c b T.toLinearMap,
    LinearMap.toMatrix c b U.symm.toLinearMap, LinearMap.toMatrix b c T.symm.toLinearMap,
    toMatrix_equiv_mul_inverse b c U, toMatrix_equiv_mul_inverse c b U.symm,
    toMatrix_equiv_mul_inverse c b T, toMatrix_equiv_mul_inverse b c T.symm, ?_⟩
  have hL : companionPencilMatrix A z = LinearMap.toMatrix b b L :=
    (toMatrix_companionBlockBasis L).symm
  have hReduction : U.toLinearMap.comp (L.comp T.toLinearMap) = LinearMap.prodMap P E := by
    apply LinearMap.ext
    exact companionPencil_block_reduction A z
  rw [hL, Matrix.mul_assoc, ← LinearMap.toMatrix_comp c b b,
    ← LinearMap.toMatrix_comp c b c, hReduction]
  change LinearMap.toMatrix (v.prod t) (v.prod t) (P.prodMap E) = _
  rw [LinearMap.toMatrix_prodMap]
  have hp : LinearMap.toMatrix v v P = companionMatrixPolynomialValue A z :=
    LinearMap.toMatrix'_toLin' _
  rw [hp, LinearMap.toMatrix_id]


/-- Math Workspace anchor: h-ea3bfdea2e967831
The reduction and both inverse matrices have entries in the actual polynomial ring. -/
theorem companionPencil_polynomial_matrix_equivalence [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι R) :
    ∃ (U : Matrix (ι ⊕ (Fin d × ι)) (Fin (d + 1) × ι) R[X])
      (T : Matrix (Fin (d + 1) × ι) (ι ⊕ (Fin d × ι)) R[X])
      (Uinv : Matrix (Fin (d + 1) × ι) (ι ⊕ (Fin d × ι)) R[X])
      (Tinv : Matrix (ι ⊕ (Fin d × ι)) (Fin (d + 1) × ι) R[X]),
      U * Uinv = 1 ∧ Uinv * U = 1 ∧ T * Tinv = 1 ∧ Tinv * T = 1 ∧
        U * companionPencilMatrix (companionPolynomialCoefficients A) Polynomial.X * T =
          Matrix.fromBlocks (companionMatrixPolynomialValue (companionPolynomialCoefficients A)
            Polynomial.X) 0 0 (1 : Matrix (Fin d × ι) (Fin d × ι) R[X]) :=
  companionPencil_matrix_equivalence (companionPolynomialCoefficients A) Polynomial.X

private noncomputable def companionPencilMatrixKernelEquiv [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι R) (z : R) :
    LinearMap.ker (companionPencilMatrix A z).mulVecLin ≃ₗ[R]
      LinearMap.ker (companionPencilAction A z) where
  toFun u := ⟨blockCurry u.val, by
    change companionPencilAction A z (blockCurry u.val) = 0
    funext j i
    have hu : (companionPencilMatrix A z).mulVec u.val = 0 := u.property
    have hi := congrFun hu (j, i)
    rw [companionPencilMatrix_mulVec] at hi
    exact hi⟩
  invFun u := ⟨blockCurry.symm u.val, by
    change (companionPencilMatrix A z).mulVec (blockCurry.symm u.val) = 0
    funext ij
    rcases ij with ⟨j, i⟩
    rw [companionPencilMatrix_mulVec]
    have hu : companionPencilAction A z u.val = 0 := u.property
    exact congrFun (congrFun hu j) i⟩
  left_inv u := Subtype.ext (blockCurry.symm_apply_apply u.val)
  right_inv u := Subtype.ext (blockCurry.apply_symm_apply u.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Math Workspace anchor: h-ea3bfdea2e967831
The actual pencil kernel and the polynomial matrix kernel have equal dimension. -/
theorem companionPencil_geometricMultiplicity_eq {K : Type*} [Field K] [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι K) (z : K) :
    Module.finrank K (LinearMap.ker (companionPencilMatrix A z).mulVecLin) =
      Module.finrank K (LinearMap.ker (companionMatrixPolynomialValue A z).mulVecLin) :=
  ((companionPencilMatrixKernelEquiv A z).trans (companionPencilKernelEquiv A z)).finrank_eq

end MathLibrary.LinearAlgebra
