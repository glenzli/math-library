import MathLibrary.LinearAlgebra.CompanionPencilLinearization
import MathLibrary.LinearAlgebra.TruncatedSmithKernelDimension
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix
open scoped BigOperators Polynomial

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {d : ℕ}

/-- Math Workspace anchor: h-df79669c56735831
The actual grade reversal of the matrix polynomial. -/
def reversedCompanionPolynomialValue (A : Fin (d + 2) → Matrix ι ι R) (w : R) :
    Matrix ι ι R :=
  ∑ j : Fin (d + 2), w ^ (j.rev : ℕ) • A j

/-- Math Workspace anchor: h-df79669c56735831
Affine coefficient reversal of the original pencil, also defined at zero. -/
def reversedCompanionPencilAction (A : Fin (d + 2) → Matrix ι ι R) (w : R) :
    (Fin (d + 1) → ι → R) →ₗ[R] (Fin (d + 1) → ι → R) :=
  w • companionPencilAction A 0 + (companionPencilAction A 1 - companionPencilAction A 0)

private theorem pencil_aux_eval (A : Fin (d + 2) → Matrix ι ι R) (z : R)
    (u : Fin (d + 1) → ι → R) (i : Fin d) :
    companionPencilAction A z u i.castSucc = z • u i.castSucc - u i.succ := by
  change Fin.lastCases (motive := fun _ => ι → R) _
    (fun j => z • u j.castSucc - u j.succ) i.castSucc = _
  rw [Fin.lastCases_castSucc]

private theorem pencil_last_eval (A : Fin (d + 2) → Matrix ι ι R) (z : R)
    (u : Fin (d + 1) → ι → R) :
    companionPencilAction A z u (Fin.last d) =
      (∑ j : Fin d, (A j.castSucc.castSucc).mulVec (u j.castSucc)) +
        (A (Fin.last d).castSucc + z • A (Fin.last (d + 1))).mulVec (u (Fin.last d)) := by
  change Fin.lastCases (motive := fun _ => ι → R) _ _ (Fin.last d) = _
  rw [Fin.lastCases_last]

theorem reversedCompanionPencil_aux_apply (A : Fin (d + 2) → Matrix ι ι R) (w : R)
    (u : Fin (d + 1) → ι → R) (i : Fin d) :
    reversedCompanionPencilAction A w u i.castSucc = u i.castSucc - w • u i.succ := by
  change w • companionPencilAction A 0 u i.castSucc +
    (companionPencilAction A 1 u i.castSucc - companionPencilAction A 0 u i.castSucc) = _
  simp only [pencil_aux_eval, zero_smul, one_smul, zero_sub, smul_neg]
  abel

theorem reversedCompanionPencil_last_apply (A : Fin (d + 2) → Matrix ι ι R) (w : R)
    (u : Fin (d + 1) → ι → R) :
    reversedCompanionPencilAction A w u (Fin.last d) =
      (∑ j : Fin d, (w • A j.castSucc.castSucc).mulVec (u j.castSucc)) +
        (w • A (Fin.last d).castSucc + A (Fin.last (d + 1))).mulVec (u (Fin.last d)) := by
  change w • companionPencilAction A 0 u (Fin.last d) +
    (companionPencilAction A 1 u (Fin.last d) - companionPencilAction A 0 u (Fin.last d)) = _
  simp only [pencil_last_eval, zero_smul, add_zero, one_smul, Matrix.smul_mulVec, Matrix.add_mulVec,
    Finset.smul_sum, smul_add]
  abel


private theorem reversedCompanion_chain_of_zero (A : Fin (d + 2) → Matrix ι ι R) (w : R)
    {u : Fin (d + 1) → ι → R} (hu : reversedCompanionPencilAction A w u = 0) :
    ∀ j, u j = w ^ (j.rev : ℕ) • u (Fin.last d) := by
  have hStep (i : Fin d) : u i.castSucc = w • u i.succ := by
    have hi := congrFun hu i.castSucc
    rw [reversedCompanionPencil_aux_apply, Pi.zero_apply, sub_eq_zero] at hi
    exact hi
  have hRev (j : Fin (d + 1)) : u j.rev = w ^ (j : ℕ) • u (Fin.last d) := by
    induction j using Fin.induction with
    | zero => simp [Fin.rev_zero]
    | succ i ih =>
      rw [Fin.rev_succ, hStep i.rev, ← Fin.rev_castSucc, ih, smul_smul, Fin.val_succ, Fin.val_castSucc, pow_succ']
  intro j
  simpa only [Fin.rev_rev] using hRev j.rev

private theorem reversedCompanion_last_chain (A : Fin (d + 2) → Matrix ι ι R) (w : R)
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

/-- Math Workspace anchor: h-df79669c56735831
The actual reversed kernel consists precisely of chains from the last block. -/
theorem reversed_companion_pencil_kernel_iff (A : Fin (d + 2) → Matrix ι ι R) (w : R)
    (u : Fin (d + 1) → ι → R) :
    reversedCompanionPencilAction A w u = 0 ↔
      (∀ j, u j = w ^ (j.rev : ℕ) • u (Fin.last d)) ∧
        (reversedCompanionPolynomialValue A w).mulVec (u (Fin.last d)) = 0 := by
  constructor
  · intro hu
    have hchain := reversedCompanion_chain_of_zero A w hu
    refine ⟨hchain, ?_⟩
    rw [← reversedCompanion_last_chain, ← funext hchain, hu, Pi.zero_apply]
  · rintro ⟨hchain, hx⟩
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [funext hchain, reversedCompanion_last_chain, hx, Pi.zero_apply]
    · rw [reversedCompanionPencil_aux_apply, hchain i.castSucc, hchain i.succ,
        Fin.rev_castSucc, Fin.rev_succ, Fin.val_succ, Fin.val_castSucc, pow_succ', smul_smul,
        sub_self, Pi.zero_apply]


/-- The reversed pencil kernel and the reversed polynomial kernel are linearly equivalent.
The chain is built from the last block by multiplication, with no division by the parameter. -/
def reversedCompanionPencilKernelEquiv (A : Fin (d + 2) → Matrix ι ι R) (w : R) :
    LinearMap.ker (reversedCompanionPencilAction A w) ≃ₗ[R]
      LinearMap.ker (reversedCompanionPolynomialValue A w).mulVecLin where
  toFun u := ⟨u.val (Fin.last d), (reversed_companion_pencil_kernel_iff A w u.val).mp u.property |>.2⟩
  invFun x := by
    let u (j : Fin (d + 1)) := w ^ (j.rev : ℕ) • x.val
    have h0 : u (Fin.last d) = x.val := by simp [u]
    refine ⟨u, (reversed_companion_pencil_kernel_iff A w u).mpr ⟨?_, ?_⟩⟩
    · intro j
      exact congrArg (w ^ (j.rev : ℕ) • ·) h0.symm
    · rw [h0]
      exact x.property
  left_inv u := Subtype.ext <| (funext (reversedCompanion_chain_of_zero A w u.property)).symm
  right_inv x := Subtype.ext <| by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem reversedCompanionPencilKernelEquiv_apply (A : Fin (d + 2) → Matrix ι ι R) (w : R)
    (u : LinearMap.ker (reversedCompanionPencilAction A w)) :
    (reversedCompanionPencilKernelEquiv A w u).val = u.val (Fin.last d) := rfl

@[simp]
theorem reversedCompanionPencilKernelEquiv_symm_apply (A : Fin (d + 2) → Matrix ι ι R) (w : R)
    (x : LinearMap.ker (reversedCompanionPolynomialValue A w).mulVecLin) (j : Fin (d + 1)) :
    ((reversedCompanionPencilKernelEquiv A w).symm x).val j = w ^ (j.rev : ℕ) • x.val := rfl


/-- Math Workspace anchor: h-df79669c56735831
The two actual kernels at infinity are linearly equivalent over the truncated ring. -/
noncomputable def reversedCompanionTruncatedRootEquiv
    (A : Fin (d + 2) → Matrix ι ι R) (k : ℕ) :
    LinearMap.ker (reversedCompanionPolynomialValue (companionTruncatedCoefficients A k)
      (companionTruncatedParameter k 0)).mulVecLin ≃ₗ[companionTruncation R k]
      LinearMap.ker (reversedCompanionPencilAction (companionTruncatedCoefficients A k)
        (companionTruncatedParameter k 0)) :=
  (reversedCompanionPencilKernelEquiv _ _).symm

/-- Math Workspace anchor: h-df79669c56735831
The forward truncated kernel map is the backward geometric chain. -/
theorem reversedCompanionTruncatedRootEquiv_apply
    (A : Fin (d + 2) → Matrix ι ι R) (k : ℕ)
    (x : LinearMap.ker (reversedCompanionPolynomialValue (companionTruncatedCoefficients A k)
      (companionTruncatedParameter k 0)).mulVecLin) (j : Fin (d + 1)) :
    (reversedCompanionTruncatedRootEquiv A k x).val j =
      companionTruncatedParameter k (0 : R) ^ (j.rev : ℕ) • x.val := rfl

/-- Math Workspace anchor: h-df79669c56735831
The inverse truncated kernel map is projection to the last block. -/
theorem reversedCompanionTruncatedRootEquiv_symm_apply
    (A : Fin (d + 2) → Matrix ι ι R) (k : ℕ)
    (v : LinearMap.ker (reversedCompanionPencilAction (companionTruncatedCoefficients A k)
      (companionTruncatedParameter k 0))) :
    ((reversedCompanionTruncatedRootEquiv A k).symm v).val = v.val (Fin.last d) := rfl

set_option synthInstance.maxHeartbeats 120000 in
/-- Math Workspace anchor: h-df79669c56735831
The two truncated block kernels have equal dimensions over the coefficient field. -/
theorem reversedCompanionTruncatedRoot_dim_eq {K : Type*} [Field K]
    (A : Fin (d + 2) → Matrix ι ι K) (k : ℕ) :
    Module.finrank K (LinearMap.ker (reversedCompanionPolynomialValue (companionTruncatedCoefficients A k)
      (companionTruncatedParameter k 0)).mulVecLin) =
    Module.finrank K (LinearMap.ker (reversedCompanionPencilAction (companionTruncatedCoefficients A k)
      (companionTruncatedParameter k 0))) :=
  ((reversedCompanionTruncatedRootEquiv A k).restrictScalars K).finrank_eq


omit [Fintype ι] in
/-- Math Workspace anchor: h-df79669c56735831
Off zero the grade reversal agrees with the inverse-parameter formula. -/
theorem reversedCompanionPolynomial_eq_smul_inv {K : Type*} [Field K]
    (A : Fin (d + 2) → Matrix ι ι K) {w : K} (hw : w ≠ 0) :
    reversedCompanionPolynomialValue A w =
      w ^ (d + 1) • companionMatrixPolynomialValue A w⁻¹ := by
  simp only [reversedCompanionPolynomialValue, companionMatrixPolynomialValue, Finset.smul_sum,
    smul_smul]
  apply Finset.sum_congr rfl
  intro j _
  have hj : (j.rev : ℕ) = d + 1 - (j : ℕ) := by
    simp [Fin.val_rev]
  rw [hj, pow_sub₀ w hw (by have := j.isLt; omega), inv_pow]

/-- Math Workspace anchor: h-df79669c56735831
Off zero the affine reversal agrees with the inverse-parameter pencil. -/
theorem reversedCompanionPencil_eq_smul_inv {K : Type*} [Field K]
    (A : Fin (d + 2) → Matrix ι ι K) {w : K} (hw : w ≠ 0) :
    reversedCompanionPencilAction A w = w • companionPencilAction A w⁻¹ := by
  apply LinearMap.ext
  intro u
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [reversedCompanionPencil_last_apply]
    change _ = w • companionPencilAction A w⁻¹ u (Fin.last d)
    simp only [pencil_last_eval, smul_add, Finset.smul_sum, Matrix.add_mulVec,
      Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hw, one_smul]
  · rw [reversedCompanionPencil_aux_apply]
    change _ = w • companionPencilAction A w⁻¹ u j.castSucc
    rw [pencil_aux_eval, smul_sub, smul_smul, mul_inv_cancel₀ hw, one_smul]


/-- Math Workspace anchor: h-df79669c56735831
The reversed pencil as an actual matrix in block coordinates. -/
noncomputable def reversedCompanionPencilMatrix [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι R) (w : R) :
    Matrix (Fin (d + 1) × ι) (Fin (d + 1) × ι) R :=
  w • companionPencilMatrix A 0 + (companionPencilMatrix A 1 - companionPencilMatrix A 0)

theorem reversedCompanionPencilMatrix_mulVec [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι R) (w : R) (u : Fin (d + 1) × ι → R)
    (j : Fin (d + 1)) (i : ι) :
    (reversedCompanionPencilMatrix A w *ᵥ u) (j,i) =
      reversedCompanionPencilAction A w (fun b a => u (b,a)) j i := by
  simp only [reversedCompanionPencilMatrix, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, companionPencilMatrix_mulVec]
  rfl

private theorem pencilAction_map {S : Type*} [CommRing S] (f : R →+* S)
    (A : Fin (d + 2) → Matrix ι ι R) (z : R) (u : Fin (d + 1) → ι → R)
    (j : Fin (d + 1)) (i : ι) :
    f (companionPencilAction A z u j i) =
      companionPencilAction (fun a => (A a).map f) (f z) (fun b a => f (u b a)) j i := by
  refine Fin.lastCases ?_ (fun b => ?_) j
  · simp only [pencil_last_eval, Pi.add_apply, Finset.sum_apply, map_add, map_sum,
      RingHom.map_mulVec, Function.comp_def]
    congr 2
    ext a b
    simp [Matrix.map_apply, smul_eq_mul]
  · simp [pencil_aux_eval, smul_eq_mul]

private theorem companionPencilMatrix_map {S : Type*} [CommRing S] [DecidableEq ι]
    (f : R →+* S) (A : Fin (d + 2) → Matrix ι ι R) (z : R) :
    (companionPencilMatrix A z).map f =
      companionPencilMatrix (fun j => (A j).map f) (f z) := by
  ext iam jbn
  rcases iam with ⟨j,i⟩
  let a : Fin (d + 1) × ι → R := Pi.single jbn 1
  let b : Fin (d + 1) × ι → S := Pi.single jbn 1
  have hb (x : Fin (d + 1) × ι) : f (a x) = b x := by
    by_cases hx : x = jbn <;> simp [a, b, hx]
  change f (companionPencilMatrix A z (j,i) jbn) =
    companionPencilMatrix (fun j => (A j).map f) (f z) (j,i) jbn

  have ha : (companionPencilMatrix A z *ᵥ a) (j,i) = companionPencilMatrix A z (j,i) jbn :=
    congrFun (Matrix.mulVec_single_one (companionPencilMatrix A z) jbn) (j,i)
  have hbb : (companionPencilMatrix (fun j => (A j).map f) (f z) *ᵥ b) (j,i) =
      companionPencilMatrix (fun j => (A j).map f) (f z) (j,i) jbn :=
    congrFun (Matrix.mulVec_single_one _ jbn) (j,i)
  rw [← ha, ← hbb, companionPencilMatrix_mulVec, companionPencilMatrix_mulVec, pencilAction_map]
  simp only [hb]


private theorem reversedCompanionPencilMatrix_map {S : Type*} [CommRing S] [DecidableEq ι]
    (f : R →+* S) (A : Fin (d + 2) → Matrix ι ι R) (w : R) :
    (reversedCompanionPencilMatrix A w).map f =
      reversedCompanionPencilMatrix (fun j => (A j).map f) (f w) := by
  ext i j
  simp only [Matrix.map_apply, reversedCompanionPencilMatrix, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, map_add, map_sub, map_mul]
  have h (z : R) := congrFun (congrFun (companionPencilMatrix_map f A z) i) j
  simp only [Matrix.map_apply] at h
  rw [h 0, h 1, map_zero, map_one]

private theorem reversedCompanionPolynomialValue_map {S : Type*} [CommRing S]
    (f : R →+* S) (A : Fin (d + 2) → Matrix ι ι R) (w : R) :
    (reversedCompanionPolynomialValue A w).map f =
      reversedCompanionPolynomialValue (fun j => (A j).map f) (f w) := by
  classical
  change f.mapMatrix (∑ j : Fin (d + 2), w ^ (j.rev : ℕ) • A j) = _
  rw [map_sum, reversedCompanionPolynomialValue]
  apply Finset.sum_congr rfl
  intro j _
  ext a b
  simp [smul_eq_mul]

noncomputable def reversedCompanionQuotientMap (K : Type*) [CommRing K] (k : ℕ) :
    K[X] →+* companionTruncation K k :=
  Ideal.Quotient.mk _

theorem reversedCompanionPencilMatrix_truncate [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι R) (k : ℕ) :
    (reversedCompanionPencilMatrix (companionPolynomialCoefficients A) Polynomial.X).map
      (reversedCompanionQuotientMap R k) =
    reversedCompanionPencilMatrix (companionTruncatedCoefficients A k)
      (companionTruncatedParameter k 0) := by
  rw [reversedCompanionPencilMatrix_map]
  have hCoeff : (fun j => ((companionPolynomialCoefficients A) j).map
      (reversedCompanionQuotientMap R k)) = companionTruncatedCoefficients A k := by
    funext j
    ext i l
    rfl
  rw [hCoeff]
  simp [reversedCompanionQuotientMap, companionTruncatedParameter]

theorem reversedCompanionPolynomialValue_truncate
    (A : Fin (d + 2) → Matrix ι ι R) (k : ℕ) :
    (reversedCompanionPolynomialValue (companionPolynomialCoefficients A) Polynomial.X).map
      (reversedCompanionQuotientMap R k) =
    reversedCompanionPolynomialValue (companionTruncatedCoefficients A k)
      (companionTruncatedParameter k 0) := by
  rw [reversedCompanionPolynomialValue_map]
  have hCoeff : (fun j => ((companionPolynomialCoefficients A) j).map
      (reversedCompanionQuotientMap R k)) = companionTruncatedCoefficients A k := by
    funext j
    ext i l
    rfl
  rw [hCoeff]
  simp [reversedCompanionQuotientMap, companionTruncatedParameter]


private noncomputable def reversedCompanionPencilMatrixKernelEquiv [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι R) (w : R) :
    LinearMap.ker (reversedCompanionPencilMatrix A w).mulVecLin ≃ₗ[R]
      LinearMap.ker (reversedCompanionPencilAction A w) where
  toFun u := ⟨LinearEquiv.curry R R (Fin (d + 1)) ι u.val, by
    change reversedCompanionPencilAction A w (fun j i => u.val (j,i)) = 0
    funext j i
    have hu : reversedCompanionPencilMatrix A w *ᵥ u.val = 0 := u.property
    have h := congrFun hu (j,i)
    rwa [reversedCompanionPencilMatrix_mulVec] at h⟩
  invFun u := ⟨(LinearEquiv.curry R R (Fin (d + 1)) ι).symm u.val, by
    change (reversedCompanionPencilMatrix A w *ᵥ fun j => u.val j.1 j.2) = 0
    funext ji
    rcases ji with ⟨j,i⟩
    rw [reversedCompanionPencilMatrix_mulVec]
    have hu : reversedCompanionPencilAction A w u.val = 0 := u.property
    exact congrFun (congrFun hu j) i⟩
  left_inv u := Subtype.ext ((LinearEquiv.curry R R (Fin (d + 1)) ι).symm_apply_apply u.val)
  right_inv u := Subtype.ext ((LinearEquiv.curry R R (Fin (d + 1)) ι).apply_symm_apply u.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The computed kernel equivalence acts on both actual symbolic matrices after truncation. -/
noncomputable def reversedCompanionPolynomialMatricesTruncatedEquiv [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι R) (k : ℕ) :
    LinearMap.ker (((reversedCompanionPolynomialValue (companionPolynomialCoefficients A)
      Polynomial.X).map (reversedCompanionQuotientMap R k)).mulVecLin) ≃ₗ[companionTruncation R k]
    LinearMap.ker (((reversedCompanionPencilMatrix (companionPolynomialCoefficients A)
      Polynomial.X).map (reversedCompanionQuotientMap R k)).mulVecLin) := by
  rw [reversedCompanionPolynomialValue_truncate, reversedCompanionPencilMatrix_truncate]
  exact (reversedCompanionTruncatedRootEquiv A k).trans
    (reversedCompanionPencilMatrixKernelEquiv _ _).symm


theorem reversedCompanionPencilMatrix_eq_smul_inv {K : Type*} [Field K] [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι K) {w : K} (hw : w ≠ 0) :
    reversedCompanionPencilMatrix A w = w • companionPencilMatrix A w⁻¹ := by
  ext row col
  let v : Fin (d + 1) × ι → K := Pi.single col 1
  have hLeft : (reversedCompanionPencilMatrix A w *ᵥ v) row =
      reversedCompanionPencilMatrix A w row col :=
    congrFun (Matrix.mulVec_single_one _ col) row
  have hRight : ((w • companionPencilMatrix A w⁻¹) *ᵥ v) row =
      (w • companionPencilMatrix A w⁻¹) row col :=
    congrFun (Matrix.mulVec_single_one _ col) row
  rw [← hLeft, ← hRight, Matrix.smul_mulVec]
  rcases row with ⟨j,i⟩
  rw [reversedCompanionPencilMatrix_mulVec, reversedCompanionPencil_eq_smul_inv A hw]
  change w • (companionPencilAction A w⁻¹ (fun b a => v (b,a)) j i) =
    w • (companionPencilMatrix A w⁻¹ *ᵥ v) (j,i)
  rw [companionPencilMatrix_mulVec]

theorem reversedCompanion_det_eq_off_zero {K : Type*} [Field K] [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι K) {w : K} (hw : w ≠ 0) :
    (reversedCompanionPencilMatrix A w).det = (reversedCompanionPolynomialValue A w).det := by
  rw [reversedCompanionPencilMatrix_eq_smul_inv A hw, Matrix.det_smul, companionPencil_det_eq_eval,
    reversedCompanionPolynomial_eq_smul_inv A hw, Matrix.det_smul, Fintype.card_prod,
    Fintype.card_fin, pow_mul]


private def kernelReindexEquiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix α α R) :
    LinearMap.ker (Matrix.reindex e e M).mulVecLin ≃ₗ[R] LinearMap.ker M.mulVecLin where
  toFun v := ⟨v.val ∘ e, by
    have h : M.submatrix e.symm e.symm *ᵥ v.val = 0 := v.property
    rw [Matrix.submatrix_mulVec_equiv, Equiv.symm_symm] at h
    change M *ᵥ (v.val ∘ e) = 0
    funext i
    simpa [Function.comp_def] using congrFun h (e i)⟩
  invFun v := ⟨v.val ∘ e.symm, by
    change M.submatrix e.symm e.symm *ᵥ (v.val ∘ e.symm) = 0
    have h : M *ᵥ v.val = 0 := v.property
    rw [Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id, h]
    rfl⟩
  left_inv v := Subtype.ext <| by funext i; simp [Function.comp_def]
  right_inv v := Subtype.ext <| by funext i; simp [Function.comp_def]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The symbolic reversed pencil as a square matrix with consecutive finite indices. -/
noncomputable def reversedCompanionPolynomialPencil {n : ℕ}
    (A : Fin (d + 2) → Matrix (Fin n) (Fin n) R) :
    Matrix (Fin ((d + 1) * n)) (Fin ((d + 1) * n)) R[X] :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    (reversedCompanionPencilMatrix (companionPolynomialCoefficients A) Polynomial.X)

/-- Math Workspace anchor: h-df79669c56735831
Actual truncated polynomial matrix kernels agree in consecutive finite coordinates. -/
noncomputable def reversedCompanionFinTruncatedEquiv {n : ℕ}
    (A : Fin (d + 2) → Matrix (Fin n) (Fin n) R) (k : ℕ) :
    LinearMap.ker (((reversedCompanionPolynomialValue (companionPolynomialCoefficients A)
      Polynomial.X).map (reversedCompanionQuotientMap R k)).mulVecLin) ≃ₗ[companionTruncation R k]
    LinearMap.ker (((reversedCompanionPolynomialPencil A).map
      (reversedCompanionQuotientMap R k)).mulVecLin) :=
  (reversedCompanionPolynomialMatricesTruncatedEquiv A k).trans
    (kernelReindexEquiv finProdFinEquiv _).symm


omit [Fintype ι] in
private theorem companionPolynomialCoefficients_eval {K : Type*} [CommRing K]
    (A : Fin (d + 2) → Matrix ι ι K) (w : K) :
    (fun j => ((companionPolynomialCoefficients A) j).map (Polynomial.evalRingHom w)) = A := by
  funext j
  ext i l
  simp [companionPolynomialCoefficients]

private theorem reversedCompanionPencilDet_eval {K : Type*} [CommRing K] [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι K) (w : K) :
    ((reversedCompanionPencilMatrix (companionPolynomialCoefficients A)
      Polynomial.X).det).eval w = (reversedCompanionPencilMatrix A w).det := by
  change (Polynomial.evalRingHom w) _ = _
  rw [RingHom.map_det]
  change ((reversedCompanionPencilMatrix (companionPolynomialCoefficients A) Polynomial.X).map
    (Polynomial.evalRingHom w)).det = _
  rw [reversedCompanionPencilMatrix_map, companionPolynomialCoefficients_eval]
  simp

private theorem reversedCompanionPolynomialDet_eval {K : Type*} [CommRing K] [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι K) (w : K) :
    ((reversedCompanionPolynomialValue (companionPolynomialCoefficients A)
      Polynomial.X).det).eval w = (reversedCompanionPolynomialValue A w).det := by
  change (Polynomial.evalRingHom w) _ = _
  rw [RingHom.map_det]
  change ((reversedCompanionPolynomialValue (companionPolynomialCoefficients A) Polynomial.X).map
    (Polynomial.evalRingHom w)).det = _
  rw [reversedCompanionPolynomialValue_map, companionPolynomialCoefficients_eval]
  simp

/-- Math Workspace anchor: h-df79669c56735831
The actual two reversed determinant polynomials coincide. -/
theorem reversedCompanion_equal_determinant_polynomials {K : Type*} [Field K] [Infinite K]
    [DecidableEq ι] (A : Fin (d + 2) → Matrix ι ι K) :
    (reversedCompanionPencilMatrix (companionPolynomialCoefficients A) Polynomial.X).det =
      (reversedCompanionPolynomialValue (companionPolynomialCoefficients A) Polynomial.X).det := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_univ.diff (Set.finite_singleton (0 : K))).mono ?_
  intro w hw
  have hne : w ≠ 0 := fun h => hw.2 (by simp [h])
  change _ = _
  rw [reversedCompanionPencilDet_eval, reversedCompanionPolynomialDet_eval]
  exact reversedCompanion_det_eq_off_zero A hne


omit [Fintype ι] in
private theorem reversedCompanionPolynomialValue_reverse
    (A : Fin (d + 2) → Matrix ι ι R) (w : R) :
    reversedCompanionPolynomialValue (fun j => A j.rev) w =
      companionMatrixPolynomialValue A w :=
  Equiv.sum_comp Fin.revPerm (fun j : Fin (d + 2) => w ^ (j : ℕ) • A j)

private theorem forwardCompanionPolynomialDet_eval {K : Type*} [CommRing K] [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι K) (w : K) :
    ((companionMatrixPolynomialValue (companionPolynomialCoefficients A)
      Polynomial.X).det).eval w = (companionMatrixPolynomialValue A w).det := by
  rw [← reversedCompanionPolynomialValue_reverse (companionPolynomialCoefficients A)]
  change ((reversedCompanionPolynomialValue (companionPolynomialCoefficients (fun j => A j.rev))
    Polynomial.X).det).eval w = _
  rw [reversedCompanionPolynomialDet_eval, reversedCompanionPolynomialValue_reverse]

/-- Math Workspace anchor: h-df79669c56735831
Reversal preserves regularity at the specified grade. -/
theorem reversedCompanionPolynomial_regular {K : Type*} [Field K] [Infinite K] [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι K)
    (hA : (companionMatrixPolynomialValue (companionPolynomialCoefficients A) Polynomial.X).det ≠ 0) :
    (reversedCompanionPolynomialValue (companionPolynomialCoefficients A) Polynomial.X).det ≠ 0 := by
  intro hz
  apply hA
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_univ.diff (Set.finite_singleton (0 : K))).mono ?_
  intro w hw
  have hne : w ≠ 0 := fun h => hw.2 (by simp [h])
  have hRev : (reversedCompanionPolynomialValue A w⁻¹).det = 0 := by
    rw [← reversedCompanionPolynomialDet_eval, hz, Polynomial.eval_zero]
  have hForward : companionMatrixPolynomialValue A w =
      w ^ (d + 1) • reversedCompanionPolynomialValue A w⁻¹ := by
    rw [← reversedCompanionPolynomialValue_reverse A w,
      reversedCompanionPolynomial_eq_smul_inv _ hne,
      ← reversedCompanionPolynomialValue_reverse (fun j => A j.rev)]
    simp
  change _ = (0 : K[X]).eval w
  rw [forwardCompanionPolynomialDet_eval, hForward, Matrix.det_smul, hRev, mul_zero,
    Polynomial.eval_zero]


private theorem truncatedLocalPolynomialEval_zero_eq {K : Type*} [Field K] (k : ℕ) :
    truncatedLocalPolynomialEval k (0 : K) = reversedCompanionQuotientMap K k := by
  apply RingHom.ext
  intro p
  change (Ideal.Quotient.mk _) (p.comp (Polynomial.X + Polynomial.C 0)) =
    (Ideal.Quotient.mk _) p
  simp

set_option synthInstance.maxHeartbeats 120000 in
/-- Math Workspace anchor: h-df79669c56735831
At every truncation length the actual symbolic kernels have equal dimensions. -/
theorem reversedCompanion_symbolic_truncated_dimension_eq {K : Type*} [Field K] {n : ℕ}
    (A : Fin (d + 2) → Matrix (Fin n) (Fin n) K) (k : ℕ) :
    truncatedMatrixKernelDimension
      (reversedCompanionPolynomialValue (companionPolynomialCoefficients A) Polynomial.X) 0 k =
    truncatedMatrixKernelDimension (reversedCompanionPolynomialPencil A) 0 k := by
  let agrees (f : K[X] →+* companionTruncation K k) : Prop :=
    Module.finrank K (LinearMap.ker (((reversedCompanionPolynomialValue
      (companionPolynomialCoefficients A) Polynomial.X).map f).mulVecLin)) =
    Module.finrank K (LinearMap.ker (((reversedCompanionPolynomialPencil A).map f).mulVecLin))
  change agrees (truncatedLocalPolynomialEval k 0)
  exact (congrArg agrees (truncatedLocalPolynomialEval_zero_eq (K := K) k)).mpr
    (((reversedCompanionFinTruncatedEquiv A k).restrictScalars K).finrank_eq)

/-- Math Workspace anchor: h-df79669c56735831
Every positive local Smith exponent occurs equally often in the two reversed matrices. -/
theorem reversedCompanion_positiveLocalExponents_eq {K : Type*} [Field K] {n : ℕ}
    (A : Fin (d + 2) → Matrix (Fin n) (Fin n) K)
    (S : RationalCanonicalForm.SmithForm
      (reversedCompanionPolynomialValue (companionPolynomialCoefficients A) Polynomial.X))
    (T : RationalCanonicalForm.SmithForm (reversedCompanionPolynomialPencil A))
    (a : ℕ) (ha : 0 < a) :
    (Finset.univ.filter fun i => (S.factors i).rootMultiplicity 0 = a).card =
      (Finset.univ.filter fun i => (T.factors i).rootMultiplicity 0 = a).card :=
  truncated_smith_positive_exponents_eq_of_kernel_dims S T 0 0
    (reversedCompanion_symbolic_truncated_dimension_eq A) a ha


/-- Math Workspace anchor: h-df79669c56735831
Both reversed matrices admit actual Smith forms when the original matrix polynomial is regular. -/
theorem reversedCompanion_exists_smithForms {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (A : Fin (d + 2) → Matrix (Fin n) (Fin n) K)
    (hA : (companionMatrixPolynomialValue (companionPolynomialCoefficients A) Polynomial.X).det ≠ 0) :
    Nonempty (RationalCanonicalForm.SmithForm
      (reversedCompanionPolynomialValue (companionPolynomialCoefficients A) Polynomial.X)) ∧
    Nonempty (RationalCanonicalForm.SmithForm (reversedCompanionPolynomialPencil A)) := by
  have hRev := reversedCompanionPolynomial_regular A hA
  have hPencil : (reversedCompanionPolynomialPencil A).det ≠ 0 := by
    rw [reversedCompanionPolynomialPencil, Matrix.det_reindex_self,
      reversedCompanion_equal_determinant_polynomials]
    exact hRev
  exact ⟨RationalCanonicalForm.exists_smith_form _ hRev,
    RationalCanonicalForm.exists_smith_form _ hPencil⟩

/-- Math Workspace anchor: h-df79669c56735831
The two algebraic multiplicities at infinity are equal. -/
theorem reversedCompanion_infinity_algebraicMultiplicity_eq {K : Type*} [Field K] [Infinite K]
    {n : ℕ} (A : Fin (d + 2) → Matrix (Fin n) (Fin n) K) :
    Polynomial.rootMultiplicity 0
      (reversedCompanionPolynomialValue (companionPolynomialCoefficients A) Polynomial.X).det =
    Polynomial.rootMultiplicity 0 (reversedCompanionPolynomialPencil A).det := by
  rw [reversedCompanionPolynomialPencil, Matrix.det_reindex_self,
    reversedCompanion_equal_determinant_polynomials]

/-- Math Workspace anchor: h-df79669c56735831
The two geometric multiplicities at infinity are equal. -/
theorem reversedCompanion_infinity_geometricMultiplicity_eq {K : Type*} [Field K] [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι K) :
    Module.finrank K (LinearMap.ker (reversedCompanionPolynomialValue A 0).mulVecLin) =
    Module.finrank K (LinearMap.ker (reversedCompanionPencilMatrix A 0).mulVecLin) :=
  ((reversedCompanionPencilKernelEquiv A 0).symm.trans
    (reversedCompanionPencilMatrixKernelEquiv A 0).symm).finrank_eq

end MathLibrary.LinearAlgebra
