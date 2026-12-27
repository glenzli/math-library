import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix
open scoped BigOperators Polynomial

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {d : ℕ}

/-- Math Workspace anchor: h-88be741e30bc27a2
Evaluation of a matrix polynomial of specified grade d+1. -/
def companionMatrixPolynomialValue (A : Fin (d + 2) → Matrix ι ι R) (z : R) : Matrix ι ι R :=
  ∑ j : Fin (d + 2), z ^ (j : ℕ) • A j

private def companionPencilActionFun (A : Fin (d + 2) → Matrix ι ι R) (z : R)
    (u : Fin (d + 1) → ι → R) : Fin (d + 1) → ι → R :=
  Fin.lastCases
    ((∑ j : Fin d, (A j.castSucc.castSucc).mulVec (u j.castSucc)) +
      (A (Fin.last d).castSucc + z • A (Fin.last (d + 1))).mulVec (u (Fin.last d)))
    (fun i => z • u i.castSucc - u i.succ)

/-- Math Workspace anchor: h-88be741e30bc27a2
The companion pencil in block coordinates, with its given last row and auxiliary recurrences. -/
def companionPencilAction (A : Fin (d + 2) → Matrix ι ι R) (z : R) :
    (Fin (d + 1) → ι → R) →ₗ[R] (Fin (d + 1) → ι → R) where
  toFun := companionPencilActionFun A z
  map_add' u v := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [companionPencilActionFun, Matrix.mulVec_add, Finset.sum_add_distrib, add_add_add_comm]
    · simp [companionPencilActionFun, smul_add, sub_add_sub_comm]
  map_smul' c u := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [companionPencilActionFun, Matrix.mulVec_smul, Finset.smul_sum, smul_add]
    · simp [companionPencilActionFun, smul_sub, smul_comm z c]

private theorem companion_chain_of_zero (A : Fin (d + 2) → Matrix ι ι R) (z : R)
    {u : Fin (d + 1) → ι → R} (hu : companionPencilAction A z u = 0) :
    ∀ j, u j = z ^ (j : ℕ) • u 0 := by
  have hstep (i : Fin d) : u i.succ = z • u i.castSucc := by
    have hi := congrFun hu i.castSucc
    change companionPencilActionFun A z u i.castSucc = 0 at hi
    simpa only [companionPencilActionFun, Fin.lastCases_castSucc, sub_eq_zero, eq_comm] using hi
  intro j
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [hstep i, ih, smul_smul, Fin.val_succ, Fin.val_castSucc, pow_succ']

private theorem companion_last_chain (A : Fin (d + 2) → Matrix ι ι R) (z : R) (x : ι → R) :
    companionPencilAction A z (fun j => z ^ (j : ℕ) • x) (Fin.last d) =
      (companionMatrixPolynomialValue A z).mulVec x := by
  change companionPencilActionFun A z (fun j => z ^ (j : ℕ) • x) (Fin.last d) = _
  simp only [companionPencilActionFun, Fin.lastCases_last, Fin.val_castSucc, Fin.val_last,
    Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, smul_smul,
    companionMatrixPolynomialValue, Matrix.sum_mulVec]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Fin.val_castSucc, pow_succ, add_assoc]

/-- Math Workspace anchor: h-88be741e30bc27a2
The actual pencil kernel consists exactly of chains lifted from the polynomial kernel. -/
theorem companion_pencil_kernel_iff (A : Fin (d + 2) → Matrix ι ι R) (z : R)
    (u : Fin (d + 1) → ι → R) :
    companionPencilAction A z u = 0 ↔
      (∀ j, u j = z ^ (j : ℕ) • u 0) ∧ (companionMatrixPolynomialValue A z).mulVec (u 0) = 0 := by
  constructor
  · intro hu
    have hchain := companion_chain_of_zero A z hu
    refine ⟨hchain, ?_⟩
    rw [← companion_last_chain A z (u 0), ← funext hchain, hu, Pi.zero_apply]
  · rintro ⟨hchain, hx⟩
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [funext hchain, companion_last_chain, hx, Pi.zero_apply]
    · change companionPencilActionFun A z u i.castSucc = 0
      simp only [companionPencilActionFun, Fin.lastCases_castSucc, hchain i.castSucc, hchain i.succ,
        Fin.val_castSucc, Fin.val_succ, smul_smul, pow_succ', sub_self]


/-- Math Workspace anchor: h-88be741e30bc27a2
The first-block projection and geometric chain are mutually inverse linear maps on the kernels. -/
def companionPencilKernelEquiv (A : Fin (d + 2) → Matrix ι ι R) (z : R) :
    LinearMap.ker (companionPencilAction A z) ≃ₗ[R]
      LinearMap.ker (companionMatrixPolynomialValue A z).mulVecLin where
  toFun u := ⟨u.val 0, (companion_pencil_kernel_iff A z u.val).mp u.property |>.2⟩
  invFun x := by
    let u (j : Fin (d + 1)) := z ^ (j : ℕ) • x.val
    have h0 : u 0 = x.val := by simp [u]
    refine ⟨u, (companion_pencil_kernel_iff A z u).mpr ⟨?_, ?_⟩⟩
    · intro j
      exact congrArg (z ^ (j : ℕ) • ·) h0.symm
    · rw [h0]
      exact x.property
  left_inv u := Subtype.ext <| (funext (companion_chain_of_zero A z u.property)).symm
  right_inv x := Subtype.ext <| by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Math Workspace anchor: h-88be741e30bc27a2
The forward map from the pencil kernel is the first-block projection. -/
@[simp]
theorem companionPencilKernelEquiv_apply (A : Fin (d + 2) → Matrix ι ι R) (z : R)
    (u : LinearMap.ker (companionPencilAction A z)) :
    (companionPencilKernelEquiv A z u).val = u.val 0 := rfl

/-- Math Workspace anchor: h-88be741e30bc27a2
The inverse map is the geometric chain extension. -/
@[simp]
theorem companionPencilKernelEquiv_symm_apply (A : Fin (d + 2) → Matrix ι ι R) (z : R)
    (x : LinearMap.ker (companionMatrixPolynomialValue A z).mulVecLin) (j : Fin (d + 1)) :
    ((companionPencilKernelEquiv A z).symm x).val j = z ^ (j : ℕ) • x.val := rfl


section TruncatedRoots

variable {K : Type*} [CommRing K]

/-- Math Workspace anchor: h-7f1cbba771421639
The coefficient ring of truncated root vectors. -/
abbrev companionTruncation (K : Type*) [CommRing K] (k : ℕ) :=
  K[X] ⧸ Ideal.span ({Polynomial.X ^ k} : Set K[X])

/-- Math Workspace anchor: h-7f1cbba771421639
The local argument given by the center plus the indeterminate. -/
noncomputable def companionTruncatedParameter (k : ℕ) (center : K) : companionTruncation K k :=
  Ideal.Quotient.mk _ (Polynomial.C center + Polynomial.X)

/-- Math Workspace anchor: h-7f1cbba771421639
The constant coefficient of a truncated polynomial is independent of its representative. -/
noncomputable def companionTruncatedConstant (K : Type*) [CommRing K] (k : ℕ) (hk : k ≠ 0) :
    companionTruncation K k →+* K :=
  Ideal.Quotient.lift _ (Polynomial.evalRingHom 0) <| by
    intro f hf
    apply (show Ideal.span ({Polynomial.X ^ k} : Set K[X]) ≤
        RingHom.ker (Polynomial.evalRingHom 0) from Ideal.span_le.mpr ?_) hf
    intro q hq
    rw [Set.mem_singleton_iff] at hq
    subst q
    change (Polynomial.X ^ k : K[X]).eval 0 = 0
    rw [Polynomial.eval_pow, Polynomial.eval_X, zero_pow hk]

/-- Math Workspace anchor: h-7f1cbba771421639
The coefficient matrices embed as constant matrices in the truncated ring. -/
noncomputable def companionTruncatedCoefficients (A : Fin (d + 2) → Matrix ι ι K) (k : ℕ) :
    Fin (d + 2) → Matrix ι ι (companionTruncation K k) :=
  fun j => (A j).map fun a => Ideal.Quotient.mk _ (Polynomial.C a)

local notation "evalAt" => companionMatrixPolynomialValue
local notation "pencil" => companionPencilAction
local notation "truncA" => companionTruncatedCoefficients
local notation "truncZ" => companionTruncatedParameter

/-- Math Workspace anchor: h-7f1cbba771421639
Geometric chain extension gives an isomorphism of the actual polynomial quotient kernels. -/
noncomputable def companionTruncatedRootEquiv (A : Fin (d + 2) → Matrix ι ι K) (k : ℕ) (center : K) :
    LinearMap.ker (evalAt (truncA A k) (truncZ k center)).mulVecLin ≃ₗ[companionTruncation K k]
      LinearMap.ker (pencil (truncA A k) (truncZ k center)) :=
  (companionPencilKernelEquiv (truncA A k) (truncZ k center)).symm

/-- Math Workspace anchor: h-7f1cbba771421639
The root vector is sent to its geometric chain in the truncated ring. -/
@[simp]
theorem companionTruncatedRootEquiv_apply (A : Fin (d + 2) → Matrix ι ι K)
    (k : ℕ) (center : K) (x : LinearMap.ker (evalAt (truncA A k) (truncZ k center)).mulVecLin)
    (j : Fin (d + 1)) :
    (companionTruncatedRootEquiv A k center x).val j = (truncZ k center) ^ (j : ℕ) • x.val := rfl

/-- Math Workspace anchor: h-7f1cbba771421639
The inverse is the first-block projection in the truncated ring. -/
@[simp]
theorem companionTruncatedRootEquiv_symm_apply (A : Fin (d + 2) → Matrix ι ι K)
    (k : ℕ) (center : K) (u : LinearMap.ker (pencil (truncA A k) (truncZ k center))) :
    ((companionTruncatedRootEquiv A k center).symm u).val = u.val 0 := rfl

/-- Math Workspace anchor: h-7f1cbba771421639
The geometric chain preserves and reflects nonzero constant coefficient. -/
theorem companionTruncatedRootEquiv_constant_ne_zero_iff (A : Fin (d + 2) → Matrix ι ι K)
    (k : ℕ) (hk : k ≠ 0) (center : K)
    (x : LinearMap.ker (evalAt (truncA A k) (truncZ k center)).mulVecLin) :
    (fun (j : Fin (d + 1)) (i : ι) => companionTruncatedConstant K k hk
      ((companionTruncatedRootEquiv A k center x).val j i)) ≠ 0 ↔
        (fun i : ι => companionTruncatedConstant K k hk (x.val i)) ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    funext i
    have hi := congrFun (congrFun h 0) i
    simpa only [companionTruncatedRootEquiv_apply, Fin.val_zero, pow_zero, one_smul,
      Pi.zero_apply] using hi
  · intro h
    funext j i
    have hi := congrFun h i
    change companionTruncatedConstant K k hk (x.val i) = 0 at hi
    rw [companionTruncatedRootEquiv_apply, Pi.smul_apply, smul_eq_mul, map_mul, hi, mul_zero]
    rfl

end TruncatedRoots

end MathLibrary.LinearAlgebra
