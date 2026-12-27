import MathLibrary.LinearAlgebra.TruncatedSmithKernelDimension
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Geometric and determinant multiplicities of a truncated matrix kernel

Evaluation at zero identifies the first truncation with the ground field.
A Smith factorization identifies the determinant root multiplicity and
therefore the stable dimension of the higher truncated kernels.
-/

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial
open RationalCanonicalForm (SmithForm)
open scoped BigOperators Polynomial

noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

private def truncationOneAlgEquiv : companionTruncation K 1 ≃ₐ[K] K :=
  (Ideal.quotientEquivAlgOfEq K (show Ideal.span ({(X : K[X]) ^ 1} : Set K[X]) =
    Ideal.span ({X - C (0 : K)} : Set K[X]) by simp)).trans
    (Polynomial.quotientSpanXSubCAlgEquiv (0 : K))

private theorem truncationOne_evaluate (center : K) (p : K[X]) :
    truncationOneAlgEquiv (truncatedLocalPolynomialEval 1 center p) = p.eval center := by
  change truncationOneAlgEquiv (Ideal.Quotient.mk _ (p.comp (X + C center))) = _
  rw [truncationOneAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Polynomial.quotientSpanXSubCAlgEquiv_mk, eval_comp, eval_add, eval_X, eval_C, zero_add]

/-- The first truncated kernel has the dimension of the actual kernel at the given center.
Math Workspace anchor: h-1634141bea08f982 -/
theorem truncated_kernel_dimension_one (P : Matrix (Fin n) (Fin n) K[X]) (center : K) :
    truncatedMatrixKernelDimension P center 1 =
      Module.finrank K (LinearMap.ker (P.map (Polynomial.evalRingHom center)).mulVecLin) := by
  let A := P.map (truncatedLocalPolynomialEval 1 center)
  let B := P.map (Polynomial.evalRingHom center)
  let e : companionTruncation K 1 ≃ₐ[K] K := truncationOneAlgEquiv
  let E : (Fin n → companionTruncation K 1) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.piCongrRight fun _ => e.toLinearEquiv
  let f := A.mulVecLin.restrictScalars K
  have hAB : A.map e.toRingHom = B := by
    ext i j
    exact truncationOne_evaluate center (P i j)
  have hMap (x : Fin n → companionTruncation K 1) : E (A *ᵥ x) = B *ᵥ E x := by
    funext i
    calc
      _ = (A.map e.toRingHom *ᵥ (e.toRingHom ∘ x)) i :=
        RingHom.map_mulVec e.toRingHom A x i
      _ = _ := by rw [hAB]; rfl
  have hKer : (LinearMap.ker B.mulVecLin).comap E.toLinearMap = LinearMap.ker f := by
    ext x
    change B *ᵥ E x = 0 ↔ A *ᵥ x = 0
    rw [← hMap]
    exact E.map_eq_zero_iff
  have hDim : Module.finrank K ((LinearMap.ker B.mulVecLin).comap E.toLinearMap) =
      Module.finrank K (LinearMap.ker B.mulVecLin) :=
    (E.ofSubmodule' _).finrank_eq
  rw [hKer] at hDim
  exact hDim

private theorem rootMultiplicity_unit (center : K) {p : K[X]} (hp : IsUnit p) :
    p.rootMultiplicity center = 0 :=
  Polynomial.rootMultiplicity_eq_zero (fun hz => (hp.map (Polynomial.evalRingHom center)).ne_zero hz)

private theorem rootMultiplicity_factor_product (center : K) {ι : Type*} (T : Finset ι)
    (b : ι → K[X]) (hb : ∀ i ∈ T, b i ≠ 0) :
    (∏ i ∈ T, b i).rootMultiplicity center = ∑ i ∈ T, (b i).rootMultiplicity center := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    have hBi : b i ≠ 0 := hb i (Finset.mem_insert_self i T)
    have hT : ∀ j ∈ T, b j ≠ 0 := fun j hj => hb j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hBi (Finset.prod_ne_zero_iff.mpr hT)), ih hT]

/-- The determinant root multiplicity is the sum of the root multiplicities of the Smith factors.
Math Workspace anchor: h-1634141bea08f982 -/
theorem smith_determinant_rootMultiplicity {P : Matrix (Fin n) (Fin n) K[X]}
    (S : SmithForm P) (center : K) :
    P.det.rootMultiplicity center = ∑ i, (S.factors i).rootMultiplicity center := by
  let L := (S.left : Matrix (Fin n) (Fin n) K[X]).det
  let R := (S.right : Matrix (Fin n) (Fin n) K[X]).det
  have hL : IsUnit L := (Matrix.isUnit_iff_isUnit_det _).mp S.left.isUnit
  have hR : IsUnit R := (Matrix.isUnit_iff_isUnit_det _).mp S.right.isUnit
  have hdet : L * P.det * R = ∏ i, S.factors i := by
    simpa only [Matrix.det_mul, Matrix.det_diagonal] using congrArg Matrix.det S.diagonal
  have hFactors (i : Fin n) (_ : i ∈ (Finset.univ : Finset (Fin n))) : S.factors i ≠ 0 :=
    (S.monic i).ne_zero
  have hnz : L * P.det * R ≠ 0 := by
    rw [hdet]
    exact Finset.prod_ne_zero_iff.mpr hFactors
  have hnz' : L * P.det ≠ 0 := (mul_ne_zero_iff.mp hnz).1
  have hr : (L * P.det * R).rootMultiplicity center =
      (∏ i, S.factors i).rootMultiplicity center :=
    congrArg (Polynomial.rootMultiplicity center) hdet
  rw [Polynomial.rootMultiplicity_mul hnz, Polynomial.rootMultiplicity_mul hnz',
    rootMultiplicity_unit center hL, rootMultiplicity_unit center hR, zero_add, add_zero] at hr
  exact hr.trans (rootMultiplicity_factor_product center Finset.univ S.factors hFactors)

/-- The truncated kernel dimension equals the determinant root multiplicity once the truncation length reaches it.
Math Workspace anchor: h-1634141bea08f982 -/
theorem truncated_smith_kernel_eq_det_multiplicity {P : Matrix (Fin n) (Fin n) K[X]}
    (S : SmithForm P) (center : K) {k : ℕ} (hk : P.det.rootMultiplicity center ≤ k) :
    truncatedMatrixKernelDimension P center k = P.det.rootMultiplicity center := by
  have hRoot := smith_determinant_rootMultiplicity S center
  have hBound (i : Fin n) : (S.factors i).rootMultiplicity center ≤ k := by
    have hTerm : (S.factors i).rootMultiplicity center ≤ ∑ j, (S.factors j).rootMultiplicity center :=
      Finset.single_le_sum (fun j _ => Nat.zero_le ((S.factors j).rootMultiplicity center))
        (Finset.mem_univ i)
    exact hTerm.trans (hRoot ▸ hk)
  rw [truncated_smith_kernel_finrank S center k, hRoot]
  exact Finset.sum_congr rfl (fun i _ => min_eq_right (hBound i))

end

end MathLibrary.LinearAlgebra
