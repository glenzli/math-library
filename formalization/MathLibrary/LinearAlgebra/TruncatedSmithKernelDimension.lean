import MathLibrary.HomologicalAlgebra.TruncatedSyzygyPeriod
import MathLibrary.LinearAlgebra.CompanionPencilKernel
import MathLibrary.LinearAlgebra.RationalCanonicalForm
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Local Smith exponents from truncated polynomial kernels

Polynomial evaluation in the actual quotient carries the Smith row and
column transformations to invertible transformations. The diagonal kernels
split into scalar power kernels, so differences in their dimensions count
the positive local exponents.
-/

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial
open RationalCanonicalForm (SmithForm)
open MathLibrary.HomologicalAlgebra
open MathLibrary.HomologicalAlgebra.TruncatedPolynomialPeriodic
open MathLibrary.HomologicalAlgebra.TruncatedStableHom
open MathLibrary.HomologicalAlgebra.TruncatedSyzygyPeriod
open scoped Polynomial BigOperators

noncomputable section

universe u v
variable {K : Type u} [Field K]

/-- The kernel of multiplication by the truncated indeterminate to power a has dimension min(k, a).
Math Workspace anchor: h-e51813b91133b1dd -/
theorem truncated_power_kernel_finrank (k a : ℕ) :
    Module.finrank K (LinearMap.ker (LinearMap.mulLeft (companionTruncation K k)
      ((companionTruncatedParameter k (0 : K)) ^ a))) = min k a := by
  have hUniformizer : companionTruncatedParameter k (0 : K) =
      (show companionTruncation K k from x K k) := by
    rw [companionTruncatedParameter, map_zero, zero_add]
    rfl
  rw [hUniformizer]
  change Module.finrank K (LinearMap.ker (regularMul K k a)) = min k a
  have hKer : LinearMap.ker (regularMul K k a) = LinearMap.ker (q K k (k - a)) := by
    ext y
    obtain ⟨p, rfl⟩ := (Ideal.Quotient.mk_surjective (I := polynomialPowerIdeal K k)) y
    change regularMul K k a (red K k p) = 0 ↔ blockProj K k (k - a) p = 0
    rw [regularMul_kernel_red, block_proj_zero K k (k - a) (Nat.sub_le k a)]
  rw [hKer]
  have hDim := ((syzygyKernelEquiv K k (k - a) (Nat.sub_le k a)).restrictScalars K).finrank_eq
  rw [← hDim, block_finrank K k (k - (k - a)) (Nat.sub_le k (k - a))]
  omega

/-- Polynomial evaluation at the center plus the truncated indeterminate.
Math Workspace anchor: h-e51813b91133b1dd -/
def truncatedLocalPolynomialEval (k : ℕ) (center : K) : Polynomial K →+* companionTruncation K k :=
  (red K k).comp (Polynomial.compRingHom (Polynomial.X + Polynomial.C center))

/-- Shift-and-reduce agrees with evaluation at the actual truncated companion parameter.
Math Workspace anchor: h-e51813b91133b1dd -/
theorem truncatedLocalPolynomialEval_eq_eval₂ (k : ℕ) (center : K) (p : Polynomial K) :
    truncatedLocalPolynomialEval k center p =
      p.eval₂ (algebraMap K (companionTruncation K k)) (companionTruncatedParameter k center) := by
  change (red K k) (p.eval₂ Polynomial.C (X + C center)) = _
  rw [Polynomial.hom_eval₂, add_comm (Polynomial.X : K[X]) (C center)]
  rfl

private theorem truncated_constant_unit (k : ℕ) {p : Polynomial K} (hp : p.eval 0 ≠ 0) :
    IsUnit (red K k p) := by
  have hD : (X : K[X]) ∣ p - C (p.eval 0) := X_dvd_iff.mpr (by
    simp [Polynomial.coeff_zero_eq_eval_zero])
  have hN : IsNilpotent (red K k (p - C (p.eval 0))) := by
    obtain ⟨r, hr⟩ := hD
    refine ⟨k, ?_⟩
    rw [hr, map_mul, mul_pow]
    change (x K k)^k * (red K k r)^k = 0
    rw [x_pow_m, zero_mul]
  have hU : IsUnit (red K k (C (p.eval 0))) :=
    ((isUnit_iff_ne_zero.mpr hp).map Polynomial.C).map (red K k)
  have hSum : red K k p = red K k (p - C (p.eval 0)) + red K k (C (p.eval 0)) := by
    rw [← map_add, sub_add_cancel]
  rw [hSum]
  exact hN.isUnit_add_right_of_commute hU (Commute.all _ _)

private theorem truncatedLocalPolynomialEval_uniformizer (k : ℕ) (center : K) :
    truncatedLocalPolynomialEval k center (X - C center) = companionTruncatedParameter k (0 : K) := by
  change red K k ((X - C center).comp (X + C center)) = _
  rw [sub_comp, X_comp, C_comp, add_sub_cancel_right, companionTruncatedParameter, map_zero,
    zero_add]
  rfl

/-- Multiplication by an evaluated nonzero polynomial has kernel dimension given by its root multiplicity.
Math Workspace anchor: h-e51813b91133b1dd -/
theorem truncated_local_polynomial_kernel_finrank (k : ℕ) (center : K)
    {p : K[X]} (hp : p ≠ 0) :
    Module.finrank K (LinearMap.ker (LinearMap.mulLeft (companionTruncation K k)
      (truncatedLocalPolynomialEval k center p))) = min k (p.rootMultiplicity center) := by
  obtain ⟨q, hFactor, hNotRoot⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp center
  let a := p.rootMultiplicity center
  let u := truncatedLocalPolynomialEval k center q
  have hEval : q.eval center ≠ 0 := fun h => hNotRoot (dvd_iff_isRoot.mpr h)
  have hUnit : IsUnit u := by
    apply truncated_constant_unit
    change (q.comp (X + C center)).eval 0 ≠ 0
    rw [eval_comp, eval_add, eval_X, eval_C, zero_add]
    exact hEval
  have hEq : truncatedLocalPolynomialEval k center p = (companionTruncatedParameter k (0 : K))^a * u := by
    conv_lhs => rw [hFactor, map_mul, map_pow, truncatedLocalPolynomialEval_uniformizer]
  have hKer :
      LinearMap.ker (LinearMap.mulLeft (companionTruncation K k)
        (truncatedLocalPolynomialEval k center p)) =
        LinearMap.ker (LinearMap.mulLeft (companionTruncation K k)
          ((companionTruncatedParameter k (0 : K))^a)) := by
    ext y
    change truncatedLocalPolynomialEval k center p * y = 0 ↔ (companionTruncatedParameter k (0 : K))^a * y = 0
    rw [hEq, show ((companionTruncatedParameter k (0 : K))^a * u) * y = ((companionTruncatedParameter k (0 : K))^a * y) * u by ac_rfl]
    constructor
    · intro h
      exact hUnit.mul_left_injective (by simpa only [zero_mul] using h)
    · intro h
      rw [h, zero_mul]
  rw [hKer]
  exact truncated_power_kernel_finrank k a


private def kernelEquivOfUnitChanges {R : Type v} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι R)
    (U V : (Matrix ι ι R)ˣ) :
    LinearMap.ker ((U : Matrix ι ι R) * P * (V : Matrix ι ι R)).mulVecLin ≃ₗ[R]
      LinearMap.ker P.mulVecLin := by
  let L : (ι → R) ≃ₗ[R] ι → R := (Matrix.GeneralLinearGroup.toLin U).toLinearEquiv
  let W : (ι → R) ≃ₗ[R] ι → R := (Matrix.GeneralLinearGroup.toLin V).toLinearEquiv
  have hL : L.toLinearMap = (U : Matrix ι ι R).mulVecLin :=
    Matrix.GeneralLinearGroup.coe_toLin U
  have hW : W.toLinearMap = (V : Matrix ι ι R).mulVecLin :=
    Matrix.GeneralLinearGroup.coe_toLin V
  have hKerL : LinearMap.ker L.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr L.injective
  have hKer : LinearMap.ker ((U : Matrix ι ι R) * P * (V : Matrix ι ι R)).mulVecLin =
      (LinearMap.ker P.mulVecLin).comap W.toLinearMap := by
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, ← hL, ← hW, LinearMap.comp_assoc,
      LinearMap.ker_comp_of_ker_eq_bot _ hKerL, LinearMap.ker_comp]
  rw [hKer]
  exact W.ofSubmodule' _

private def diagonalKernelPiEquiv {R : Type v} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → R) :
    LinearMap.ker (Matrix.diagonal b).mulVecLin ≃ₗ[R]
      ∀ i, LinearMap.ker (LinearMap.mulLeft R (b i)) where
  toFun y i := ⟨y.val i, by
    change b i * y.val i = 0
    have h := congrFun (LinearMap.mem_ker.mp y.property) i
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Pi.zero_apply] using h⟩
  invFun y := ⟨fun i => (y i).val, by
    apply LinearMap.mem_ker.mpr
    funext i
    change ((Matrix.diagonal b) *ᵥ fun j => (y j).val) i = 0
    rw [Matrix.mulVec_diagonal]
    exact LinearMap.mem_ker.mp (y i).property⟩
  left_inv y := Subtype.ext rfl
  right_inv y := funext fun i => Subtype.ext rfl
  map_add' y z := funext fun i => Subtype.ext rfl
  map_smul' c y := funext fun i => Subtype.ext rfl

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem truncated_diagonal_kernel_finrank {n : ℕ} (k : ℕ)
    (b : Fin n → companionTruncation K k) :
    Module.finrank K (LinearMap.ker (Matrix.diagonal b).mulVecLin) =
      ∑ i, Module.finrank K (LinearMap.ker (LinearMap.mulLeft (companionTruncation K k) (b i))) := by
  let B (i : Fin n) : Submodule (companionTruncation K k) (companionTruncation K k) :=
    LinearMap.ker (LinearMap.mulLeft (companionTruncation K k) (b i))
  have hProduct : Module.finrank K (LinearMap.ker (Matrix.diagonal b).mulVecLin) =
      Module.finrank K (∀ i, B i) := ((diagonalKernelPiEquiv b).restrictScalars K).finrank_eq
  letI : Module.Finite K (companionTruncation K k) :=
    (AdjoinRoot.powerBasis' (Polynomial.monic_X.pow k : (Polynomial.X ^ k : K[X]).Monic)).finite
  letI (i : Fin n) : Module.Finite K (B i) :=
    Module.Finite.of_injective ((B i).subtype.restrictScalars K)
      (fun _ _ h => Subtype.ext h)
  exact hProduct.trans (Module.finrank_pi_fintype K (M := fun i : Fin n => ↥(B i)))

/-- The ground-field dimension of the actual truncated matrix kernel.
Math Workspace anchor: h-e51813b91133b1dd -/
def truncatedMatrixKernelDimension {n : ℕ} (P : Matrix (Fin n) (Fin n) K[X])
    (center : K) (k : ℕ) : ℕ :=
  Module.finrank K (LinearMap.ker (P.map (truncatedLocalPolynomialEval k center)).mulVecLin)

set_option maxHeartbeats 500000 in
/-- The kernel dimension is the sum of truncated local multiplicities of the actual Smith factors.
Math Workspace anchor: h-e51813b91133b1dd -/
theorem truncated_smith_kernel_finrank {n : ℕ} {P : Matrix (Fin n) (Fin n) K[X]}
    (S : SmithForm P) (center : K) (k : ℕ) :
    truncatedMatrixKernelDimension P center k =
      ∑ i, min k ((S.factors i).rootMultiplicity center) := by
  let f := truncatedLocalPolynomialEval k center
  let φ : Matrix (Fin n) (Fin n) K[X] →+*
      Matrix (Fin n) (Fin n) (companionTruncation K k) := f.mapMatrix
  let U := Units.map φ.toMonoidHom S.left
  let V := Units.map φ.toMonoidHom S.right
  have hDiagonal : (U : Matrix (Fin n) (Fin n) (companionTruncation K k)) * φ P *
      (V : Matrix (Fin n) (Fin n) (companionTruncation K k)) =
        Matrix.diagonal (fun i => f (S.factors i)) := by
    calc
      _ = φ ((S.left : Matrix (Fin n) (Fin n) K[X]) * P * (S.right : Matrix (Fin n) (Fin n) K[X])) := by
        rw [map_mul, map_mul]
        rfl
      _ = _ := by
        rw [S.diagonal]
        exact Matrix.diagonal_map (map_zero f)
  let e := kernelEquivOfUnitChanges (φ P) U V
  have hUnits := (e.restrictScalars K).finrank_eq
  rw [hDiagonal] at hUnits
  change Module.finrank K (LinearMap.ker (φ P).mulVecLin) = _
  calc
    _ = Module.finrank K (LinearMap.ker (Matrix.diagonal (fun i => f (S.factors i))).mulVecLin) :=
      hUnits.symm
    _ = ∑ i, Module.finrank K (LinearMap.ker (LinearMap.mulLeft (companionTruncation K k)
        (f (S.factors i)))) := truncated_diagonal_kernel_finrank k _
    _ = _ := Finset.sum_congr rfl
      (fun i _ => truncated_local_polynomial_kernel_finrank k center (S.monic i).ne_zero)

/-- A successive kernel dimension difference counts local exponents at least k + 1.
Math Workspace anchor: h-e51813b91133b1dd -/
theorem truncated_smith_adjacent_difference {n : ℕ} {P : Matrix (Fin n) (Fin n) K[X]}
    (S : SmithForm P) (center : K) (k : ℕ) :
    truncatedMatrixKernelDimension P center (k + 1) - truncatedMatrixKernelDimension P center k =
      (Finset.univ.filter fun i => k + 1 ≤ (S.factors i).rootMultiplicity center).card := by
  rw [truncated_smith_kernel_finrank S center (k + 1), truncated_smith_kernel_finrank S center k,
    ← Finset.sum_tsub_distrib _ (fun i _ => min_le_min (Nat.le_succ k) le_rfl),
    Finset.card_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let a := (S.factors i).rootMultiplicity center
  change min (k + 1) a - min k a = if k + 1 ≤ a then 1 else 0
  by_cases h : k + 1 ≤ a
  · rw [if_pos h, min_eq_left h, min_eq_left ((Nat.le_succ k).trans h)]
    omega
  · have h' : a ≤ k := by omega
    rw [if_neg h, min_eq_right (h'.trans (Nat.le_succ k)), min_eq_right h', Nat.sub_self]

/-- Two successive differences give the multiplicity of the positive exponent k + 1.
Math Workspace anchor: h-e51813b91133b1dd -/
theorem truncated_smith_positive_exponent_count {n : ℕ}
    {P : Matrix (Fin n) (Fin n) K[X]} (S : SmithForm P) (center : K) (k : ℕ) :
    (truncatedMatrixKernelDimension P center (k + 1) - truncatedMatrixKernelDimension P center k) -
      (truncatedMatrixKernelDimension P center (k + 1 + 1) -
        truncatedMatrixKernelDimension P center (k + 1)) =
      (Finset.univ.filter fun i => (S.factors i).rootMultiplicity center = k + 1).card := by
  rw [truncated_smith_adjacent_difference S center k, truncated_smith_adjacent_difference S center (k + 1)]
  have h : (Finset.univ.filter fun i => k + 1 + 1 ≤ (S.factors i).rootMultiplicity center) ⊆
      (Finset.univ.filter fun i => k + 1 ≤ (S.factors i).rootMultiplicity center) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  rw [← Finset.card_sdiff_of_subset h]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  omega


/-- Equal sequences of actual kernel dimensions determine the same counts of every positive local exponent.
Math Workspace anchor: h-e51813b91133b1dd -/
theorem truncated_smith_positive_exponents_eq_of_kernel_dims {n m : ℕ}
    {P : Matrix (Fin n) (Fin n) K[X]} {Q : Matrix (Fin m) (Fin m) K[X]}
    (S : SmithForm P) (T : SmithForm Q) (center center' : K)
    (hDims : ∀ k, truncatedMatrixKernelDimension P center k =
      truncatedMatrixKernelDimension Q center' k)
    (a : ℕ) (ha : 0 < a) :
    (Finset.univ.filter fun i => (S.factors i).rootMultiplicity center = a).card =
      (Finset.univ.filter fun i => (T.factors i).rootMultiplicity center' = a).card := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [← truncated_smith_positive_exponent_count S center k,
    ← truncated_smith_positive_exponent_count T center' k]
  simp only [hDims]

end

end MathLibrary.LinearAlgebra
