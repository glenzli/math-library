import MathLibrary.MathematicalRelativity.MinkowskiPlane
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-! # Lorentz boosts on the Minkowski plane -/

namespace MathLibrary.MathematicalRelativity

open Matrix

noncomputable section

/-- A Lorentz transformation is a real linear equivalence preserving the quadratic form.
Math Workspace anchor: h-6485816e789a9576 -/
def IsLorentz (L : MinkowskiPlane ≃ₗ[ℝ] MinkowskiPlane) : Prop :=
  ∀ v, quadraticForm (L v) = quadraticForm v

/-- The convention has positive hyperbolic sine in both off-diagonal entries.
Math Workspace anchor: h-6485816e789a9576 -/
def boostMatrix (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh η, Real.sinh η; Real.sinh η, Real.cosh η]

private def nullStretch (η : ℝ) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun v := (Real.exp η * v.1, Real.exp (-η) * v.2)
  invFun v := (Real.exp (-η) * v.1, Real.exp η * v.2)
  left_inv v := by
    ext <;> dsimp <;> rw [← mul_assoc, ← Real.exp_add] <;> simp
  right_inv v := by
    ext <;> dsimp <;> rw [← mul_assoc, ← Real.exp_add] <;> simp
  map_add' u v := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' a v := by
    ext <;> simp [Prod.smul_def, smul_eq_mul] <;> ring

/-- The boost acts by opposite exponential dilations in null coordinates.
Math Workspace anchor: h-c03aa4df7a64da6c -/
def boost (η : ℝ) : MinkowskiPlane ≃ₗ[ℝ] MinkowskiPlane :=
  (nullCoordinates.trans (nullStretch η)).trans nullCoordinates.symm

/-- The two null coordinates are multiplied by reciprocal positive numbers.
Math Workspace anchor: h-c03aa4df7a64da6c -/
theorem nullCoordinates_boost (η : ℝ) (v : MinkowskiPlane) :
    nullCoordinates (boost η v) =
      (Real.exp η * (nullCoordinates v).1, Real.exp (-η) * (nullCoordinates v).2) := by
  change nullCoordinates (nullCoordinates.symm (nullStretch η (nullCoordinates v))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The actual linear equivalence has the stated coordinate action.
Math Workspace anchor: h-c03aa4df7a64da6c -/
theorem boost_apply (η : ℝ) (v : MinkowskiPlane) :
    boost η v =
      (Real.cosh η * v.1 + Real.sinh η * v.2,
        Real.sinh η * v.1 + Real.cosh η * v.2) := by
  apply nullCoordinates.injective
  rw [nullCoordinates_boost, Real.cosh_eq, Real.sinh_eq]
  ext <;> dsimp [nullCoordinates] <;> ring

/-- Matrix multiplication by the coordinate column is the action of the boost.
Math Workspace anchor: h-c03aa4df7a64da6c -/
theorem boostMatrix_mulVec (η : ℝ) (v : MinkowskiPlane) :
    boostMatrix η *ᵥ ![v.1, v.2] = ![(boost η v).1, (boost η v).2] := by
  rw [boost_apply]
  ext i
  fin_cases i <;> simp [boostMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Each boost preserves the quadratic form on the full real Minkowski plane.
Math Workspace anchor: h-c03aa4df7a64da6c -/
theorem boost_isLorentz (η : ℝ) : IsLorentz (boost η) := by
  intro v
  rw [quadraticForm_eq_null_product (boost η v), nullCoordinates_boost,
    quadraticForm_eq_null_product v]
  change (Real.exp η * (nullCoordinates v).1) * (Real.exp (-η) * (nullCoordinates v).2) = _
  calc
    _ = (Real.exp η * Real.exp (-η)) * ((nullCoordinates v).1 * (nullCoordinates v).2) := by ring
    _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- The standard boost matrix has determinant one.
Math Workspace anchor: h-c03aa4df7a64da6c -/
theorem det_boostMatrix (η : ℝ) : (boostMatrix η).det = 1 := by
  rw [boostMatrix, Matrix.det_fin_two_of, ← pow_two, ← pow_two, Real.cosh_sq_sub_sinh_sq]

/-- A Lorentz transformation preserves the indefinite bilinear pairing.
Math Workspace anchor: h-c03aa4df7a64da6c -/
theorem IsLorentz.preserves_pairing {L : MinkowskiPlane ≃ₗ[ℝ] MinkowskiPlane}
    (hL : IsLorentz L) (u v : MinkowskiPlane) : pairing (L u) (L v) = pairing u v := by
  have h (w : MinkowskiPlane) : pairing (L w) (L w) = pairing w w := hL w
  rw [pairing_isSymm.polarization (L u) (L v), pairing_isSymm.polarization u v,
    ← map_add, h (u + v), h u, h v]

/-- A common Lorentz transformation of two points preserves their signed squared interval.
Math Workspace anchor: h-c03aa4df7a64da6c -/
theorem IsLorentz.preserves_interval {L : MinkowskiPlane ≃ₗ[ℝ] MinkowskiPlane}
    (hL : IsLorentz L) (P Q : MinkowskiPlane) : interval (L P) (L Q) = interval P Q := by
  change quadraticForm (L Q - L P) = quadraticForm (Q - P)
  rw [← map_sub]
  exact hL (Q - P)

/-- Composing boosts multiplies the two null-coordinate dilations.
Math Workspace anchor: h-392609e716ead772 -/
theorem boost_apply_comp (η ξ : ℝ) (v : MinkowskiPlane) :
    boost η (boost ξ v) = boost (η + ξ) v := by
  apply nullCoordinates.injective
  rw [nullCoordinates_boost η, nullCoordinates_boost ξ, nullCoordinates_boost (η + ξ)]
  simp [Real.exp_add, mul_assoc]
  ring

/-- The product of the boost matrices is obtained by adding their parameters.
Math Workspace anchor: h-392609e716ead772 -/
theorem boostMatrix_mul (η ξ : ℝ) : boostMatrix η * boostMatrix ξ = boostMatrix (η + ξ) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  let w : MinkowskiPlane := (v 0, v 1)
  have hw : ![w.1, w.2] = v := by
    ext i
    fin_cases i <;> rfl
  rw [← hw, ← Matrix.mulVec_mulVec, boostMatrix_mulVec, boostMatrix_mulVec,
    boostMatrix_mulVec, boost_apply_comp]

/-- Parameter zero gives the identity matrix.
Math Workspace anchor: h-392609e716ead772 -/
theorem boostMatrix_zero : boostMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [boostMatrix]

/-- Negating the parameter gives the nonsingular matrix inverse.
Math Workspace anchor: h-392609e716ead772 -/
theorem boostMatrix_inv (η : ℝ) : (boostMatrix η)⁻¹ = boostMatrix (-η) := by
  apply Matrix.inv_eq_left_inv
  rw [boostMatrix_mul, neg_add_cancel, boostMatrix_zero]

/-- The first row sum recovers the exponential of the parameter.
Math Workspace anchor: h-392609e716ead772 -/
theorem boostMatrix_injective : Function.Injective boostMatrix := by
  intro η ξ h
  have hsum := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0 + M 0 1) h
  change Real.cosh η + Real.sinh η = Real.cosh ξ + Real.sinh ξ at hsum
  rw [Real.cosh_add_sinh, Real.cosh_add_sinh] at hsum
  exact Real.exp_injective hsum

private theorem boostMatrix_log (r : ℝ) (hr : 0 < r) :
    boostMatrix (Real.log r) =
      !![(r + r⁻¹) / 2, (r - r⁻¹) / 2; (r - r⁻¹) / 2, (r + r⁻¹) / 2] := by
  simp only [boostMatrix, Real.cosh_eq, Real.sinh_eq, Real.exp_neg, Real.exp_log hr]

/-- The rational product and its inverse are computed by composing boost parameters.
Math Workspace anchor: h-c1adff7934125f04 -/
theorem rational_boost_composition :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![5/4, 3/4; 3/4, 5/4]
    let N : Matrix (Fin 2) (Fin 2) ℝ := !![5/3, -4/3; -4/3, 5/3]
    M = boostMatrix (Real.log 2) ∧
    N = boostMatrix (Real.log (1/3)) ∧
    M * N = boostMatrix (Real.log (2/3)) ∧
    M * N = !![13/12, -5/12; -5/12, 13/12] ∧
    (M * N)⁻¹ = boostMatrix (-Real.log (2/3)) ∧
    (M * N)⁻¹ = !![13/12, 5/12; 5/12, 13/12] := by
  intro M N
  have hM : M = boostMatrix (Real.log 2) := by
    rw [boostMatrix_log _ (by norm_num)]
    dsimp [M]
    norm_num
  have hN : N = boostMatrix (Real.log (1/3)) := by
    rw [boostMatrix_log _ (by norm_num)]
    dsimp [N]
    norm_num
  have hlog : Real.log 2 + Real.log (1/3) = Real.log (2/3) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    congr 1
    ring
  have hMN : M * N = boostMatrix (Real.log (2/3)) := by
    rw [hM, hN, boostMatrix_mul, hlog]
  have hInv : (M * N)⁻¹ = boostMatrix (-Real.log (2/3)) := by
    rw [hMN, boostMatrix_inv]
  refine ⟨hM, hN, hMN, ?_, hInv, ?_⟩
  · rw [hMN, boostMatrix_log _ (by norm_num)]
    norm_num
  · rw [hInv, ← Real.log_inv, boostMatrix_log _ (by norm_num)]
    norm_num

end

end MathLibrary.MathematicalRelativity
