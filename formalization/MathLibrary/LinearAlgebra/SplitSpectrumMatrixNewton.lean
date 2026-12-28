import MathLibrary.LinearAlgebra.MatrixSignPolynomial
import MathLibrary.LinearAlgebra.RightHalfPlaneMatrixNewton
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Filter Matrix Polynomial
open scoped Matrix.Norms.L2Operator Polynomial Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The spectral sign is an involution.
Math Workspace anchor: h-33d92613cce6fad9 -/
theorem matrix_sign_squares_to_one (A : Matrix ι ι ℂ)
    (hA : ∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z → z.re ≠ 0) :
    matrix_sign A hA * matrix_sign A hA = 1 := by
  let P := matrix_sign_positive_projection A hA
  let Q := matrix_sign_negative_projection A hA
  let S := matrix_sign A hA
  obtain ⟨hP,hQ,hSum,hPQ,hQP⟩ := matrix_sign_projection_identities A hA
  have hDiff : P - Q = S := by
    change (2 : ℂ)⁻¹ • (1 + S) - (2 : ℂ)⁻¹ • (1 - S) = S
    rw [← smul_sub]
    have hu : (1 + S) - (1 - S) = (2 : ℂ) • S := by rw [two_smul]; abel
    rw [hu, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  change S * S = _
  rw [← hDiff]
  calc
    (P - Q) * (P - Q) = (P * P + Q * Q) - P * Q - Q * P := by noncomm_ring
    _ = 1 := by rw [hP,hQ,hSum,hPQ,hQP,sub_zero,sub_zero]

private theorem matrix_spectrum_iff_mulVec_hasEigenvalue (A : Matrix ι ι ℂ) (z : ℂ) :
    z ∈ spectrum ℂ A ↔ Module.End.HasEigenvalue A.mulVecLin z := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum]
  change z ∈ spectrum ℂ A ↔ z ∈ spectrum ℂ (Matrix.toLinAlgEquiv' A)
  rw [AlgEquiv.spectrum_eq]

private theorem sign_polynomial_eval_at_eigenvalue (A : Matrix ι ι ℂ) {p : ℂ[X]}
    (hp : MatrixSignMinpolyResidues A p) {z : ℂ} (hz : z ∈ spectrum ℂ A) :
    p.eval z = matrix_sign_polynomial_value z := by
  have hs := (matrix_spectrum_iff_mulVec_hasEigenvalue A z).1 hz
  have hRoot : (minpoly ℂ A).IsRoot z := by
    rw [← minpoly.algEquiv_eq Matrix.toLinAlgEquiv' A]
    exact Module.End.isRoot_of_hasEigenvalue hs
  have hMult : 0 < (minpoly ℂ A).rootMultiplicity z :=
    (Polynomial.rootMultiplicity_pos (minpoly.ne_zero (Algebra.IsIntegral.isIntegral A))).2 hRoot
  have hDvd : X - C z ∣ p - C (matrix_sign_polynomial_value z) :=
    (dvd_pow_self _ hMult.ne').trans (hp z hRoot)
  simpa only [Polynomial.IsRoot, eval_sub, eval_C, sub_eq_zero] using Polynomial.dvd_iff_isRoot.mp hDvd

/-- Multiplication by the spectral sign moves the entire spectrum into the right half-plane.
Math Workspace anchor: h-33d92613cce6fad9 -/
theorem matrix_sign_product_right_spectrum (A : Matrix ι ι ℂ)
    (hA : ∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z → z.re ≠ 0) :
    spectrum ℂ (matrix_sign A hA * A) ⊆ {z | 0 < z.re} := by
  rcases isEmpty_or_nonempty ι with he | hn
  · letI := he
    rw [spectrum.of_subsingleton]
    exact Set.empty_subset _
  · letI := hn
    obtain ⟨p,hp⟩ := matrix_sign_polynomial_exists A
    have hS := matrix_sign_aeval_eq_of_minpoly_residues A hA hp
    have hEval : matrix_sign A hA * A = aeval A (p * X) := by rw [map_mul,hS,aeval_X]
    intro z hz
    rw [hEval, spectrum.map_polynomial_aeval_of_nonempty A (p * X) (spectrum.nonempty A)] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    have hws := hA w ((matrix_spectrum_iff_mulVec_hasEigenvalue A w).1 hw)
    change 0 < ((p * X).eval w).re
    rw [eval_mul,eval_X,sign_polynomial_eval_at_eigenvalue A hp hw]
    by_cases hpos : 0 < w.re
    · simpa only [matrix_sign_polynomial_value, if_pos hpos, one_mul] using hpos
    · have hneg : w.re < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hws
      simpa only [matrix_sign_polynomial_value, if_neg hpos, neg_one_mul, Complex.neg_re, neg_pos] using hneg

/-- The spectral sign commutes with the original matrix by its polynomial representation.
Math Workspace anchor: h-33d92613cce6fad9 -/
theorem matrix_sign_commute (A : Matrix ι ι ℂ)
    (hA : ∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z → z.re ≠ 0) :
    Commute (matrix_sign A hA) A := by
  obtain ⟨p,hp⟩ := matrix_sign_polynomial_exists A
  rw [← matrix_sign_aeval_eq_of_minpoly_residues A hA hp]
  simpa only [aeval_X] using
    (Commute.all p X).map (aeval A : ℂ[X] →ₐ[ℂ] Matrix ι ι ℂ)

private theorem commute_matrix_nonsingular_inv {S X : Matrix ι ι ℂ}
    (h : Commute S X) (hx : IsUnit X) : Commute S X⁻¹ := by
  change S * X⁻¹ = X⁻¹ * S
  have hInv := Matrix.nonsing_inv_mul X ((Matrix.isUnit_iff_isUnit_det _).mp hx)
  apply hx.mul_left_inj.mp
  calc
    (S * X⁻¹) * X = S := by rw [mul_assoc,hInv,mul_one]
    _ = (X⁻¹ * S) * X := by rw [mul_assoc,h.eq,← mul_assoc,hInv,one_mul]

/-- On any complex matrix whose spectrum avoids the imaginary axis, all actual Newton sign
iterates exist and converge to the spectral sign given by the generalized eigenspaces.
Math Workspace anchor: h-33d92613cce6fad9 -/
theorem matrix_newton_split_spectrum (A : Matrix ι ι ℂ)
    (hA : ∀ z : ℂ, Module.End.HasEigenvalue A.mulVecLin z → z.re ≠ 0) :
    (∀ j : ℕ, IsUnit (matrix_sign_newton_iterate A j)) ∧
      Tendsto (matrix_sign_newton_iterate A) atTop (𝓝 (matrix_sign A hA)) := by
  let S := matrix_sign A hA
  let B := S * A
  have hSS : S * S = 1 := matrix_sign_squares_to_one A hA
  have hSunit : IsUnit S := ⟨⟨S,S,hSS,hSS⟩,rfl⟩
  have hSA : Commute S A := matrix_sign_commute A hA
  have hB : spectrum ℂ B ⊆ {z | 0 < z.re} := matrix_sign_product_right_spectrum A hA
  have hRight := matrix_newton_right_half_plane B hB
  have hUnit (j : ℕ) : IsUnit (matrix_sign_newton_iterate B j) := (hRight.1 j).1
  have hComm (j : ℕ) : Commute S (matrix_sign_newton_iterate B j) := by
    induction j with
    | zero => exact (Commute.refl S).mul_right hSA
    | succ j ih =>
      let X := matrix_sign_newton_iterate B j
      have hSum : Commute S (X + X⁻¹) := ih.add_right (commute_matrix_nonsingular_inv ih (hUnit j))
      change S * ((2 : ℂ)⁻¹ • (X + X⁻¹)) = ((2 : ℂ)⁻¹ • (X + X⁻¹)) * S
      rw [Matrix.mul_smul, Matrix.smul_mul, hSum.eq]
  have hIter (j : ℕ) : matrix_sign_newton_iterate A j = S * matrix_sign_newton_iterate B j := by
    induction j with
    | zero =>
      change A = S * (S * A)
      rw [← mul_assoc,hSS,one_mul]
    | succ j ih =>
      let X := matrix_sign_newton_iterate B j
      have hX : IsUnit X := hUnit j
      have hInv : (S * X)⁻¹ = X⁻¹ * S := Matrix.inv_eq_right_inv (by
        rw [mul_assoc S X _, ← mul_assoc X X⁻¹ S,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hX), one_mul, hSS])
      have hEq : X⁻¹ * S = S * X⁻¹ := (commute_matrix_nonsingular_inv (hComm j) hX).symm.eq
      change (2 : ℂ)⁻¹ • (matrix_sign_newton_iterate A j + (matrix_sign_newton_iterate A j)⁻¹) =
        S * ((2 : ℂ)⁻¹ • (X + X⁻¹))
      rw [ih, hInv, hEq, Matrix.mul_smul, Matrix.mul_add]
  refine ⟨fun j => (hIter j).symm ▸ hSunit.mul (hUnit j), ?_⟩
  rw [show matrix_sign_newton_iterate A = fun j => S * matrix_sign_newton_iterate B j from funext hIter]
  simpa only [mul_one] using (tendsto_const_nhds (x := S)).mul hRight.2

end MathLibrary.LinearAlgebra
