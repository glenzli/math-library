import MathLibrary.LinearAlgebra.PrincipalSquareRootExistenceUniqueness
import Mathlib.Algebra.GroupWithZero.Commute

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix
open scoped Ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem matrix_nonsingular_inverse_spectrum (A : Matrix ι ι ℂ) (hu : IsUnit A) (z : ℂ) :
    z ∈ spectrum ℂ A⁻¹ ↔ z⁻¹ ∈ spectrum ℂ A := by
  simpa only [Matrix.coe_units_inv,hu.unit_spec] using
    ((spectrum.inv₀_mem_iff (a := hu.unit) (r := z)).symm)

/-- Inversion preserves the principal square root for the actual matrices. Both spectral
reciprocal assertions use the genuine matrix inverse, and the inverse root is unique.
Math Workspace anchor: h-2f965b695819b415 -/
theorem principal_inverse_square_root_exercise (A S : Matrix ι ι ℂ)
    (hA : Disjoint (spectrum ℂ A) {z : ℂ | z.im = 0 ∧ z.re ≤ 0})
    (hSquare : S ^ 2 = A) (hS : ∀ z ∈ spectrum ℂ S, 0 < z.re) :
    ((S⁻¹) ^ 2 = A⁻¹) ∧
      (∀ z, z ∈ spectrum ℂ S⁻¹ ↔ z⁻¹ ∈ spectrum ℂ S) ∧
      (∀ z, z ∈ spectrum ℂ A⁻¹ ↔ z⁻¹ ∈ spectrum ℂ A) ∧
      Disjoint (spectrum ℂ A⁻¹) {z : ℂ | z.im = 0 ∧ z.re ≤ 0} ∧
      (∀ z ∈ spectrum ℂ S⁻¹, 0 < z.re) ∧
      (∀ T : Matrix ι ι ℂ, T ^ 2 = A⁻¹ → (∀ z ∈ spectrum ℂ T, 0 < z.re) → T = S⁻¹) := by
  have huS : IsUnit S := by
    apply spectrum.isUnit_of_zero_notMem ℂ
    intro hz
    have hzero := hS 0 hz
    norm_num at hzero
  have huA : IsUnit A := hSquare ▸ huS.pow 2
  have hiS := matrix_nonsingular_inverse_spectrum S huS
  have hiA := matrix_nonsingular_inverse_spectrum A huA
  have hSquareInv : (S⁻¹) ^ 2 = A⁻¹ := by
    rw [← hSquare]
    simp only [Matrix.nonsing_inv_eq_ringInverse,Ring.inverse_pow]
  have hAxisInv : Disjoint (spectrum ℂ A⁻¹) {z : ℂ | z.im = 0 ∧ z.re ≤ 0} := by
    apply Set.disjoint_left.2
    intro z hz hNonpos
    change z.im = 0 ∧ z.re ≤ 0 at hNonpos
    apply Set.disjoint_left.mp hA ((hiA z).1 hz)
    change z⁻¹.im = 0 ∧ z⁻¹.re ≤ 0
    exact ⟨by simp [Complex.inv_im,hNonpos.1],
      by rw [Complex.inv_re]; exact div_nonpos_of_nonpos_of_nonneg hNonpos.2 (Complex.normSq_nonneg z)⟩
  have hPosInv (z : ℂ) (hz : z ∈ spectrum ℂ S⁻¹) : 0 < z.re := by
    have hOriginal := hS z⁻¹ ((hiS z).1 hz)
    have hNonzero : z⁻¹ ≠ 0 := by
      intro hz₀
      rw [hz₀] at hOriginal
      norm_num at hOriginal
    rw [← inv_inv z,Complex.inv_re]
    exact div_pos hOriginal (Complex.normSq_pos.mpr hNonzero)
  refine ⟨hSquareInv,hiS,hiA,hAxisInv,hPosInv,?_⟩
  intro T hT hPosT
  obtain ⟨U,_,hUnique⟩ := principal_square_root_exists_unique (A⁻¹) hAxisInv
  exact (hUnique T ⟨hT,hPosT⟩).trans (hUnique (S⁻¹) ⟨hSquareInv,hPosInv⟩).symm

end MathLibrary.LinearAlgebra
