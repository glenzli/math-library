import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial Set

/-- Negative identity in positive dimension has complex square roots but no square root
with its full spectrum in the open right half-plane.
Math Workspace anchor: h-e7642c798daed4d0 -/
theorem exercise_195_3_negative_identity_root {n : ℕ} (hn : 0 < n) :
    let A := -(1 : Matrix (Fin n) (Fin n) ℂ)
    (-1 : ℂ) ∈ spectrum ℂ A ∧
      ((Complex.I : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ 2 = A ∧
      ((-Complex.I : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ 2 = A ∧
      (∀ S : Matrix (Fin n) (Fin n) ℂ, S ^ 2 = A →
        ∀ z ∈ spectrum ℂ S, z = Complex.I ∨ z = -Complex.I) ∧
      ¬ ∃ S : Matrix (Fin n) (Fin n) ℂ, S ^ 2 = A ∧ ∀ z ∈ spectrum ℂ S, 0 < z.re := by
  intro A
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hSpec : spectrum ℂ A = ({(-1 : ℂ)} : Set ℂ) := by
    change spectrum ℂ (-(1 : Matrix (Fin n) (Fin n) ℂ)) = _
    simpa only [map_neg, map_one] using (spectrum.scalar_eq (A := Matrix (Fin n) (Fin n) ℂ) (-1 : ℂ))
  have hPlus : ((Complex.I : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ 2 = A := by
    change _ = -1
    rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, ← pow_two, Complex.I_sq,
      neg_one_smul]
  have hMinus : ((-Complex.I : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ 2 = A := by
    rw [neg_smul, neg_sq, hPlus]
  have hEig (S : Matrix (Fin n) (Fin n) ℂ) (hS : S ^ 2 = A) (z : ℂ)
      (hz : z ∈ spectrum ℂ S) : z = Complex.I ∨ z = -Complex.I := by
    have hzSq : z ^ 2 ∈ spectrum ℂ A := hS ▸ spectrum.pow_mem_pow S 2 hz
    rw [hSpec] at hzSq
    exact sq_eq_sq_iff_eq_or_eq_neg.mp ((Set.mem_singleton_iff.mp hzSq).trans Complex.I_sq.symm)
  refine ⟨hSpec.symm ▸ Set.mem_singleton (-1), hPlus, hMinus, hEig, ?_⟩
  rintro ⟨S, hS, hRight⟩
  have hDegree : S.charpoly.degree ≠ 0 := by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
    exact_mod_cast hn.ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root S.charpoly hDegree
  have hzS : z ∈ spectrum ℂ S := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz
  have hPos := hRight z hzS
  rcases hEig S hS z hzS with rfl | rfl <;> norm_num at hPos

end MathLibrary.LinearAlgebra
