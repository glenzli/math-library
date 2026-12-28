import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.PrincipalIdealDomain

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial
open scoped Pointwise Polynomial

private theorem aeval_intertwines {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S B X : Matrix ι ι ℂ} (h : SemiconjBy X B S) (p : ℂ[X]) :
    aeval S p * X = X * aeval B p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial k b =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, one_mul, Matrix.mul_smul]
    exact congrArg (fun Y : Matrix ι ι ℂ => b • Y) (h.pow_right k).eq.symm

/-- The homogeneous Sylvester equation has only the zero solution when the spectra
of the two complex matrices lie in the open right half-plane.
Math Workspace anchor: h-f0821798a183ad99 -/
theorem sylvester_eq_zero_of_spectrum_re_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T X : Matrix ι ι ℂ) (hS : ∀ z ∈ spectrum ℂ S, 0 < z.re)
    (hT : ∀ z ∈ spectrum ℂ T, 0 < z.re) (h : S * X + X * T = 0) : X = 0 := by
  have hCoprime : IsCoprime S.charpoly (-T).charpoly := by
    apply (gcd_isUnit_iff _ _).mp
    rw [Polynomial.isUnit_iff_degree_eq_zero]
    by_contra hd
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hd
    have hLeft : z ∈ spectrum ℂ S := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      (hz.dvd (gcd_dvd_left _ _))
    have hOther : z ∈ spectrum ℂ (-T) := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      (hz.dvd (gcd_dvd_right _ _))
    rw [← spectrum.neg_eq] at hOther
    have hRight : -z ∈ spectrum ℂ T := Set.mem_neg.mp hOther
    have hNegative : z.re < 0 := by simpa only [Complex.neg_re, neg_pos] using hT (-z) hRight
    exact (not_lt_of_ge (hS z hLeft).le) hNegative
  have hIntertwines : SemiconjBy X (-T) S := by
    change X * (-T) = S * X
    rw [mul_neg]
    exact (eq_neg_iff_add_eq_zero.mpr h).symm
  have hAnnihilateS : aeval S S.charpoly * X = 0 := by rw [Matrix.aeval_self_charpoly, zero_mul]
  have hAnnihilateT : aeval S (-T).charpoly * X = 0 := by
    rw [aeval_intertwines hIntertwines, Matrix.aeval_self_charpoly, mul_zero]
  obtain ⟨p, q, hpq⟩ := hCoprime
  calc
    X = aeval S (1 : ℂ[X]) * X := by rw [map_one, one_mul]
    _ = aeval S (p * S.charpoly + q * (-T).charpoly) * X := by rw [hpq]
    _ = 0 := by simp only [map_add, map_mul, add_mul, mul_assoc, hAnnihilateS, hAnnihilateT, mul_zero, add_zero]

end MathLibrary.LinearAlgebra
