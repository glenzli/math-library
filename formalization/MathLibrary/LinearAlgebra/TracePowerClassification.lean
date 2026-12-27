import MathLibrary.LinearAlgebra.TraceNewtonCoefficients
import Mathlib.LinearAlgebra.Eigenspace.Zero

namespace MathLibrary.LinearAlgebra

open Polynomial
open scoped BigOperators

/-- Math Workspace anchor: h-f3b97c745cfc5f67. Two complex matrices of the same size
have equal first n power traces exactly when their characteristic polynomials agree. -/
theorem trace_prefix_eq_iff_charpoly_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (∀ k : ℕ, 1 ≤ k → k ≤ n → (A ^ k).trace = (B ^ k).trace) ↔
      A.charpoly = B.charpoly := by
  constructor
  · intro htrace
    obtain ⟨_, _, h_unique⟩ := trace_newton_coefficients A
    obtain ⟨hb0, hbrec, _⟩ := trace_newton_coefficients B
    have hrec (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
        (i : ℂ) * B.charpoly.coeff (n - i) +
          ∑ j ∈ Finset.Icc 1 i, B.charpoly.coeff (n - (i - j)) * (A ^ j).trace = 0 := by
      have hsum :
          (∑ j ∈ Finset.Icc 1 i, B.charpoly.coeff (n - (i - j)) * (A ^ j).trace) =
            ∑ j ∈ Finset.Icc 1 i, B.charpoly.coeff (n - (i - j)) * (B ^ j).trace := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨hjlo, hjhi⟩ := Finset.mem_Icc.mp hj
        rw [htrace j hjlo (hjhi.trans hin)]
      rw [hsum]
      exact (hbrec i hi hin).1
    apply Polynomial.ext
    intro d
    by_cases hd : d ≤ n
    · have hcoeff := h_unique (fun k ↦ B.charpoly.coeff (n - k)) hb0 hrec
        (n - d) (Nat.sub_le n d)
      simpa only [Nat.sub_sub_self hd] using hcoeff.symm
    · have hdeg_A : A.charpoly.natDegree < d := by
        simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using lt_of_not_ge hd
      have hdeg_B : B.charpoly.natDegree < d := by
        simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] using lt_of_not_ge hd
      rw [coeff_eq_zero_of_natDegree_lt hdeg_A, coeff_eq_zero_of_natDegree_lt hdeg_B]
  · intro hp k _ _
    rw [trace_pow_eq_sum_charpoly_roots, trace_pow_eq_sum_charpoly_roots, hp]

/-- Math Workspace anchor: h-f3b97c745cfc5f67. A complex matrix is nilpotent exactly
when its first n power traces vanish. -/
theorem nilpotent_iff_trace_prefix_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    IsNilpotent A ↔ ∀ k : ℕ, 1 ≤ k → k ≤ n → (A ^ k).trace = 0 := by
  have hmap : IsNilpotent (Matrix.toLin' A) ↔ IsNilpotent A :=
    IsNilpotent.map_iff (f := Matrix.toLinAlgEquiv') Matrix.toLinAlgEquiv'.injective
  have hnil : IsNilpotent A ↔ A.charpoly = (0 : Matrix (Fin n) (Fin n) ℂ).charpoly := by
    rw [← hmap, LinearMap.isNilpotent_iff_charpoly, Matrix.charpoly_toLin',
      Module.finrank_fintype_fun_eq_card, Matrix.charpoly_zero]
  rw [hnil, ← trace_prefix_eq_iff_charpoly_eq A 0]
  constructor
  · intro h k hk hn
    simpa only [zero_pow (Nat.ne_of_gt hk), Matrix.trace_zero] using h k hk hn
  · intro h k hk hn
    simpa only [zero_pow (Nat.ne_of_gt hk), Matrix.trace_zero] using h k hk hn

end MathLibrary.LinearAlgebra
