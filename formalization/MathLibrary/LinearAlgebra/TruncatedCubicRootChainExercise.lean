import MathLibrary.LinearAlgebra.TruncatedSmithKernelDimension

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Polynomial
open scoped BigOperators Polynomial

variable {K : Type*} [Field K]

/-- Math Workspace anchor: h-d063e40951c416a4
The exact polynomial in the exercise, with the variable centered at 2. -/
noncomputable def truncatedCubicExample : K[X] := (X - C 2) ^ 3

private noncomputable abbrev truncQuotient (k : ℕ) : K[X] →+* companionTruncation K k :=
  Ideal.Quotient.mk (Ideal.span ({(X : K[X]) ^ k} : Set K[X]))

/-- Math Workspace anchor: h-902aaab26c27b7a8
Translating the actual polynomial to the local variable gives the cube of the indeterminate. -/
theorem truncatedCubicExample_translate :
    (truncatedCubicExample (K := K)).comp (X + C 2) = X ^ 3 := by
  simp [truncatedCubicExample, Polynomial.pow_comp, Polynomial.sub_comp]

/-- Math Workspace anchor: h-902aaab26c27b7a8
The kernel dimension of multiplication by the cubic is min(k,3) in the actual local quotient. -/
theorem truncatedCubicExample_kernel_dimension (k : ℕ) :
    Module.finrank K (LinearMap.ker (LinearMap.mulLeft (companionTruncation K k)
      (truncatedLocalPolynomialEval k (2 : K) truncatedCubicExample))) = min k 3 := by
  have hp : (truncatedCubicExample (K := K)) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  rw [truncated_local_polynomial_kernel_finrank k (2 : K) hp]
  rw [truncatedCubicExample, Polynomial.rootMultiplicity_X_sub_C_pow]

/-- Math Workspace anchor: h-d063e40951c416a4
The first four actual truncated kernel dimensions are 1, 2, 3 and 3. -/
theorem truncatedCubicExample_first_dimensions :
    let ν := fun k => Module.finrank K (LinearMap.ker (LinearMap.mulLeft (companionTruncation K k)
      (truncatedLocalPolynomialEval k (2 : K) truncatedCubicExample)))
    ν 1 = 1 ∧ ν 2 = 2 ∧ ν 3 = 3 ∧ ν 4 = 3 := by
  dsimp only
  simp only [truncatedCubicExample_kernel_dimension]
  decide

private theorem truncatedCubicExample_eval (k : ℕ) :
    truncatedLocalPolynomialEval k (2 : K) truncatedCubicExample = truncQuotient k (X ^ 3) := by
  change truncQuotient k (truncatedCubicExample.comp (X + C 2)) = _
  rw [truncatedCubicExample_translate]

/-- Math Workspace anchor: h-902aaab26c27b7a8
In the actual quotient, a vector with nonzero constant coefficient is in the root kernel
exactly at lengths at most three. -/
theorem truncatedCubicExample_rootChain_iff {k : ℕ} (hk : k ≠ 0) (x : companionTruncation K k)
    (hx : companionTruncatedConstant K k hk x ≠ 0) :
    truncatedLocalPolynomialEval k (2 : K) truncatedCubicExample * x = 0 ↔ k ≤ 3 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change companionTruncatedConstant K k hk (truncQuotient k p) ≠ 0 at hx
  have hc : p.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact hx
  change truncatedLocalPolynomialEval k (2 : K) truncatedCubicExample * truncQuotient k p = 0 ↔ k ≤ 3
  rw [truncatedCubicExample_eval, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  constructor
  · intro h
    by_contra hbad
    have hz := Polynomial.X_pow_dvd_iff.mp h 3 (by omega)
    have hcoeff := Polynomial.coeff_X_pow_mul p 3 0
    exact hc (hcoeff.symm.trans hz)
  · intro h
    exact dvd_mul_of_dvd_left (pow_dvd_pow X h) p

/-- Math Workspace anchor: h-d063e40951c416a4
The vector 1 realizes every positive length up to three and no longer primitive chain exists. -/
theorem truncatedCubicExample_exists_rootChain_iff {k : ℕ} (hk : k ≠ 0) :
    (∃ x : companionTruncation K k,
      companionTruncatedConstant K k hk x ≠ 0 ∧
      truncatedLocalPolynomialEval k (2 : K) truncatedCubicExample * x = 0) ↔ k ≤ 3 := by
  constructor
  · rintro ⟨x, hc, hz⟩
    exact (truncatedCubicExample_rootChain_iff hk x hc).mp hz
  · intro h
    have hc : companionTruncatedConstant K k hk 1 ≠ 0 := by simp
    exact ⟨1, hc, (truncatedCubicExample_rootChain_iff hk 1 hc).mpr h⟩

/-- Math Workspace anchor: h-902aaab26c27b7a8
The higher truncations still have nonzero kernel vectors, all with zero initial coefficient. -/
theorem truncatedCubicExample_longer_truncation {k : ℕ} (h : 3 < k) :
    let A := truncatedLocalPolynomialEval k (2 : K) truncatedCubicExample
    (∃ x : companionTruncation K k, x ≠ 0 ∧ A * x = 0) ∧
      ∀ x : companionTruncation K k, A * x = 0 →
        companionTruncatedConstant K k (by omega) x = 0 := by
  dsimp only
  constructor
  · let L := LinearMap.mulLeft (companionTruncation K k)
      (truncatedLocalPolynomialEval k (2 : K) truncatedCubicExample)
    have hf : 0 < Module.finrank K (LinearMap.ker L) := by
      dsimp [L]
      rw [truncatedCubicExample_kernel_dimension, min_eq_right (by omega)]
      decide
    letI := Module.nontrivial_of_finrank_pos hf
    obtain ⟨u, hu⟩ := exists_ne (0 : LinearMap.ker L)
    refine ⟨u.1, fun he => hu (Subtype.ext he), u.2⟩
  · intro x hx
    by_contra hc
    exact (Nat.not_le_of_gt h) ((truncatedCubicExample_rootChain_iff (by omega) x hc).mp hx)

end MathLibrary.LinearAlgebra
