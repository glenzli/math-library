import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Explicit two-variable derivation calculation, using Mathlib's actual
derivations, partial derivatives and generator extensionality. -/
set_option autoImplicit false
namespace MathLibrary.HomologicalAlgebra.PolynomialDerivationExample
open MvPolynomial

variable (k : Type*) [Field k]
abbrev P := MvPolynomial (Fin 2) k
abbrev Der := Derivation k (P k) (P k)
noncomputable def u : P k := X 0
noncomputable def v : P k := X 1

/-- The actual derivation with prescribed values p,q on u,v. -/
noncomputable def prescribed (p q : P k) : Der k :=
  p • (pderiv (0 : Fin 2) : Der k) + q • (pderiv (1 : Fin 2) : Der k)

@[simp] theorem prescribed_u (p q : P k) : prescribed k p q (u k) = p := by
  simp [prescribed, u, Derivation.add_apply, Derivation.smul_apply]

@[simp] theorem prescribed_v (p q : P k) : prescribed k p q (v k) = q := by
  simp [prescribed, v, Derivation.add_apply, Derivation.smul_apply]

/-- Uniqueness uses the existing Mathlib theorem; no extra constraint on p,q. -/
theorem eq_prescribed (D : Der k) :
    D = prescribed k (D (u k)) (D (v k)) := by
  apply MvPolynomial.derivation_ext
  intro i
  fin_cases i
  · exact (prescribed_u k (D (u k)) (D (v k))).symm
  · exact (prescribed_v k (D (u k)) (D (v k))).symm

theorem exists_unique_values (p q : P k) :
    ∃! D : Der k, D (u k) = p ∧ D (v k) = q := by
  refine ⟨prescribed k p q, ⟨prescribed_u k p q, prescribed_v k p q⟩, ?_⟩
  intro D h
  calc
    D = prescribed k (D (u k)) (D (v k)) := eq_prescribed k D
    _ = prescribed k p q := by rw [h.1,h.2]

theorem monomial_derivative (D : Der k) (i j : ℕ) :
    D (u k ^ i * v k ^ j) =
      (i : P k) * u k ^ (i-1) * v k ^ j * D (u k) +
      (j : P k) * u k ^ i * v k ^ (j-1) * D (v k) := by
  rw [D.leibniz, D.leibniz_pow, D.leibniz_pow]
  simp only [nsmul_eq_mul, smul_eq_mul]
  ring

noncomputable def exampleD : Der k := prescribed k (v k ^ 2) (u k)

@[simp] theorem example_u : exampleD k (u k) = v k ^ 2 := prescribed_u k _ _
@[simp] theorem example_v : exampleD k (v k) = u k := prescribed_v k _ _

theorem concrete_derivative :
    exampleD k (u k ^ 3 * v k ^ 2) =
      3 * u k ^ 2 * v k ^ 4 + 2 * u k ^ 4 * v k := by
  rw [monomial_derivative, example_u, example_v]
  norm_num
  ring

theorem any_derivation_formula (D : Der k)
    (hu : D (u k) = v k ^ 2) (hv : D (v k) = u k) :
    D (u k ^ 3 * v k ^ 2) = 3 * u k ^ 2 * v k ^ 4 + 2 * u k ^ 4 * v k := by
  have h := eq_prescribed k D
  rw [hu,hv] at h
  rw [h]
  exact concrete_derivative k

theorem example_nonzero : exampleD k ≠ 0 := by
  intro h
  have hv := example_v k
  rw [h, Derivation.zero_apply] at hv
  exact MvPolynomial.X_ne_zero (R := k) (0 : Fin 2) hv.symm

theorem char_two_formula [CharP k 2] :
    exampleD k (u k ^ 3 * v k ^ 2) = u k ^ 2 * v k ^ 4 := by
  have h2 : (2 : P k) = 0 := by
    have h : (2 : k) = 0 := CharP.cast_eq_zero k 2
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap k (P k)) h
  have h3 : (3 : P k) = 1 := by
    calc
      (3 : P k) = 2 + 1 := by norm_num
      _ = 1 := by rw [h2, zero_add]
  rw [concrete_derivative, h2, h3]
  simp

theorem char_two_nonzero [CharP k 2] : exampleD k ≠ 0 := example_nonzero k

end MathLibrary.HomologicalAlgebra.PolynomialDerivationExample
