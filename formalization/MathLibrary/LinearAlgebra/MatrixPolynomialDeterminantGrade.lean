import MathLibrary.LinearAlgebra.MatrixPolynomialInfinityGrade
import MathLibrary.LinearAlgebra.MatrixPolynomialInfinityDiagonalExercise

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial
open scoped BigOperators Polynomial

variable {R : Type*} [CommRing R]
variable {ι : Type*} {d : ℕ}

private theorem companionPolynomial_entry_degree_bound (A : Fin (d + 2) → Matrix ι ι R) (i j : ι) :
    ((companionMatrixPolynomialValue (companionPolynomialCoefficients A) X) i j).natDegree ≤ d + 1 := by
  simp only [companionMatrixPolynomialValue, companionPolynomialCoefficients,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  rw [mul_comm]
  exact (Polynomial.natDegree_C_mul_X_pow_le (A k i j) k).trans (Nat.le_of_lt_succ k.isLt)

/-- Math Workspace anchor: h-5cf4b257e7268090
The degree of the determinant is bounded by size times the specified grade. -/
theorem companionPolynomial_det_degree_bound [Fintype ι] [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι R) :
    (companionMatrixPolynomialValue (companionPolynomialCoefficients A) X).det.natDegree ≤
      Fintype.card ι * (d + 1) := by
  let P := companionMatrixPolynomialValue (companionPolynomialCoefficients A) X
  change P.det.natDegree ≤ _
  rw [Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    (∑ i, (P (σ i) i).natDegree) ≤ ∑ _i : ι, (d + 1) :=
      Finset.sum_le_sum fun i _ => companionPolynomial_entry_degree_bound A _ _
    _ = Fintype.card ι * (d + 1) := by simp

private theorem companionReversed_evaluate_zero (A : Fin (d + 2) → Matrix ι ι R) :
    (reversedCompanionPolynomialValue (companionPolynomialCoefficients A) X).map
      (Polynomial.evalRingHom (0 : R)) = A (Fin.last (d + 1)) := by
  apply Matrix.ext
  intro i j
  change ((reversedCompanionPolynomialValue (companionPolynomialCoefficients A) X) i j).eval 0 = _
  simp only [reversedCompanionPolynomialValue, companionPolynomialCoefficients, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Polynomial.eval_finset_sum,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  rw [Fin.sum_univ_castSucc]
  simp [Fin.rev_castSucc, Fin.val_succ, pow_succ]

/-- Math Workspace anchor: h-5cf4b257e7268090
The coefficient at the full determinant grade is the determinant of the last coefficient. -/
theorem companionPolynomial_det_topCoeff [Fintype ι] [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι R) :
    (companionMatrixPolynomialValue (companionPolynomialCoefficients A) X).det.coeff
      (Fintype.card ι * (d + 1)) = (A (Fin.last (d + 1))).det := by
  let P := companionMatrixPolynomialValue (companionPolynomialCoefficients A) X
  have h := reversedCompanion_determinant_reflect A
  change P.det.coeff _ = _
  rw [← Polynomial.revAt_zero (Fintype.card ι * (d + 1)), ← Polynomial.coeff_reflect, ← h,
    Polynomial.coeff_zero_eq_eval_zero]
  change (Polynomial.evalRingHom (0 : R)) _ = _
  rw [RingHom.map_det]
  change ((reversedCompanionPolynomialValue (companionPolynomialCoefficients A) X).map
    (Polynomial.evalRingHom (0 : R))).det = _
  rw [companionReversed_evaluate_zero]

/-- Math Workspace anchor: h-5cf4b257e7268090
Invertibility of the last coefficient implies regularity and equality in the degree bound. -/
theorem companionPolynomial_det_regular_of_leading_unit [Fintype ι] [DecidableEq ι] [Nontrivial R]
    (A : Fin (d + 2) → Matrix ι ι R) (h : IsUnit (A (Fin.last (d + 1)))) :
    let D := (companionMatrixPolynomialValue (companionPolynomialCoefficients A) X).det
    D ≠ 0 ∧ D.natDegree = Fintype.card ι * (d + 1) := by
  dsimp only
  have hn : (A (Fin.last (d + 1))).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _ |>.mp h).ne_zero
  have hc := companionPolynomial_det_topCoeff A
  rw [← hc] at hn
  refine ⟨?_, le_antisymm (companionPolynomial_det_degree_bound A) (Polynomial.le_natDegree_of_ne_zero hn)⟩
  intro H
  exact hn (by simp [H])

/-- Math Workspace anchor: h-5cf4b257e7268090
The grade-two diagonal example is regular even though its last coefficient is singular. -/
theorem companionPolynomial_regular_singular_leading_example {K : Type*} [Field K] :
    let A := infinityDiagonalCoefficients (R := K)
    let D := (companionMatrixPolynomialValue (companionPolynomialCoefficients A) X).det
    (A 2).det = 0 ∧ ¬ IsUnit (A 2) ∧ D = X ^ 2 + 1 ∧ D ≠ 0 := by
  dsimp only
  have hz : (infinityDiagonalCoefficients (R := K) 2).det = 0 := by
    change (Matrix.diagonal (![(1 : K), 0] : Fin 2 → K)).det = 0
    simp [Matrix.det_diagonal, Fin.prod_univ_two]
  have hn : ¬ IsUnit (infinityDiagonalCoefficients (R := K) 2) := by
    intro h
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h).ne_zero hz
  let D := (companionMatrixPolynomialValue
    (companionPolynomialCoefficients (infinityDiagonalCoefficients (R := K))) X).det
  have hd : (reversedCompanionPolynomialValue
      (companionPolynomialCoefficients (infinityDiagonalCoefficients (R := K))) X).det = (1 + X ^ 2) * X ^ 2 := by
    rw [infinityDiagonal_reversedPolynomial, Matrix.det_diagonal, Fin.prod_univ_two]
    rfl
  have hr := reversedCompanion_determinant_reflect (infinityDiagonalCoefficients (R := K))
  rw [hd] at hr
  have hp : D.reflect 4 = (1 + X ^ 2) * X ^ 2 := hr.symm
  have he : D = X ^ 2 + 1 := by
    rw [← Polynomial.reflect_reflect (N := 4) (p := D), hp, add_mul, one_mul, ← pow_add,
      Polynomial.reflect_add, Polynomial.reflect_monomial, Polynomial.reflect_monomial]
    simp
  refine ⟨hz, hn, he, ?_⟩
  intro hc
  have hv := congrArg (fun p : K[X] => p.eval 0) (he.symm.trans hc)
  simp at hv

end MathLibrary.LinearAlgebra
