import MathLibrary.LinearAlgebra.ReversedCompanionPencilKernel
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.BigOperators

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Matrix Polynomial
open scoped BigOperators Polynomial

variable {R : Type*} [CommRing R]
variable {ι : Type*}
variable {d : ℕ}

private theorem reflect_sum_finset {α : Type*} (s : Finset α) (k : ℕ) (f : α → R[X]) :
    (∑ a ∈ s, f a).reflect k = ∑ a ∈ s, (f a).reflect k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem reflect_prod_finset {α : Type*} (s : Finset α) (k : ℕ) (f : α → R[X])
    (h : ∀ i ∈ s, (f i).natDegree ≤ k) :
    (∏ a ∈ s, f a).reflect (s.card * k) = ∏ a ∈ s, (f a).reflect k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, (f i).natDegree ≤ k := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hb : (∏ i ∈ s, f i).natDegree ≤ s.card * k := by
      refine (Polynomial.natDegree_prod_le s f).trans ?_
      calc
        (∑ i ∈ s, (f i).natDegree) ≤ ∑ _i ∈ s, k := Finset.sum_le_sum hs
        _ = s.card * k := by simp [Nat.mul_comm]
    rw [Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm (s.card * k),
      Finset.prod_insert ha, Finset.prod_insert ha,
      Polynomial.reflect_mul _ _ (h a (Finset.mem_insert_self _ _)) hb, ih hs]

private theorem matrix_det_natDegree_le [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R[X]) (grade : ℕ)
    (bounds : ∀ i j, (M i j).natDegree ≤ grade) :
    M.det.natDegree ≤ Fintype.card ι * grade := by
  rw [Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    (∑ i, (M (σ i) i).natDegree) ≤ ∑ _i : ι, grade :=
      Finset.sum_le_sum fun i _ => bounds (σ i) i
    _ = Fintype.card ι * grade := by simp [Nat.mul_comm]

private theorem reflect_matrix_det [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R[X]) (grade : ℕ)
    (bounds : ∀ i j, (M i j).natDegree ≤ grade) :
    M.det.reflect (Fintype.card ι * grade) = (M.map (Polynomial.reflect grade)).det := by
  rw [Matrix.det_apply', Matrix.det_apply', reflect_sum_finset]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Polynomial.C_eq_intCast, Polynomial.reflect_C_mul]
  congr 1
  simpa only [Matrix.map_apply, Finset.card_univ] using
    reflect_prod_finset (Finset.univ : Finset ι) grade (fun i => M (σ i) i)
      (fun i _ => bounds (σ i) i)

private theorem companionPolynomial_entry_natDegree_le (A : Fin (d + 2) → Matrix ι ι R)
    (i j : ι) : ((companionMatrixPolynomialValue (companionPolynomialCoefficients A) X) i j).natDegree ≤
      d + 1 := by
  simp only [companionMatrixPolynomialValue, companionPolynomialCoefficients, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  rw [mul_comm]
  exact (Polynomial.natDegree_C_mul_X_pow_le (A k i j) k).trans (by have hk := k.isLt; omega)

private theorem reversedCompanionPolynomial_eq_entry_reflect (A : Fin (d + 2) → Matrix ι ι R) :
    reversedCompanionPolynomialValue (companionPolynomialCoefficients A) X =
      (companionMatrixPolynomialValue (companionPolynomialCoefficients A) X).map
        (Polynomial.reflect (d + 1)) := by
  apply Matrix.ext
  intro i j
  simp only [reversedCompanionPolynomialValue, companionMatrixPolynomialValue,
    companionPolynomialCoefficients, Matrix.map_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, reflect_sum_finset]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) ≤ d + 1 := by have hk := k.isLt; omega
  have hrev : (k.rev : ℕ) = d + 1 - k := by simp only [Fin.val_rev]; omega
  rw [mul_comm (X ^ (k : ℕ)), Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le hk,
    hrev, mul_comm]

/-- Math Workspace anchor: h-e8d81d0987daa1e9
The determinant of the actual reversed matrix polynomial is the reflection of the
original determinant at the matrix size times the specified grade. -/
theorem reversedCompanion_determinant_reflect [Fintype ι] [DecidableEq ι] (A : Fin (d + 2) → Matrix ι ι R) :
    (reversedCompanionPolynomialValue (companionPolynomialCoefficients A) X).det =
      (companionMatrixPolynomialValue (companionPolynomialCoefficients A) X).det.reflect
        (Fintype.card ι * (d + 1)) := by
  rw [reversedCompanionPolynomial_eq_entry_reflect]
  exact (reflect_matrix_det _ _ (companionPolynomial_entry_natDegree_le A)).symm

private theorem reflect_natTrailingDegree_of_le {p : R[X]} {N : ℕ}
    (hp : p ≠ 0) (hN : p.natDegree ≤ N) :
    (p.reflect N).natTrailingDegree = N - p.natDegree := by
  apply le_antisymm
  · apply Polynomial.natTrailingDegree_le_of_ne_zero
    have hsub : N - (N - p.natDegree) = p.natDegree := by omega
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le (by omega), hsub,
      ← Polynomial.leadingCoeff]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
  · refine Polynomial.le_natTrailingDegree (fun h => hp (Polynomial.reflect_eq_zero_iff.mp h)) ?_
    intro m hm
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le (by omega)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Math Workspace anchor: h-e8d81d0987daa1e9
A regular matrix polynomial has infinity algebraic multiplicity equal to matrix size times
its specified grade, minus the degree of its determinant. -/
theorem reversedCompanion_infinity_algebraicMultiplicity_formula [Fintype ι] [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι R)
    (hA : (companionMatrixPolynomialValue (companionPolynomialCoefficients A) X).det ≠ 0) :
    (reversedCompanionPolynomialValue (companionPolynomialCoefficients A) X).det.rootMultiplicity 0 =
      Fintype.card ι * (d + 1) -
        (companionMatrixPolynomialValue (companionPolynomialCoefficients A) X).det.natDegree := by
  rw [reversedCompanion_determinant_reflect, Polynomial.rootMultiplicity_eq_natTrailingDegree']
  exact reflect_natTrailingDegree_of_le hA
    (matrix_det_natDegree_le _ _ (companionPolynomial_entry_natDegree_le A))

/-- Math Workspace anchor: h-e8d81d0987daa1e9
At each nonzero parameter, the determinant identity has its inverse-parameter form. -/
theorem reversedCompanion_determinant_eval_nonzero [Fintype ι] [DecidableEq ι]
    {K : Type*} [Field K]
    (A : Fin (d + 2) → Matrix ι ι K) {w : K} (hw : w ≠ 0) :
    (reversedCompanionPolynomialValue A w).det =
      w ^ (Fintype.card ι * (d + 1)) * (companionMatrixPolynomialValue A w⁻¹).det := by
  rw [reversedCompanionPolynomial_eq_smul_inv A hw, Matrix.det_smul, ← pow_mul, Nat.mul_comm (d + 1)]

/-- Math Workspace anchor: h-e8d81d0987daa1e9
Increase the grade by one by appending a zero coefficient. -/
def zeroPadCompanionCoefficients (A : Fin (d + 2) → Matrix ι ι R) :
    Fin ((d + 1) + 2) → Matrix ι ι R :=
  Fin.lastCases (motive := fun _ => Matrix ι ι R) 0 A

private theorem zeroPadPolynomial_last (A : Fin (d + 2) → Matrix ι ι R) :
    companionPolynomialCoefficients (zeroPadCompanionCoefficients A) (Fin.last (d + 2)) = 0 := by
  ext i j
  simp [companionPolynomialCoefficients, zeroPadCompanionCoefficients]

private theorem zeroPadPolynomial_castSucc (A : Fin (d + 2) → Matrix ι ι R)
    (j : Fin (d + 2)) :
    companionPolynomialCoefficients (zeroPadCompanionCoefficients A) j.castSucc =
      companionPolynomialCoefficients A j := by
  simp [companionPolynomialCoefficients, zeroPadCompanionCoefficients]

/-- Math Workspace anchor: h-e8d81d0987daa1e9
Appending a zero coefficient preserves the actual matrix polynomial. -/
theorem zeroPadCompanion_polynomial (A : Fin (d + 2) → Matrix ι ι R) :
    companionMatrixPolynomialValue (companionPolynomialCoefficients (zeroPadCompanionCoefficients A))
        Polynomial.X =
      companionMatrixPolynomialValue (companionPolynomialCoefficients A) Polynomial.X := by
  simp only [companionMatrixPolynomialValue]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, zeroPadPolynomial_castSucc, zeroPadPolynomial_last,
    smul_zero, add_zero]

/-- Math Workspace anchor: h-e8d81d0987daa1e9
The reversed polynomial gains a factor of the variable after zero padding. -/
theorem zeroPadCompanion_reversed_polynomial (A : Fin (d + 2) → Matrix ι ι R) :
    reversedCompanionPolynomialValue
        (companionPolynomialCoefficients (zeroPadCompanionCoefficients A)) Polynomial.X =
      (Polynomial.X : R[X]) •
        reversedCompanionPolynomialValue (companionPolynomialCoefficients A) Polynomial.X := by
  simp only [reversedCompanionPolynomialValue]
  rw [Fin.sum_univ_castSucc, Finset.smul_sum]
  simp only [zeroPadPolynomial_last, smul_zero, add_zero, zeroPadPolynomial_castSucc,
    Fin.rev_castSucc, Fin.val_succ, pow_succ', smul_smul]

/-- Math Workspace anchor: h-e8d81d0987daa1e9
The finite determinant is preserved by appending a zero coefficient. -/
theorem zeroPadCompanion_finite_determinant [Fintype ι] [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι R) :
    (companionMatrixPolynomialValue (companionPolynomialCoefficients (zeroPadCompanionCoefficients A))
        X).det = (companionMatrixPolynomialValue (companionPolynomialCoefficients A) X).det := by
  rw [zeroPadCompanion_polynomial]

/-- Math Workspace anchor: h-e8d81d0987daa1e9
One extra grade with a zero coefficient adds the matrix size to infinity algebraic multiplicity. -/
theorem zeroPadCompanion_infinity_algebraicMultiplicity [Fintype ι] [DecidableEq ι]
    (A : Fin (d + 2) → Matrix ι ι R)
    (hA : (companionMatrixPolynomialValue (companionPolynomialCoefficients A) X).det ≠ 0) :
    (reversedCompanionPolynomialValue
        (companionPolynomialCoefficients (zeroPadCompanionCoefficients A)) X).det.rootMultiplicity 0 =
      (reversedCompanionPolynomialValue (companionPolynomialCoefficients A) X).det.rootMultiplicity 0 +
        Fintype.card ι := by
  have hpad : (companionMatrixPolynomialValue
      (companionPolynomialCoefficients (zeroPadCompanionCoefficients A)) X).det ≠ 0 := by
    rwa [zeroPadCompanion_finite_determinant]
  have hdeg := matrix_det_natDegree_le _ _ (companionPolynomial_entry_natDegree_le A)
  rw [reversedCompanion_infinity_algebraicMultiplicity_formula _ hpad,
    reversedCompanion_infinity_algebraicMultiplicity_formula _ hA,
    zeroPadCompanion_finite_determinant, Nat.mul_add, Nat.mul_one]
  omega

end MathLibrary.LinearAlgebra
