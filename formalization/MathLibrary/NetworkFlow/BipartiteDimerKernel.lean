import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open Matrix Polynomial

namespace MathLibrary.NetworkFlow.BipartiteDimers

variable {V I : Type*} [Fintype V]

section Ring

variable {R : Type*} [CommRing R]

/-- The determinant term of the matching that sends right vertex `j` to left vertex
`p j`. A term is zero if the matching uses a zero matrix entry. -/
noncomputable def signedMatchingWeight (A : Matrix V V R) (p : Equiv.Perm V) : R :=
  (((Equiv.Perm.sign p : ℤˣ) : ℤ) : R) * ∏ j, A (p j) j

/-- The edge-indexed matrix formed from the signed bipartite entries and a right inverse. -/
def edgeKernelWith (A B : Matrix V V R) (left right : I → V) : Matrix I I R :=
  fun i j => A (left i) (right i) * B (right i) (left j)

private noncomputable def leftColumns (left : I → V) : Matrix V I R :=
  fun u i => if u = left i then 1 else 0

private noncomputable def rightRows (A : Matrix V V R) (left right : I → V) (t : I → R) : Matrix I V R :=
  fun i v => if v = right i then t i * A (left i) (right i) else 0

variable [Fintype I]

/-- The perturbation multiplying candidate entries by one plus their edge parameter. -/
noncomputable def update (A : Matrix V V R) (left right : I → V) (t : I → R) : Matrix V V R :=
  A + leftColumns left * rightRows A left right t

omit [Fintype V] in
private theorem update_entry (A : Matrix V V R) (left right : I → V)
    (hPairs : Function.Injective (fun i => (left i, right i))) (t : I → R) (u v : V) :
    update A left right t u v =
      A u v * ∏ i, if left i = u ∧ right i = v then 1 + t i else 1 := by
  classical
  let p (i : I) := left i = u ∧ right i = v
  change A u v + (∑ i, (leftColumns left : Matrix V I R) u i * rightRows A left right t i v) =
    A u v * ∏ i, if p i then 1 + t i else 1
  have hTerm (i : I) :
      (leftColumns left : Matrix V I R) u i * rightRows A left right t i v =
        if p i then t i * A u v else 0 := by
    by_cases hl : left i = u
    · by_cases hr : right i = v
      · simp [leftColumns, rightRows, p, hl, hr]
      · simp [leftColumns, rightRows, p, hl, hr, Ne.symm hr]
    · simp [leftColumns, rightRows, p, hl, Ne.symm hl]
  simp only [hTerm]
  by_cases h : ∃ i, p i
  · obtain ⟨j, hj⟩ := h
    have hNone (i) (hne : i ≠ j) : ¬ p i := fun hi =>
      hne (hPairs (Prod.ext (hi.1.trans hj.1.symm) (hi.2.trans hj.2.symm)))
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun i _ hi => if_neg (hNone i hi)),
      Finset.prod_eq_single_of_mem j (Finset.mem_univ _) (fun i _ hi => if_neg (hNone i hi)),
      if_pos hj, if_pos hj, mul_add, mul_one, mul_comm (t j)]
  · push Not at h
    simp [h]

private theorem swap_edge_and_vertex_products (left right : I → V) (t : I → R) (p : Equiv.Perm V) :
    (∏ j : V, ∏ i : I, if left i = p j ∧ right i = j then 1 + t i else 1) =
      ∏ i : I, if p (right i) = left i then 1 + t i else 1 := by
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_eq_single_of_mem (right i) (Finset.mem_univ _)]
  · simp [eq_comm]
  · intro j _ hj
    simp [Ne.symm hj]

/-- Expanding the updated determinant multiplies each matching by exactly the factors
corresponding to its chosen candidate edges. -/
theorem det_update_expansion (A : Matrix V V R) (left right : I → V)
    (hPairs : Function.Injective (fun i => (left i, right i))) (t : I → R) :
    (update A left right t).det =
      ∑ p : Equiv.Perm V, signedMatchingWeight A p * ∏ i, if p (right i) = left i then 1 + t i else 1 := by
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro p _
  simp only [update_entry A left right hPairs, Finset.prod_mul_distrib, swap_edge_and_vertex_products,
    signedMatchingWeight, mul_assoc]

/-- The matrix determinant update using the edge-indexed kernel. It only requires a right
inverse for the original matrix and makes no invertibility assumption on the update. -/
theorem det_update_factor [DecidableEq I] (A B : Matrix V V R) (hAB : A * B = 1) (left right : I → V) (t : I → R) :
    (update A left right t).det = A.det * (1 + Matrix.diagonal t * edgeKernelWith A B left right).det := by
  let U : Matrix V I R := leftColumns left
  let T : Matrix I V R := rightRows A left right t
  have hFact : update A left right t = A * (1 + (B * U) * T) := by
    change A + U * T = _
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc A (B * U) T,
      ← Matrix.mul_assoc A B U, hAB, Matrix.one_mul]
  have hBU (v : V) (j : I) : (B * U) v j = B v (left j) := by
    simp [U, leftColumns, Matrix.mul_apply, mul_ite]
  have hKernel : T * (B * U) = Matrix.diagonal t * edgeKernelWith A B left right := by
    ext i j
    rw [Matrix.diagonal_mul]
    simp [T, rightRows, Matrix.mul_apply, hBU, edgeKernelWith, ite_mul, mul_assoc]
  rw [hFact, Matrix.det_mul, Matrix.det_one_add_mul_comm, hKernel]

end Ring

section Real

variable [Fintype I]

/-- Probability mass of the matching represented by the right-to-left permutation.
A determinant with uniform nonzero term sign normalizes the positive matching weights. -/
noncomputable def matchingProbability (A : Matrix V V ℝ) (p : Equiv.Perm V) : ℝ :=
  signedMatchingWeight A p / A.det

theorem matching_probability_sum (A : Matrix V V ℝ) (hA : A.det ≠ 0) :
    ∑ p : Equiv.Perm V, matchingProbability A p = 1 := by
  simp only [matchingProbability, ← Finset.sum_div, signedMatchingWeight, ← Matrix.det_apply']
  exact div_self hA

theorem matching_probability_zero_of_missing_edge (A : Matrix V V ℝ) (p : Equiv.Perm V) {j : V}
    (h : A (p j) j = 0) : matchingProbability A p = 0 := by
  have hProd : ∏ j, A (p j) j = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h
  simp [matchingProbability, signedMatchingWeight, hProd]

/-- When the determinant's nonzero terms have a common sign, their ratios are exactly
the probabilities obtained by normalizing products of absolute edge weights. -/
theorem matching_probability_of_common_sign (A : Matrix V V ℝ) (c : ℝ) (hc : c ≠ 0)
    (hSign : ∀ p, signedMatchingWeight A p = c * ∏ j, |A (p j) j|) (p : Equiv.Perm V) :
    matchingProbability A p = (∏ j, |A (p j) j|) / (∑ q : Equiv.Perm V, ∏ j, |A (q j) j|) := by
  have hDet : A.det = c * ∑ q : Equiv.Perm V, ∏ j, |A (q j) j| := by
    rw [Matrix.det_apply', Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _ => hSign q)
  rw [matchingProbability, hSign p, hDet, mul_div_mul_left _ _ hc]

/-- Signed bipartite edge kernel from the inverse matrix of the two sides. -/
noncomputable def edgeKernel (A : Matrix V V ℝ) (left right : I → V) : Matrix I I ℝ :=
  edgeKernelWith A A⁻¹ left right

/-- Expected product of one plus each parameter times its edge inclusion indicator. -/
noncomputable def generatingExpectation (A : Matrix V V ℝ) (left right : I → V) (t : I → ℝ) : ℝ :=
  ∑ p : Equiv.Perm V, matchingProbability A p * ∏ i, if p (right i) = left i then 1 + t i else 1

/-- The determinant generating identity for distinct candidate edges. They may share vertices.

Math Workspace anchor: h-f2e75016db57d40e -/
theorem generating_determinant [DecidableEq I] (A : Matrix V V ℝ) (hA : A.det ≠ 0) (left right : I → V)
    (hPairs : Function.Injective (fun i => (left i, right i))) (t : I → ℝ) :
    generatingExpectation A left right t = (1 + Matrix.diagonal t * edgeKernel A left right).det := by
  have hExpansion := det_update_expansion A left right hPairs t
  have hFactor := det_update_factor A A⁻¹ (Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)) left right t
  unfold generatingExpectation
  simp_rw [matchingProbability, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [← hExpansion, hFactor, mul_div_cancel_left₀ _ hA]
  rfl

/-- Joint inclusion probability for all candidates in the table. -/
noncomputable def jointProbability (A : Matrix V V ℝ) (left right : I → V) : ℝ :=
  (∑ p : Equiv.Perm V, if ∀ i, p (right i) = left i then signedMatchingWeight A p else 0) / A.det

private theorem top_coefficient (P : I → Prop) :
    (∏ i, if P i then (1 : ℝ[X]) + X else 1).coeff (Fintype.card I) =
      if ∀ i, P i then 1 else 0 := by
  have hDeg (i : I) (_ : i ∈ Finset.univ) :
      (if P i then (1 : ℝ[X]) + X else 1).natDegree ≤ 1 := by
    by_cases h : P i
    · rw [if_pos h]
      exact (natDegree_add_le (1 : ℝ[X]) X).trans (by simp)
    · simp [h]
  have hProd := Polynomial.coeff_prod_of_natDegree_le (s := (Finset.univ : Finset I))
    (fun i => if P i then (1 : ℝ[X]) + X else 1) 1 hDeg
  simp only [Finset.card_univ, mul_one] at hProd
  rw [hProd, ← Fintype.prod_boole]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : P i <;> simp [h, coeff_add, coeff_one]

omit [Fintype I] in
private theorem edgeKernel_map_C (A B : Matrix V V ℝ) (left right : I → V) :
    edgeKernelWith (Polynomial.C.mapMatrix A) (Polynomial.C.mapMatrix B) left right =
      (edgeKernelWith A B left right).map Polynomial.C := by
  ext i j
  simp [edgeKernelWith, RingHom.mapMatrix_apply]

/-- Extracting the top coefficient after giving all candidates the same indeterminate
picks out the event that all of them appear. -/
theorem joint_determinant [DecidableEq I] (A : Matrix V V ℝ) (hA : A.det ≠ 0) (left right : I → V)
    (hPairs : Function.Injective (fun i => (left i, right i))) :
    jointProbability A left right = (edgeKernel A left right).det := by
  classical
  let A' : Matrix V V ℝ[X] := Polynomial.C.mapMatrix A
  let B' : Matrix V V ℝ[X] := Polynomial.C.mapMatrix A⁻¹
  have hAB : A' * B' = 1 := by
    simpa only [map_mul, map_one] using
      congrArg (Polynomial.C.mapMatrix : Matrix V V ℝ →+* Matrix V V ℝ[X])
        (Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA))
  let uniform (_ : I) : ℝ[X] := X
  have hDetA : A'.det = Polynomial.C A.det := (Polynomial.C.map_det A).symm
  have hFactor := det_update_factor A' B' hAB left right uniform
  have hExpansion := det_update_expansion A' left right hPairs uniform
  have hLin : (1 : Matrix I I ℝ[X]) + Matrix.diagonal uniform * edgeKernelWith A' B' left right =
      (X : ℝ[X]) • (edgeKernel A left right).map Polynomial.C + (1 : Matrix I I ℝ).map Polynomial.C := by
    change _ + _ * edgeKernelWith (Polynomial.C.mapMatrix A) (Polynomial.C.mapMatrix A⁻¹) left right = _
    rw [edgeKernel_map_C, Matrix.map_one Polynomial.C (map_zero _) (map_one _)]
    ext i j
    rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_comm _ _
  have hPoly := hExpansion.symm.trans hFactor
  rw [hDetA, hLin] at hPoly
  have hCoeff := congrArg (fun f : ℝ[X] => f.coeff (Fintype.card I)) hPoly
  have hMatchMap (p : Equiv.Perm V) : signedMatchingWeight A' p = Polynomial.C (signedMatchingWeight A p) := by
    simp [signedMatchingWeight, A', RingHom.mapMatrix_apply]
  simp only [Polynomial.finset_sum_coeff, hMatchMap, Polynomial.coeff_C_mul, uniform, top_coefficient,
    Polynomial.coeff_det_X_add_C_card] at hCoeff
  simp_rw [mul_ite, mul_one, mul_zero] at hCoeff
  unfold jointProbability
  rw [hCoeff, mul_div_cancel_left₀ _ hA]

omit [Fintype I] in
/-- The joint probability for any subset is the corresponding principal minor. -/
theorem principal_joint_determinant (A : Matrix V V ℝ) (hA : A.det ≠ 0) (left right : I → V)
    (hPairs : Function.Injective (fun i => (left i, right i))) (S : Finset I) :
    jointProbability A (fun i : S => left i.val) (fun i : S => right i.val) =
      ((edgeKernel A left right).submatrix (fun i : S => i.val) Subtype.val).det := by
  exact joint_determinant (I := ↥S) A hA (fun i => left i.val) (fun i => right i.val)
    (fun _ _ h => Subtype.ext (hPairs h))

end Real

end MathLibrary.NetworkFlow.BipartiteDimers
