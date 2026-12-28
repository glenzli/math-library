import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Matrix

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Math Workspace anchor: h-14c710195cff6680
The pair of matrices from the coupled recurrence with initial values `(A, 1)`. -/
noncomputable def denmanBeaversPair (A : Matrix n n K) : ℕ → Matrix n n K × Matrix n n K
  | 0 => (A, 1)
  | j + 1 =>
    let p := denmanBeaversPair A j
    ((2 : K)⁻¹ • (p.1 + p.2⁻¹), (2 : K)⁻¹ • (p.2 + p.1⁻¹))

private theorem commute_denman_beavers_inverse {S M : Matrix n n K}
    (h : Commute S M) (hM : IsUnit M) : Commute S M⁻¹ := by
  letI : Invertible M := hM.invertible
  rw [← Matrix.invOf_eq_nonsing_inv]
  exact h.invOf_right

private theorem denman_beavers_balance (A S : Matrix n n K) (hSquare : A = S * S)
    (hUnits : ∀ j, IsUnit (denmanBeaversPair A j).1 ∧ IsUnit (denmanBeaversPair A j).2) :
    ∀ j, (denmanBeaversPair A j).1 = A * (denmanBeaversPair A j).2 ∧
      Commute S (denmanBeaversPair A j).1 ∧ Commute S (denmanBeaversPair A j).2 := by
  intro j
  induction j with
  | zero =>
    have hSA : Commute S A := by
      rw [hSquare]
      exact (Commute.refl S).mul_right (Commute.refl S)
    exact ⟨(mul_one A).symm, hSA, Commute.one_right S⟩
  | succ j ih =>
    let p := denmanBeaversPair A j
    obtain ⟨hBalance, hY, hZ⟩ : p.1 = A * p.2 ∧ Commute S p.1 ∧ Commute S p.2 := ih
    obtain ⟨hYUnit, hZUnit⟩ : IsUnit p.1 ∧ IsUnit p.2 := hUnits j
    have hAZ : Commute A p.2 := by
      rw [hSquare]
      exact hZ.mul_left hZ
    have hAYInv : A * p.1⁻¹ = p.2⁻¹ := by
      symm
      apply inv_eq_right_inv
      rw [← mul_assoc, ← hAZ.eq, ← hBalance]
      exact mul_nonsing_inv p.1 ((isUnit_iff_isUnit_det p.1).mp hYUnit)
    change (2 : K)⁻¹ • (p.1 + p.2⁻¹) = A * ((2 : K)⁻¹ • (p.2 + p.1⁻¹)) ∧
      Commute S ((2 : K)⁻¹ • (p.1 + p.2⁻¹)) ∧ Commute S ((2 : K)⁻¹ • (p.2 + p.1⁻¹))
    refine ⟨?_, (hY.add_right (commute_denman_beavers_inverse hZ hZUnit)).smul_right _,
      (hZ.add_right (commute_denman_beavers_inverse hY hYUnit)).smul_right _⟩
    rw [Matrix.mul_smul, mul_add, ← hBalance, hAYInv]

/-- Math Workspace anchor: h-14c710195cff6680
The coupled recurrence preserves the balance and commutation with the square root.
Under the inherited unit condition its normalized variable obeys the Newton sign recurrence
and reconstructs both members of the pair. -/
theorem denman_beavers_invariants (A S : Matrix n n K) (hSquare : A = S * S)
    (hUnits : ∀ j, IsUnit (denmanBeaversPair A j).1 ∧ IsUnit (denmanBeaversPair A j).2) :
    let T (j : ℕ) := S * (denmanBeaversPair A j).2
    (∀ j, (denmanBeaversPair A j).1 = A * (denmanBeaversPair A j).2 ∧
      Commute S (denmanBeaversPair A j).1 ∧ Commute S (denmanBeaversPair A j).2) ∧
      T 0 = S ∧ (∀ j, IsUnit (T j)) ∧ (∀ j, T (j + 1) = (2 : K)⁻¹ • (T j + (T j)⁻¹)) ∧
      ∀ j, (denmanBeaversPair A j).1 = S * T j ∧ (denmanBeaversPair A j).2 = S⁻¹ * T j := by
  intro T
  have hBalance := denman_beavers_balance A S hSquare hUnits
  have hA : IsUnit A := (hUnits 0).1
  have hS : IsUnit S := isUnit_mul_self_iff.mp (hSquare ▸ hA)
  have reconstructY (j : ℕ) : (denmanBeaversPair A j).1 = S * T j := by
    calc
      _ = A * (denmanBeaversPair A j).2 := (hBalance j).1
      _ = (S * S) * (denmanBeaversPair A j).2 := congrArg (· * (denmanBeaversPair A j).2) hSquare
      _ = S * T j := mul_assoc _ _ _
  refine ⟨hBalance, mul_one S, fun j => hS.mul (hUnits j).2, ?_, ?_⟩
  · intro j
    let p := denmanBeaversPair A j
    have hYUnit : IsUnit p.1 := (hUnits j).1
    have hST : Commute S (T j) := (Commute.refl S).mul_right (hBalance j).2.2
    have hSInv : S * p.1⁻¹ = (T j)⁻¹ := by
      symm
      apply inv_eq_right_inv
      rw [← mul_assoc, ← hST.eq, ← reconstructY j]
      exact mul_nonsing_inv p.1 ((isUnit_iff_isUnit_det p.1).mp hYUnit)
    change S * ((2 : K)⁻¹ • (p.2 + p.1⁻¹)) = _
    rw [Matrix.mul_smul, mul_add, hSInv]
  · intro j
    refine ⟨reconstructY j, ?_⟩
    change (denmanBeaversPair A j).2 = S⁻¹ * (S * (denmanBeaversPair A j).2)
    rw [← mul_assoc, nonsing_inv_mul S ((isUnit_iff_isUnit_det S).mp hS), one_mul]

end MathLibrary.LinearAlgebra
