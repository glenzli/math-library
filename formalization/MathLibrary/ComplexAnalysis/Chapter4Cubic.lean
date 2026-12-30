import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

/-! # Roots and multiplicities for the cubic `z³ + z = w` -/

namespace MathLibrary.ComplexAnalysis

open Complex Polynomial
open scoped Polynomial

/-- Math Workspace anchor: h-bbe3b57c940555b2
The actual polynomial for the fiber over `w`. -/
noncomputable def cubicFiberPolynomial (w : ℂ) : ℂ[X] := X ^ 3 + X - C w

/-- Math Workspace anchor: h-bbe3b57c940555b2 -/
theorem cubicFiberPolynomial_natDegree (w : ℂ) : (cubicFiberPolynomial w).natDegree = 3 := by
  rw [cubicFiberPolynomial, add_sub_assoc, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_sub_C, natDegree_X_pow]
  decide

private theorem cubicFiberPolynomial_ne_zero (w : ℂ) : cubicFiberPolynomial w ≠ 0 := by
  intro h
  have hd := cubicFiberPolynomial_natDegree w
  simp [h] at hd

/-- Math Workspace anchor: h-bbe3b57c940555b2 -/
theorem cubicFiberPolynomial_eval (w z : ℂ) : (cubicFiberPolynomial w).eval z = z ^ 3 + z - w := by
  simp [cubicFiberPolynomial]

private theorem cubicFiberPolynomial_derivative_eval (w z : ℂ) :
    (derivative (cubicFiberPolynomial w)).eval z = 3 * z ^ 2 + 1 := by
  norm_num [cubicFiberPolynomial]

/-- Math Workspace anchor: h-bbe3b57c940555b2 -/
theorem cubicFiber_exists (w : ℂ) : ∃ z : ℂ, z ^ 3 + z = w := by
  have hd : 0 < (cubicFiberPolynomial w).degree := by
    rw [← natDegree_pos_iff_degree_pos, cubicFiberPolynomial_natDegree]
    decide
  obtain ⟨z, hz⟩ := Complex.exists_root hd
  rw [IsRoot, cubicFiberPolynomial_eval] at hz
  exact ⟨z, sub_eq_zero.mp hz⟩

private theorem cubicCriticalPoint_sq : (I / (Real.sqrt 3 : ℂ)) ^ 2 = -(1 / 3) := by
  have h : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [div_pow, I_sq, h]
  ring

/-- Math Workspace anchor: h-bbe3b57c940555b2
At a repeated root, `w` has the corresponding sign and the value `2a/3`. -/
theorem cubicFiber_multipleRoot_iff (w a : ℂ) :
    1 < (cubicFiberPolynomial w).rootMultiplicity a ↔
      (a = I / (Real.sqrt 3 : ℂ) ∨ a = -(I / (Real.sqrt 3 : ℂ))) ∧ w = 2 * a / 3 := by
  rw [one_lt_rootMultiplicity_iff_isRoot (cubicFiberPolynomial_ne_zero w)]
  simp only [IsRoot, cubicFiberPolynomial_eval, cubicFiberPolynomial_derivative_eval]
  have hs : a ^ 2 = -(1 / 3) ↔
      a = I / (Real.sqrt 3 : ℂ) ∨ a = -(I / (Real.sqrt 3 : ℂ)) := by
    rw [← cubicCriticalPoint_sq, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro ⟨hroot, hderiv⟩
    have ha : a ^ 2 = -(1 / 3) := by linear_combination hderiv / 3
    exact ⟨hs.mp ha, by linear_combination a * ha - hroot⟩
  · rintro ⟨ha, rfl⟩
    have hsq := hs.mpr ha
    exact ⟨by linear_combination a * hsq, by linear_combination 3 * hsq⟩

/-- Math Workspace anchor: h-bbe3b57c940555b2 -/
theorem cubicFiber_factorization_at_multipleRoot {w a : ℂ}
    (ha : 1 < (cubicFiberPolynomial w).rootMultiplicity a) :
    cubicFiberPolynomial w = (X - C a) ^ 2 * (X + C (2 * a)) := by
  have ⟨hcrit, hw⟩ := (cubicFiber_multipleRoot_iff w a).mp ha
  have hsq : a ^ 2 = -(1 / 3) := by
    rcases hcrit with h | h <;> rw [h] <;> simp [cubicCriticalPoint_sq]
  apply Polynomial.funext
  intro z
  simp only [cubicFiberPolynomial_eval, eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_C, hw]
  linear_combination (3 * z - 2 * a) * hsq

/-- Math Workspace anchor: h-bbe3b57c940555b2
The repeated root has multiplicity two and the distinct third root `-2a` has multiplicity one. -/
theorem cubicFiber_rootMultiplicities {w a : ℂ}
    (ha : 1 < (cubicFiberPolynomial w).rootMultiplicity a) :
    (cubicFiberPolynomial w).rootMultiplicity a = 2 ∧
      -2 * a ≠ a ∧ (cubicFiberPolynomial w).rootMultiplicity (-2 * a) = 1 := by
  have hd := ((one_lt_rootMultiplicity_iff_isRoot (cubicFiberPolynomial_ne_zero w)).mp ha).2
  rw [IsRoot, cubicFiberPolynomial_derivative_eval] at hd
  have hne : -2 * a ≠ a := by
    intro h
    have hzero : a = 0 := by linear_combination -h / 3
    norm_num [hzero] at hd
  have hfactor := cubicFiber_factorization_at_multipleRoot ha
  have hne₀ : (X - C a) ^ 2 * (X + C (2 * a)) ≠ 0 := hfactor ▸ cubicFiberPolynomial_ne_zero w
  have hright : (X + C (2 * a) : ℂ[X]) = X - C (-2 * a) := by
    simp [neg_mul, sub_eq_add_neg]
  rw [hfactor, rootMultiplicity_mul hne₀, rootMultiplicity_X_sub_C_pow, hright,
    rootMultiplicity_X_sub_C, if_neg hne.symm, add_zero]
  refine ⟨rfl, hne, ?_⟩
  rw [← hright, rootMultiplicity_mul hne₀, hright, rootMultiplicity_X_sub_C_self]
  have hleft : ¬ ((X - C a : ℂ[X]) ^ 2).IsRoot (-2 * a) := by
    simpa [IsRoot, sub_eq_zero] using hne
  rw [rootMultiplicity_eq_zero hleft, zero_add]

/-- Math Workspace anchor: h-bbe3b57c940555b2
These two values of `w`, with signs paired to the root, exhaust the repeated fibers. -/
theorem cubicFiber_has_multipleRoot_iff (w : ℂ) :
    (∃ a, 1 < (cubicFiberPolynomial w).rootMultiplicity a) ↔
      w = 2 * I / (3 * (Real.sqrt 3 : ℂ)) ∨ w = -(2 * I / (3 * (Real.sqrt 3 : ℂ))) := by
  constructor
  · rintro ⟨a, ha⟩
    rcases (cubicFiber_multipleRoot_iff w a).mp ha with ⟨h | h, rfl⟩
    · left
      rw [h]
      ring
    · right
      rw [h]
      ring
  · rintro (rfl | rfl)
    · refine ⟨I / (Real.sqrt 3 : ℂ), (cubicFiber_multipleRoot_iff _ _).mpr ⟨Or.inl rfl, ?_⟩⟩
      ring
    · refine ⟨-(I / (Real.sqrt 3 : ℂ)), (cubicFiber_multipleRoot_iff _ _).mpr ⟨Or.inr rfl, ?_⟩⟩
      ring

end MathLibrary.ComplexAnalysis
