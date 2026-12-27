import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The signed binomial expansion for the spherical loop-space coproduct

These identities model the algebraic step after the primitive homology
generator and the Koszul tensor-product sign have been identified.
-/

open scoped BigOperators

namespace MathLibrary.Topology.SphericalLoop

private theorem square_add_of_anticommute {R : Type*} [Ring R] (a b : R)
    (h : b * a = -(a * b)) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  calc
    (a + b) ^ 2 = a ^ 2 + a * b + b * a + b ^ 2 := by noncomm_ring
    _ = a ^ 2 + b ^ 2 := by rw [h]; noncomm_ring

private theorem commute_square_left {R : Type*} [Ring R] (a b : R)
    (h : b * a = -(a * b)) : Commute (a ^ 2) b := by
  have h' : a * b = -(b * a) := by rw [h, neg_neg]
  show a ^ 2 * b = b * a ^ 2
  calc
    a ^ 2 * b = a * (a * b) := by noncomm_ring
    _ = a * (-(b * a)) := by rw [h']
    _ = -(a * b) * a := by noncomm_ring
    _ = (b * a) * a := by rw [h]
    _ = b * a ^ 2 := by noncomm_ring

/-- Math Workspace anchor: h-0c8617e3029274f7
An even power of the sum of two anticommuting elements expands in their commuting squares. -/
theorem add_pow_anticommute_even {R : Type*} [Ring R] (a b : R)
    (h : b * a = -(a * b)) (k : ℕ) :
    (a + b) ^ (2 * k) =
      ∑ i ∈ Finset.range (k + 1), a ^ (2 * i) * b ^ (2 * (k - i)) * (k.choose i : R) := by
  rw [pow_mul, square_add_of_anticommute a b h]
  simpa only [← pow_mul] using ((commute_square_left a b h).pow_right 2).add_pow k

/-- Math Workspace anchor: h-0c8617e3029274f7
An odd power of the sum of anticommuting elements has a contribution
from each choice of the one odd exponent. -/
theorem add_pow_anticommute_odd {R : Type*} [Ring R] (a b : R)
    (h : b * a = -(a * b)) (k : ℕ) :
    (a + b) ^ (2 * k + 1) =
      ∑ i ∈ Finset.range (k + 1),
        (a ^ (2 * i + 1) * b ^ (2 * (k - i)) +
          a ^ (2 * i) * b ^ (2 * (k - i) + 1)) * (k.choose i : R) := by
  rw [pow_succ, add_pow_anticommute_even a b h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hswap : a * b = -(b * a) := by rw [h, neg_neg]
  have hmove : Commute (b ^ (2 * (k - i))) a := by
    rw [pow_mul]
    exact (commute_square_left b a hswap).pow_left _
  let c : R := k.choose i
  change (a ^ (2 * i) * b ^ (2 * (k - i)) * c) * (a + b) = _
  have hcast : Commute c (a + b) := Nat.cast_commute _ _
  calc
    (a ^ (2 * i) * b ^ (2 * (k - i)) * c) * (a + b) =
        (a ^ (2 * i) * b ^ (2 * (k - i)) * (a + b)) * c := by
      rw [mul_assoc, hcast.eq, ← mul_assoc]
    _ = _ := by
      simp only [pow_succ, mul_add]
      rw [mul_assoc (a ^ (2 * i)) (b ^ (2 * (k - i))) a, hmove.eq]
      simp only [mul_assoc, c]

noncomputable section

abbrev Scalar := Polynomial (Polynomial ℤ)

abbrev TensorMatrix := Matrix (Fin 2) (Fin 2) Scalar

private abbrev x : Scalar := Polynomial.C Polynomial.X

private abbrev y : Scalar := Polynomial.X

/-- The first tensor generator. The value of its second diagonal entry
encodes the parity of the primitive generator. -/
def first_generator (odd : Bool) : TensorMatrix :=
  !![x, 0; 0, if odd then -x else x]

/-- The second tensor generator interchanges the two coordinates. -/
def second_generator : TensorMatrix := !![0, y; y, 0]

/-- Math Workspace anchor: h-ec4e45fc4a9688d2
The tensor generators commute in even degree. -/
theorem generators_commute_even : Commute (first_generator false) second_generator := by
  show first_generator false * second_generator = second_generator * first_generator false
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [first_generator, second_generator, Matrix.mul_apply, Fin.sum_univ_two]

/-- Math Workspace anchor: h-ec4e45fc4a9688d2
The tensor generators anticommute in odd degree. -/
theorem generators_anticommute_odd :
    second_generator * first_generator true = -(first_generator true * second_generator) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [first_generator, second_generator, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Math Workspace anchor: h-ec4e45fc4a9688d2
The sum of the two entries in the first row separates the ordered
monomials into bivariate integer coefficients. -/
def tensor_coefficient (i j : ℕ) : TensorMatrix →+ ℤ where
  toFun M := ((M 0 0 + M 0 1).coeff j).coeff i
  map_zero' := by simp
  map_add' M N := by
    simp [add_add_add_comm, Polynomial.coeff_add]

private theorem first_generator_pow_row (odd : Bool) (i : ℕ) :
    (first_generator odd ^ i) 0 0 = x ^ i ∧ (first_generator odd ^ i) 0 1 = 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    constructor
    · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2]
      change x ^ i * x + 0 * 0 = x ^ (i + 1)
      simp [pow_succ]
    · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2]
      change x ^ i * 0 + 0 * (if odd then -x else x) = 0
      simp

private theorem second_generator_pow_row_sum (j : ℕ) (r : Fin 2) :
    (second_generator ^ j) r 0 + (second_generator ^ j) r 1 = y ^ j := by
  induction j with
  | zero => fin_cases r <;> simp
  | succ j ih =>
    simp only [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    change ((second_generator ^ j) r 0 * 0 + (second_generator ^ j) r 1 * y) +
        ((second_generator ^ j) r 0 * y + (second_generator ^ j) r 1 * 0) = y ^ j * y
    simp only [mul_zero, add_zero, zero_add]
    rw [add_comm, ← add_mul, ih]

/-- Math Workspace anchor: h-ec4e45fc4a9688d2
The concrete model has independent ordered monomial coefficients,
so matrix identities here preserve every coefficient of the signed tensor. -/
theorem tensor_coefficient_monomial (odd : Bool) (i j r s : ℕ) :
    tensor_coefficient i j (first_generator odd ^ r * second_generator ^ s) =
      if i = r ∧ j = s then 1 else 0 := by
  rcases first_generator_pow_row odd r with ⟨h0, h1⟩
  have hx : x ^ r = Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ r) :=
    (map_pow Polynomial.C _ _).symm
  simp only [tensor_coefficient, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Matrix.mul_apply, Fin.sum_univ_two, h0, h1, zero_mul, add_zero]
  rw [← mul_add, second_generator_pow_row_sum, hx, Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j = s
  · simp [hj, Polynomial.coeff_X_pow]
  · simp [hj]

/-- Math Workspace anchor: h-0b6a90ebe551636d
The central coefficient in the fourth coproduct power in even degree. -/
theorem even_degree_fourth_middle_coefficient :
    tensor_coefficient 2 2 ((first_generator false + second_generator) ^ 4) = 6 := by
  rw [generators_commute_even.add_pow 4, map_sum]
  simp_rw [← nsmul_eq_mul', map_nsmul, tensor_coefficient_monomial]
  norm_num [Finset.sum_range_succ, Nat.choose]

/-- Math Workspace anchor: h-0b6a90ebe551636d
A mixed odd/even coefficient in the fifth coproduct power in odd degree. -/
theorem odd_degree_fifth_mixed_coefficient :
    tensor_coefficient 3 2 ((first_generator true + second_generator) ^ 5) = 2 := by
  rw [show 5 = 2 * 2 + 1 by omega, add_pow_anticommute_odd _ _ generators_anticommute_odd,
    map_sum]
  simp_rw [← nsmul_eq_mul', map_nsmul, map_add, tensor_coefficient_monomial]
  norm_num [Finset.sum_range_succ, Nat.choose]

/-- Math Workspace anchor: h-0b6a90ebe551636d
Two odd tensor exponents cannot contribute to an even coproduct power
of an odd-degree generator. -/
theorem odd_degree_even_power_zero_on_odd (i j k : ℕ) :
    tensor_coefficient (2 * i + 1) (2 * j + 1)
      ((first_generator true + second_generator) ^ (2 * k)) = 0 := by
  rw [add_pow_anticommute_even _ _ generators_anticommute_odd, map_sum]
  apply Finset.sum_eq_zero
  intro r _
  have h : 2 * i + 1 ≠ 2 * r := by omega
  simp_rw [← nsmul_eq_mul', map_nsmul, tensor_coefficient_monomial]
  simp [h]

end

end MathLibrary.Topology.SphericalLoop
