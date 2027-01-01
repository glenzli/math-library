import MathLibrary.ClassicalNumberTheory.ContinuedFractionError
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Positivity

namespace MathLibrary.ClassicalNumberTheory
open Polynomial

/-- Larger root of the actual quadratic corresponding to the pure
continued fraction [overline{3}].
Math Workspace anchor: h-6b7561e460aebfe4 -/
noncomputable def reducedThreeRoot : ℝ := (3+Real.sqrt 13)/2

/-- The other real algebraic root.
Math Workspace anchor: h-6b7561e460aebfe4 -/
noncomputable def reducedThreeOtherRoot : ℝ := (3-Real.sqrt 13)/2

/-- The actual polynomial X²-3X-1, over the integers or rationals.
Math Workspace anchor: h-6b7561e460aebfe4 -/
noncomputable def reducedThreePolynomial (R : Type*) [Ring R] : R[X] :=
  C 1*X^2+C (-3)*X+C (-1)

/-- The discriminant's square root lies strictly between 3 and 5.
Both concrete algebraic roots lie in their required intervals.
Math Workspace anchor: h-6b7561e460aebfe4 -/
theorem reduced_three_root_intervals :
    3<Real.sqrt (13:ℝ) ∧ Real.sqrt (13:ℝ)<5 ∧
    3<reducedThreeRoot ∧ reducedThreeRoot<4 ∧
    -1<reducedThreeOtherRoot ∧ reducedThreeOtherRoot<0 := by
  have hl : (3:ℝ)<Real.sqrt 13 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hu : Real.sqrt (13:ℝ)<5 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  refine ⟨hl,hu,?_,?_,?_,?_⟩
  · unfold reducedThreeRoot; linarith
  · unfold reducedThreeRoot; linarith
  · unfold reducedThreeOtherRoot; linarith
  · unfold reducedThreeOtherRoot; linarith

/-- Algebraic sum and product of the two actual real roots.
Math Workspace anchor: h-6b7561e460aebfe4 -/
theorem reduced_three_sum_product :
    reducedThreeRoot+reducedThreeOtherRoot=3 ∧
    reducedThreeRoot*reducedThreeOtherRoot= -1 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤13)
  unfold reducedThreeRoot reducedThreeOtherRoot
  constructor
  · ring
  · nlinarith only [hs]

/-- Exactly the two given values are the real roots of the polynomial.
Math Workspace anchor: h-6b7561e460aebfe4 -/
theorem reduced_three_real_roots (x : ℝ) :
    x^2-3*x-1=0 ↔ x=reducedThreeRoot ∨ x=reducedThreeOtherRoot := by
  obtain ⟨hs,hp⟩ := reduced_three_sum_product
  have he : (x-reducedThreeRoot)*(x-reducedThreeOtherRoot)=x^2-3*x-1 := by
    calc
      _ = x^2-(reducedThreeRoot+reducedThreeOtherRoot)*x+
          reducedThreeRoot*reducedThreeOtherRoot := by ring
      _ = _ := by simp only [hs,hp,sub_eq_add_neg]
  rw [←he,mul_eq_zero,sub_eq_zero,sub_eq_zero]

/-- The discriminant 13 is a prime, and both actual roots are irrational.
Math Workspace anchor: h-6b7561e460aebfe4 -/
theorem reduced_three_irrational_roots :
    Irrational reducedThreeRoot ∧ Irrational reducedThreeOtherRoot := by
  have hs : Irrational (Real.sqrt ((13:ℕ):ℝ)) :=
    (by decide : Nat.Prime 13).irrational_sqrt
  have h := (hs.natCast_add 3).div_natCast (by decide : (2:ℕ)≠0)
  have hp : Irrational reducedThreeRoot := by simpa [reducedThreeRoot] using h
  have he : reducedThreeOtherRoot=3-reducedThreeRoot := by linarith [reduced_three_sum_product.1]
  refine ⟨hp,?_⟩
  rw [he]
  simpa using hp.intCast_sub 3

/-- The larger root obeys the actual fixed-point relation z=3+1/z and
has floor three, not just an asserted periodic label.
Math Workspace anchor: h-6b7561e460aebfe4 -/
theorem reduced_three_fixed_point :
    reducedThreeRoot=3+1/reducedThreeRoot ∧ ⌊reducedThreeRoot⌋=(3:ℤ) := by
  have hp : 0<reducedThreeRoot := by linarith [reduced_three_root_intervals.2.2.1]
  have h := (reduced_three_real_roots reducedThreeRoot).2 (Or.inl rfl)
  constructor
  · have he : reducedThreeRoot-3=1/reducedThreeRoot := by
      exact (eq_div_iff hp.ne').2 (by nlinarith only [h])
    linarith
  · apply Int.floor_eq_iff.mpr
    norm_num
    exact ⟨reduced_three_root_intervals.2.2.1.le,
      reduced_three_root_intervals.2.2.2.1⟩

/-- Every actual complete quotient is the same actual larger root.
Math Workspace anchor: h-6b7561e460aebfe4 -/
theorem reduced_three_complete_quotient (n : ℕ) :
    cfCompleteQuotient reducedThreeRoot n=reducedThreeRoot := by
  obtain ⟨he,hf⟩ := reduced_three_fixed_point
  have he' : reducedThreeRoot-3=1/reducedThreeRoot := by linarith
  have hstep : (Int.fract reducedThreeRoot)⁻¹=reducedThreeRoot := by
    rw [Int.fract,hf]
    norm_num only [Int.cast_ofNat]
    rw [he',one_div,inv_inv]
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Int.fract (cfCompleteQuotient reducedThreeRoot n))⁻¹=_
    rw [ih,hstep]

/-- Thus the actual continued fraction digits are all 3, as required.
Math Workspace anchor: h-6b7561e460aebfe4 -/
theorem reduced_three_digits (n : ℕ) :
    ⌊cfCompleteQuotient reducedThreeRoot n⌋=(3:ℤ) := by
  rw [reduced_three_complete_quotient]
  exact reduced_three_fixed_point.2

/-- The actual rational polynomial is monic of exact degree two.
Math Workspace anchor: h-6b7561e460aebfe4 -/
theorem reduced_three_rational_monic_degree :
    (reducedThreePolynomial ℚ).Monic ∧ (reducedThreePolynomial ℚ).natDegree=2 := by
  unfold reducedThreePolynomial
  constructor
  · exact leadingCoeff_quadratic (by norm_num : (1:ℚ)≠0)
  · exact natDegree_quadratic (by norm_num : (1:ℚ)≠0)

/-- Evaluation over the reals of the genuine rational polynomial.
Math Workspace anchor: h-6b7561e460aebfe4 -/
theorem reduced_three_polynomial_aeval (x : ℝ) :
    aeval x (reducedThreePolynomial ℚ)=x^2-3*x-1 := by
  simp [reducedThreePolynomial,sub_eq_add_neg,neg_mul]

/-- The actual degree-two rational polynomial has no rational roots,
hence is irreducible.
Math Workspace anchor: h-6b7561e460aebfe4 -/
theorem reduced_three_polynomial_irreducible : Irreducible (reducedThreePolynomial ℚ) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [reduced_three_rational_monic_degree.2]
    decide
  · intro r hr
    have hq : r^2-3*r-1=0 := by
      simpa [IsRoot,reducedThreePolynomial,sub_eq_add_neg,neg_mul] using hr
    have hreal : (r:ℝ)^2-3*(r:ℝ)-1=0 := by exact_mod_cast hq
    rcases (reduced_three_real_roots (r:ℝ)).1 hreal with he | he
    · exact reduced_three_irrational_roots.1.ne_rat r he.symm
    · exact reduced_three_irrational_roots.2.ne_rat r he.symm

/-- Both actual roots have precisely this minimal polynomial over Q.
Math Workspace anchor: h-6b7561e460aebfe4 -/
theorem reduced_three_minpoly :
    minpoly ℚ reducedThreeRoot=reducedThreePolynomial ℚ ∧
    minpoly ℚ reducedThreeOtherRoot=reducedThreePolynomial ℚ := by
  constructor
  · symm
    apply minpoly.eq_of_irreducible_of_monic reduced_three_polynomial_irreducible _
      reduced_three_rational_monic_degree.1
    rw [reduced_three_polynomial_aeval]
    exact (reduced_three_real_roots reducedThreeRoot).2 (Or.inl rfl)
  · symm
    apply minpoly.eq_of_irreducible_of_monic reduced_three_polynomial_irreducible _
      reduced_three_rational_monic_degree.1
    rw [reduced_three_polynomial_aeval]
    exact (reduced_three_real_roots reducedThreeOtherRoot).2 (Or.inr rfl)

/-- The integer primitive monic polynomial's actual discriminant is 13,
using Mathlib's polynomial discriminant via the exact coefficient formula.
Math Workspace anchor: h-6b7561e460aebfe4 -/
theorem reduced_three_discriminant :
    (reducedThreePolynomial ℤ).Monic ∧
    (reducedThreePolynomial ℤ).discr=13 ∧ ¬IsSquare (13:ℕ) := by
  have hd : (reducedThreePolynomial ℤ).degree=2 :=
    degree_quadratic (by norm_num : (1:ℤ)≠0)
  have hm : (reducedThreePolynomial ℤ).Monic :=
    leadingCoeff_quadratic (by norm_num : (1:ℤ)≠0)
  refine ⟨hm,?_,?_⟩
  · rw [discr_of_degree_eq_two hd]
    norm_num [reducedThreePolynomial,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_one]
  · rintro ⟨k,hk⟩
    by_cases h : k≤3
    · have hh := Nat.mul_le_mul h h
      nlinarith
    · have hk' : 4≤k := by omega
      have hh := Nat.mul_le_mul hk' hk'
      nlinarith

/-- Real quadratic conjugacy and the exact reduced interval criterion.
Math Workspace anchor: h-6b7561e460aebfe4 -/
theorem reduced_three_is_reduced :
    IsConjRoot ℚ reducedThreeRoot reducedThreeOtherRoot ∧
    reducedThreeRoot≠reducedThreeOtherRoot ∧
    1<reducedThreeRoot ∧ -1<reducedThreeOtherRoot ∧ reducedThreeOtherRoot<0 := by
  have hc := reduced_three_minpoly.1.trans reduced_three_minpoly.2.symm
  obtain ⟨_,_,ha,_,hb,hc'⟩ := reduced_three_root_intervals
  exact ⟨hc,by linarith,by linarith,hb,hc'⟩

end MathLibrary.ClassicalNumberTheory

#check MathLibrary.ClassicalNumberTheory.reducedThreeRoot
#print axioms MathLibrary.ClassicalNumberTheory.reducedThreeRoot
#check MathLibrary.ClassicalNumberTheory.reducedThreeOtherRoot
#print axioms MathLibrary.ClassicalNumberTheory.reducedThreeOtherRoot
#check MathLibrary.ClassicalNumberTheory.reducedThreePolynomial
#print axioms MathLibrary.ClassicalNumberTheory.reducedThreePolynomial
#check MathLibrary.ClassicalNumberTheory.reduced_three_root_intervals
#print axioms MathLibrary.ClassicalNumberTheory.reduced_three_root_intervals
#check MathLibrary.ClassicalNumberTheory.reduced_three_sum_product
#print axioms MathLibrary.ClassicalNumberTheory.reduced_three_sum_product
#check MathLibrary.ClassicalNumberTheory.reduced_three_real_roots
#print axioms MathLibrary.ClassicalNumberTheory.reduced_three_real_roots
#check MathLibrary.ClassicalNumberTheory.reduced_three_irrational_roots
#print axioms MathLibrary.ClassicalNumberTheory.reduced_three_irrational_roots
#check MathLibrary.ClassicalNumberTheory.reduced_three_fixed_point
#print axioms MathLibrary.ClassicalNumberTheory.reduced_three_fixed_point
#check MathLibrary.ClassicalNumberTheory.reduced_three_complete_quotient
#print axioms MathLibrary.ClassicalNumberTheory.reduced_three_complete_quotient
#check MathLibrary.ClassicalNumberTheory.reduced_three_digits
#print axioms MathLibrary.ClassicalNumberTheory.reduced_three_digits
#check MathLibrary.ClassicalNumberTheory.reduced_three_rational_monic_degree
#print axioms MathLibrary.ClassicalNumberTheory.reduced_three_rational_monic_degree
#check MathLibrary.ClassicalNumberTheory.reduced_three_polynomial_aeval
#print axioms MathLibrary.ClassicalNumberTheory.reduced_three_polynomial_aeval
#check MathLibrary.ClassicalNumberTheory.reduced_three_polynomial_irreducible
#print axioms MathLibrary.ClassicalNumberTheory.reduced_three_polynomial_irreducible
#check MathLibrary.ClassicalNumberTheory.reduced_three_minpoly
#print axioms MathLibrary.ClassicalNumberTheory.reduced_three_minpoly
#check MathLibrary.ClassicalNumberTheory.reduced_three_discriminant
#print axioms MathLibrary.ClassicalNumberTheory.reduced_three_discriminant
#check MathLibrary.ClassicalNumberTheory.reduced_three_is_reduced
#print axioms MathLibrary.ClassicalNumberTheory.reduced_three_is_reduced
