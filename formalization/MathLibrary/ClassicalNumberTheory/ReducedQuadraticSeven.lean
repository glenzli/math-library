import MathLibrary.ClassicalNumberTheory.SqrtCFSixSeven
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

namespace MathLibrary.ClassicalNumberTheory
open Polynomial GenContFract

private theorem seven_irr : Irrational (Real.sqrt 7) :=
  (by decide : Nat.Prime 7).irrational_sqrt

private theorem seven_ns : ¬IsSquare (7:ℕ) :=
  irrational_sqrt_natCast_iff.mp seven_irr

/-- The exact radicals of the actual complete quotients 0 through 5,
obtained from the verified actual integer-state sequence, not decimals.
Math Workspace anchor: h-31c8bf941578fad2 -/
theorem sqrt_seven_actual_quotients :
    cfCompleteQuotient (Real.sqrt 7) 0=Real.sqrt 7 ∧
    cfCompleteQuotient (Real.sqrt 7) 1=(Real.sqrt 7+2)/3 ∧
    cfCompleteQuotient (Real.sqrt 7) 2=(Real.sqrt 7+1)/2 ∧
    cfCompleteQuotient (Real.sqrt 7) 3=(Real.sqrt 7+1)/3 ∧
    cfCompleteQuotient (Real.sqrt 7) 4=Real.sqrt 7+2 ∧
    cfCompleteQuotient (Real.sqrt 7) 5=(Real.sqrt 7+2)/3 := by
  obtain ⟨_,s1,s2,s3,s4,s5,_,_,_,_⟩ := sqrt_seven_states
  have h1 := (sqrtCFState_exact 7 seven_ns 1).2.2
  have h2 := (sqrtCFState_exact 7 seven_ns 2).2.2
  have h3 := (sqrtCFState_exact 7 seven_ns 3).2.2
  have h4 := (sqrtCFState_exact 7 seven_ns 4).2.2
  have h5 := (sqrtCFState_exact 7 seven_ns 5).2.2
  rw [s1] at h1
  rw [s2] at h2
  rw [s3] at h3
  rw [s4] at h4
  rw [s5] at h5
  norm_num at h1 h2 h3 h4 h5
  exact ⟨rfl,h1,h2,h3,h4,h5⟩

/-- The first two conjugate coordinates of the genuine integer states.
Math Workspace anchor: h-31c8bf941578fad2 -/
theorem sqrt_seven_actual_conjugates :
    sqrtCFConjugate 7 0= -Real.sqrt 7 ∧
    sqrtCFConjugate 7 1=(2-Real.sqrt 7)/3 := by
  have h1 := sqrt_seven_states.2.1
  constructor
  · simp [sqrtCFConjugate,sqrtCFState]
  · simp [sqrtCFConjugate,h1]

private theorem seven_no_rat_square (r : ℚ) : r^2≠7 := by
  intro hr
  have hrr : (r:ℝ)^2=7 := by exact_mod_cast hr
  have he : (r:ℝ)^2=(Real.sqrt 7)^2 :=
    hrr.trans (Real.sq_sqrt (by norm_num : (0:ℝ)≤7)).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact seven_irr.ne_rat r h.symm
  · exact seven_irr.neg.ne_rat r h.symm

private noncomputable def sevenAffinePolynomial (p q : ℚ) : ℚ[X] :=
  C 1*X^2+C (-2*p/q)*X+C ((p^2-7)/q^2)

private theorem sevenAffinePolynomial_monic_degree (p q : ℚ) :
    (sevenAffinePolynomial p q).Monic ∧ (sevenAffinePolynomial p q).natDegree=2 := by
  unfold sevenAffinePolynomial
  exact ⟨leadingCoeff_quadratic (by norm_num : (1:ℚ)≠0),
    natDegree_quadratic (by norm_num : (1:ℚ)≠0)⟩

private theorem sevenAffinePolynomial_irreducible (p q : ℚ) (hq : q≠0) :
    Irreducible (sevenAffinePolynomial p q) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [(sevenAffinePolynomial_monic_degree p q).2]
    decide
  · intro r hr
    have he : r^2+(-2*p/q)*r+(p^2-7)/q^2=0 := by
      simpa [IsRoot,sevenAffinePolynomial] using hr
    apply seven_no_rat_square (q*r-p)
    field_simp [hq] at he
    nlinarith only [he]

private theorem sevenAffinePolynomial_eval (p q : ℚ) (x : ℝ) :
    aeval x (sevenAffinePolynomial p q)=
      x^2+(((-2*p/q:ℚ):ℝ))*x+((((p^2-7)/q^2:ℚ):ℝ)) := by
  simp [sevenAffinePolynomial]

private theorem seven_affine_root (p q : ℚ) (hq : q≠0) :
    aeval (((p:ℝ)+Real.sqrt 7)/(q:ℝ)) (sevenAffinePolynomial p q)=0 ∧
    aeval (((p:ℝ)-Real.sqrt 7)/(q:ℝ)) (sevenAffinePolynomial p q)=0 := by
  have hqr : (q:ℝ)≠0 := by exact_mod_cast hq
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤7)
  constructor
  · rw [sevenAffinePolynomial_eval]
    push_cast
    field_simp [hqr]
    nlinarith only [hs]
  · rw [sevenAffinePolynomial_eval]
    push_cast
    field_simp [hqr]
    nlinarith only [hs]

private theorem seven_affine_conj (p q : ℚ) (hq : q≠0) :
    IsConjRoot ℚ (((p:ℝ)+Real.sqrt 7)/(q:ℝ)) (((p:ℝ)-Real.sqrt 7)/(q:ℝ)) := by
  obtain ⟨h1,h2⟩ := seven_affine_root p q hq
  have hm := (sevenAffinePolynomial_monic_degree p q).1
  have hi := sevenAffinePolynomial_irreducible p q hq
  exact (minpoly.eq_of_irreducible_of_monic hi h1 hm).symm.trans
    (minpoly.eq_of_irreducible_of_monic hi h2 hm)

/-- In particular these are genuine Mathlib conjugate roots over Q,
not merely a syntactically substituted radical.
Math Workspace anchor: h-31c8bf941578fad2 -/
theorem sqrt_seven_first_conjugacy :
    IsConjRoot ℚ (cfCompleteQuotient (Real.sqrt 7) 0) (sqrtCFConjugate 7 0) ∧
    IsConjRoot ℚ (cfCompleteQuotient (Real.sqrt 7) 1) (sqrtCFConjugate 7 1) := by
  obtain ⟨h0,h1,_,_,_,_⟩ := sqrt_seven_actual_quotients
  obtain ⟨hc0,hc1⟩ := sqrt_seven_actual_conjugates
  constructor
  · rw [h0,hc0]
    simpa using seven_affine_conj 0 1 (by norm_num)
  · rw [h1,hc1]
    have h := seven_affine_conj 2 3 (by norm_num)
    norm_num at h
    simpa only [add_comm (2:ℝ) (Real.sqrt 7)] using h

/-- The initial quotient is not reduced because its actual conjugate is
below -1; the next one is reduced, and the actual identified roots are
distinct. Therefore the first reduced quotient really is at index one.
Math Workspace anchor: h-31c8bf941578fad2 -/
theorem sqrt_seven_first_reduced :
    sqrtCFConjugate 7 0< -1 ∧
    ¬(1<cfCompleteQuotient (Real.sqrt 7) 0 ∧
      -1<sqrtCFConjugate 7 0 ∧ sqrtCFConjugate 7 0<0) ∧
    1<cfCompleteQuotient (Real.sqrt 7) 1 ∧
    -1<sqrtCFConjugate 7 1 ∧ sqrtCFConjugate 7 1<0 ∧
    cfCompleteQuotient (Real.sqrt 7) 1≠sqrtCFConjugate 7 1 := by
  have hs : (2:ℝ)<Real.sqrt 7 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hn : sqrtCFConjugate 7 0< -1 := by
    rw [sqrt_seven_actual_conjugates.1]
    linarith
  have hred := sqrtCFState_reduced 7 seven_ns (by decide) 0
  refine ⟨hn,fun h => (not_lt_of_ge hn.le) h.2.1,hred.1,hred.2.1,hred.2.2,?_⟩
  exact ne_of_gt (hred.2.2.trans (zero_lt_one.trans hred.1))

/-- All four actual cyclic complete quotients are pairwise distinct:
the verified integer-state repeat equivalence is applied to actual
indices, not a numerical approximation.
Math Workspace anchor: h-31c8bf941578fad2 -/
theorem sqrt_seven_four_distinct :
    Function.Injective (fun i : Fin 4 => cfCompleteQuotient (Real.sqrt 7) (i.val+1)) := by
  obtain ⟨_,s1,s2,s3,s4,_,_,_,_,_⟩ := sqrt_seven_states
  intro i j h
  have he := (sqrtCFState_repeat_iff 7 seven_ns (i.val+1) (j.val+1)).mp h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [s1,s2,s3,s4] at he

/-- The actual exact first return and least positive digit period follow
from the independently verified square-root-seven computation.
Math Workspace anchor: h-31c8bf941578fad2 -/
theorem sqrt_seven_reduced_cycle :
    ⌊cfCompleteQuotient (Real.sqrt 7) 0⌋=(2:ℤ) ∧
    cfCompleteQuotient (Real.sqrt 7) 1=cfCompleteQuotient (Real.sqrt 7) 5 ∧
    (∀ n : ℕ, ⌊cfCompleteQuotient (Real.sqrt 7) (n+1)⌋=
      if n%4=3 then (4:ℤ) else 1) ∧
    (∀ k : ℕ, 0<k → (∀ n : ℕ, ⌊cfCompleteQuotient (Real.sqrt 7) (n+1)⌋=
      ⌊cfCompleteQuotient (Real.sqrt 7) (n+k+1)⌋) → 4≤k) := by
  obtain ⟨_,hreturn,_,hdigits,_,hperiod⟩ := sqrt_seven_period
  exact ⟨sqrt_seven_states.1,hreturn,hdigits,hperiod⟩

end MathLibrary.ClassicalNumberTheory

#check MathLibrary.ClassicalNumberTheory.sqrt_seven_actual_quotients
#print axioms MathLibrary.ClassicalNumberTheory.sqrt_seven_actual_quotients
#check MathLibrary.ClassicalNumberTheory.sqrt_seven_actual_conjugates
#print axioms MathLibrary.ClassicalNumberTheory.sqrt_seven_actual_conjugates
#check MathLibrary.ClassicalNumberTheory.sqrt_seven_first_conjugacy
#print axioms MathLibrary.ClassicalNumberTheory.sqrt_seven_first_conjugacy
#check MathLibrary.ClassicalNumberTheory.sqrt_seven_first_reduced
#print axioms MathLibrary.ClassicalNumberTheory.sqrt_seven_first_reduced
#check MathLibrary.ClassicalNumberTheory.sqrt_seven_four_distinct
#print axioms MathLibrary.ClassicalNumberTheory.sqrt_seven_four_distinct
#check MathLibrary.ClassicalNumberTheory.sqrt_seven_reduced_cycle
#print axioms MathLibrary.ClassicalNumberTheory.sqrt_seven_reduced_cycle
