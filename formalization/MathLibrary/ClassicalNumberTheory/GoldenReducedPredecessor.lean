import MathLibrary.ClassicalNumberTheory.HurwitzSharpApproximation
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Tactic.Positivity

namespace MathLibrary.ClassicalNumberTheory
open Polynomial
open scoped goldenRatio

/-- The source's actual golden quadratic polynomial over Q.
Math Workspace anchor: h-01b54eb9dc87c217 -/
noncomputable def goldenPredecessorPolynomial : ℚ[X] :=
  C 1*X^2+C (-1)*X+C (-1)

private theorem golden_pred_poly_monic_degree :
    goldenPredecessorPolynomial.Monic ∧ goldenPredecessorPolynomial.natDegree=2 := by
  unfold goldenPredecessorPolynomial
  exact ⟨leadingCoeff_quadratic (by norm_num : (1:ℚ)≠0),
    natDegree_quadratic (by norm_num : (1:ℚ)≠0)⟩

private theorem golden_pred_real_roots (x : ℝ) : x^2-x-1=0 ↔ x=φ ∨ x=ψ := by
  have he : (x-φ)*(x-ψ)=x^2-x-1 := by
    calc
      _ = x^2-(φ+ψ)*x+φ*ψ := by ring
      _ = _ := by simp only [Real.goldenRatio_add_goldenConj,Real.goldenRatio_mul_goldenConj,one_mul,sub_eq_add_neg]
  rw [←he,mul_eq_zero,sub_eq_zero,sub_eq_zero]

private theorem golden_pred_poly_irr : Irreducible goldenPredecessorPolynomial := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [golden_pred_poly_monic_degree.2]
    decide
  · intro r hr
    have hq : r^2-r-1=0 := by
      simpa [IsRoot,goldenPredecessorPolynomial,sub_eq_add_neg] using hr
    have hreal : (r:ℝ)^2-(r:ℝ)-1=0 := by exact_mod_cast hq
    have hpsi : Irrational ψ := by
      rw [←Real.one_sub_goldenConj]
      simpa using Real.goldenRatio_irrational.intCast_sub 1
    rcases (golden_pred_real_roots (r:ℝ)).1 hreal with h | h
    · exact Real.goldenRatio_irrational.ne_rat r h.symm
    · exact hpsi.ne_rat r h.symm

private theorem golden_pred_aeval (x : ℝ) :
    aeval x goldenPredecessorPolynomial=x^2-x-1 := by
  simp [goldenPredecessorPolynomial,sub_eq_add_neg]

/-- The actual golden root and its actual other root have exactly the
same genuine minimal polynomial, hence really are conjugate over Q.
Math Workspace anchor: h-01b54eb9dc87c217 -/
theorem golden_pred_conjugacy :
    minpoly ℚ φ=goldenPredecessorPolynomial ∧
    minpoly ℚ ψ=goldenPredecessorPolynomial ∧ IsConjRoot ℚ φ ψ := by
  have hp : minpoly ℚ φ=goldenPredecessorPolynomial := by
    symm
    apply minpoly.eq_of_irreducible_of_monic golden_pred_poly_irr _
      golden_pred_poly_monic_degree.1
    rw [golden_pred_aeval]
    exact (golden_pred_real_roots φ).2 (Or.inl rfl)
  have hq : minpoly ℚ ψ=goldenPredecessorPolynomial := by
    symm
    apply minpoly.eq_of_irreducible_of_monic golden_pred_poly_irr _
      golden_pred_poly_monic_degree.1
    rw [golden_pred_aeval]
    exact (golden_pred_real_roots ψ).2 (Or.inr rfl)
  exact ⟨hp,hq,hp.trans hq.symm⟩

/-- The conjugate determines the integer parameter of the unique
reduced predecessor by the exact floor formula.
Math Workspace anchor: h-01b54eb9dc87c217 -/
theorem golden_pred_floor_formula :
    ψ= -1/φ ∧ -1/ψ=φ ∧ ⌊-1/ψ⌋=(1:ℤ) := by
  have hb : (-1:ℝ)/ψ=φ := by
    rw [neg_div,one_div,Real.inv_goldenConj,neg_neg]
  have ha : ψ= -1/φ := by
    rw [neg_div,one_div,Real.inv_goldenRatio,neg_neg]
  refine ⟨ha,hb,?_⟩
  rw [hb]
  exact goldenRatio_partial_quotient 0

/-- The actual necessary and sufficient condition for the predecessor's
conjugate coordinate to lie in (-1,0) is that the integer is 1.
Math Workspace anchor: h-01b54eb9dc87c217 -/
theorem golden_pred_integer_unique (a : ℤ) :
    (-1<(a:ℝ)+1/ψ ∧ (a:ℝ)+1/ψ<0) ↔ a=1 := by
  rw [one_div,Real.inv_goldenConj]
  constructor
  · intro ⟨hl,hu⟩
    have ha0 : (0:ℝ)<a := by linarith [Real.one_lt_goldenRatio]
    have ha2 : (a:ℝ)<2 := by linarith [Real.goldenRatio_lt_two]
    have ha0' : 0<a := by exact_mod_cast ha0
    have ha2' : a<2 := by exact_mod_cast ha2
    omega
  · rintro rfl
    norm_num only [Int.cast_one]
    exact ⟨by linarith [Real.goldenRatio_lt_two],by linarith [Real.one_lt_goldenRatio]⟩

/-- The chosen integer 1 gives the actual original pair again.
The real next quotient is the true continued fraction complete quotient.
Math Workspace anchor: h-01b54eb9dc87c217 -/
theorem golden_pred_fixed_pair :
    1+1/φ=φ ∧ 1+1/ψ=ψ ∧
    ⌊φ⌋=(1:ℤ) ∧ 1/(φ-1)=φ ∧ cfCompleteQuotient φ 1=φ ∧
    (ψ-(⌊φ⌋:ℝ))⁻¹=ψ := by
  have hp : 1+1/φ=φ := by
    rw [one_div,Real.inv_goldenRatio]
    simpa only [sub_eq_add_neg] using Real.one_sub_goldenRatio
  have hq : 1+1/ψ=ψ := by
    rw [one_div,Real.inv_goldenConj]
    simpa only [sub_eq_add_neg] using Real.one_sub_goldenConj
  have hf : ⌊φ⌋=(1:ℤ) := goldenRatio_partial_quotient 0
  have hi : φ-1=1/φ := by linarith
  have hj : ψ-1=1/ψ := by linarith
  refine ⟨hp,hq,hf,?_,goldenRatio_complete_quotient 1,?_⟩
  · rw [hi,one_div,one_div,inv_inv]
  · rw [hf,Int.cast_one,hj,one_div,inv_inv]

/-- Actual reduced predecessor of the actual given ordered pair:
both coordinates are transformed by the same integer part.
Math Workspace anchor: h-01b54eb9dc87c217 -/
noncomputable def goldenReducedPredecessor (p : ℝ×ℝ) : Prop :=
  IsConjRoot ℚ p.1 p.2 ∧ p.1≠p.2 ∧ 1<p.1 ∧ -1<p.2 ∧ p.2<0 ∧
  cfCompleteQuotient p.1 1=φ ∧ (p.2-(⌊p.1⌋:ℝ))⁻¹=ψ

/-- The genuine reduced pair itself is a predecessor of itself.
Math Workspace anchor: h-01b54eb9dc87c217 -/
theorem golden_pred_exists : goldenReducedPredecessor (φ,ψ) := by
  unfold goldenReducedPredecessor
  exact ⟨golden_pred_conjugacy.2.2,by linarith [Real.one_lt_goldenRatio,Real.goldenConj_neg],
    Real.one_lt_goldenRatio,Real.neg_one_lt_goldenConj,Real.goldenConj_neg,
    golden_pred_fixed_pair.2.2.2.2.1,golden_pred_fixed_pair.2.2.2.2.2⟩

/-- Uniqueness from the actual pair recurrence: the integer part must be
one, and then both real coordinates equal the original golden pair.
Math Workspace anchor: h-01b54eb9dc87c217 -/
theorem golden_pred_unique (p : ℝ×ℝ) (h : goldenReducedPredecessor p) :
    p=(φ,ψ) := by
  obtain ⟨_,_,_,hl,hu,hnext,hconj⟩ := h
  have hnext' : (p.1-(⌊p.1⌋:ℝ))⁻¹=φ := by
    simpa only [cfCompleteQuotient,Int.fract] using hnext
  have h1 := congrArg Inv.inv hnext'
  have h2 := congrArg Inv.inv hconj
  change (p.1-(⌊p.1⌋:ℝ))⁻¹⁻¹=φ⁻¹ at h1
  change (p.2-(⌊p.1⌋:ℝ))⁻¹⁻¹=ψ⁻¹ at h2
  rw [inv_inv,←one_div] at h1 h2
  have he1 : p.1=(⌊p.1⌋:ℝ)+1/φ := by linarith
  have he2 : p.2=(⌊p.1⌋:ℝ)+1/ψ := by linarith
  rw [he2] at hl hu
  have hf := (golden_pred_integer_unique ⌊p.1⌋).1 ⟨hl,hu⟩
  rw [hf,Int.cast_one,golden_pred_fixed_pair.1] at he1
  rw [hf,Int.cast_one,golden_pred_fixed_pair.2.1] at he2
  exact Prod.ext he1 he2

/-- Exercise 31.4: existence and uniqueness of the actual reduced
predecessor, whose period is one with digit one.
Math Workspace anchor: h-01b54eb9dc87c217 -/
theorem golden_pred_exists_unique :
    (∃! p : ℝ×ℝ, goldenReducedPredecessor p) ∧
    (∀ n : ℕ, cfCompleteQuotient φ n=φ ∧ ⌊cfCompleteQuotient φ n⌋=(1:ℤ)) := by
  exact ⟨⟨(φ,ψ),golden_pred_exists,golden_pred_unique⟩,
    fun n => ⟨goldenRatio_complete_quotient n,goldenRatio_partial_quotient n⟩⟩

end MathLibrary.ClassicalNumberTheory

#check MathLibrary.ClassicalNumberTheory.goldenPredecessorPolynomial
#print axioms MathLibrary.ClassicalNumberTheory.goldenPredecessorPolynomial
#check MathLibrary.ClassicalNumberTheory.golden_pred_conjugacy
#print axioms MathLibrary.ClassicalNumberTheory.golden_pred_conjugacy
#check MathLibrary.ClassicalNumberTheory.golden_pred_floor_formula
#print axioms MathLibrary.ClassicalNumberTheory.golden_pred_floor_formula
#check MathLibrary.ClassicalNumberTheory.golden_pred_integer_unique
#print axioms MathLibrary.ClassicalNumberTheory.golden_pred_integer_unique
#check MathLibrary.ClassicalNumberTheory.golden_pred_fixed_pair
#print axioms MathLibrary.ClassicalNumberTheory.golden_pred_fixed_pair
#check MathLibrary.ClassicalNumberTheory.goldenReducedPredecessor
#print axioms MathLibrary.ClassicalNumberTheory.goldenReducedPredecessor
#check MathLibrary.ClassicalNumberTheory.golden_pred_exists
#print axioms MathLibrary.ClassicalNumberTheory.golden_pred_exists
#check MathLibrary.ClassicalNumberTheory.golden_pred_unique
#print axioms MathLibrary.ClassicalNumberTheory.golden_pred_unique
#check MathLibrary.ClassicalNumberTheory.golden_pred_exists_unique
#print axioms MathLibrary.ClassicalNumberTheory.golden_pred_exists_unique
