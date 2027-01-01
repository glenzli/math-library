import MathLibrary.ClassicalNumberTheory.FermatCubicSeven
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace MathLibrary.ClassicalNumberTheory

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The actual fourth-power image of every nonzero element of the field
of five elements is one, and the zero element has image zero.
Math Workspace anchor: h-1ebdba44b2282d3a -/
theorem fermatQuartic5_fourth_values :
    (0:ZMod 5)^4=0 ∧ ∀ x : ZMod 5, x≠0 → x^4=1 := by decide

/-- The original target two is exactly the case in which both actual
coordinates are nonzero; no other coordinate pairs qualify.
Math Workspace anchor: h-1ebdba44b2282d3a -/
theorem fermatQuartic5_affine_condition :
    ∀ x y : ZMod 5, x^4+y^4=2 ↔ x≠0 ∧ y≠0 := by decide

/-- The genuine original affine finite set is exactly the Cartesian
product of the two actual four-element nonzero sets.
Math Workspace anchor: h-1ebdba44b2282d3a -/
theorem fermatQuartic5_affine_product :
    fermatCurveAffine 5 4 2 =
      ((Finset.univ : Finset (ZMod 5)).erase 0) ×ˢ
      ((Finset.univ : Finset (ZMod 5)).erase 0) := by
  ext1 v
  simp only [fermatCurveAffine,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_product,Finset.mem_erase,and_true]
  exact fermatQuartic5_affine_condition v.1 v.2

/-- Actual affine count 4²=16, by the real Cartesian product of the
nonzero field elements.
Math Workspace anchor: h-1ebdba44b2282d3a -/
theorem fermatQuartic5_affine_count :
    (fermatCurveAffine 5 4 2).card=16 := by
  rw [fermatQuartic5_affine_product,Finset.card_product]
  decide

/-- The true infinity equation x⁴=−1 has no root in the original field.
Math Workspace anchor: h-1ebdba44b2282d3a -/
theorem fermatQuartic5_infinity_empty :
    fermatCurveRoots 5 4 (-1)=∅ := by decide

/-- Its actual infinity cardinal is zero.
Math Workspace anchor: h-1ebdba44b2282d3a -/
theorem fermatQuartic5_infinity_count :
    (fermatCurveRoots 5 4 (-1)).card=0 := by
  rw [fermatQuartic5_infinity_empty,Finset.card_empty]

/-- The original actual projective quotient, using the proved exact
homogeneous scalar charts, has 16+0=16 points.
Math Workspace anchor: h-1ebdba44b2282d3a -/
theorem fermatQuartic5_projective_count :
    fermatCurveProjectiveCard 5 4 (by decide) 2=16 := by
  rw [fermatCurve_projective_chart_count,fermatQuartic5_affine_count,
    fermatQuartic5_infinity_count,add_zero]

/-- The actual deviation from p+1=6 is ten, and the exact degree-four
square-root bound has square 180, greater than the deviation square 100.
The true positive bound is strictly greater than the actual deviation.
Math Workspace anchor: h-1ebdba44b2282d3a -/
theorem fermatQuartic5_deviation :
    |(fermatCurveProjectiveCard 5 4 (by decide) 2:ℝ)-6|=10 ∧
    ((4-1)*(4-2)*Real.sqrt 5)^2=180 ∧
    (10:ℝ)^2=100 ∧
    |(fermatCurveProjectiveCard 5 4 (by decide) 2:ℝ)-6|<(4-1)*(4-2)*Real.sqrt 5 := by
  rw [fermatQuartic5_projective_count]
  have h2 : (2:ℝ)≤Real.sqrt 5 := by
    calc
      (2:ℝ)=Real.sqrt (2^2) := (Real.sqrt_sq (by norm_num : (0:ℝ)≤2)).symm
      _ ≤ Real.sqrt 5 := Real.sqrt_le_sqrt (by norm_num)
  refine ⟨by norm_num,?_,by norm_num,?_⟩
  · have h : ((4-1)*(4-2):ℝ)=6 := by norm_num
    rw [h,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
    norm_num
  · norm_num
    linarith

#check fermatQuartic5_fourth_values
#print axioms fermatQuartic5_fourth_values
#check fermatQuartic5_affine_condition
#print axioms fermatQuartic5_affine_condition
#check fermatQuartic5_affine_product
#print axioms fermatQuartic5_affine_product
#check fermatQuartic5_affine_count
#print axioms fermatQuartic5_affine_count
#check fermatQuartic5_infinity_empty
#print axioms fermatQuartic5_infinity_empty
#check fermatQuartic5_infinity_count
#print axioms fermatQuartic5_infinity_count
#check fermatQuartic5_projective_count
#print axioms fermatQuartic5_projective_count
#check fermatQuartic5_deviation
#print axioms fermatQuartic5_deviation

end MathLibrary.ClassicalNumberTheory
