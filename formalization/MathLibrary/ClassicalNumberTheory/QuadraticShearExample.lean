import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.ClassicalNumberTheory
open scoped Matrix BigOperators

/-- The source's literal orientation-preserving integer shear.
Math Workspace anchor: h-743393af7710b55e -/
def quadraticShearExample : Matrix (Fin 2) (Fin 2) ℤ := !![1,-1;0,1]

/-- The actual unimodular shear, explicit integer inverse and coordinate action.
Math Workspace anchor: h-743393af7710b55e -/
theorem quadratic_shear_example_matrix :
    quadraticShearExample.det=1 ∧
    quadraticShearExample * (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) ℤ)=1 ∧
    (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) ℤ)*quadraticShearExample=1 ∧
    (∀ u v : ℤ, quadraticShearExample.mulVec ![u,v]=![u-v,v]) := by
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [quadraticShearExample,Matrix.det_fin_two_of]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [quadraticShearExample,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [quadraticShearExample,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.one_apply]
  · intro u v
    funext i
    fin_cases i <;> simp [quadraticShearExample,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    all_goals ring

/-- Full source calculation, including unchanged discriminant and exact
reduced boundary convention.
Math Workspace anchor: h-743393af7710b55e -/
theorem quadratic_shear_example_reduction :
    (∀ u v : ℝ, 2*(u-v)^2+6*(u-v)*v+7*v^2=2*u^2+2*u*v+3*v^2) ∧
    (6:ℤ)^2-4*2*7= -20 ∧
    (2:ℤ)^2-4*2*3= -20 ∧
    (0:ℤ)<2 ∧ |(2:ℤ)|≤2 ∧ (2:ℤ)≤3 ∧
    ((|(2:ℤ)|=2 ∨ (2:ℤ)=3) → (0:ℤ)≤2) := by
  refine ⟨?_,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  · intro u v
    ring
  · intro _
    norm_num

/-- Integer represented values coincide in both directions via the explicit
integer shear and its inverse, not a mere equality of discriminants.
Math Workspace anchor: h-743393af7710b55e -/
theorem quadratic_shear_example_represented_values (n : ℤ) :
    (∃ x y : ℤ, n=2*x^2+6*x*y+7*y^2) ↔
      (∃ u v : ℤ, n=2*u^2+2*u*v+3*v^2) := by
  constructor
  · rintro ⟨x,y,rfl⟩
    exact ⟨x+y,y,by ring⟩
  · rintro ⟨u,v,rfl⟩
    exact ⟨u-v,v,by ring⟩

end MathLibrary.ClassicalNumberTheory
