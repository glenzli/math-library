import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.NormNum

namespace MathLibrary.ClassicalNumberTheory
open scoped QuadraticAlgebra

/-- The actual integer quadratic algebra for the irreducible relation ω² = −1 − ω.
Math Workspace anchor: h-a34d1373b192c25f -/
abbrev EisensteinInteger := QuadraticAlgebra ℤ (-1) (-1)

/-- Actual canonical root of the relation in the source.
Math Workspace anchor: h-a34d1373b192c25f -/
def eisensteinOmega : EisensteinInteger := QuadraticAlgebra.omega

/-- The original numerical example in the actual ring, with the canonical
root and Mathlib's existing multiplicative norm.
Math Workspace anchor: h-a34d1373b192c25f -/
theorem eisenstein_product_example :
    eisensteinOmega^2+eisensteinOmega+1=0 ∧
    (2-eisensteinOmega)*(1+2*eisensteinOmega)=4+5*eisensteinOmega ∧
    QuadraticAlgebra.norm (2-eisensteinOmega)=7 ∧
    QuadraticAlgebra.norm (1+2*eisensteinOmega)=3 ∧
    QuadraticAlgebra.norm (4+5*eisensteinOmega)=21 ∧
    QuadraticAlgebra.norm ((2-eisensteinOmega)*(1+2*eisensteinOmega)) =
      QuadraticAlgebra.norm (2-eisensteinOmega) *
        QuadraticAlgebra.norm (1+2*eisensteinOmega) := by
  refine ⟨?_,?_,?_,?_,?_,map_mul _ _ _⟩
  · ext <;> norm_num [pow_two,eisensteinOmega]
  · ext <;> norm_num [eisensteinOmega]
  · norm_num [QuadraticAlgebra.norm_def,eisensteinOmega]
  · norm_num [QuadraticAlgebra.norm_def,eisensteinOmega]
  · norm_num [QuadraticAlgebra.norm_def,eisensteinOmega]

end MathLibrary.ClassicalNumberTheory
