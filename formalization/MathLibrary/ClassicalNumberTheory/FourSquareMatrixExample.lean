import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MathLibrary.ClassicalNumberTheory
open scoped Matrix BigOperators

/-- The literal matrix M(a) in the source answer for a=(2,1,0,0).
Math Workspace anchor: h-2dbdeb4bcf908017 -/
def fourSquareMatrix35 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2,-1,0,0;1,2,0,0;0,0,2,-1;0,0,1,2]

/-- Derive the four coordinates by actual integer matrix multiplication
and the square identity, not by independent search.
Math Workspace anchor: h-2dbdeb4bcf908017 -/
theorem four_square_matrix_example35 :
    let a : Fin 4 → ℤ := ![2,1,0,0]
    let b : Fin 4 → ℤ := ![-2,1,1,1]
    let z := fourSquareMatrix35.mulVec b
    (∑ i, (a i)^2)=5 ∧
    (∑ i, (b i)^2)=7 ∧
    z=(![-5,0,1,3] : Fin 4→ℤ) ∧
    (∑ i, (z i)^2)=(∑ i,(a i)^2)*(∑ i,(b i)^2) ∧
    (∑ i, (z i)^2)=35 := by
  dsimp only
  have hz : fourSquareMatrix35.mulVec (![(-2:ℤ),1,1,1])=(![-5,0,1,3] : Fin 4→ℤ) := by
    funext i
    fin_cases i <;> norm_num [fourSquareMatrix35,Matrix.mulVec,dotProduct,Fin.sum_univ_four, Matrix.cons_val] <;> decide
  refine ⟨?_,?_,hz,?_,?_⟩
  · norm_num [Fin.sum_univ_four, Matrix.cons_val]; decide
  · norm_num [Fin.sum_univ_four, Matrix.cons_val]; decide
  · rw [hz]
    norm_num [Fin.sum_univ_four, Matrix.cons_val]; decide
  · rw [hz]
    norm_num [Fin.sum_univ_four, Matrix.cons_val]; decide

end MathLibrary.ClassicalNumberTheory
