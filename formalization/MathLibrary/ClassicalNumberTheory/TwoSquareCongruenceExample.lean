import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.NormNum

namespace MathLibrary.ClassicalNumberTheory

/-- The source-answer pairs (2,3) for seven and (1,3) for eleven,
with their actual integer arithmetic identities and congruences.
Math Workspace anchor: h-b7ea90dc3a4c61d3 -/
theorem two_square_congruence_example :
    (2:ℤ)^2+3^2=2*7-1 ∧ ((2:ℤ)^2+3^2 ≡ -1 [ZMOD 7]) ∧
    (1:ℤ)^2+3^2=11-1 ∧ ((1:ℤ)^2+3^2 ≡ -1 [ZMOD 11]) := by
  constructor
  · norm_num
  constructor
  · decide
  constructor
  · norm_num
  · decide

end MathLibrary.ClassicalNumberTheory
