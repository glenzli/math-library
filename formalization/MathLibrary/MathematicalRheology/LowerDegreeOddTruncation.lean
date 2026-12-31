import Mathlib.Data.Real.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

/-! # A degree-two square in the degree-three truncation -/

namespace MathLibrary.MathematicalRheology

open Polynomial

/-- The two linear coefficients in Exercise 40.5 give the actual weighted
certificate of degree bound three for a polynomial of degree two.

Math Workspace anchor: h-61a5559caffa87ff
-/
theorem lower_degree_odd_truncation_certificate :
    let q : ℝ[X] := X - C (1 / 2)
    let p := q ^ 2
    let a₁ := q
    let b₁ := q
    let a₂ : ℝ[X] := 0
    let b₂ : ℝ[X] := 0
    p.natDegree = 2 ∧ p.natDegree < 3 ∧
    a₁.natDegree = 1 ∧ a₂.natDegree ≤ 1 ∧ b₁.natDegree = 1 ∧ b₂.natDegree ≤ 1 ∧
    p = (1 - X) * (a₁ ^ 2 + a₂ ^ 2) + X * (b₁ ^ 2 + b₂ ^ 2) := by
  have hLinear : (X - C (1 / 2 : ℝ)).natDegree = 1 := by compute_degree!
  have hSquare : ((X - C (1 / 2 : ℝ)) ^ 2).natDegree = 2 := by compute_degree!
  dsimp only
  refine ⟨hSquare, by rw [hSquare]; decide, hLinear, by simp, hLinear, by simp, ?_⟩
  simp
  ring

end MathLibrary.MathematicalRheology
