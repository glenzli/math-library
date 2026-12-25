import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MathLibrary.Geometry

open scoped Matrix BigOperators

noncomputable section

private def halfCotangentSum (first second : ℝ) : ℝ :=
  (Real.cos first / Real.sin first + Real.cos second / Real.sin second) / 2

/-- The two angles opposite a side of the doubled square at the flip wall are π/4. -/
theorem square_side_weight : halfCotangentSum (Real.pi / 4) (Real.pi / 4) = 1 := by
  have hs : Real.sqrt 2 / 2 ≠ 0 := by positivity
  simp [halfCotangentSum, Real.cos_pi_div_four, Real.sin_pi_div_four, hs]

/-- A cyclic diagonal has two right angles opposite it and hence contributes zero weight. -/
theorem square_diagonal_weight : halfCotangentSum (Real.pi / 2) (Real.pi / 2) = 0 := by
  simp [halfCotangentSum, Real.cos_pi_div_two, Real.sin_pi_div_two]

private def squareWallWeight (i j : Fin 4) : ℝ :=
  if i + 1 = j ∨ j + 1 = i then halfCotangentSum (Real.pi / 4) (Real.pi / 4)
  else if i + 2 = j then halfCotangentSum (Real.pi / 2) (Real.pi / 2)
  else 0

/-- The cotangent Laplacian of the four marked vertices at the double-square flip wall. -/
def squareWallLaplacian : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  (if i = j then ∑ k, squareWallWeight i k else 0) - squareWallWeight i j

private theorem sum_fin_four {A : Type*} [AddCommMonoid A] (f : Fin 4 → A) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + 0))) = _
  simp [add_assoc]

private theorem square_wall_row_sum (i : Fin 4) : (∑ k, squareWallWeight i k) = 2 := by
  rw [sum_fin_four]
  fin_cases i <;>
    norm_num [squareWallWeight, square_side_weight, square_diagonal_weight, Fin.add_def, Fin.ext_iff]

/-- The zero diagonal weights leave the four-cycle Laplacian with unit side weights. -/
theorem square_wall_matrix : squareWallLaplacian =
    !![(2 : ℝ), -1, 0, -1; -1, 2, -1, 0; 0, -1, 2, -1; -1, 0, -1, 2] := by
  ext i j
  simp only [squareWallLaplacian, square_wall_row_sum]
  fin_cases i <;> fin_cases j <;>
    norm_num [squareWallWeight, square_side_weight, square_diagonal_weight, Fin.add_def]

/-- Four candidate eigenvectors, ordered by their eigenvalues with multiplicity. -/
def squareWallVector : Fin 4 → Fin 4 → ℝ :=
  ![![(1 : ℝ), 1, 1, 1], ![1, 0, -1, 0], ![0, 1, 0, -1], ![1, -1, 1, -1]]

/-- The eigenvalues assigned to the four displayed vectors. -/
def squareWallEigenvalue : Fin 4 → ℝ := ![0, 2, 2, 4]

/-- Acting on each displayed vector multiplies it by the assigned eigenvalue. -/
theorem square_wall_eigenvector (k : Fin 4) :
    squareWallLaplacian *ᵥ squareWallVector k = squareWallEigenvalue k • squareWallVector k := by
  rw [square_wall_matrix]
  funext i
  fin_cases k <;> fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, squareWallVector, squareWallEigenvalue]

/-- Recover the four basis coefficients from the vertex values. -/
def squareWallCoordinates (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(v 0 + v 1 + v 2 + v 3) / 4, (v 0 - v 2) / 2, (v 1 - v 3) / 2,
    (v 0 - v 1 + v 2 - v 3) / 4]

/-- Add the four eigenvectors with the given coefficients. -/
def squareWallSynthesis (a : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  ∑ k, a k * squareWallVector k i

/-- Every vertex vector has a representation in the displayed eigenvectors. -/
theorem square_wall_synthesis_coordinates (v : Fin 4 → ℝ) :
    squareWallSynthesis (squareWallCoordinates v) = v := by
  funext i
  fin_cases i <;>
    norm_num [squareWallSynthesis, squareWallCoordinates, squareWallVector, Fin.sum_univ_succ]
  all_goals ring_nf
  all_goals rfl

private theorem square_synthesis_entries (a : Fin 4 → ℝ) :
    squareWallSynthesis a = ![a 0 + a 1 + a 3, a 0 + a 2 - a 3,
      a 0 - a 1 + a 3, a 0 - a 2 - a 3] := by
  funext i
  unfold squareWallSynthesis
  rw [sum_fin_four]
  fin_cases i
  · change a 0 * 1 + a 1 * 1 + a 2 * 0 + a 3 * 1 = a 0 + a 1 + a 3
    ring
  · change a 0 * 1 + a 1 * 0 + a 2 * 1 + a 3 * (-1) = a 0 + a 2 - a 3
    ring
  · change a 0 * 1 + a 1 * (-1) + a 2 * 0 + a 3 * 1 = a 0 - a 1 + a 3
    ring
  · change a 0 * 1 + a 1 * 0 + a 2 * (-1) + a 3 * (-1) = a 0 - a 2 - a 3
    ring

/-- The representation is unique, giving all four eigenvalues with multiplicity. -/
theorem square_wall_coordinates_synthesis (a : Fin 4 → ℝ) :
    squareWallCoordinates (squareWallSynthesis a) = a := by
  rw [square_synthesis_entries]
  funext i
  fin_cases i
  · change ((a 0 + a 1 + a 3) + (a 0 + a 2 - a 3) + (a 0 - a 1 + a 3) +
      (a 0 - a 2 - a 3)) / 4 = a 0
    ring
  · change ((a 0 + a 1 + a 3) - (a 0 - a 1 + a 3)) / 2 = a 1
    ring
  · change ((a 0 + a 2 - a 3) - (a 0 - a 2 - a 3)) / 2 = a 2
    ring
  · change ((a 0 + a 1 + a 3) - (a 0 + a 2 - a 3) + (a 0 - a 1 + a 3) -
      (a 0 - a 2 - a 3)) / 4 = a 3
    ring

/-- The parameter direction of the double-square example is the eigenvector of eigenvalue four. -/
theorem square_wall_alternating_response :
    squareWallLaplacian *ᵥ ![(1 : ℝ), -1, 1, -1] = ![4, -4, 4, -4] := by
  rw [square_wall_matrix]
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- Given the cotangent linearization along the alternating scaling path, the
first component of the angle defect has derivative four at the wall. -/
theorem square_wall_first_component_derivative (curvature : ℝ → Fin 4 → ℝ)
    (linearization : HasDerivAt curvature
      (squareWallLaplacian *ᵥ ![(1 : ℝ), -1, 1, -1]) 0) :
    HasDerivAt (fun t => curvature t 0) 4 0 := by
  have h := (hasDerivAt_pi.mp linearization) (0 : Fin 4)
  rw [square_wall_alternating_response] at h
  simpa using h

end
end MathLibrary.Geometry
