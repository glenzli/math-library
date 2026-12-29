import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.LowLevels.Dyadic

/-! # Exact signed weights at the first two sparse levels -/

open Finset

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

noncomputable section

/-- Two complete dyadic trapezoids applied to coordinate slices. -/
def dyadicTensor (i j : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
  dyadicTrapezoid i (fun x => dyadicTrapezoid j (f x))

theorem dyadicTrapezoid_sub (ℓ : ℕ) (f g : ℝ → ℝ) :
    dyadicTrapezoid ℓ (fun x => f x - g x) = dyadicTrapezoid ℓ f - dyadicTrapezoid ℓ g := by
  simp only [dyadicTrapezoid, trapezoidal_integral, Finset.sum_sub_distrib]
  ring

/-- The first sparse level uses the three full tensor rules in the source. -/
theorem sparse_one_expansion (f : ℝ → ℝ → ℝ) :
    twoDimensionalRule 1 f = dyadicTensor 1 0 f + dyadicTensor 0 1 f - dyadicTensor 0 0 f := by
  norm_num [twoDimensionalRule, Finset.sum_range_succ, tensorDifference,
    dyadicDifference, dyadicTensor, dyadicTrapezoid_sub]
  ring

/-- Math Workspace anchor: h-3407fd264b705834
The six level differences give the exact five-rule expansion in Exercise 17.3. -/
theorem sparse_two_expansion (f : ℝ → ℝ → ℝ) :
    twoDimensionalRule 2 f = dyadicTensor 2 0 f + dyadicTensor 1 1 f + dyadicTensor 0 2 f -
      dyadicTensor 1 0 f - dyadicTensor 0 1 f := by
  norm_num [twoDimensionalRule, Finset.sum_range_succ, tensorDifference,
    dyadicDifference, dyadicTensor, dyadicTrapezoid_sub]
  ring

/-- The four corners cancel at level one and the four edge midpoints have weight 1/4. -/
theorem sparse_one_midpoints (f : ℝ → ℝ → ℝ) :
    twoDimensionalRule 1 f = (f 0 (1 / 2) + f (1 / 2) 0 + f 1 (1 / 2) + f (1 / 2) 1) / 4 := by
  rw [sparse_one_expansion]
  norm_num [dyadicTensor, dyadicTrapezoid, trapezoidal_integral, Finset.sum_range_succ]
  ring

/-- Math Workspace anchor: h-a49aa1e1c3ff359a
Evaluation of the indicator of the origin recovers its merged coefficient. -/
theorem sparse_two_origin_weight :
    twoDimensionalRule 2 (fun x y => if x = 0 ∧ y = 0 then 1 else 0) = -1 / 16 := by
  rw [sparse_two_expansion]
  have nonzero (x : ℕ) : (x : ℝ) + 1 ≠ 0 := (by positivity : 0 < (x : ℝ) + 1).ne'
  norm_num [dyadicTensor, dyadicTrapezoid, trapezoidal_integral, Finset.sum_range_succ, nonzero]

/-- The source's continuous nonnegative function concentrated at the origin on the grid. -/
def cornerBump (x y : ℝ) : ℝ := max 0 (1 - 8 * (x + y))

/-- Math Workspace anchor: h-a49aa1e1c3ff359a
The actual sparse rule is negative on the original continuous nonnegative example. -/
theorem sparse_two_negative_on_bump :
    Continuous (fun p : ℝ × ℝ => cornerBump p.1 p.2) ∧
      (∀ x y, 0 ≤ cornerBump x y) ∧ twoDimensionalRule 2 cornerBump = -1 / 16 := by
  refine ⟨?_, fun _ _ => le_max_left _ _, ?_⟩
  · unfold cornerBump
    fun_prop
  · rw [sparse_two_expansion]
    norm_num [cornerBump, max_def, dyadicTensor, dyadicTrapezoid, trapezoidal_integral, Finset.sum_range_succ]

end
end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
