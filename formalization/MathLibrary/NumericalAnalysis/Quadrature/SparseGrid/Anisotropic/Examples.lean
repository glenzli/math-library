import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Anisotropic.Regularity

/-! # The separable nonsmooth example with its exact level-zero factors -/

open Set

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

/-- The horizontal cusp in Exercise 18.3. -/
noncomputable def oneThirdCusp (x : ℝ) : ℝ := |x - 1 / 3|

/-- Math Workspace anchor: h-bf7778099eb28407
The horizontal zero layer evaluates to one half. -/
theorem oneThirdCusp_zero :
    dyadicDifference 0 oneThirdCusp = 1 / 2 := by
  norm_num [dyadicDifference, dyadicTrapezoid, trapezoidal_integral_one, oneThirdCusp,
    abs_of_nonneg, abs_of_nonpos]

/-- Math Workspace anchor: h-bf7778099eb28407
At every horizontal level, the cusp difference has the required first-order bound. -/
theorem oneThirdCusp_difference_bound (i : ℕ) :
    |dyadicDifference i oneThirdCusp| ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i := by
  cases i with
  | zero =>
    rw [oneThirdCusp_zero]
    norm_num
  | succ i =>
    apply dyadic_lipschitz_half_power
    intro x _ y _
    have bound := abs_abs_sub_abs_le_abs_sub (x - 1 / 3) (y - 1 / 3)
    rw [show (x - 1 / 3) - (y - 1 / 3) = x - y by ring] at bound
    simpa only [oneThirdCusp, one_mul] using bound

/-- Math Workspace anchor: h-bf7778099eb28407
The square's absolute difference covers both level zero and every positive level. -/
theorem dyadic_square_difference_abs (j : ℕ) :
    |dyadicDifference j (fun y => y ^ 2)| = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ j := by
  cases j with
  | zero =>
    rw [dyadic_square_differences.1]
    norm_num
  | succ j =>
    rw [dyadic_square_differences.2, abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) * 4 ^ (j + 1))]
    simp only [abs_neg, abs_one, one_div, inv_pow, mul_inv_rev]
    ring

/-- Math Workspace anchor: h-23fc612fce654f9c
Exercise 18.3 has the stated constant 1/4 on every actual tensor block. -/
theorem cusp_square_anisotropic_bound (i j : ℕ) :
    |dyadicBlock ![i, j] (fun z => |z 0 - 1 / 3| * (z 1) ^ 2)| ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-weightedLevel ![1, 2] ![i, j]) := by
  change |dyadicBlock ![i, j] (fun z => oneThirdCusp (z 0) * (z 1) ^ 2)| ≤ _
  rw [dyadicBlock_two_axes i j (fun x y : ℝ => oneThirdCusp x * y ^ 2),
    tensorDifference_separable i j oneThirdCusp (fun y => y ^ 2), abs_mul, dyadic_square_difference_abs,
    ← anisotropic_two_axis_decay]
  have bound := mul_le_mul_of_nonneg_right (oneThirdCusp_difference_bound i)
    (by positivity : 0 ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ j)
  exact bound.trans_eq (by ring)

end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
