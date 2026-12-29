import MathLibrary.NumericalAnalysis.Quadrature.Gaussian.Construction.Rule
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-! # The exact two- and three-point Gauss–Legendre rules on the reference interval -/

open Finset Polynomial intervalIntegral

namespace MathLibrary.NumericalAnalysis.Quadrature.Gaussian

noncomputable section

/-- The constant positive weight on the actual reference interval. -/
theorem legendreWeight : PositiveWeight (fun _ => 1) (-1) 1 := unitWeight (by norm_num)

private theorem legendre_moment (k : ℕ) :
    polynomialIntegral legendreWeight (X ^ k) =
      ((1 : ℝ) ^ (k + 1) - (-1 : ℝ) ^ (k + 1)) / (k + 1) := by
  rw [polynomialIntegral_unit (by norm_num : (-1 : ℝ) < 1)]
  simpa only [eval_pow, eval_X] using (integral_pow (a := (-1 : ℝ)) (b := 1) (n := k))

def two_node : ℝ := 1 / Real.sqrt 3

def three_outer_node : ℝ := Real.sqrt (3 / 5)

private theorem two_node_square : two_node ^ 2 = 1 / 3 := by
  rw [two_node, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private theorem three_outer_node_square : three_outer_node ^ 2 = 3 / 5 :=
  Real.sq_sqrt (by norm_num)

private theorem two_node_positive : 0 < two_node := by
  unfold two_node
  positivity

private theorem three_outer_node_positive : 0 < three_outer_node := Real.sqrt_pos.2 (by norm_num)

private theorem two_node_lt_one : two_node < 1 := by
  by_contra! ge
  have positive := two_node_positive
  nlinarith [two_node_square, mul_nonneg (sub_nonneg.mpr ge) (by positivity : 0 ≤ two_node + 1)]

private theorem three_outer_node_lt_one : three_outer_node < 1 := by
  by_contra! ge
  have positive := three_outer_node_positive
  nlinarith [three_outer_node_square,
    mul_nonneg (sub_nonneg.mpr ge) (by positivity : 0 ≤ three_outer_node + 1)]

/-- Math Workspace anchor: h-dae61c4165309bb5
Two reference nodes at `±1/√3`, each with weight one. -/
def gaussLegendreTwo : Rule 2 := ⟨![-two_node, two_node], ![1, 1]⟩

/-- Math Workspace anchor: h-fc12a58071710675
Three reference nodes at `−√(3/5),0,√(3/5)` with weights `5/9,8/9,5/9`. -/
def gaussLegendreThree : Rule 3 :=
  ⟨![-three_outer_node, 0, three_outer_node], ![5 / 9, 8 / 9, 5 / 9]⟩

theorem gaussLegendreTwo_admissible : gaussLegendreTwo.Admissible (-1) 1 := by
  have increasing : StrictMono gaussLegendreTwo.nodes := by
    intro i j less
    fin_cases i <;> fin_cases j <;> norm_num at less
    change -two_node < two_node
    linarith [two_node_positive]
  refine ⟨increasing.injective, ?_⟩
  intro i
  fin_cases i
  · change (-1 : ℝ) ≤ -two_node ∧ -two_node ≤ 1
    exact ⟨by linarith [two_node_lt_one], by linarith [two_node_positive]⟩
  · change (-1 : ℝ) ≤ two_node ∧ two_node ≤ 1
    exact ⟨by linarith [two_node_positive], two_node_lt_one.le⟩

theorem gaussLegendreThree_admissible : gaussLegendreThree.Admissible (-1) 1 := by
  have increasing : StrictMono gaussLegendreThree.nodes := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;>
      first | exact neg_lt_zero.mpr three_outer_node_positive |
        exact (by linarith [three_outer_node_positive] : -three_outer_node < three_outer_node) |
        exact three_outer_node_positive
  refine ⟨increasing.injective, ?_⟩
  intro i
  have left : (-1 : ℝ) ≤ gaussLegendreThree.nodes 0 := by
    change (-1 : ℝ) ≤ -three_outer_node
    linarith [three_outer_node_lt_one]
  exact ⟨left.trans (increasing.monotone (Fin.zero_le i)),
    (increasing.monotone (Fin.le_last i)).trans three_outer_node_lt_one.le⟩

private theorem two_moment_eval (k : ℕ) : gaussLegendreTwo.eval (fun x => x ^ k) =
    (-two_node) ^ k + two_node ^ k := by
  rw [Rule.eval, Fin.sum_univ_two]
  change 1 * (-two_node) ^ k + 1 * two_node ^ k = _
  simp

private theorem three_moment_eval (k : ℕ) : gaussLegendreThree.eval (fun x => x ^ k) =
    (5 / 9) * (-three_outer_node) ^ k + (8 / 9) * 0 ^ k + (5 / 9) * three_outer_node ^ k := by
  rw [Rule.eval, Fin.sum_univ_three]
  rfl

/-- Math Workspace anchor: h-dae61c4165309bb5
The concrete two-sample rule is exact through degree three. -/
theorem gaussLegendreTwo_precision : gaussLegendreTwo.Precision legendreWeight 3 := by
  have accurate : gaussLegendreTwo.ExactThrough legendreWeight 3 := by
    apply Rule.exact_of_moments
    intro k hk
    rw [two_moment_eval, legendre_moment]
    interval_cases k
    · norm_num
    · norm_num
    · rw [neg_sq, two_node_square]; norm_num
    · norm_num; ring
  exact Rule.precision_of_optimal_exact legendreWeight (by decide : 0 < (2 : ℕ)) gaussLegendreTwo accurate

/-- Math Workspace anchor: h-fc12a58071710675
The concrete three-sample rule is exact through degree five. -/
theorem gaussLegendreThree_precision : gaussLegendreThree.Precision legendreWeight 5 := by
  have accurate : gaussLegendreThree.ExactThrough legendreWeight 5 := by
    apply Rule.exact_of_moments
    intro k hk
    rw [three_moment_eval, legendre_moment]
    have fourth : three_outer_node ^ 4 = (3 / 5 : ℝ) ^ 2 := calc
      three_outer_node ^ 4 = (three_outer_node ^ 2) ^ 2 := by ring
      _ = _ := by rw [three_outer_node_square]
    interval_cases k
    · norm_num
    · norm_num
    · rw [neg_sq, three_outer_node_square]; norm_num
    · norm_num; ring
    · rw [Even.neg_pow (by decide : Even (4 : ℕ)), fourth]; norm_num
    · norm_num; ring
  exact Rule.precision_of_optimal_exact legendreWeight (by decide : 0 < (3 : ℕ)) gaussLegendreThree accurate

/-- Math Workspace anchor: h-dae61c4165309bb5
The actual degree-two monic orthogonal polynomial on the reference interval. -/
theorem legendre_pi_two : orthogonalPolynomial legendreWeight 2 = X ^ 2 - C (1 / 3) := by
  have same := (gaussLegendreTwo.orthogonal_of_exact legendreWeight (by decide : 0 < (2 : ℕ))
    gaussLegendreTwo_precision.1).unique (orthogonalPolynomial_spec legendreWeight 2)
  rw [← same]
  apply Polynomial.funext
  intro t
  rw [Rule.nodal, Lagrange.eval_nodal, Fin.prod_univ_two, eval_sub, eval_pow, eval_X, eval_C]
  change (t - -two_node) * (t - two_node) = t ^ 2 - 1 / 3
  calc
    (t - -two_node) * (t - two_node) = t ^ 2 - two_node ^ 2 := by ring
    _ = _ := by rw [two_node_square]

/-- Math Workspace anchor: h-fc12a58071710675
The actual degree-three monic orthogonal polynomial on the reference interval. -/
theorem legendre_pi_three : orthogonalPolynomial legendreWeight 3 = X ^ 3 - C (3 / 5) * X := by
  have same := (gaussLegendreThree.orthogonal_of_exact legendreWeight (by decide : 0 < (3 : ℕ))
    gaussLegendreThree_precision.1).unique (orthogonalPolynomial_spec legendreWeight 3)
  rw [← same]
  apply Polynomial.funext
  intro t
  rw [Rule.nodal, Lagrange.eval_nodal, Fin.prod_univ_three, eval_sub, eval_pow, eval_mul, eval_X, eval_C]
  change (t - -three_outer_node) * (t - 0) * (t - three_outer_node) = t ^ 3 - (3 / 5) * t
  calc
    (t - -three_outer_node) * (t - 0) * (t - three_outer_node) = t ^ 3 - three_outer_node ^ 2 * t := by ring
    _ = _ := by rw [three_outer_node_square]

/-- Math Workspace anchor: h-dae61c4165309bb5
For the quartic, the two-sample rule underestimates and the Simpson rule overestimates. -/
theorem gaussLegendreTwo_quartic_comparison :
    gaussLegendreTwo.eval (fun x => x ^ 4) = 2 / 9 ∧
    polynomialIntegral legendreWeight (X ^ 4) - gaussLegendreTwo.eval (fun x => x ^ 4) = 8 / 45 ∧
    Simpson.simpsonError (fun x => x ^ 4) (-1) 1 = -4 / 15 := by
  have fourth : two_node ^ 4 = (1 / 3 : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, two_node_square]
  have value : gaussLegendreTwo.eval (fun x => x ^ 4) = 2 / 9 := by
    rw [two_moment_eval, Even.neg_pow (by decide : Even (4 : ℕ)), fourth]
    norm_num
  exact ⟨value, by rw [value, legendre_moment]; norm_num, Simpson.simpsonError_quartic_reference⟩

/-- Math Workspace anchor: h-8c028c72093d6901
The sextic error from the actual rule and the independently integrated squared monic
polynomial both give `8/175`. -/
theorem gaussLegendreThree_sextic :
    gaussLegendreThree.eval (fun x => x ^ 6) = 6 / 25 ∧
    polynomialIntegral legendreWeight (X ^ 6) - gaussLegendreThree.eval (fun x => x ^ 6) = 8 / 175 ∧
    polynomialIntegral legendreWeight ((orthogonalPolynomial legendreWeight 3) ^ 2) = 8 / 175 := by
  have sixth : three_outer_node ^ 6 = (3 / 5 : ℝ) ^ 3 := calc
    three_outer_node ^ 6 = (three_outer_node ^ 2) ^ 3 := by ring
    _ = _ := by rw [three_outer_node_square]
  have value : gaussLegendreThree.eval (fun x => x ^ 6) = 6 / 25 := by
    rw [three_moment_eval, Even.neg_pow (by decide : Even (6 : ℕ)), sixth]
    norm_num
  have expanded : (X ^ 3 - C (3 / 5) * X : ℝ[X]) ^ 2 =
      X ^ 6 - C (6 / 5) * X ^ 4 + C (9 / 25) * X ^ 2 := by
    apply Polynomial.funext
    intro x
    simp only [eval_pow, eval_sub, eval_mul, eval_C, eval_X, eval_add]
    ring
  refine ⟨value, by rw [value, legendre_moment]; norm_num, ?_⟩
  rw [legendre_pi_three, expanded]
  simp only [map_add, map_sub, ← smul_eq_C_mul, map_smul, smul_eq_mul, legendre_moment]
  norm_num

end

end MathLibrary.NumericalAnalysis.Quadrature.Gaussian
