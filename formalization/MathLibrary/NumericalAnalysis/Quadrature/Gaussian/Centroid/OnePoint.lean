import MathLibrary.NumericalAnalysis.Quadrature.Gaussian.Construction.Rule

/-! # The one-point Gaussian rule and its exact quadratic error -/

open Finset Polynomial intervalIntegral

namespace MathLibrary.NumericalAnalysis.Quadrature.Gaussian

noncomputable section

/-- Math Workspace anchor: h-fbb64a6769090a83
The centroid is computed from the actual first moment and positive total mass. -/
def weightedCentroid {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b) : ℝ :=
  polynomialIntegral weight X / polynomialIntegral weight 1

theorem weightedCentroid_interior {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b) :
    weightedCentroid weight ∈ Set.Ioo a b := by
  have mass : 0 < polynomialIntegral weight 1 := by
    simpa only [polynomialIntegral_apply, eval_one] using weightedMass_pos weight
  have constant (c : ℝ) : polynomialIntegral weight (C c) = c * polynomialIntegral weight 1 := by
    rw [show C c = c • (1 : ℝ[X]) by simp [smul_eq_C_mul], map_smul, smul_eq_mul]
  have left : 0 < polynomialIntegral weight (X - C a) := by
    apply polynomialIntegral_pos_of_nonneg weight (X_sub_C_ne_zero _)
    intro t ht
    rw [eval_sub, eval_X, eval_C]
    exact sub_nonneg.mpr ht.1.le
  have right : 0 < polynomialIntegral weight (C b - X) := by
    apply polynomialIntegral_pos_of_nonneg weight (by
      rw [← neg_sub]; exact neg_ne_zero.mpr (X_sub_C_ne_zero _))
    intro t ht
    rw [eval_sub, eval_X, eval_C]
    exact sub_nonneg.mpr ht.2.le
  rw [map_sub, constant] at left right
  exact ⟨(lt_div_iff₀ mass).2 (sub_pos.mp left), (div_lt_iff₀ mass).2 (sub_pos.mp right)⟩

/-- Math Workspace anchor: h-fbb64a6769090a83
Exactness on constants and the identity identifies the only node and coefficient. -/
theorem gaussianOne_centroid {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b) :
    (gaussianRule weight 1).nodes 0 = weightedCentroid weight ∧
      (gaussianRule weight 1).weights 0 = polynomialIntegral weight 1 := by
  let rule := gaussianRule weight 1
  have mass : 0 < polynomialIntegral weight 1 := by
    simpa only [polynomialIntegral_apply, eval_one] using weightedMass_pos weight
  have precise := (gaussianRule_precision weight (n := 1) (by decide)).1
  have total : rule.weights 0 = polynomialIntegral weight 1 := by
    simpa only [Rule.eval, Fin.sum_univ_one, eval_one, mul_one] using precise 1 (by simp)
  have first : rule.weights 0 * rule.nodes 0 = polynomialIntegral weight X := by
    simpa only [Rule.eval, Fin.sum_univ_one, eval_X] using precise X (by simp)
  refine ⟨(eq_div_iff mass.ne').2 ?_, total⟩
  change rule.nodes 0 * polynomialIntegral weight 1 = polynomialIntegral weight X
  rw [← total, mul_comm]
  exact first

theorem gaussianOne_polynomial {w : ℝ → ℝ} {a b : ℝ} (weight : PositiveWeight w a b) :
    orthogonalPolynomial weight 1 = X - C (weightedCentroid weight) := by
  rw [← gaussianRule_nodal weight 1, Rule.nodal, Lagrange.nodal_eq, Fin.prod_univ_one,
    (gaussianOne_centroid weight).1]

/-- The case whose continuous weight vanishes at the left endpoint. -/
theorem twice_x_weight : PositiveWeight (fun t => 2 * t) 0 1 :=
  ⟨by norm_num, (continuous_const.mul continuous_id).continuousOn,
    fun t ht => mul_pos (by norm_num) ht.1⟩

private theorem twice_x_moment (k : ℕ) :
    polynomialIntegral twice_x_weight (X ^ k) = 2 / ((k : ℝ) + 2) := by
  rw [polynomialIntegral_apply, weightedIntegral]
  simp only [eval_pow, eval_X]
  calc
    (∫ t in (0 : ℝ)..1, (2 * t) * t ^ k) = ∫ t in (0 : ℝ)..1, 2 * t ^ (k + 1) := by
      apply integral_congr
      intro t _
      change (2 : ℝ) * t * t ^ k = 2 * t ^ (k + 1)
      rw [pow_succ]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp [pow_succ, Nat.cast_add, div_eq_mul_inv, add_assoc]
      norm_num

/-- Math Workspace anchor: h-b384022189348477
The one-point rule for `w(t)=2t` on `[0,1]`, including its independently integrated
quadratic norm and the corresponding specialization of the signed remainder. -/
theorem gaussianOne_twice_x_quadratic :
    (gaussianRule twice_x_weight 1).nodes 0 = 2 / 3 ∧
    (gaussianRule twice_x_weight 1).weights 0 = 1 ∧
    (gaussianRule twice_x_weight 1).eval (fun t => t ^ 2) = 4 / 9 ∧
    polynomialIntegral twice_x_weight (X ^ 2) - (gaussianRule twice_x_weight 1).eval (fun t => t ^ 2) = 1 / 18 ∧
    polynomialIntegral twice_x_weight ((orthogonalPolynomial twice_x_weight 1) ^ 2) = 1 / 18 ∧
    polynomialIntegral twice_x_weight (X ^ 2) - (gaussianRule twice_x_weight 1).eval (fun t => t ^ 2) =
      polynomialIntegral twice_x_weight ((orthogonalPolynomial twice_x_weight 1) ^ 2) := by
  have j₀ : polynomialIntegral twice_x_weight 1 = 1 := by simpa using twice_x_moment 0
  have j₁ : polynomialIntegral twice_x_weight X = 2 / 3 := calc
    polynomialIntegral twice_x_weight X = polynomialIntegral twice_x_weight (X ^ 1) := by rw [pow_one]
    _ = 2 / ((1 : ℕ) + 2 : ℝ) := twice_x_moment 1
    _ = 2 / 3 := by norm_num
  have j₂ : polynomialIntegral twice_x_weight (X ^ 2) = 1 / 2 := by
    rw [twice_x_moment]
    norm_num
  have center : weightedCentroid twice_x_weight = 2 / 3 := by rw [weightedCentroid, j₁, j₀, div_one]
  have node : (gaussianRule twice_x_weight 1).nodes 0 = 2 / 3 :=
    (gaussianOne_centroid twice_x_weight).1.trans center
  have coefficient : (gaussianRule twice_x_weight 1).weights 0 = 1 :=
    (gaussianOne_centroid twice_x_weight).2.trans j₀
  have approx : (gaussianRule twice_x_weight 1).eval (fun t => t ^ 2) = 4 / 9 := by
    rw [Rule.eval, Fin.sum_univ_one, node, coefficient]
    norm_num
  have expanded : (X - C (2 / 3) : ℝ[X]) ^ 2 = X ^ 2 - C (4 / 3) * X + C (4 / 9) := by
    apply Polynomial.funext
    intro t
    simp only [eval_pow, eval_sub, eval_mul, eval_C, eval_X, eval_add]
    ring
  have norm_value : polynomialIntegral twice_x_weight ((orthogonalPolynomial twice_x_weight 1) ^ 2) =
      1 / 18 := by
    rw [gaussianOne_polynomial, center, expanded, map_add, map_sub]
    rw [show C (4 / 9 : ℝ) = (4 / 9 : ℝ) • (1 : ℝ[X]) by simp [smul_eq_C_mul]]
    rw [← smul_eq_C_mul, map_smul, map_smul, j₀, j₁, j₂]
    norm_num
  refine ⟨node, coefficient, approx, by rw [j₂, approx]; norm_num, norm_value, ?_⟩
  have check := gaussian_top_monomial_error twice_x_weight (n := 1) (by decide)
  simpa only [polynomialIntegral_apply, eval_pow, eval_X, Nat.mul_one] using check

end

end MathLibrary.NumericalAnalysis.Quadrature.Gaussian
