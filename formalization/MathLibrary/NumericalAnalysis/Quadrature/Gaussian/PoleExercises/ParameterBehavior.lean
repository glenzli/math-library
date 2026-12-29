import MathLibrary.NumericalAnalysis.Quadrature.Gaussian.BernsteinGauss.Convergence
import MathLibrary.NumericalAnalysis.Quadrature.Gaussian.Remainder.General
import Mathlib.Topology.Algebra.Order.Field

/-! # Dependence on pole location and interval bisection -/

open Complex Filter Finset MeasureTheory Polynomial Set intervalIntegral
open MathLibrary.NumericalAnalysis.Interpolation
open scoped Topology

namespace MathLibrary.NumericalAnalysis.Quadrature.Gaussian

noncomputable section

private abbrev legendrePoly (n : ℕ) := orthogonalPolynomial legendreWeight n
private abbrev legendreNode {n : ℕ} (i : Fin n) := gaussianNodes legendreWeight n i
private abbrev legendreRule (n : ℕ) := gaussianRule legendreWeight n

private theorem legendre_eval_prod (n : ℕ) (a : ℝ) :
    (legendrePoly n).eval a = ∏ i : Fin n, (a - legendreNode i) := by
  unfold legendrePoly
  rw [← gaussianRule_nodal legendreWeight n, Rule.nodal, Lagrange.eval_nodal]
  rfl

private theorem legendre_eval_pos {n : ℕ} {a : ℝ} (ha : 1 < a) :
    0 < (legendrePoly n).eval a := by
  rw [legendre_eval_prod]
  exact prod_pos (fun i _ => sub_pos.mpr ((gaussianNodes_interior legendreWeight i).2.trans ha))

private theorem legendre_eval_increases {n : ℕ} (positive : 0 < n) {a b : ℝ}
    (ha : 1 < a) (hab : a < b) : (legendrePoly n).eval a < (legendrePoly n).eval b := by
  letI : NeZero n := ⟨positive.ne'⟩
  simp only [legendre_eval_prod]
  exact prod_lt_prod_of_nonempty
    (fun i _ => sub_pos.mpr ((gaussianNodes_interior legendreWeight i).2.trans ha))
    (fun _ _ => sub_lt_sub_right hab _) univ_nonempty

private theorem pole_denominator_pos {a x : ℝ} (outside : 1 < a) (inside : x ∈ Icc (-1 : ℝ) 1) :
    0 < a - x := sub_pos.mpr (inside.2.trans_lt outside)

private theorem pole_continuous {a : ℝ} (outside : 1 < a) :
    ContinuousOn (poleIntegrand a) (Icc (-1 : ℝ) 1) :=
  (continuous_const.sub continuous_id).continuousOn.inv₀
    (fun _ hx => (pole_denominator_pos outside hx).ne')

private def remainderIntegral (n : ℕ) (a : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (legendrePoly n).eval x ^ 2 / (a - x)

private theorem continuous_remainder {a : ℝ} (outside : 1 < a) (n : ℕ) :
    ContinuousOn (fun x => (legendrePoly n).eval x ^ 2 / (a - x)) (Icc (-1 : ℝ) 1) :=
  ((legendrePoly n).continuous.continuousOn.pow 2).div (continuous_const.sub continuous_id).continuousOn
    (fun _ hx => (pole_denominator_pos outside hx).ne')

/-- Math Workspace anchor: h-ea49865c42d08057
For fixed positive order the actual signed error is strictly decreasing to the right of the interval. -/
theorem legendre_pole_error_strictAnti {n : ℕ} (positive : 0 < n) :
    StrictAntiOn (legendrePoleError n) (Ioi 1) := by
  intro a ha b hb hab
  have pa := legendre_eval_pos (n := n) ha
  have squared : (legendrePoly n).eval a ^ 2 < (legendrePoly n).eval b ^ 2 :=
    pow_lt_pow_left₀ (legendre_eval_increases positive ha hab) pa.le (by decide)
  have rem_b : 0 < remainderIntegral n b := by
    have error := legendre_pole_error_positive positive hb
    rw [legendre_pole_error_identity positive hb] at error
    rcases div_pos_iff.mp error with h | h
    · exact h.1
    · exact False.elim ((not_lt_of_ge (sq_nonneg _)) h.2)
  have rem_order : remainderIntegral n b ≤ remainderIntegral n a := by
    have interval : (-1 : ℝ) ≤ 1 := by norm_num
    apply integral_mono_on interval ((continuous_remainder hb n).intervalIntegrable_of_Icc interval)
      ((continuous_remainder ha n).intervalIntegrable_of_Icc interval)
    intro x hx
    exact div_le_div_of_nonneg_left (sq_nonneg _) (pole_denominator_pos ha hx) (sub_le_sub_right hab.le x)
  rw [legendre_pole_error_identity positive ha, legendre_pole_error_identity positive hb]
  exact (div_lt_div_of_pos_left rem_b (pow_pos pa _) squared).trans_le
    (div_le_div_of_nonneg_right rem_order (sq_nonneg _))

private def normalizedNodal (n : ℕ) (a : ℝ) : ℝ :=
  ∏ i : Fin n, (1 - legendreNode i * a⁻¹)

private theorem normalizedNodal_eq {n : ℕ} {a : ℝ} (ha : a ≠ 0) :
    (legendrePoly n).eval a / a ^ n = normalizedNodal n a := by
  calc
    _ = (∏ i : Fin n, (a - legendreNode i)) / (∏ _ : Fin n, a) := by
      simp only [legendre_eval_prod, prod_const, card_univ, Fintype.card_fin]
    _ = ∏ i : Fin n, (a - legendreNode i) / a := (prod_div_distrib _ _).symm
    _ = _ := by
      apply prod_congr rfl
      intro i _
      rw [sub_div, div_self ha, div_eq_mul_inv]

private theorem normalizedNodal_tendsto (n : ℕ) : Tendsto (normalizedNodal n) atTop (𝓝 1) := by
  have each (i : Fin n) : Tendsto (fun a : ℝ => 1 - legendreNode i * a⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := legendreNode i)).mul tendsto_inv_atTop_zero)
  simpa only [normalizedNodal, prod_const_one] using tendsto_finset_prod univ (fun i _ => each i)

/-- Math Workspace anchor: h-3c3657c112cbe8b3
The leading error coefficient at infinity is the squared norm of the monic Legendre polynomial. -/
theorem legendre_pole_error_tendsto {n : ℕ} (positive : 0 < n) :
    Tendsto (fun a : ℝ => a ^ (2 * n + 1) * legendrePoleError n a) atTop
      (𝓝 (∫ x in (-1 : ℝ)..1, (legendrePoly n).eval x ^ 2)) := by
  let mass := ∫ x in (-1 : ℝ)..1, (legendrePoly n).eval x ^ 2
  let lower := fun a : ℝ => mass / ((1 + a⁻¹) * normalizedNodal n a ^ 2)
  let upper := fun a : ℝ => mass / ((1 - a⁻¹) * normalizedNodal n a ^ 2)
  have plus : Tendsto (fun a : ℝ => 1 + a⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
  have minus : Tendsto (fun a : ℝ => 1 - a⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
  have normalized := (normalizedNodal_tendsto n).pow 2
  have lower_limit : Tendsto lower atTop (𝓝 mass) := by
    simpa only [lower, one_pow, mul_one, div_one] using
      (tendsto_const_nhds (x := mass)).div (plus.mul normalized) (by norm_num)
  have upper_limit : Tendsto upper atTop (𝓝 mass) := by
    simpa only [upper, one_pow, mul_one, div_one] using
      (tendsto_const_nhds (x := mass)).div (minus.mul normalized) (by norm_num)
  have sides : ∀ᶠ a in (atTop : Filter ℝ),
      lower a ≤ a ^ (2 * n + 1) * legendrePoleError n a ∧
      a ^ (2 * n + 1) * legendrePoleError n a ≤ upper a := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with a ha
    have a_pos := zero_lt_one.trans ha
    have p_value : (legendrePoly n).eval a = normalizedNodal n a * a ^ n :=
      (div_eq_iff (pow_ne_zero _ a_pos.ne')).mp (normalizedNodal_eq a_pos.ne')
    have exponent : a ^ (2 * n + 1) = (a ^ n) ^ 2 * a := by
      rw [show 2 * n + 1 = n * 2 + 1 by omega, pow_add, pow_mul, pow_one]
    have scale (b : ℝ) : a ^ (2 * n + 1) * (mass / ((a * b) * (legendrePoly n).eval a ^ 2)) =
        mass / (b * normalizedNodal n a ^ 2) := by
      rw [p_value, mul_pow, exponent, ← mul_div_assoc]
      have rearrange : a * b * (normalizedNodal n a ^ 2 * (a ^ n) ^ 2) =
          ((a ^ n) ^ 2 * a) * (b * normalizedNodal n a ^ 2) := by ring
      rw [rearrange, mul_div_mul_left _ _ (by positivity)]
    have left : a + 1 = a * (1 + a⁻¹) := by rw [mul_add, mul_one, mul_inv_cancel₀ a_pos.ne']
    have right : a - 1 = a * (1 - a⁻¹) := by rw [mul_sub, mul_one, mul_inv_cancel₀ a_pos.ne']
    obtain ⟨lo, hi⟩ := legendre_pole_error_bounds positive ha
    have lo' := mul_le_mul_of_nonneg_left lo (pow_nonneg a_pos.le (2 * n + 1))
    have hi' := mul_le_mul_of_nonneg_left hi (pow_nonneg a_pos.le (2 * n + 1))
    change a ^ (2 * n + 1) * (mass / ((a + 1) * (legendrePoly n).eval a ^ 2)) ≤ _ at lo'
    change _ ≤ a ^ (2 * n + 1) * (mass / ((a - 1) * (legendrePoly n).eval a ^ 2)) at hi'
    rw [left, scale] at lo'
    rw [right, scale] at hi'
    exact ⟨lo', hi'⟩
  exact lower_limit.squeeze' upper_limit (sides.mono (fun _ h => h.1)) (sides.mono (fun _ h => h.2))

private def squaredPoleDerivatives (a : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ((k + 1).factorial : ℝ) * poleIntegrand a x ^ (k + 2)

private theorem squaredPole_smooth {a : ℝ} (outside : 1 < a) (m : ℕ) :
    ClosedIntervalDerivatives (fun x => poleIntegrand a x ^ 2) (squaredPoleDerivatives a) m (-1) 1 := by
  constructor
  · funext x
    simp [squaredPoleDerivatives]
  · intro k _
    exact continuousOn_const.mul ((pole_continuous outside).pow (k + 2))
  · intro k _ x hx
    have slope : HasDerivAt (poleIntegrand a) (poleIntegrand a x ^ 2) x := by
      have raw := ((hasDerivAt_id x).const_sub a).inv (pole_denominator_pos outside (Ioo_subset_Icc_self hx)).ne'
      simpa only [poleIntegrand, id_eq, neg_neg, one_div, inv_pow] using raw
    convert (slope.pow (k + 2)).const_mul (((k + 1).factorial : ℕ) : ℝ) using 1
    rw [squaredPoleDerivatives, Nat.factorial_succ (n := k + 1), Nat.cast_mul]
    rw [mul_assoc ((k + 2 : ℕ) : ℝ) (poleIntegrand a x ^ (k + 2 - 1)) (poleIntegrand a x ^ 2),
      ← pow_add, show k + 2 - 1 + 2 = k + 1 + 2 by omega]
    ring

/-- Math Workspace anchor: h-3c3657c112cbe8b3
The actual Gaussian error for the squared reciprocal is strictly positive. -/
theorem legendre_squared_pole_error_pos {n : ℕ} (positive : 0 < n) {a : ℝ} (outside : 1 < a) :
    0 < (∫ x in (-1 : ℝ)..1, poleIntegrand a x ^ 2) -
      (legendreRule n).eval (fun x => poleIntegrand a x ^ 2) := by
  obtain ⟨t, ht, error⟩ := gaussian_remainder legendreWeight positive
    (squaredPole_smooth outside (2 * n))
  have derivative : 0 < squaredPoleDerivatives a (2 * n) t := by
    unfold squaredPoleDerivatives poleIntegrand
    positivity [pole_denominator_pos outside ht]
  have factorial_pos : 0 < ((2 * n).factorial : ℝ) := by positivity
  have sign := mul_pos (div_pos derivative factorial_pos) (gaussian_square_integral_pos legendreWeight n)
  rw [← error] at sign
  simpa only [weightedIntegral, one_mul] using sign

private theorem affine_pole (a d t : ℝ) : (1 / 2 : ℝ) * poleIntegrand a ((1 / 2) * t + d) =
    poleIntegrand (2 * a - 2 * d) t := by
  have factor : a - (1 / 2 * t + d) = 1 / 2 * (2 * a - 2 * d - t) := by ring
  rw [poleIntegrand, poleIntegrand, factor, mul_inv_rev]
  norm_num
  ring

private theorem affine_pole_integral (a d : ℝ) :
    (∫ t in (-1 : ℝ)..1, poleIntegrand (2 * a - 2 * d) t) =
      ∫ x in (-1 / 2 + d)..(1 / 2 + d), poleIntegrand a x := by
  simp_rw [← affine_pole a d]
  rw [intervalIntegral.integral_const_mul]
  simpa only [smul_eq_mul, mul_neg, mul_one, ← neg_div, neg_mul] using
    (smul_integral_comp_mul_add (a := (-1 : ℝ)) (b := 1) (poleIntegrand a) (1 / 2) d)

/-- Math Workspace anchor: h-e76d583e96f4ba58
The two Jacobian-weighted pullbacks have poles at `2a+1` and `2a−1`. -/
theorem pole_bisection_change_of_variables (a t : ℝ) :
    (1 / 2 : ℝ) * poleIntegrand a ((t - 1) / 2) = poleIntegrand (2 * a + 1) t ∧
      (1 / 2 : ℝ) * poleIntegrand a ((t + 1) / 2) = poleIntegrand (2 * a - 1) t := by
  have left := affine_pole a (-1 / 2) t
  have right := affine_pole a (1 / 2) t
  rw [show 1 / 2 * t + -1 / 2 = (t - 1) / 2 by ring,
    show 2 * a - 2 * (-1 / 2) = 2 * a + 1 by ring] at left
  rw [show 1 / 2 * t + 1 / 2 = (t + 1) / 2 by ring,
    show 2 * a - 2 * (1 / 2) = 2 * a - 1 by ring] at right
  exact ⟨left, right⟩

/-- Math Workspace anchor: h-1353456ed04082f3
The bisection error is the sum of two genuine `n`-node errors after the affine changes. -/
theorem legendre_pole_bisection_error {a : ℝ} (outside : 1 < a) (n : ℕ) :
    (∫ x in (-1 : ℝ)..1, poleIntegrand a x) -
      ((legendreRule n).eval (poleIntegrand (2 * a + 1)) +
        (legendreRule n).eval (poleIntegrand (2 * a - 1))) =
      legendrePoleError n (2 * a + 1) + legendrePoleError n (2 * a - 1) := by
  have integrable := (pole_continuous outside).intervalIntegrable_of_Icc (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
  have left := affine_pole_integral a (-1 / 2)
  have right := affine_pole_integral a (1 / 2)
  rw [show 2 * a - 2 * (-1 / 2) = 2 * a + 1 by ring] at left
  rw [show 2 * a - 2 * (1 / 2) = 2 * a - 1 by ring] at right
  norm_num at left right
  have integrable_left : IntervalIntegrable (poleIntegrand a) volume (-1) 0 := by
    apply integrable.mono_set'
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0), uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Ioc_subset_Ioc_right zero_le_one
  have integrable_right : IntervalIntegrable (poleIntegrand a) volume 0 1 := by
    apply integrable.mono_set'
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Ioc_subset_Ioc_left (by norm_num)
  have split := integral_add_adjacent_intervals integrable_left integrable_right
  rw [← split, legendrePoleError, legendrePoleError, left, right]
  ring

/-- The open upper ellipse cutoff for a real pole `a > 1`. -/
def poleRadius (a : ℝ) : ℝ := a + Real.sqrt (a ^ 2 - 1)

/-- Math Workspace anchor: h-1353456ed04082f3
Both pullbacks have strictly larger cutoff than the original pole, with exact admissible radii. -/
theorem pole_bisection_radius {a ρ : ℝ} (outside : 1 < a) (hρ : 1 < ρ) :
    poleRadius a < poleRadius (2 * a + 1) ∧ poleRadius a < poleRadius (2 * a - 1) ∧
    ((∃ U : Set ℂ, IsOpen U ∧ bernsteinEllipse ρ ⊆ U ∧
      DifferentiableOn ℂ (reciprocalPole (2 * a + 1)) U) ↔ ρ < poleRadius (2 * a + 1)) ∧
    ((∃ U : Set ℂ, IsOpen U ∧ bernsteinEllipse ρ ⊆ U ∧
      DifferentiableOn ℂ (reciprocalPole (2 * a - 1)) U) ↔ ρ < poleRadius (2 * a - 1)) := by
  have increasing (b : ℝ) (hab : a < b) : poleRadius a < poleRadius b := by
    have square := pow_lt_pow_left₀ hab (zero_lt_one.trans outside).le (n := 2) (by decide)
    exact add_lt_add_of_lt_of_le hab (Real.sqrt_le_sqrt (sub_le_sub_right square.le 1))
  exact ⟨increasing _ (by linarith), increasing _ (by linarith),
    bernstein_reciprocal_neighborhood_iff (by linarith) hρ,
    bernstein_reciprocal_neighborhood_iff (by linarith) hρ⟩

/-- The boundary modulus for a real exterior pole keeps the distance factor visible. -/
theorem legendre_pole_ellipse_bound {a ρ : ℝ} {n : ℕ} (outside : 1 < a) (positive : 0 < n)
    (hρ : 1 < ρ) (radius : ρ < poleRadius a) :
    |legendrePoleError n a| ≤ 8 * (a - bernsteinMajor ρ)⁻¹ * (ρ⁻¹) ^ (2 * n) / (1 - ρ⁻¹) := by
  obtain ⟨U, open_U, inside, analytic⟩ := (bernstein_reciprocal_neighborhood_iff outside hρ).mpr radius
  have left : bernsteinMajor ρ < a := by
    rw [bernsteinMajor_eq (zero_lt_one.trans hρ)]
    exact (ellipse_parameter_below_pole outside hρ).mpr radius
  have pointwise (z : ℂ) (hz : z ∈ bernsteinBoundary ρ) :
      ‖reciprocalPole a z‖ ≤ (a - bernsteinMajor ρ)⁻¹ := by
    have re := bernstein_re_le (bernsteinBoundary_subset hρ hz)
    have norm_re := Complex.abs_re_le_norm ((a : ℂ) - z)
    rw [Complex.sub_re, Complex.ofReal_re] at norm_re
    rw [reciprocalPole, norm_inv]
    exact inv_anti₀ (sub_pos.mpr left) ((sub_le_sub_left re a).trans ((le_abs_self _).trans norm_re))
  have trace (x : ℝ) : (reciprocalPole a (x : ℂ)).re = poleIntegrand a x := by
    rw [reciprocalPole, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re, poleIntegrand]
  have estimate := legendre_bernstein_real positive hρ open_U inside analytic pointwise
  simpa only [trace, legendrePoleError] using estimate

/-- Math Workspace anchor: h-1353456ed04082f3
The split error retains the separate distance and radius factors of each half. -/
theorem pole_bisection_bound {a ρL ρR : ℝ} {n : ℕ} (outside : 1 < a) (positive : 0 < n)
    (hL : 1 < ρL) (hR : 1 < ρR) (left : ρL < poleRadius (2 * a + 1))
    (right : ρR < poleRadius (2 * a - 1)) :
    |(∫ x in (-1 : ℝ)..1, poleIntegrand a x) -
      ((legendreRule n).eval (poleIntegrand (2 * a + 1)) +
        (legendreRule n).eval (poleIntegrand (2 * a - 1)))| ≤
      8 * (2 * a + 1 - bernsteinMajor ρL)⁻¹ * (ρL⁻¹) ^ (2 * n) / (1 - ρL⁻¹) +
      8 * (2 * a - 1 - bernsteinMajor ρR)⁻¹ * (ρR⁻¹) ^ (2 * n) / (1 - ρR⁻¹) := by
  rw [legendre_pole_bisection_error outside n]
  exact (abs_add_le _ _).trans (add_le_add (legendre_pole_ellipse_bound (by linarith) positive hL left)
    (legendre_pole_ellipse_bound (by linarith) positive hR right))

/-- Math Workspace anchor: h-1353456ed04082f3
With the same total number of samples the single rule has degree `4n−1` and a `4n` exponent. -/
theorem pole_same_budget {a ρ : ℝ} {n : ℕ} (positive : 0 < n) (outside : 1 < a)
    (hρ : 1 < ρ) (radius : ρ < poleRadius a) :
    (legendreRule (2 * n)).Precision legendreWeight (4 * n - 1) ∧
      |legendrePoleError (2 * n) a| ≤ 8 * (a - bernsteinMajor ρ)⁻¹ * (ρ⁻¹) ^ (4 * n) / (1 - ρ⁻¹) := by
  have nodes : 0 < 2 * n := by omega
  have twice : 2 * (2 * n) = 4 * n := by omega
  exact ⟨by simpa only [twice] using gaussianRule_precision legendreWeight nodes,
    by simpa only [twice] using legendre_pole_ellipse_bound outside nodes hρ radius⟩

end
end MathLibrary.NumericalAnalysis.Quadrature.Gaussian
