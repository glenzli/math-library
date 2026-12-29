import MathLibrary.NumericalAnalysis.Quadrature.Gaussian.Legendre.Reference
import MathLibrary.NumericalAnalysis.Quadrature.Gaussian.Centroid.OnePoint
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Polynomial.Div

/-! # Gauss–Legendre error for a reciprocal with a real pole outside the interval -/

open Finset MeasureTheory Polynomial Set intervalIntegral

namespace MathLibrary.NumericalAnalysis.Quadrature.Gaussian

noncomputable section

private abbrev legendreMonic (n : ℕ) := orthogonalPolynomial legendreWeight n
private abbrev referenceRule (n : ℕ) := gaussianRule legendreWeight n

/-- The real integrand with pole at `a`. -/
def poleIntegrand (a x : ℝ) : ℝ := (a - x)⁻¹

/-- Exact integral minus the actual Gauss–Legendre point-value rule. -/
def legendrePoleError (n : ℕ) (a : ℝ) : ℝ :=
  (∫ x in (-1 : ℝ)..(1 : ℝ), poleIntegrand a x) - (referenceRule n).eval (poleIntegrand a)

private theorem legendre_at_pole_pos (n : ℕ) {a : ℝ} (outside : 1 < a) :
    0 < (legendreMonic n).eval a := by
  unfold legendreMonic
  rw [← gaussianRule_nodal legendreWeight n, Rule.nodal, Lagrange.eval_nodal]
  apply prod_pos
  intro i _
  exact sub_pos.mpr ((gaussianNodes_interior legendreWeight i).2.trans outside)

private def poleNumerator (n : ℕ) (a : ℝ) : ℝ[X] :=
  1 - C (((legendreMonic n).eval a ^ 2)⁻¹) * (legendreMonic n) ^ 2

private def polePolynomial (n : ℕ) (a : ℝ) : ℝ[X] :=
  -(poleNumerator n a /ₘ (X - C a))

private theorem polePolynomial_degree (n : ℕ) (a : ℝ) :
    (polePolynomial n a).natDegree ≤ 2 * n - 1 := by
  have monic := orthogonalPolynomial_spec legendreWeight n
  have pdeg : (legendreMonic n).natDegree = n := monic.natDegree
  have powdeg : ((legendreMonic n) ^ 2).natDegree = 2 * n := by
    rw [monic.monic.natDegree_pow, pdeg]
  have numerator : (poleNumerator n a).natDegree ≤ 2 * n := by
    unfold poleNumerator
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · simp
    · exact natDegree_mul_le.trans (by rw [natDegree_C, zero_add, powdeg])
  rw [polePolynomial, natDegree_neg, natDegree_divByMonic _ (monic_X_sub_C a), natDegree_X_sub_C]
  exact Nat.sub_le_sub_right numerator _

private theorem polePolynomial_value {n : ℕ} {a x : ℝ} (outside : 1 < a) (hx : x ≤ 1) :
    (polePolynomial n a).eval x =
      (1 - (legendreMonic n).eval x ^ 2 / (legendreMonic n).eval a ^ 2) / (a - x) := by
  have hP : (legendreMonic n).eval a ≠ 0 := (legendre_at_pole_pos n outside).ne'
  have zero : IsRoot (poleNumerator n a) a := by
    rw [IsRoot, poleNumerator, eval_sub, eval_one, eval_mul, eval_C, eval_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hP), sub_self]
  have divides := mul_divByMonic_eq_iff_isRoot.mpr zero
  have at_x := congrArg (eval x) divides
  simp only [eval_mul, eval_sub, eval_X, eval_C, poleNumerator, eval_one, eval_pow] at at_x
  rw [polePolynomial, eval_neg, poleNumerator]
  apply (eq_div_iff (sub_pos.mpr (hx.trans_lt outside)).ne').mpr
  rw [div_eq_mul_inv, mul_comm ((legendreMonic n).eval x ^ 2)]
  linear_combination at_x

private theorem pole_continuousOn {a : ℝ} (outside : 1 < a) :
    ContinuousOn (poleIntegrand a) (Icc (-1 : ℝ) 1) :=
  (continuous_const.sub continuous_id).continuousOn.inv₀
    (fun _ hx => (sub_pos.mpr (hx.2.trans_lt outside)).ne')

private def poleRemainder (n : ℕ) (a x : ℝ) : ℝ :=
  (legendreMonic n).eval x ^ 2 / (a - x)

private theorem remainder_continuousOn (n : ℕ) {a : ℝ} (outside : 1 < a) :
    ContinuousOn (poleRemainder n a) (Icc (-1 : ℝ) 1) :=
  (legendreMonic n).continuous.continuousOn.pow 2 |>.div
    (continuous_const.sub continuous_id).continuousOn
    (fun _ hx => (sub_pos.mpr (hx.2.trans_lt outside)).ne')

/-- Math Workspace anchor: h-d317dbe880636d2b
The exact signed quadrature error is the integral of the squared-nodal remainder. -/
theorem legendre_pole_error_identity {n : ℕ} (positive : 0 < n) {a : ℝ} (outside : 1 < a) :
    legendrePoleError n a =
      (∫ x in (-1 : ℝ)..(1 : ℝ), (legendreMonic n).eval x ^ 2 / (a - x)) /
        (legendreMonic n).eval a ^ 2 := by
  let p := polePolynomial n a
  have interval : (-1 : ℝ) ≤ 1 := by norm_num
  have exactness := (gaussianRule_precision legendreWeight positive).1 p (polePolynomial_degree n a)
  have sample : (referenceRule n).eval (poleIntegrand a) = (referenceRule n).eval p.eval := by
    simp only [Rule.eval]
    apply sum_congr rfl
    intro i _
    have located := gaussianNodes_interior legendreWeight i
    have root : (legendreMonic n).eval ((referenceRule n).nodes i) = 0 := by
      unfold legendreMonic
      rw [← gaussianRule_nodal legendreWeight n, Rule.nodal_vanishes]
    rw [show p.eval ((referenceRule n).nodes i) =
        (1 - (legendreMonic n).eval ((referenceRule n).nodes i) ^ 2 /
          (legendreMonic n).eval a ^ 2) / (a - (referenceRule n).nodes i) from
          polePolynomial_value outside located.2.le, root]
    simp [poleIntegrand, one_div]
  rw [legendrePoleError, sample, exactness, polynomialIntegral_unit (by norm_num : (-1 : ℝ) < 1),
    ← intervalIntegral.integral_sub ((pole_continuousOn outside).intervalIntegrable_of_Icc interval)
      (p.continuous.intervalIntegrable _ _), ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le interval] at hx
  change poleIntegrand a x - p.eval x = (legendreMonic n).eval x ^ 2 /
    (a - x) / (legendreMonic n).eval a ^ 2
  rw [show p.eval x = (1 - (legendreMonic n).eval x ^ 2 / (legendreMonic n).eval a ^ 2) / (a - x) from
    polePolynomial_value outside hx.2]
  unfold poleIntegrand
  field_simp [(sub_pos.mpr (hx.2.trans_lt outside)).ne',
    (legendre_at_pole_pos n outside).ne']
  ring

/-- Math Workspace anchor: h-d317dbe880636d2b
The integral identity gives both original bounds involving the squared polynomial norm. -/
theorem legendre_pole_error_bounds {n : ℕ} (positive : 0 < n) {a : ℝ} (outside : 1 < a) :
    (∫ x in (-1 : ℝ)..(1 : ℝ), (legendreMonic n).eval x ^ 2) /
      ((a + 1) * (legendreMonic n).eval a ^ 2) ≤ legendrePoleError n a ∧
    legendrePoleError n a ≤ (∫ x in (-1 : ℝ)..(1 : ℝ), (legendreMonic n).eval x ^ 2) /
      ((a - 1) * (legendreMonic n).eval a ^ 2) := by
  let P := legendreMonic n
  have interval : (-1 : ℝ) ≤ 1 := by norm_num
  have hR := (remainder_continuousOn n outside).intervalIntegrable_of_Icc (μ := volume) interval
  have hP := (P.continuous.pow 2).intervalIntegrable (μ := volume) (-1) 1
  have lower :
      (∫ x in (-1 : ℝ)..(1 : ℝ), P.eval x ^ 2 / (a + 1)) ≤
        ∫ x in (-1 : ℝ)..(1 : ℝ), poleRemainder n a x := by
    apply intervalIntegral.integral_mono_on interval (hP.div_const _) hR
    intro x hx
    change P.eval x ^ 2 / (a + 1) ≤ P.eval x ^ 2 / (a - x)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr (hx.2.trans_lt outside)) (by linarith [hx.1])
  have upper :
      (∫ x in (-1 : ℝ)..(1 : ℝ), poleRemainder n a x) ≤
        ∫ x in (-1 : ℝ)..(1 : ℝ), P.eval x ^ 2 / (a - 1) := by
    apply intervalIntegral.integral_mono_on interval hR (hP.div_const _)
    intro x hx
    change P.eval x ^ 2 / (a - x) ≤ P.eval x ^ 2 / (a - 1)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr outside) (sub_le_sub_left hx.2 _)
  rw [legendre_pole_error_identity positive outside]
  constructor
  · have estimate := div_le_div_of_nonneg_right lower (sq_nonneg (P.eval a))
    simpa only [intervalIntegral.integral_div, div_div, poleRemainder, P] using estimate
  · have estimate := div_le_div_of_nonneg_right upper (sq_nonneg (P.eval a))
    simpa only [intervalIntegral.integral_div, div_div, poleRemainder, P] using estimate

/-- Math Workspace anchor: h-d317dbe880636d2b
The true error for the reciprocal at an exterior pole is strictly positive. -/
theorem legendre_pole_error_positive {n : ℕ} (positive : 0 < n) {a : ℝ} (outside : 1 < a) :
    0 < legendrePoleError n a := by
  have sq := ((referenceRule n).square_obstruction legendreWeight).2.2
  rw [gaussianRule_nodal, polynomialIntegral_unit (by norm_num : (-1 : ℝ) < 1)] at sq
  have numerator : 0 < ∫ x in (-1 : ℝ)..(1 : ℝ), (legendreMonic n).eval x ^ 2 := by
    simpa only [eval_pow] using sq
  have denom : 0 < (a + 1) * (legendreMonic n).eval a ^ 2 :=
    mul_pos (by linarith) (pow_pos (legendre_at_pole_pos n outside) _)
  exact (div_pos numerator denom).trans_le (legendre_pole_error_bounds positive outside).1

/-- Math Workspace anchor: h-d317dbe880636d2b
The ellipse's right endpoint lies before the real pole exactly below the stated radius. -/
theorem ellipse_parameter_below_pole {a ρ : ℝ} (outside : 1 < a) (radius : 1 < ρ) :
    (ρ + ρ⁻¹) / 2 < a ↔ ρ < a + Real.sqrt (a ^ 2 - 1) := by
  let s := Real.sqrt (a ^ 2 - 1)
  have asq : 0 ≤ a ^ 2 - 1 := by nlinarith
  have ssq : s ^ 2 = a ^ 2 - 1 := Real.sq_sqrt asq
  have s_pos : 0 ≤ s := Real.sqrt_nonneg _
  have initial : a - 1 < s := by
    by_contra! h
    have prod := mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ a - 1 + s)
    nlinarith
  have rp : 0 < ρ := zero_lt_one.trans radius
  have lpos : 0 < ρ - (a - s) := by linarith
  have numerator : ρ * ((ρ + ρ⁻¹) / 2 - a) =
      (ρ - (a - s)) * (ρ - (a + s)) / 2 := by
    have cancel := mul_inv_cancel₀ rp.ne'
    linear_combination cancel / 2 + ssq / 2
  constructor
  · intro h
    have sign : ρ * ((ρ + ρ⁻¹) / 2 - a) < 0 := mul_neg_of_pos_of_neg rp (sub_neg.mpr h)
    rw [numerator] at sign
    exact sub_neg.mp (neg_of_mul_neg_right (neg_of_div_neg_left sign (by norm_num)) lpos.le)
  · intro h
    apply sub_neg.mp
    apply neg_of_mul_neg_right _ rp.le
    rw [numerator]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg lpos (sub_neg.mpr h)) (by norm_num)

private theorem direct_pole_integral {a : ℝ} (outside : 1 < a) :
    (∫ x in (-1 : ℝ)..(1 : ℝ), poleIntegrand a x) =
      Real.log ((a + 1) / (a - 1)) := by
  unfold poleIntegrand
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹),
    integral_inv_of_pos (sub_pos.mpr outside) (by linarith)]
  ring_nf

private theorem legendre_one_centroid : weightedCentroid legendreWeight = 0 := by
  have moment : polynomialIntegral legendreWeight X = 0 := by
    rw [polynomialIntegral_unit (by norm_num : (-1 : ℝ) < 1)]
    simp only [eval_X]
    norm_num [integral_id]
  rw [weightedCentroid, moment, zero_div]

/-- Math Workspace anchor: h-e791deaa6274c360
The one-node rule has node zero and weight two. -/
theorem legendre_one_node_weight :
    (referenceRule 1).nodes 0 = 0 ∧ (referenceRule 1).weights 0 = 2 := by
  obtain ⟨node, weight⟩ := gaussianOne_centroid legendreWeight
  rw [legendre_one_centroid] at node
  rw [polynomialIntegral_unit (by norm_num : (-1 : ℝ) < 1)] at weight
  simp only [eval_one] at weight
  refine ⟨node, ?_⟩
  norm_num at weight ⊢
  exact weight

/-- Math Workspace anchor: h-e791deaa6274c360
The monic polynomial for the one-node rule is the identity. -/
theorem legendre_one_monic_polynomial : legendreMonic 1 = X := by
  unfold legendreMonic
  rw [gaussianOne_polynomial, legendre_one_centroid, map_zero, sub_zero]

/-- Math Workspace anchor: h-fa54813e1068a7fd
Direct integration and the one Gauss–Legendre node give the stated logarithmic error. -/
theorem legendre_one_pole_error {a : ℝ} (outside : 1 < a) :
    legendrePoleError 1 a = Real.log ((a + 1) / (a - 1)) - 2 / a := by
  obtain ⟨node, weight⟩ := legendre_one_node_weight
  rw [legendrePoleError, direct_pole_integral outside, Rule.eval, Fin.sum_univ_one, node, weight]
  simp [poleIntegrand, div_eq_mul_inv]

/-- Math Workspace anchor: h-e791deaa6274c360
The squared-node expression gives the same answer by direct polynomial division. -/
theorem legendre_one_pole_remainder {a : ℝ} (outside : 1 < a) :
    (∫ x in (-1 : ℝ)..(1 : ℝ), x ^ 2 / (a - x)) / a ^ 2 =
      Real.log ((a + 1) / (a - 1)) - 2 / a := by
  have reciprocal := (pole_continuousOn outside).intervalIntegrable_of_Icc (μ := volume) (by norm_num)
  have constant : IntervalIntegrable (fun _ : ℝ => a) volume (-1) 1 := intervalIntegral.intervalIntegrable_const
  have linear : IntervalIntegrable (fun x : ℝ => x) volume (-1) 1 := continuous_id.intervalIntegrable _ _
  have division : (∫ x in (-1 : ℝ)..(1 : ℝ), x ^ 2 / (a - x)) =
      ∫ x in (-1 : ℝ)..(1 : ℝ), a ^ 2 * poleIntegrand a x - a - x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    unfold poleIntegrand
    field_simp [(sub_pos.mpr (hx.2.trans_lt outside)).ne']
    ring
  rw [division, intervalIntegral.integral_sub ((reciprocal.const_mul _).sub constant) linear,
    intervalIntegral.integral_sub (reciprocal.const_mul _) constant,
    intervalIntegral.integral_const_mul, direct_pole_integral outside]
  have hlinear : (∫ x in (-1 : ℝ)..(1 : ℝ), x) = 0 := by
    norm_num [integral_id]
  rw [hlinear, intervalIntegral.integral_const]
  simp only [sub_neg_eq_add, smul_eq_mul, sub_zero]
  field_simp [(show 0 < a by linarith).ne']
  ring

/-- Math Workspace anchor: h-e791deaa6274c360
The example's exact formula specializes to the same positive one-node error. -/
theorem legendre_one_pole_agreement {a : ℝ} (outside : 1 < a) :
    legendrePoleError 1 a = (∫ x in (-1 : ℝ)..(1 : ℝ), x ^ 2 / (a - x)) / a ^ 2 ∧
      0 < Real.log ((a + 1) / (a - 1)) - 2 / a := by
  constructor
  · rw [legendre_pole_error_identity (by decide) outside, legendre_one_monic_polynomial]
    simp only [eval_X]
  · rw [← legendre_one_pole_error outside]
    exact legendre_pole_error_positive (by decide) outside

end

end MathLibrary.NumericalAnalysis.Quadrature.Gaussian
