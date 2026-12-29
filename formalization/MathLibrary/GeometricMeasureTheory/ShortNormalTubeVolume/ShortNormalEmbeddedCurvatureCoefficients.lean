import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalEmbeddedShape
import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalAmbientDeterminant
import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalJacobian
import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalCurvaturePolynomial
import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalPolynomial

/-! # The ambient normal determinant has the intrinsic curvature coefficients -/

open Polynomial
open scoped BigOperators

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "P[" m "]" => EuclideanSpace ℝ (Fin m)
local notation "E[" m "]" => EuclideanSpace ℝ (Fin (m + 1))

variable {m : ℕ} {M : Set (E[m])} {ν : M → E[m]} {x : M}

/-- The ambient determinant polynomial has exactly the elementary
symmetric coefficients of the chart's genuine tangent shape. -/
theorem short_normal_chart_ambient_curvaturePolynomial_eq
    (c : ShortNormalEmbeddedChart m M ν x) (hν : Continuous ν) (hunit : ∀ y, ‖ν y‖ = 1)
    (e : (P[m] × ℝ) ≃L[ℝ] E[m])
    (he : (e : (P[m] × ℝ) →L[ℝ] E[m]) =
      shortNormalChartDerivative (fderiv ℝ c.position c.center) (c.normal c.center)) :
    shortNormalCurvaturePolynomial (shortNormalChartAmbientShape c e) =
      ∑ j ∈ Finset.range (m + 1),
        Polynomial.C (tubeCurvatureSigma (c.shape hν hunit) j) * (Polynomial.X : ℝ[X]) ^ j := by
  apply Polynomial.funext
  intro t
  rw [eval_shortNormalCurvaturePolynomial,
    short_normal_chart_ambient_det_eq_tangent c e he (c.shape_compatible hν hunit),
    det_short_normal_shape_eq_prod (c.shape_symmetric hν hunit) (c.tangent_finrank hν hunit),
    short_normal_product_eq_symmetric_sum, Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← tube_curvature_sigma_eq_principal_curvatures (c.shape_symmetric hν hunit)
    (c.tangent_finrank hν hunit) j]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact mul_comm _ _

theorem short_normal_chart_ambient_curvaturePolynomial_coeff
    (c : ShortNormalEmbeddedChart m M ν x) (hν : Continuous ν) (hunit : ∀ y, ‖ν y‖ = 1)
    (e : (P[m] × ℝ) ≃L[ℝ] E[m])
    (he : (e : (P[m] × ℝ) →L[ℝ] E[m]) =
      shortNormalChartDerivative (fderiv ℝ c.position c.center) (c.normal c.center))
    {j : ℕ} (hj : j ≤ m) :
    (shortNormalCurvaturePolynomial (shortNormalChartAmbientShape c e)).coeff j =
      tubeCurvatureSigma (c.shape hν hunit) j := by
  rw [short_normal_chart_ambient_curvaturePolynomial_eq c hν hunit e he]
  simp [Polynomial.finset_sum_coeff, hj]

theorem short_normal_chart_ambient_curvaturePolynomial_eval_coeff_sum
    (c : ShortNormalEmbeddedChart m M ν x) (hν : Continuous ν) (hunit : ∀ y, ‖ν y‖ = 1)
    (e : (P[m] × ℝ) ≃L[ℝ] E[m])
    (he : (e : (P[m] × ℝ) →L[ℝ] E[m]) =
      shortNormalChartDerivative (fderiv ℝ c.position c.center) (c.normal c.center)) (t : ℝ) :
    (shortNormalCurvaturePolynomial (shortNormalChartAmbientShape c e)).eval t =
      ∑ j ∈ Finset.range (m + 1),
        (shortNormalCurvaturePolynomial (shortNormalChartAmbientShape c e)).coeff j * t ^ j := by
  calc
    _ = ∑ j ∈ Finset.range (m + 1), tubeCurvatureSigma (c.shape hν hunit) j * t ^ j := by
      rw [short_normal_chart_ambient_curvaturePolynomial_eq c hν hunit e he, Polynomial.eval_finset_sum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    _ = _ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [short_normal_chart_ambient_curvaturePolynomial_coeff c hν hunit e he
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

end MathLibrary.GeometricMeasureTheory
