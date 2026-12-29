import MathLibrary.GeometricMeasureTheory.NormalTubeDilation.TubeCurvatureSymmetric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # Exact polynomial integrals for the normal tube Jacobian -/

open MeasureTheory
open scoped BigOperators

namespace MathLibrary.GeometricMeasureTheory

/-- Expanding the actual principal stretch factors gives the elementary
symmetric coefficients, with each degree counted once. -/
theorem short_normal_product_eq_symmetric_sum {m : ℕ} (κ : Fin m → ℝ) (t : ℝ) :
    (∏ i, (1 + t * κ i)) =
      ∑ j ∈ Finset.range (m + 1), t ^ j * (Finset.univ.val.map κ).esymm j := by
  rw [Finset.prod_one_add, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.esymm_map_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]

/-- For any oriented interval, integrate the actual principal-factor
polynomial term by term against real Lebesgue measure. -/
theorem short_normal_intervalIntegral_product {m : ℕ} (κ : Fin m → ℝ) (a b : ℝ) :
    (∫ t in a..b, ∏ i, (1 + t * κ i)) = ∑ j ∈ Finset.range (m + 1),
      ((b ^ (j + 1) - a ^ (j + 1)) / ((j : ℝ) + 1)) * (Finset.univ.val.map κ).esymm j := by
  simp_rw [short_normal_product_eq_symmetric_sum κ]
  rw [intervalIntegral.integral_finset_sum]
  · simp only [intervalIntegral.integral_mul_const, integral_pow]
  · intro j _
    exact ((continuous_id.pow j).mul continuous_const).intervalIntegrable a b

/-- The positive side retains all curvature degrees. -/
theorem short_normal_integral_product_positive {m : ℕ} (κ : Fin m → ℝ) (ε : ℝ) :
    (∫ t in 0..ε, ∏ i, (1 + t * κ i)) = ∑ j ∈ Finset.range (m + 1),
      ε ^ (j + 1) / ((j : ℝ) + 1) * (Finset.univ.val.map κ).esymm j := by
  rw [short_normal_intervalIntegral_product]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]

/-- The negative side multiplies the degree-`j` term by `(-1)^j`. -/
theorem short_normal_integral_product_negative {m : ℕ} (κ : Fin m → ℝ) (ε : ℝ) :
    (∫ t in (-ε)..0, ∏ i, (1 + t * κ i)) = ∑ j ∈ Finset.range (m + 1),
      ((-1 : ℝ) ^ j * ε ^ (j + 1) / ((j : ℝ) + 1)) * (Finset.univ.val.map κ).esymm j := by
  rw [short_normal_intervalIntegral_product]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zero_pow (Nat.succ_ne_zero j), zero_sub, show -ε = (-1 : ℝ) * ε by ring,
    mul_pow, pow_succ (-1 : ℝ) j]
  ring

/-- On the symmetric interval precisely the even degrees survive. -/
theorem short_normal_integral_product_symmetric {m : ℕ} (κ : Fin m → ℝ) (ε : ℝ) :
    (∫ t in (-ε)..ε, ∏ i, (1 + t * κ i)) =
      ∑ j ∈ (Finset.range (m + 1)).filter Even,
        (2 * ε ^ (j + 1) / ((j : ℝ) + 1)) * (Finset.univ.val.map κ).esymm j := by
  rw [short_normal_intervalIntegral_product, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : Even j
  · have hj' : Odd (j + 1) := Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hj)
    rw [if_pos hj, hj'.neg_pow]
    ring
  · have hj' : Even (j + 1) := Nat.even_add_one.mpr hj
    rw [if_neg hj, hj'.neg_pow]
    simp

/-- The same termwise integral in the intrinsic shape-operator coefficients. -/
theorem short_normal_integral_product_symmetric_shape
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {S : V →ₗ[ℝ] V} (hS : S.IsSymmetric) {m : ℕ} (hm : Module.finrank ℝ V = m) (ε : ℝ) :
    (∫ t in (-ε)..ε, ∏ i, (1 + t * hS.eigenvalues hm i)) =
      ∑ j ∈ (Finset.range (m + 1)).filter Even,
        (2 * ε ^ (j + 1) / ((j : ℝ) + 1)) * tubeCurvatureSigma S j := by
  simpa only [tube_curvature_sigma_eq_principal_curvatures hS hm] using
    short_normal_integral_product_symmetric (hS.eigenvalues hm) ε

/-- The outer integral commutes with the finite weighted sum once its
curvature coefficients are integrable for the given measure. -/
theorem short_normal_integral_curvature_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ℕ) (factor : ℕ → ℝ) (curvature : ℕ → X → ℝ)
    (hInt : ∀ j ∈ s, Integrable (curvature j) μ) :
    (∫ x, ∑ j ∈ s, factor j * curvature j x ∂μ) =
      ∑ j ∈ s, factor j * ∫ x, curvature j x ∂μ := by
  rw [MeasureTheory.integral_finset_sum s (fun j hj => (hInt j hj).const_mul (factor j))]
  simp only [MeasureTheory.integral_const_mul]

end MathLibrary.GeometricMeasureTheory
