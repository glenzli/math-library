import MathLibrary.GeometricMeasureTheory.FractionalBVIsotropicLimit.FractionalBVNormalizedIntegral
import MathLibrary.GeometricMeasureTheory.FractionalBVIsotropicLimit.BVIsotropicNormalization

/-! # The isotropic fractional variation limit for Euclidean BV functions -/

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" m "]" => EuclideanSpace ℝ (Fin (m + 1))
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m]) 1

/-- The actual Euclidean Slobodeckij seminorm has the normalized BV limit.
The dimensional factor is twice the volume of the actual codimension-one
Euclidean unit ball.

Math Workspace anchor: h-2b69a69bd03cda18
-/
theorem tendsto_scaled_euclidean_slobodeckij_bv {m : ℕ} {u : 𝔼[m] → ℝ} (hu : Integrable u)
    (D : VectorMeasure 𝔼[m] 𝔼[m]) (hFinite : D.variation univ ≠ ∞)
    (hDerivative : HasBVDistributionalGradient u D) :
    Tendsto (fun s : ℝ => (1 - s) * (euclideanSlobodeckijSeminorm m s u).toReal) (𝓝[<] 1)
      (𝓝 (2 * (volume : Measure (EuclideanSpace ℝ (Fin m))).real (ball 0 1) *
        D.variation.real univ)) := by
  obtain ⟨G, _, _, _, hUnit, hWeighted⟩ :=
    tendsto_fractional_weighted_bv hu (integrable_const (1 : ℝ)) D hFinite hDerivative
  have hCoeff :
      (∫ x, fractionalAngularNormalCoefficient (fun _ : 𝕊[m] => (1 : ℝ)) (G x) ∂D.variation) =
        2 * (volume : Measure (EuclideanSpace ℝ (Fin m))).real (ball 0 1) * D.variation.real univ := by
    calc
      _ = ∫ _ : 𝔼[m], 2 * (volume : Measure (EuclideanSpace ℝ (Fin m))).real (ball 0 1) ∂D.variation := by
        refine integral_congr_ae (hUnit.mono fun x hx => ?_)
        simp only [fractionalAngularNormalCoefficient, one_mul]
        exact bv_isotropic_angular_normalization m (G x) hx
      _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]
  rw [hCoeff] at hWeighted
  refine hWeighted.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
  exact (euclidean_fractional_seminorm_finite_and_scaled_eq_radial hu hs
    (fun θ _ hr => bv_fractional_difference_quotient_le_gradient_mass hu D hFinite hDerivative θ hr.1)).2.symm

end MathLibrary.GeometricMeasureTheory
