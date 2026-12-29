import MathLibrary.GeometricMeasureTheory.FractionalBVIsotropicLimit.FractionalBVIsotropicLimit
import MathLibrary.GeometricMeasureTheory.FractionalEuclideanPerimeter.FractionalEuclideanPerimeter
import MathLibrary.GeometricMeasureTheory.FractionalEuclideanPerimeter.BVVectorTestPerimeter

/-! # The local limit of the true fractional perimeter -/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" m "]" => EuclideanSpace ℝ (Fin (m + 1))
local notation "χ[" E "]" => Set.indicator E (fun _ => (1 : ℝ))

/-- A set of finite volume whose indicator has a finite-variation gradient
has finite fractional perimeter at every exponent between zero and one. -/
theorem euclidean_fractional_perimeter_is_finite {m : ℕ} {E : Set 𝔼[m]}
    (hE : MeasurableSet E) (hVolume : volume E ≠ ∞)
    (D : VectorMeasure 𝔼[m] 𝔼[m]) (hFinite : D.variation univ ≠ ∞)
    (hDerivative : HasBVDistributionalGradient χ[E] D) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    euclideanFractionalPerimeter m s E ≠ ∞ := by
  have hu : Integrable χ[E] volume := (integrableOn_const hVolume).integrable_indicator hE
  have hSeminorm := (euclidean_fractional_seminorm_finite_and_scaled_eq_radial hu hs
    (fun θ _ hr => bv_fractional_difference_quotient_le_gradient_mass hu D hFinite hDerivative θ hr.1)).1
  intro hInfinite
  apply hSeminorm
  rw [euclidean_slobodeckij_indicator_eq_two_perimeter s hE, hInfinite, ENNReal.mul_top (by norm_num)]

/-- For a set of finite volume and finite perimeter, the normalized
fractional perimeter tends to the actual ordinary vector-test perimeter
times the volume of the codimension-one Euclidean unit ball.

Math Workspace anchor: h-e42591413dad8ebc
-/
theorem tendsto_scaled_euclidean_fractional_perimeter {m : ℕ} {E : Set 𝔼[m]}
    (hE : MeasurableSet E) (hVolume : volume E ≠ ∞)
    (D : VectorMeasure 𝔼[m] 𝔼[m]) (hFinite : D.variation univ ≠ ∞)
    (hDerivative : HasBVDistributionalGradient χ[E] D) :
    Tendsto (fun s : ℝ => (1 - s) * (euclideanFractionalPerimeter m s E).toReal) (𝓝[<] (1 : ℝ))
      (𝓝 ((volume : Measure (EuclideanSpace ℝ (Fin m))).real (ball 0 1) * (bvEuclideanPerimeter E).toReal)) := by
  have hu : Integrable χ[E] volume := (integrableOn_const hVolume).integrable_indicator hE
  let ω := (volume : Measure (EuclideanSpace ℝ (Fin m))).real (ball 0 1)
  have hHalf := (tendsto_scaled_euclidean_slobodeckij_bv hu D hFinite hDerivative).const_mul (1 / 2 : ℝ)
  have hPerimeter := bv_euclidean_perimeter_eq_gradient_variation hE D hFinite hDerivative
  have hTarget : (1 / 2 : ℝ) * (2 * ω * D.variation.real univ) =
      ω * (bvEuclideanPerimeter E).toReal := by
    rw [hPerimeter, MeasureTheory.measureReal_def]
    ring
  change Tendsto _ _ (𝓝 ((1 / 2 : ℝ) * (2 * ω * D.variation.real univ))) at hHalf
  rw [hTarget] at hHalf
  refine hHalf.congr' (Eventually.of_forall fun s => ?_)
  have hDouble : (euclideanSlobodeckijSeminorm m s χ[E]).toReal =
      2 * (euclideanFractionalPerimeter m s E).toReal := by
    rw [euclidean_slobodeckij_indicator_eq_two_perimeter s hE, ENNReal.toReal_mul]
    norm_num
  change (1 / 2 : ℝ) * ((1 - s) * (euclideanSlobodeckijSeminorm m s χ[E]).toReal) =
    (1 - s) * (euclideanFractionalPerimeter m s E).toReal
  rw [hDouble]
  ring

end MathLibrary.GeometricMeasureTheory
