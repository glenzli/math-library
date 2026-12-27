import Mathlib.Analysis.Calculus.FDeriv.Measurable
import MathLibrary.Analysis.Area.LinearHausdorffArea
import MathLibrary.Analysis.Area.RelativeLinearImageMeasure

namespace MathLibrary.Analysis

open MeasureTheory Set
open scoped ENNReal NNReal

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The Gram Jacobian varies continuously with the underlying Euclidean linear map. -/
theorem continuous_rectangular_gram_jacobian {m n : ℕ} :
    Continuous (rectangular_gram_jacobian : (𝔼[m] →L[ℝ] 𝔼[n]) → ℝ) := by
  have hAdj : Continuous (fun A : 𝔼[m] →L[ℝ] 𝔼[n] => A.adjoint) :=
    ContinuousLinearMap.adjoint.continuous
  have hGram : Continuous (fun A : 𝔼[m] →L[ℝ] 𝔼[n] => A.adjoint.comp A) :=
    hAdj.clm_comp continuous_id
  have hEq (A : 𝔼[m] →L[ℝ] 𝔼[n]) :
      rectangular_gram_jacobian A = Real.sqrt (A.adjoint.comp A).det := by
    rw [rectangular_gram_jacobian_eq_sqrt_det_adjoint_comp, LinearMap.adjoint_eq_toCLM_adjoint]
    rfl
  rw [show (rectangular_gram_jacobian : (𝔼[m] →L[ℝ] 𝔼[n]) → ℝ) = _ from funext hEq]
  exact Real.continuous_sqrt.comp (ContinuousLinearMap.continuous_det.comp hGram)

/-- The extended nonnegative Gram Jacobian of the Fréchet derivative is Borel measurable. -/
theorem measurable_ofReal_rectangular_gram_jacobian_fderiv {m n : ℕ} (f : 𝔼[m] → 𝔼[n]) :
    Measurable (fun x => ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ f x))) :=
  ENNReal.continuous_ofReal.measurable.comp
    (continuous_rectangular_gram_jacobian.measurable.comp (measurable_fderiv ℝ f))

/-- A relative bound on the linear difference controls the two Gram Jacobians
by the source-dimensional powers of the two chord factors. -/
theorem rectangular_gram_jacobian_bounds_of_relative_linear_bound {m n : ℕ}
    {A B : 𝔼[m] →L[ℝ] 𝔼[n]} {ε : ℝ≥0} (hA : Function.Injective A) (hε : ε < 1)
    (hB : ∀ v, ‖B v - A v‖ ≤ (ε : ℝ) * ‖A v‖) :
    (↑(1 - ε : ℝ≥0) : ℝ≥0∞) ^ m * ENNReal.ofReal (rectangular_gram_jacobian A) ≤
        ENNReal.ofReal (rectangular_gram_jacobian B) ∧
      ENNReal.ofReal (rectangular_gram_jacobian B) ≤
        (↑(1 + ε : ℝ≥0) : ℝ≥0∞) ^ m * ENNReal.ofReal (rectangular_gram_jacobian A) := by
  let Q : Set 𝔼[m] := parallelepiped (EuclideanSpace.basisFun (Fin m) ℝ)
  have hVol : volume Q = 1 := (EuclideanSpace.basisFun (Fin m) ℝ).volume_parallelepiped
  have hChord : ∀ x ∈ Q, ∀ y ∈ Q, ‖B y - B x - A (y - x)‖ ≤ (ε : ℝ) * ‖A (y - x)‖ := by
    intro x _ y _
    simpa only [B.map_sub] using hB (y - x)
  have h := euclideanHausdorffMeasure_image_bounds_of_relative_linear_chord_bound
    (s := Q) (f := B) hA hε hChord m
  rw [euclidean_hausdorff_measure_image_linear_map A Q,
    euclidean_hausdorff_measure_image_linear_map B Q, hVol, mul_one, mul_one] at h
  exact h

/-- On a Borel piece, the relative chord bound controls its image measure and
the relative derivative bound controls its Jacobian integral, with the same factors. -/
theorem lintegral_jacobian_image_bounds_of_relative_linear_bound {m n : ℕ}
    {f : 𝔼[m] → 𝔼[n]} {A : 𝔼[m] →L[ℝ] 𝔼[n]} {S : Set 𝔼[m]} {ε : ℝ≥0}
    (hA : Function.Injective A) (hε : ε < 1) (hS : MeasurableSet S)
    (hChord : ∀ x ∈ S, ∀ y ∈ S, ‖f y - f x - A (y - x)‖ ≤ (ε : ℝ) * ‖A (y - x)‖)
    (hDerivative : ∀ x ∈ S, ∀ v, ‖(fderiv ℝ f x) v - A v‖ ≤ (ε : ℝ) * ‖A v‖) :
    let lower := (↑(1 - ε : ℝ≥0) : ℝ≥0∞) ^ m
    let upper := (↑(1 + ε : ℝ≥0) : ℝ≥0∞) ^ m
    let I := ∫⁻ x in S, ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ f x))
    lower * μHE[m] (f '' S) ≤ upper * I ∧ lower * I ≤ upper * μHE[m] (f '' S) := by
  let lower := (↑(1 - ε : ℝ≥0) : ℝ≥0∞) ^ m
  let upper := (↑(1 + ε : ℝ≥0) : ℝ≥0∞) ^ m
  let j := ENNReal.ofReal (rectangular_gram_jacobian A)
  let M := j * volume S
  let I := ∫⁻ x in S, ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ f x))
  let H := μHE[m] (f '' S)
  change lower * H ≤ upper * I ∧ lower * I ≤ upper * H
  have hImage : lower * M ≤ H ∧ H ≤ upper * M := by
    have h := euclideanHausdorffMeasure_image_bounds_of_relative_linear_chord_bound hA hε hChord m
    rw [euclidean_hausdorff_measure_image_linear_map] at h
    exact h
  have hInt : lower * M ≤ I ∧ I ≤ upper * M := by
    constructor
    · calc
        lower * M = ∫⁻ _ in S, lower * j := by
          rw [setLIntegral_const]
          exact (mul_assoc _ _ _).symm
        _ ≤ I := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hS] with x hx
          exact (rectangular_gram_jacobian_bounds_of_relative_linear_bound hA hε
            (hDerivative x hx)).1
    · calc
        I ≤ ∫⁻ _ in S, upper * j := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hS] with x hx
          exact (rectangular_gram_jacobian_bounds_of_relative_linear_bound hA hε
            (hDerivative x hx)).2
        _ = upper * M := by
          rw [setLIntegral_const]
          exact mul_assoc _ _ _
  constructor
  · calc
      lower * H ≤ lower * (upper * M) := by gcongr; exact hImage.2
      _ = upper * (lower * M) := mul_left_comm _ _ _
      _ ≤ upper * I := by gcongr; exact hInt.1
  · calc
      lower * I ≤ lower * (upper * M) := by gcongr; exact hInt.2
      _ = upper * (lower * M) := mul_left_comm _ _ _
      _ ≤ upper * H := by gcongr; exact hImage.1

end MathLibrary.Analysis
