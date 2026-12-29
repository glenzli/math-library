import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Metric Set
open scoped ENNReal

local notation "E[" m "]" => EuclideanSpace ℝ (Fin (m + 1))
local notation "S[" m "]" => sphere (0 : E[m]) 1
local notation "σ[" m "]" => Measure.toSphere (volume : Measure E[m])

/-- A positive radial function of the form `1 + u`, with continuous nonconstant
height of mean zero, has strict power-moment excess on the actual unit sphere.
The normalized average is taken with respect to the spherical measure of
Euclidean Lebesgue measure.

Math Workspace anchor: h-a5cf2b21703d8920
-/
theorem radial_toSphere_jensen_strict {m : ℕ} (hd : 2 ≤ m + 1) (u : S[m] → ℝ)
    (hu : Continuous u) (hNonconstant : ∃ x y, u x ≠ u y) (hPositive : ∀ x, 0 < 1 + u x)
    (hMean : (∫ x, u x ∂σ[m]) = 0) :
    σ[m].real univ < ∫ x, (1 + u x) ^ (m + 1) ∂σ[m] := by
  let μ := σ[m]
  let r (x : S[m]) : ℝ := 1 + u x
  letI : NeZero μ := ⟨Measure.toSphere_ne_zero _⟩
  have hArea : 0 < μ.real univ := measureReal_univ_pos
  have hSupport (f : S[m] → ℝ) : HasCompactSupport f := (isClosed_tsupport f).isCompact
  have hR : Continuous r := continuous_const.add hu
  have hPow : Continuous (fun x => r x ^ (m + 1)) := hR.pow _
  have hRInt : Integrable r μ := hR.integrable_of_hasCompactSupport (hSupport _)
  have hPowInt : Integrable (fun x => r x ^ (m + 1)) μ := hPow.integrable_of_hasCompactSupport (hSupport _)
  have hIntegral : (∫ x, r x ∂μ) = μ.real univ := by
    change (∫ x, 1 + u x ∂μ) = μ.real univ
    change (∫ x, u x ∂μ) = 0 at hMean
    rw [integral_add (integrable_const _) (hu.integrable_of_hasCompactSupport (hSupport _)),
      integral_const, hMean, smul_eq_mul, mul_one, add_zero]
  have hAverage : (⨍ x, r x ∂μ) = 1 := by
    rw [average_eq, hIntegral, smul_eq_mul, inv_mul_cancel₀ hArea.ne']
  obtain hConst | hStrict := (strictConvexOn_pow hd).ae_eq_const_or_map_average_lt
    ((continuous_id.pow (m + 1)).continuousOn) isClosed_Ici
    (Eventually.of_forall fun x => (hPositive x).le) hRInt hPowInt
  · have hEq := Measure.eq_of_ae_eq hConst hR continuous_const
    obtain ⟨x, y, hxy⟩ := hNonconstant
    exact (hxy (add_left_cancel ((congrFun hEq x).trans (congrFun hEq y).symm))).elim
  · rw [hAverage, one_pow, average_eq, smul_eq_mul] at hStrict
    have hScaled := mul_lt_mul_of_pos_left hStrict hArea
    rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hArea.ne', one_mul] at hScaled

end MathLibrary.GeometricMeasureTheory
