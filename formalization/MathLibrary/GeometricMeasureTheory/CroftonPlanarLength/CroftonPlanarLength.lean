import MathLibrary.GeometricMeasureTheory.CroftonFixedDirection.CroftonFixedDirection
import MathLibrary.GeometricMeasureTheory.CroftonPlanarLength.CroftonJointMeasurability
import MathLibrary.GeometricMeasureTheory.Crofton.CroftonAngularTonelli

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Real

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Length" => (normalizedHausdorffMeasure 1 : Measure Plane)

private theorem crofton_half_mul_two : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
  rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by simp)]

/-- Integrating the exact weighted fixed-direction formula over the half turn. -/
theorem crofton_planar_iterated_weighted {E : Set Plane} (hE : MeasurableSet E)
    (hRect : countablyEuclideanRectifiable 1 E)
    (hLoc : ∀ K : Set Plane, IsCompact K → Length (E ∩ K) < ∞)
    {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ θ in Ico 0 π, ∫⁻ t, crofton_weighted_count E g (crofton_normal θ) t) =
      2 * ∫⁻ x in E, g x ∂Length := by
  letI : IsFiniteMeasureOnCompacts ((Length).restrict E) :=
    ⟨fun K hK => by rw [Measure.restrict_apply hK.measurableSet, inter_comm]; exact hLoc K hK⟩
  obtain ⟨τ, hτ, hTang, hFixed⟩ := crofton_fixed_direction_weighted hE hRect hLoc
  calc
    _ = ∫⁻ θ in Ico 0 π, ∫⁻ x in E,
          g x * ENNReal.ofReal |crofton_projection (crofton_normal θ) (τ x)| ∂Length :=
      lintegral_congr fun θ => (hFixed g hg (crofton_normal θ)).2
    _ = _ := crofton_weighted_tangent_angular_average ((Length).restrict E) hτ
      (hTang.mono fun _ hx => hx.1) hg

theorem crofton_planar_iterated_count_twice_length {E : Set Plane} (hE : MeasurableSet E)
    (hRect : countablyEuclideanRectifiable 1 E)
    (hLoc : ∀ K : Set Plane, IsCompact K → Length (E ∩ K) < ∞) :
    (∫⁻ θ in Ico 0 π, ∫⁻ t, crofton_count E (crofton_normal θ) t) = 2 * Length E := by
  have h := crofton_planar_iterated_weighted hE hRect hLoc
    (g := fun _ => (1 : ℝ≥0∞)) measurable_const
  simpa only [crofton_weighted_count_one, lintegral_const, Measure.restrict_apply_univ, one_mul] using h

/-- The planar Crofton length formula with actual line counts, allowing infinite
length. The count is measurable on completed angle-times-offset Lebesgue measure.

Math Workspace anchor: h-a51efe941aa2e50c
-/
theorem crofton_planar_length_formula {E : Set Plane} (hE : MeasurableSet E)
    (hRect : countablyEuclideanRectifiable 1 E)
    (hLoc : ∀ K : Set Plane, IsCompact K → Length (E ∩ K) < ∞) :
    @Measurable (NullMeasurableSpace (ℝ × ℝ) crofton_joint_parameter_measure) ℝ≥0∞ _ _
      (fun p => crofton_count E (crofton_normal p.1) p.2) ∧
      Length E = (1 / 2 : ℝ≥0∞) *
        ∫⁻ θ in Ico 0 π, ∫⁻ t, crofton_count E (crofton_normal θ) t := by
  refine ⟨crofton_count_jointly_measurable hE hLoc, ?_⟩
  rw [crofton_planar_iterated_count_twice_length hE hRect hLoc, ← mul_assoc,
    crofton_half_mul_two, one_mul]

end MathLibrary.GeometricMeasureTheory
