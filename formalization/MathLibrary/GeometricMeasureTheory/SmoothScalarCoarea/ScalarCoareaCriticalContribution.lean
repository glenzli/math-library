import MathLibrary.GeometricMeasureTheory.RegularScalarCoarea.RegularScalarChartPartition
import MathLibrary.GeometricMeasureTheory.CriticalScalarFibers.CriticalScalarLevelFibers

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set
open scoped ENNReal Gradient

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

private theorem scalarRegular_union_critical {d : ℕ} (u : 𝔼[d] → ℝ) (U : Set 𝔼[d]) :
    scalarRegularPoints u U ∪ scalarCriticalPoints u U = U := by
  ext x
  change (x ∈ U ∧ ∇ u x ≠ 0) ∨ (x ∈ U ∧ ∇ u x = 0) ↔ x ∈ U
  tauto

private theorem scalarRegular_disjoint_critical {d : ℕ} (u : 𝔼[d] → ℝ) (U : Set 𝔼[d]) :
    Disjoint (scalarRegularPoints u U) (scalarCriticalPoints u U) :=
  Set.disjoint_left.2 fun _ hr hc => hr.2 hc.2

private theorem measurableSet_scalarCritical {m : ℕ} {u : 𝔼[m+1] → ℝ} {U : Set 𝔼[m+1]}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) : MeasurableSet (scalarCriticalPoints u U) := by
  have hEq : scalarCriticalPoints u U = U \ scalarRegularPoints u U := by
    ext x
    change (x ∈ U ∧ ∇ u x = 0) ↔ (x ∈ U ∧ ¬ (x ∈ U ∧ ∇ u x ≠ 0))
    tauto
  rw [hEq]
  exact hU.measurableSet.diff (isOpen_scalarRegularPoints hU hu).measurableSet

/-- Critical points contribute zero to the volume integral, including
when the nonnegative weight takes the value ∞ there.

Math Workspace anchor: h-11406662d1783b3c
-/
theorem scalarCoarea_volume_eq_regular {m : ℕ} {u : 𝔼[m+1] → ℝ} {U : Set 𝔼[m+1]}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (g : 𝔼[m+1] → ℝ≥0∞) :
    ∫⁻ x in U, g x * ENNReal.ofReal ‖∇ u x‖ =
      ∫⁻ x in scalarRegularPoints u U, g x * ENNReal.ofReal ‖∇ u x‖ := by
  have hC : MeasurableSet (scalarCriticalPoints u U) := measurableSet_scalarCritical hU hu
  have hZero :
      ∫⁻ x in scalarCriticalPoints u U, g x * ENNReal.ofReal ‖∇ u x‖ = 0 := by
    calc
      _ = ∫⁻ _ in scalarCriticalPoints u U, (0 : ℝ≥0∞) :=
        setLIntegral_congr_fun hC fun x hx => by simp [hx.2]
      _ = 0 := lintegral_zero
  conv_lhs => rw [← scalarRegular_union_critical u U]
  rw [lintegral_union hC (scalarRegular_disjoint_critical u U), hZero, add_zero]

/-- At almost every height, replacing the regular part of the fiber by
the whole fiber preserves its weighted normalized area integral.

Math Workspace anchor: h-11406662d1783b3c
-/
theorem scalarCoarea_fiber_integral_ae_eq_regular {m : ℕ} (hm : 1 ≤ m)
    {u : 𝔼[m+1] → ℝ} {U : Set 𝔼[m+1]} (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U)
    (g : 𝔼[m+1] → ℝ≥0∞) :
    (fun t : ℝ => ∫⁻ x in U ∩ u ⁻¹' {t}, g x
      ∂(normalizedHausdorffMeasure m : Measure 𝔼[m+1])) =ᵐ[volume]
    (fun t : ℝ => ∫⁻ x in scalarRegularPoints u U ∩ u ⁻¹' {t}, g x
      ∂(normalizedHausdorffMeasure m : Measure 𝔼[m+1])) := by
  have hAE := criticalScalarLevelFiber_area_ae_zero (d := m+1) (by omega) hU hu
  filter_upwards [hAE] with t ht
  have ht' : normalizedHausdorffMeasure m (scalarCriticalPoints u U ∩ u ⁻¹' {t}) = 0 := by
    simpa only [Nat.add_sub_cancel] using ht
  have hC : MeasurableSet (scalarCriticalPoints u U ∩ u ⁻¹' {t}) :=
    scalarLevel_inter_measurableSet hU hu.continuousOn (measurableSet_scalarCritical hU hu)
      (fun _ hx => hx.1) t
  have hD : Disjoint (scalarRegularPoints u U ∩ u ⁻¹' {t})
      (scalarCriticalPoints u U ∩ u ⁻¹' {t}) :=
    (scalarRegular_disjoint_critical u U).mono inter_subset_left inter_subset_left
  conv_lhs => rw [← scalarRegular_union_critical u U]
  rw [union_inter_distrib_right, lintegral_union hC hD,
    Measure.restrict_eq_zero.mpr ht', lintegral_zero_measure, add_zero]

end MathLibrary.GeometricMeasureTheory
