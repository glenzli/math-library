import MathLibrary.Analysis.CoareaFormula.ScalarCoareaChart
import MathLibrary.Analysis.CoareaFormula.ScalarCoareaSliceFactor
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace MathLibrary.Analysis

open MeasureTheory Set
open scoped ENNReal Gradient

noncomputable section

local notation "Space[" n "]" => EuclideanSpace ℝ (Fin n)

/-- Inserting the height into a chosen coordinate sends the product of
height and horizontal Lebesgue measures to ambient Lebesgue measure.

Math Workspace anchor: h-f3744d550789ba9a
-/
theorem measurePreserving_scalar_chart_parameter {d : ℕ} (i : Fin (d + 1)) :
    MeasurePreserving (fun p : ℝ × Space[d] => scalar_chart_parameter i p.1 p.2) volume volume := by
  have hTail := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_ofLp (Fin d))
  have hInsert := (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i).symm
  have hLp := PiLp.volume_preserving_toLp (Fin (d + 1))
  exact hLp.comp (hInsert.comp hTail)

namespace ScalarCoareaChart

variable {d : ℕ} {u : Space[d + 1] → ℝ} (C : ScalarCoareaChart u)

/-- The Gram and scalar inverse-gradient formulas on a fixed-height slice
of an actual coarea chart. -/
def SliceFactors (t : ℝ) (v : Space[d]) : Prop :=
  let x := C.inverse (scalar_chart_parameter C.coordinate t v)
  let factor := ‖∇ u x‖ / |(∇ u x) C.coordinate|
  rectangular_gram_jacobian (fderiv ℝ (C.inverse ∘ scalar_chart_parameter C.coordinate t) v) =
    factor ∧
  Real.sqrt (1 + ‖∇ (fun y => C.missing (scalar_chart_parameter C.coordinate t y)) v‖ ^ 2) =
    factor

/-- Almost every point in the actual chart image satisfies the two
fixed-height area-factor formulas after deleting the height coordinate.

Math Workspace anchor: h-f3744d550789ba9a
-/
theorem ae_slice_factors :
    ∀ᵐ z ∂volume.restrict C.target,
      C.SliceFactors (z C.coordinate) (WithLp.toLp 2 (C.coordinate.removeNth z.ofLp)) := by
  filter_upwards [C.ae_inverse_derivative, ae_restrict_mem C.target_borel] with z hz hzTarget
  let t := z C.coordinate
  let v : Space[d] := WithLp.toLp 2 (C.coordinate.removeNth z.ofLp)
  have hParam : scalar_chart_parameter C.coordinate t v = z :=
    scalar_chart_parameter_remove C.coordinate z
  have hSource := C.inverse_maps_to hzTarget
  have hU := C.differentiable _ hSource
  have hDu : HasFDerivAt u (fderiv ℝ u (C.inverse z))
      (C.inverse (scalar_chart_parameter C.coordinate t v)) := by
    rw [hParam]
    exact hU.hasFDerivAt
  have hPartial : (∇ u (C.inverse (scalar_chart_parameter C.coordinate t v))) C.coordinate ≠ 0 := by
    rw [← scalar_derivative_coordinate_eq_gradient hDu]
    exact C.partial_ne_zero _ hSource
  have hG : HasFDerivAt C.inverse (fderiv ℝ C.inverse z) (scalar_chart_parameter C.coordinate t v) := by
    rw [hParam]
    exact hz.2.1.hasFDerivAt
  have hInverse : (scalar_chart_linear C.coordinate (fderiv ℝ u (C.inverse z))).comp
      (fderiv ℝ C.inverse z) = ContinuousLinearMap.id ℝ Space[d + 1] := by
    rw [← fderiv_scalar_chart_replace C.coordinate hU]
    exact hz.2.2.1
  have hFactors := scalar_inverse_slice_factors C.coordinate t hDu hPartial hG hInverse
  have hMissing : (fun y => C.inverse (scalar_chart_parameter C.coordinate t y) C.coordinate) =
      fun y => C.missing (scalar_chart_parameter C.coordinate t y) := by
    funext y
    exact scalar_chart_replace_same C.coordinate C.missing (scalar_chart_parameter C.coordinate t y)
  rw [hMissing] at hFactors
  exact hFactors

/-- For almost every height, both area-factor formulas hold at almost
every retained coordinate in the corresponding chart slice.

Math Workspace anchor: h-f3744d550789ba9a
-/
theorem ae_height_slice_factors :
    ∀ᵐ t : ℝ ∂volume,
      ∀ᵐ v ∂volume.restrict {v | scalar_chart_parameter C.coordinate t v ∈ C.target},
        C.SliceFactors t v := by
  have hAmbient := (ae_restrict_iff' C.target_borel).mp C.ae_slice_factors
  have hPull := (measurePreserving_scalar_chart_parameter C.coordinate).quasiMeasurePreserving.ae
    hAmbient
  have hProd : ∀ᵐ p : ℝ × Space[d] ∂(volume : Measure ℝ).prod volume,
      scalar_chart_parameter C.coordinate p.1 p.2 ∈ C.target → C.SliceFactors p.1 p.2 := by
    filter_upwards [hPull] with p hp
    have hRemove : WithLp.toLp 2 (C.coordinate.removeNth
        (scalar_chart_parameter C.coordinate p.1 p.2).ofLp) = p.2 := by
      simp [scalar_chart_parameter]
    simpa only [scalar_chart_parameter_height, hRemove] using hp
  filter_upwards [Measure.ae_ae_of_ae_prod hProd] with t ht
  exact (ae_restrict_iff' (C.slice_borel t)).mpr ht

end ScalarCoareaChart

end

end MathLibrary.Analysis
