import MathLibrary.Analysis.CoareaFormula.ScalarCoareaExceptional
import MathLibrary.Analysis.CoareaFormula.ScalarChartLocalCoarea

namespace MathLibrary.Analysis

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

local notation "Space[" n "]" => EuclideanSpace ℝ (Fin n)

/-- Scalar coarea on an open Euclidean domain of any positive dimension, with
normalized Hausdorff measure on the actual level sets.

Math Workspace anchor: h-007ddcf1d931d937
-/
theorem lipschitz_scalar_coarea {d : ℕ} {u : Space[d + 1] → ℝ}
    {U : Set Space[d + 1]} {K : ℝ≥0} (hU : IsOpen U)
    (hu : LipschitzOnWith K u U) {w : Space[d + 1] → ℝ≥0∞} (hw : Measurable w) :
    AEMeasurable (fun t => ∫⁻ x in {x ∈ U | u x = t}, w x ∂μHE[d]) volume ∧
      (∫⁻ x in U, w x * ENNReal.ofReal ‖gradient u x‖) =
      ∫⁻ t : ℝ, ∫⁻ x in {x ∈ U | u x = t}, w x ∂μHE[d] := by
  obtain ⟨C, hDisjoint, hC⟩ := exists_scalar_coarea_charts (u := u) hU
  have hRegular : scalarRegularPoints u U ⊆ U := fun _ hx => hx.1
  have hCover : (⋃ i, (C i).source) = U ∩ scalarRegularPoints u U := by
    rw [hC, ← scalarRegularPoints_eq_differentiableWithinAt hU, inter_eq_right.mpr hRegular]
  exact scalar_coarea_of_disjoint_regular_pieces hU hu subset_rfl hU.measurableSet w
    (fun i => (C i).source) (fun i => (C i).source_borel) hDisjoint hCover
    (fun i => (C i).lintegral_gradient_eq_lintegral_sourceLevels hw)

/-- Scalar coarea for a Borel weight defined on the open parameter subtype.

Math Workspace anchor: h-007ddcf1d931d937
-/
theorem lipschitz_scalar_coarea_on_subtype {d : ℕ} {u : Space[d + 1] → ℝ}
    {U : Set Space[d + 1]} {K : ℝ≥0} (hU : IsOpen U) (hu : LipschitzOnWith K u U)
    (w : U → ℝ≥0∞) (hw : Measurable w) :
    AEMeasurable (fun t => ∫⁻ x in {x : U | u x.val = t}, w x ∂μHE[d]) volume ∧
      (∫⁻ x : U, w x * ENNReal.ofReal ‖gradient u x.val‖
        ∂(volume : Measure Space[d + 1]).comap Subtype.val) =
      ∫⁻ t : ℝ, ∫⁻ x in {x : U | u x.val = t}, w x ∂μHE[d] := by
  let W := Function.extend (Subtype.val : U → Space[d + 1]) w (fun _ => 0)
  have hEmb := MeasurableEmbedding.subtype_coe hU.measurableSet
  have hW : Measurable W := hEmb.measurable_extend hw measurable_const
  have hExtension (x : U) : W x.val = w x := hEmb.injective.extend_apply _ _ _
  obtain ⟨hMeas, hArea⟩ := lipschitz_scalar_coarea hU hu hW
  have hHausdorff : ((μHE[d] : Measure Space[d + 1]).comap (Subtype.val : U → Space[d + 1])) = μHE[d] := by
    apply Measure.ext
    intro s _
    exact (hEmb.comap_apply _ s).trans (isometry_subtype_coe.euclideanHausdorffMeasure_image s)
  have hLevel (t : ℝ) :
      (∫⁻ x in {x : U | u x.val = t}, w x ∂μHE[d]) =
      ∫⁻ x in {x ∈ U | u x = t}, W x ∂μHE[d] := by
    have hImage : Subtype.val '' {x : U | u x.val = t} = {x ∈ U | u x = t} := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.property, hz⟩
      · rintro ⟨hx, ht⟩
        exact ⟨⟨x, hx⟩, ht, rfl⟩
    calc
      _ = ∫⁻ x in {x : U | u x.val = t}, W x.val
          ∂((μHE[d] : Measure Space[d + 1]).comap Subtype.val) := by
        rw [hHausdorff]
        exact lintegral_congr fun x => (hExtension x).symm
      _ = _ := by rw [setLIntegral_subtype hU.measurableSet, hImage]
  refine ⟨hMeas.congr (Filter.Eventually.of_forall fun t => (hLevel t).symm), ?_⟩
  calc
    _ = ∫⁻ x : U, W x.val * ENNReal.ofReal ‖gradient u x.val‖
        ∂(volume : Measure Space[d + 1]).comap Subtype.val := by
      apply lintegral_congr
      intro x
      rw [hExtension]
    _ = _ := (lintegral_subtype_comap hU.measurableSet
      (fun x : Space[d + 1] => W x * ENNReal.ofReal ‖gradient u x‖)).trans
        (hArea.trans (lintegral_congr fun t => (hLevel t).symm))

end
end MathLibrary.Analysis
