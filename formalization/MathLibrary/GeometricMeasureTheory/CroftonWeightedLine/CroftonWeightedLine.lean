import MathLibrary.GeometricMeasureTheory.CroftonPlanarLength.CroftonPlanarLength
import MathLibrary.GeometricMeasureTheory.CroftonWeightedLine.CroftonWeightedCounting

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal Real

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Length" => (normalizedHausdorffMeasure 1 : Measure Plane)

/-- The weighted Crofton formula and joint completed measurability for an
ambient Borel weight. The weight outside the original set plays no role.

Math Workspace anchor: h-2977b9a72fe994b8
-/
theorem crofton_planar_weighted_formula {E : Set Plane} (hE : MeasurableSet E)
    (hRect : countablyEuclideanRectifiable 1 E)
    (hLoc : ∀ K : Set Plane, IsCompact K → Length (E ∩ K) < ∞)
    {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    @Measurable (NullMeasurableSpace (ℝ × ℝ) crofton_joint_parameter_measure) ℝ≥0∞ _ _
      (fun p => crofton_weighted_count E g (crofton_normal p.1) p.2) ∧
      (∫⁻ x in E, g x ∂Length) = (1 / 2 : ℝ≥0∞) *
        ∫⁻ θ in Ico 0 π, ∫⁻ t, crofton_weighted_count E g (crofton_normal θ) t := by
  have hCount (s : Set Plane) (hs : MeasurableSet s) :
      AEMeasurable (fun p : ℝ × ℝ => crofton_count (E ∩ s) (crofton_normal p.1) p.2)
        crofton_joint_parameter_measure := by
    letI : IsFiniteMeasureOnCompacts
        ((Measure.hausdorffMeasure 1 : Measure Plane).restrict (E ∩ s)) :=
      ⟨fun K hK => by
        rw [Measure.restrict_apply hK.measurableSet, ← normalizedHausdorffMeasure_one_eq_hausdorffMeasure]
        have hSub : K ∩ (E ∩ s) ⊆ E ∩ K := fun _ hx => ⟨hx.2.1, hx.1⟩
        exact (measure_mono hSub).trans_lt (hLoc K hK)⟩
    exact aemeasurable_crofton_count (hE.inter hs)
  refine ⟨(aemeasurable_crofton_weighted_of_indicators E _ hCount hg).nullMeasurable.measurable', ?_⟩
  have hTwo : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
    rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by simp)]
  rw [crofton_planar_iterated_weighted hE hRect hLoc hg, ← mul_assoc, hTwo, one_mul]

/-- A Borel weight on the actual rectifiable set, summed on its true line
intersections and integrated on that set with its inherited length measure.

Math Workspace anchor: h-6463de6d3e95cd07
-/
theorem crofton_planar_weighted_formula_on_subtype {E : Set Plane} (hE : MeasurableSet E)
    (hRect : countablyEuclideanRectifiable 1 E)
    (hLoc : ∀ K : Set Plane, IsCompact K → Length (E ∩ K) < ∞)
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    @Measurable (NullMeasurableSpace (ℝ × ℝ) crofton_joint_parameter_measure) ℝ≥0∞ _ _
      (fun p => ∑' x : crofton_line_fiber E (crofton_normal p.1) p.2, g ⟨x.val, x.property.1⟩) ∧
      (∫⁻ x : E, g x ∂((Length).comap Subtype.val)) = (1 / 2 : ℝ≥0∞) *
        ∫⁻ θ in Ico 0 π, ∫⁻ t,
          ∑' x : crofton_line_fiber E (crofton_normal θ) t, g ⟨x.val, x.property.1⟩ := by
  let G := Function.extend (Subtype.val : E → Plane) g (fun _ => 0)
  have hEmb := MeasurableEmbedding.subtype_coe hE
  have hG : Measurable G := hEmb.measurable_extend hg measurable_const
  have hValue (x : E) : G x.val = g x := hEmb.injective.extend_apply _ _ _
  have hPart (u : Plane) (t : ℝ) :
      crofton_weighted_count E G u t =
        ∑' x : crofton_line_fiber E u t, g ⟨x.val, x.property.1⟩ :=
    tsum_congr fun x => hValue ⟨x.val, x.property.1⟩
  have hSource :
      (∫⁻ x : E, g x ∂((Length).comap Subtype.val)) = ∫⁻ x in E, G x ∂Length :=
    (lintegral_congr fun x => (hValue x).symm).trans (lintegral_subtype_comap hE G)
  simpa only [hPart, hSource] using crofton_planar_weighted_formula hE hRect hLoc hG

end MathLibrary.GeometricMeasureTheory
