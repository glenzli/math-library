import MathLibrary.GeometricMeasureTheory.ShortNormalCoordinates.ShortNormalLocalAtlas
import MathLibrary.GeometricMeasureTheory.SmoothArea.SmoothInjectiveAreaFormula

/-! # Surface area in actual embedded charts -/

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "V[" m "]" => EuclideanSpace ℝ (Fin m)

variable {m : ℕ} {M : Set V[m + 1]} {ν : M → V[m + 1]} {x : M}

/-- The same full chart centered at a different point in its open source. -/
def ShortNormalEmbeddedChart.recenter (c : ShortNormalEmbeddedChart m M ν x)
    (u : V[m]) (hu : u ∈ c.coordinates.source) :
    ShortNormalEmbeddedChart m M ν (c.coordinates u) where
  coordinates := c.coordinates
  center := u
  center_mem := hu
  center_eq := rfl
  smoothOn := c.smoothOn
  regularOn := c.regularOn
  orthogonalOn := c.orthogonalOn

theorem ShortNormalEmbeddedChart.normal_contDiffOn (c : ShortNormalEmbeddedChart m M ν x)
    (hν : Continuous ν) (hunit : ∀ y, ‖ν y‖ = 1) :
    ContDiffOn ℝ 1 c.normal c.coordinates.source :=
  fun u hu => ((c.recenter u hu).normal_contDiffAt hν hunit).contDiffWithinAt

/-- Surface area restricted to an actual measurable chart piece. The base
weight is evaluated on the hypersurface with its inherited Hausdorff measure. -/
theorem short_normal_chart_area_weighted (c : ShortNormalEmbeddedChart m M ν x)
    (hM : MeasurableSet M) {S : Set V[m]} (hS : MeasurableSet S)
    (hsub : S ⊆ c.coordinates.source) {g : M → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y in c.coordinates '' S, g y ∂(normalizedHausdorffMeasure m : Measure M)) =
      ∫⁻ u in S, g (c.coordinates u) * rectifiableAreaDensity c.position u := by
  let coeM : M → V[m + 1] := Subtype.val
  let μM : Measure M := normalizedHausdorffMeasure m
  let μE : Measure V[m + 1] := normalizedHausdorffMeasure m
  have hcoe : MeasurableEmbedding coeM := MeasurableEmbedding.subtype_coe hM
  obtain ⟨G, hG, hGcoe⟩ := hcoe.exists_measurable_extend hg (fun _ => ⟨0⟩)
  have hGeq (y : M) : G (coeM y) = g y := congr_fun hGcoe y
  have hmap : MeasurePreserving coeM μM (μE.restrict M) := by
    refine ⟨hcoe.measurable, ?_⟩
    change Measure.map coeM (normalizedHausdorffMeasure m) =
      (normalizedHausdorffMeasure m).restrict M
    rw [normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure,
      normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure]
    simpa [coeM] using (isometry_subtype_coe (s := M)).map_euclideanHausdorffMeasure (d := m)
  have hC1 : ContDiffOn ℝ 1 c.position c.coordinates.source := c.smoothOn.of_le (by norm_num)
  have hinj : InjOn c.position c.coordinates.source :=
    Subtype.val_injective.injOn.comp c.coordinates.injOn (fun _ _ => mem_univ _)
  have hIm : MeasurableSet (c.position '' S) :=
    (smoothInjective_areaFormula c.coordinates.open_source hS hsub hC1 hinj c.regularOn).1
  have hSub : c.position '' S ⊆ M := by
    rintro _ ⟨u, hu, rfl⟩
    exact (c.coordinates u).property
  calc
    _ = ∫⁻ y in c.coordinates '' S, G (coeM y) ∂μM := by
      change (∫⁻ y in c.coordinates '' S, g y ∂μM) = _
      simp only [hGeq]
    _ = ∫⁻ y in c.position '' S, G y ∂μE.restrict M := by
      simpa only [coeM, image_image, ShortNormalEmbeddedChart.position, Function.comp_def] using
        hmap.setLIntegral_comp_emb hcoe G (c.coordinates '' S)
    _ = ∫⁻ y in c.position '' S, G y ∂μE := by
      rw [Measure.restrict_restrict hIm, inter_eq_left.mpr hSub]
    _ = ∫⁻ u in S, G (c.position u) * rectifiableAreaDensity c.position u :=
      smoothInjective_areaFormula_weighted_ambient c.coordinates.open_source hS hsub
        hC1 hinj c.regularOn hG
    _ = ∫⁻ u in S, g (c.coordinates u) * rectifiableAreaDensity c.position u := by
      exact lintegral_congr fun u =>
        congrArg (fun v => v * rectifiableAreaDensity c.position u) (hGeq (c.coordinates u))

end MathLibrary.GeometricMeasureTheory
