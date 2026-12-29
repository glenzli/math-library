import MathLibrary.GeometricMeasureTheory.SmoothArea.InjectiveAreaEquality
import MathLibrary.GeometricMeasureTheory.LinearHausdorffArea.NormalizedLinearArea
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

open Function MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

private def areaImageRestriction {m n : ℕ} {F : 𝔼[m] → 𝔼[n]} {S : Set 𝔼[m]} (x : S) :
    F '' S := ⟨F x, mem_image_of_mem F x.property⟩

private theorem continuous_areaImageRestriction {m n : ℕ} {F : 𝔼[m] → 𝔼[n]} {S : Set 𝔼[m]}
    (hF : ContinuousOn F S) : Continuous (areaImageRestriction (F := F) (S := S)) :=
  (continuousOn_iff_continuous_restrict.mp hF).subtype_mk _

private theorem surjective_areaImageRestriction {m n : ℕ} {F : 𝔼[m] → 𝔼[n]} {S : Set 𝔼[m]} :
    Surjective (areaImageRestriction (F := F) (S := S)) := by
  intro y
  rcases y.property with ⟨x, hx, hxy⟩
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

private theorem euclideanHausdorffMeasure_comap_subtype {n m : ℕ} {R : Set 𝔼[n]}
    (hR : MeasurableSet R) :
    (μHE[m] : Measure 𝔼[n]).comap (Subtype.val : R → 𝔼[n]) = (μHE[m] : Measure R) := by
  ext1 s hs
  have h := MeasurableEmbedding.subtype_coe hR
  rw [Measure.comap_apply _ h.injective (fun _ ht => h.measurableSet_image' ht) _ hs]
  exact isometry_subtype_coe.euclideanHausdorffMeasure_image s

private theorem areaImageRestriction_map_withDensity {m n : ℕ} {F : 𝔼[m] → 𝔼[n]} {S : Set 𝔼[m]}
    (hS : MeasurableSet S) (hDiff : ∀ x ∈ S, DifferentiableAt ℝ F x)
    (hRank : ∀ x ∈ S, Injective (fderiv ℝ F x)) (hInj : InjOn F S) :
    Measure.map (areaImageRestriction (F := F) (S := S))
      (((volume : Measure 𝔼[m]).comap (Subtype.val : S → 𝔼[m])).withDensity
        (fun x => rectifiableAreaDensity F x)) =
      (μHE[m] : Measure (F '' S)) := by
  let g := areaImageRestriction (F := F) (S := S)
  have hCont : ContinuousOn F S := fun x hx => (hDiff x hx).continuousAt.continuousWithinAt
  have hg : Measurable g := (continuous_areaImageRestriction hCont).measurable
  ext1 D hD
  let T := (Subtype.val : S → 𝔼[m]) '' (g ⁻¹' D)
  have hT : MeasurableSet T := (MeasurableEmbedding.subtype_coe hS).measurableSet_image' (hg hD)
  have hTS : T ⊆ S := Subtype.coe_image_subset _ _
  have hArea := (euclideanHausdorffMeasure_image_eq_lintegral_rectifiableAreaDensity hT
    (fun x hx => hDiff x (hTS hx)) (fun x hx => hRank x (hTS hx)) (hInj.mono hTS)).2
  have hImage : F '' T = (Subtype.val : (F '' S) → 𝔼[n]) '' D := by
    calc
      _ = (Subtype.val : (F '' S) → 𝔼[n]) '' (g '' (g ⁻¹' D)) := by
        rw [image_image, image_image]
        rfl
      _ = _ := by rw [surjective_areaImageRestriction.image_preimage]
  rw [Measure.map_apply hg hD, withDensity_apply _ (hg hD),
    setLIntegral_subtype hS (g ⁻¹' D) (rectifiableAreaDensity F), ← hArea, hImage]
  exact isometry_subtype_coe.euclideanHausdorffMeasure_image D

private theorem differentiableAt_of_contDiffOn_one {m n : ℕ} {F : 𝔼[m] → 𝔼[n]} {U : Set 𝔼[m]}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) (x : 𝔼[m]) (hx : x ∈ U) :
    DifferentiableAt ℝ F x :=
  ((hF.differentiableOn (by norm_num)) x hx).differentiableAt (hU.mem_nhds hx)

/-- For a smooth injection of full column rank on an open Euclidean domain,
the actual image of every Borel set is Borel and has the unweighted area in (8.3).

Math Workspace anchor: h-4c0262a6cd0fe497
-/
theorem smoothInjective_areaFormula {m n : ℕ} {F : 𝔼[m] → 𝔼[n]} {U S : Set 𝔼[m]}
    (hU : IsOpen U) (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hF : ContDiffOn ℝ 1 F U) (hInj : InjOn F U)
    (hRank : ∀ x ∈ U, Injective (fderiv ℝ F x)) :
    MeasurableSet (F '' S) ∧
      normalizedHausdorffMeasure m (F '' S) = ∫⁻ x in S, rectifiableAreaDensity F x := by
  rw [normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure]
  exact euclideanHausdorffMeasure_image_eq_lintegral_rectifiableAreaDensity hS
    (fun x hx => differentiableAt_of_contDiffOn_one hU hF x (hSU hx))
    (fun x hx => hRank x (hSU hx)) (hInj.mono hSU)

/-- The weighted area formula for an arbitrary Borel nonnegative weight defined
only on the actual image. The source integral is over the subtype of the Borel
set with its inherited Lebesgue measure.

Math Workspace anchor: h-4c0262a6cd0fe497
-/
theorem smoothInjective_areaFormula_weighted {m n : ℕ} {F : 𝔼[m] → 𝔼[n]} {U S : Set 𝔼[m]}
    (hU : IsOpen U) (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hF : ContDiffOn ℝ 1 F U) (hInj : InjOn F U)
    (hRank : ∀ x ∈ U, Injective (fderiv ℝ F x)) {w : (F '' S) → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ y, w y ∂(normalizedHausdorffMeasure m : Measure (F '' S))) =
      ∫⁻ x : S, w ⟨F x, mem_image_of_mem F x.property⟩ * rectifiableAreaDensity F x
        ∂((volume : Measure 𝔼[m]).comap (Subtype.val : S → 𝔼[m])) := by
  have hg : Measurable (areaImageRestriction (F := F) (S := S)) :=
    (continuous_areaImageRestriction (hF.continuousOn.mono hSU)).measurable
  have hD := areaImageRestriction_map_withDensity hS
    (fun x hx => differentiableAt_of_contDiffOn_one hU hF x (hSU hx))
    (fun x hx => hRank x (hSU hx)) (hInj.mono hSU)
  rw [normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure, ← hD, lintegral_map hw hg]
  have hm : Measurable (fun x : S => rectifiableAreaDensity F x) :=
    (measurable_rectifiableAreaDensity F).comp measurable_subtype_coe
  calc
    _ = ∫⁻ x : S, rectifiableAreaDensity F x * w (areaImageRestriction x)
          ∂((volume : Measure 𝔼[m]).comap (Subtype.val : S → 𝔼[m])) :=
      lintegral_withDensity_eq_lintegral_mul _ hm (hw.comp hg)
    _ = _ := lintegral_congr (fun _ => mul_comm _ _)

/-- The same weighted identity expressed with ambient restrictions for a
nonnegative Borel weight on the target Euclidean space.

Math Workspace anchor: h-4c0262a6cd0fe497
-/
theorem smoothInjective_areaFormula_weighted_ambient {m n : ℕ} {F : 𝔼[m] → 𝔼[n]} {U S : Set 𝔼[m]}
    (hU : IsOpen U) (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hF : ContDiffOn ℝ 1 F U) (hInj : InjOn F U)
    (hRank : ∀ x ∈ U, Injective (fderiv ℝ F x)) {w : 𝔼[n] → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ y in F '' S, w y ∂(normalizedHausdorffMeasure m : Measure 𝔼[n])) =
      ∫⁻ x in S, w (F x) * rectifiableAreaDensity F x := by
  have hImage := (smoothInjective_areaFormula hU hS hSU hF hInj hRank).1
  rw [← lintegral_subtype_comap hImage, ← lintegral_subtype_comap hS]
  rw [normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure, euclideanHausdorffMeasure_comap_subtype hImage,
    ← normalizedHausdorffMeasure_eq_euclideanHausdorffMeasure]
  exact smoothInjective_areaFormula_weighted hU hS hSU hF hInj hRank
    (hw.comp measurable_subtype_coe)

end MathLibrary.GeometricMeasureTheory
