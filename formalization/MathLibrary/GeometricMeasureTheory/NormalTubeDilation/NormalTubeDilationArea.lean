import MathLibrary.GeometricMeasureTheory.HausdorffNormalization.NormalizedHausdorffMeasure
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Dilating the surface measure used in a normal tube -/

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace MathLibrary.GeometricMeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Positive dilations scale normalized Hausdorff measure by the intrinsic
dimension, on every set. Uses Mathlib's unnormalized dilation law. -/
theorem normalizedHausdorffMeasure_dilation (m : ℕ) {s : ℝ} (hs : 0 < s) (M : Set E) :
    normalizedHausdorffMeasure m (s • M) =
      ENNReal.ofReal (s ^ m) * normalizedHausdorffMeasure m M := by
  simp only [normalizedHausdorffMeasure, Measure.smul_apply,
    Measure.hausdorffMeasure_smul₀ (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hs.ne',
    NNReal.rpow_natCast]
  have hNorm : (↑‖s‖₊ : ℝ≥0∞) = ENNReal.ofReal s := by
    rw [ENNReal.coe_nnreal_eq, coe_nnnorm, Real.norm_of_nonneg hs.le]
  change (hausdorffCubeConstant m)⁻¹ *
      (↑(‖s‖₊ ^ m) * (Measure.hausdorffMeasure (m : ℝ)) M) =
    ENNReal.ofReal (s ^ m) *
      ((hausdorffCubeConstant m)⁻¹ * (Measure.hausdorffMeasure (m : ℝ)) M)
  rw [ENNReal.coe_pow, hNorm, ENNReal.ofReal_pow hs.le]
  ac_rfl

/-- The dilation pushforward of the ambient normalized Hausdorff measure,
with its factor moved to the pushforward side. -/
theorem normalizedHausdorffMeasure_eq_smul_map_dilation
    (m : ℕ) {s : ℝ} (hs : 0 < s) :
    (normalizedHausdorffMeasure m : Measure E) =
      ENNReal.ofReal (s ^ m) • Measure.map (fun x : E => s • x)
        (normalizedHausdorffMeasure m) := by
  have hMap : MeasurableEmbedding (fun x : E => s • x) :=
    measurableEmbedding_const_smul₀ hs.ne'
  have hSurj : Function.Surjective (fun x : E => s • x) :=
    (MeasurableEquiv.smul₀ s hs.ne' : E ≃ᵐ E).surjective
  ext T hT
  rw [Measure.smul_apply, hMap.map_apply]
  have hImage : s • ((fun x : E => s • x) ⁻¹' T) = T :=
    image_preimage_eq T hSurj
  simpa only [hImage] using
    normalizedHausdorffMeasure_dilation m hs ((fun x : E => s • x) ⁻¹' T)

/-- Surface measure on the dilated set is the scaled pushforward of genuine
surface measure restricted to the original set. Restriction is valid for every
set because the dilation is a measurable automorphism. -/
theorem normalizedHausdorffMeasure_restrict_dilation
    (m : ℕ) {s : ℝ} (hs : 0 < s) (M : Set E) :
    (normalizedHausdorffMeasure m).restrict (s • M) =
      ENNReal.ofReal (s ^ m) • Measure.map (fun x : E => s • x)
        ((normalizedHausdorffMeasure m).restrict M) := by
  have hMap : MeasurableEmbedding (fun x : E => s • x) :=
    measurableEmbedding_const_smul₀ hs.ne'
  have hPreimage : (fun x : E => s • x) ⁻¹' (s • M) = M :=
    preimage_image_eq M hMap.injective
  calc
    _ = (ENNReal.ofReal (s ^ m) • Measure.map (fun x : E => s • x)
          (normalizedHausdorffMeasure m)).restrict (s • M) :=
      congrArg (fun μ : Measure E => μ.restrict (s • M))
        (normalizedHausdorffMeasure_eq_smul_map_dilation m hs)
    _ = _ := by
      rw [Measure.restrict_smul, hMap.restrict_map, hPreimage]

/-- The actual restricted-measure integral under a dilation, for the Bochner
integral of Mathlib. In the real-valued case the factor is ordinary
multiplication by the intrinsic power of the scale. -/
theorem integral_normalizedHausdorffMeasure_dilation
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (m : ℕ) {s : ℝ} (hs : 0 < s) (M : Set E) (f : E → G) :
    (∫ y in s • M, f y ∂normalizedHausdorffMeasure m) =
      s ^ m • (∫ x in M, f (s • x) ∂normalizedHausdorffMeasure m) := by
  have hMap : MeasurableEmbedding (fun x : E => s • x) :=
    measurableEmbedding_const_smul₀ hs.ne'
  rw [normalizedHausdorffMeasure_restrict_dilation m hs M, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg hs.le m), hMap.integral_map]

end MathLibrary.GeometricMeasureTheory
