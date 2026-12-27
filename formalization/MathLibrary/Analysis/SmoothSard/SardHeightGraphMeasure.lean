import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

namespace MathLibrary.Analysis.SmoothSard

open Set MeasureTheory
open scoped ENNReal

variable {E F : Type*}

/-- Sections of a height-graph image are the images of the corresponding source slices. -/
theorem preimage_prodMk_heightGraph_image (K : Set (ℝ × E)) (g : ℝ × E → F) (t : ℝ) :
    Prod.mk t ⁻¹' ((fun x : ℝ × E => (x.1, g x)) '' K) =
      (fun y : E => g (t, y)) '' {y : E | (t, y) ∈ K} := by
  ext z
  constructor
  · rintro ⟨⟨r, y⟩, hy, hValue⟩
    have hr : r = t := congrArg Prod.fst hValue
    subst r
    exact ⟨y, hy, congrArg Prod.snd hValue⟩
  · rintro ⟨y, hy, hValue⟩
    exact ⟨(t,y), hy, Prod.ext rfl hValue⟩

variable [TopologicalSpace E] [TopologicalSpace F]
  [MeasurableSpace F] [BorelSpace F] [T2Space F] [SecondCountableTopology F]

/-- A compact height-graph image whose sections are null has zero product measure. -/
theorem measure_heightGraph_image_eq_zero_of_compact {K : Set (ℝ × E)} (hK : IsCompact K)
    {g : ℝ × E → F} (hg : ContinuousOn g K) {μ : Measure ℝ} {ν : Measure F} [SFinite ν]
    (hSlice : ∀ t : ℝ, ν ((fun y : E => g (t, y)) '' {y : E | (t,y) ∈ K}) = 0) :
    (μ.prod ν) ((fun x : ℝ × E => (x.1, g x)) '' K) = 0 := by
  have hImage : IsCompact ((fun x : ℝ × E => (x.1, g x)) '' K) :=
    hK.image_of_continuousOn (continuous_fst.continuousOn.prodMk hg)
  rw [Measure.prod_apply hImage.isClosed.measurableSet]
  simp only [preimage_prodMk_heightGraph_image, hSlice, lintegral_zero]

end MathLibrary.Analysis.SmoothSard
