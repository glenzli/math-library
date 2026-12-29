import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Group.Pointwise

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set WithLp
open scoped ENNReal Pointwise

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

/-- Taking the standard Euclidean coordinates preserves actual volume of every set. -/
theorem minkowski_euclidean_coordinates_volume {d : ℕ} (S : Set 𝔼[d]) :
    volume ((WithLp.ofLp : 𝔼[d] → Fin d → ℝ) '' S) = volume S := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  change volume (e '' S) = volume S
  calc
    _ = volume (e ⁻¹' (e '' S)) :=
      ((PiLp.volume_preserving_ofLp (Fin d)).measure_preimage_emb e.measurableEmbedding (e '' S)).symm
    _ = _ := by rw [preimage_image_eq _ e.injective]

/-- The same coordinates carry physical weighted Minkowski sums to the actual
pointwise sum in the product coordinates. -/
theorem minkowski_euclidean_coordinates_weighted_sum {d : ℕ} (A B : Set 𝔼[d]) (s t : ℝ) :
    (WithLp.ofLp : 𝔼[d] → Fin d → ℝ) '' (s • A + t • B) =
      s • (WithLp.ofLp : 𝔼[d] → Fin d → ℝ) '' A + t • (WithLp.ofLp : 𝔼[d] → Fin d → ℝ) '' B := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  change e '' (s • A + t • B) = s • (e '' A) + t • (e '' B)
  rw [Set.image_add e, Set.image_smul_comm e s A (map_smul e s), Set.image_smul_comm e t B (map_smul e t)]

end MathLibrary.GeometricMeasureTheory
