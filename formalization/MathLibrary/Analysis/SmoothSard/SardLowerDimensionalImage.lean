import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Topology.MetricSpace.HausdorffDimension

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MathLibrary.Analysis

/-- A subset of Euclidean space whose Hausdorff dimension is strictly smaller
than the ambient dimension has zero Lebesgue measure. -/
theorem volume_eq_zero_of_dimH_lt_euclidean {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : dimH s < (n : ℝ≥0∞)) :
    volume s = 0 := by
  have hDim : dimH s < ((n : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.coe_natCast] using hs
  have hNull : μH[(n : ℝ)] s = 0 := by
    simpa only [NNReal.coe_natCast] using hausdorffMeasure_of_dimH_lt hDim
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume n,
    Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, hNull]
  simp

/-- A locally Lipschitz image of a set in a smaller Euclidean domain is
Lebesgue null. The source may have dimension zero.

Math Workspace anchor: h-6e7ca704f1512984
-/
theorem volume_image_eq_zero_of_locallyLipschitzOn_of_dim_lt {m n : ℕ} (hmn : m < n)
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hF : LocallyLipschitzOn U F) : volume (F '' U) = 0 := by
  apply volume_eq_zero_of_dimH_lt_euclidean
  calc
    dimH (F '' U) ≤ dimH U := dimH_image_le_of_locally_lipschitzOn (fun _ hx => hF hx)
    _ ≤ dimH (univ : Set (EuclideanSpace ℝ (Fin m))) := dimH_mono (subset_univ _)
    _ = m := by rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]
    _ < n := Nat.cast_lt.mpr hmn

/-- On an open domain the `C¹` hypothesis provides the local Lipschitz
condition needed for the low-dimensional case of Sard's theorem.

Math Workspace anchor: h-6e7ca704f1512984
-/
theorem volume_image_eq_zero_of_contDiffOn_one_of_dim_lt {m n : ℕ} (hmn : m < n)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffOn ℝ 1 F U) : volume (F '' U) = 0 := by
  apply volume_image_eq_zero_of_locallyLipschitzOn_of_dim_lt hmn
  intro x hx
  obtain ⟨K, t, ht, hK⟩ := (hF.contDiffAt (hU.mem_nhds hx)).exists_lipschitzOnWith
  exact ⟨K, t, nhdsWithin_le_nhds ht, hK⟩

end MathLibrary.Analysis
