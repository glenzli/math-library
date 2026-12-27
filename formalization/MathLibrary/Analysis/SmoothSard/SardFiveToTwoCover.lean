import MathLibrary.Analysis.SmoothSard.SardFlatCubeCover

namespace MathLibrary.Analysis

open MeasureTheory Metric Set
open scoped ENNReal NNReal

/-- At source dimension five and target dimension two, order two is the first
positive cover exponent, and that exponent is one.

Math Workspace anchor: h-afa39b90977223fb
-/
theorem sard_five_to_two_cover_order :
    IsLeast {k : ℕ | 1 ≤ k ∧ 0 < ((k : ℤ) + 1) * 2 - 5} 2 ∧
      ((2 : ℤ) + 1) * 2 - 5 = 1 := by
  refine ⟨⟨by norm_num, ?_⟩, by norm_num⟩
  intro k hk
  change 1 ≤ k ∧ 0 < ((k : ℤ) + 1) * 2 - 5 at hk
  omega

/-- The actual grid bound has a single inverse power of the grid resolution.

Math Workspace anchor: h-afa39b90977223fb
-/
theorem volume_five_to_two_flat_image_cube_le {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 2)}
    {U K : Set (EuclideanSpace ℝ (Fin 5))} {C : ℝ≥0}
    {a : EuclideanSpace ℝ (Fin 5)} {δ : ℝ} (hδ : 0 < δ)
    (hCube : sardAxisCube a δ ⊆ K)
    (hTaylor : ∀ x ∈ sardFlatSet F U 2 ∩ K, ∀ y ∈ K,
      dist (F y) (F x) ≤ C * dist y x ^ 3) :
    volume (F '' (sardAxisCube a δ ∩ sardFlatSet F U 2)) ≤
      ENNReal.ofReal ((C : ℝ) ^ 2 * (Real.sqrt 5 * δ) ^ 6 / (N + 1 : ℝ)) *
        volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hGrid := volume_image_sardFlatSet_inter_axisCube_le (N := N) hδ hCube hTaylor
  have hResolution : 0 < (N + 1 : ℝ) := by positivity
  have hFactor : ((N + 1 : ℕ) : ℝ≥0∞) ^ 5 *
      ENNReal.ofReal (((C : ℝ) * (Real.sqrt 5 * (δ / (N + 1 : ℝ))) ^ 3) ^ 2) =
      ENNReal.ofReal ((C : ℝ) ^ 2 * (Real.sqrt 5 * δ) ^ 6 / (N + 1 : ℝ)) := by
    rw [← ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one,
      ← ENNReal.ofReal_pow hResolution.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hResolution.ne']
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at hGrid
  rwa [hFactor] at hGrid

end MathLibrary.Analysis
