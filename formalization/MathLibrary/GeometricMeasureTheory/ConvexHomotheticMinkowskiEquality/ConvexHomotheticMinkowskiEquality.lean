import MathLibrary.GeometricMeasureTheory.OpenBallMinkowskiEquality.MinkowskiVolumeHomogeneity
import Mathlib.Analysis.Convex.Basic

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set
open scoped ENNReal Pointwise

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The Minkowski sum of two translated positive dilates of the same convex
set is its dilation by the sum of the scales, translated by the sum of the centers.

Math Workspace anchor: h-6bfb8f84dd453190
-/
theorem convex_homothetic_minkowski_sum {d : ℕ} {K : Set 𝔼[d]} (hK : Convex ℝ K) (p q : 𝔼[d])
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (p +ᵥ a • K) + (q +ᵥ b • K) = (p + q) +ᵥ (a + b) • K := by
  simp only [← image_vadd, vadd_eq_add, ← singleton_add]
  rw [add_add_add_comm, singleton_add_singleton, ← hK.add_smul ha.le hb.le]

private theorem homothety_volume_pos_finite {d : ℕ} {K : Set 𝔼[d]}
    (hK_pos : 0 < volume K) (hK_finite : volume K < ∞) (p : 𝔼[d]) {a : ℝ} (ha : 0 < a) :
    0 < volume (p +ᵥ a • K) ∧ volume (p +ᵥ a • K) < ∞ := by
  rw [measure_vadd volume p, Measure.addHaar_smul_of_nonneg volume ha.le, finrank_euclideanSpace_fin]
  exact ⟨ENNReal.mul_pos_iff.2 ⟨ENNReal.ofReal_pos.mpr (pow_pos ha d), hK_pos⟩,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_finite⟩

/-- Translated positive dilates of a single nonempty bounded convex open set
attain the exact Brunn–Minkowski volume-root equality. The volumes involved
are strictly positive and finite.

Math Workspace anchor: h-6bfb8f84dd453190
-/
theorem convex_homothetic_minkowski_equality {d : ℕ} (hd : 0 < d) {K : Set 𝔼[d]}
    (hK : Convex ℝ K) (hOpen : IsOpen K) (hBounded : Bornology.IsBounded K) (hNonempty : K.Nonempty)
    (p q : 𝔼[d]) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let A := p +ᵥ a • K
    let B := q +ᵥ b • K
    minkowskiVolumeRoot (A + B) = (a + b) * minkowskiVolumeRoot K ∧
      minkowskiVolumeRoot (A + B) = minkowskiVolumeRoot A + minkowskiVolumeRoot B ∧
      (0 < volume A ∧ volume A < ∞) ∧ (0 < volume B ∧ volume B < ∞) ∧
      (0 < volume (A + B) ∧ volume (A + B) < ∞) := by
  dsimp only
  have hSum := convex_homothetic_minkowski_sum hK p q ha hb
  have hK_pos := hOpen.measure_pos volume hNonempty
  have hK_finite : volume K < ∞ := hBounded.measure_lt_top
  refine ⟨?_, ?_, homothety_volume_pos_finite hK_pos hK_finite p ha,
    homothety_volume_pos_finite hK_pos hK_finite q hb, ?_⟩
  · rw [hSum, minkowski_volume_root_homothety hd (p + q) (add_pos ha hb) K]
  · rw [hSum, minkowski_volume_root_homothety hd (p + q) (add_pos ha hb) K,
      minkowski_volume_root_homothety hd p ha K, minkowski_volume_root_homothety hd q hb K, add_mul]
  · rw [hSum]
    exact homothety_volume_pos_finite hK_pos hK_finite (p + q) (add_pos ha hb)

end MathLibrary.GeometricMeasureTheory
