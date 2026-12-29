import MathLibrary.GeometricMeasureTheory.DyadicContentComparison.DyadicContentCubes
import MathLibrary.GeometricMeasureTheory.BallMass.HausdorffContentAtTop

namespace MathLibrary.GeometricMeasureTheory

open Set Metric MeasureTheory
open scoped ENNReal

/-- A chosen subcube, or the empty set representing an unused entry of a
finite or countable cover.

Math Workspace anchor: h-d45ec8d67ccc514d
-/
def dyadicCoverPiece {d : ℕ} (q : DyadicEuclideanCube d) :
    Option (DyadicSubcubeCode d) → Set (EuclideanSpace ℝ (Fin d))
  | none => ∅
  | some p => (dyadicSubcube q p).cell

/-- The original side-length power cost for a chosen subcube, with zero cost
for an unused entry of the cover.

Math Workspace anchor: h-d45ec8d67ccc514d
-/
noncomputable def dyadicCoverCost {d : ℕ} (s : ℝ) (q : DyadicEuclideanCube d) :
    Option (DyadicSubcubeCode d) → ℝ≥0∞
  | none => 0
  | some p => ENNReal.ofReal ((dyadicSubcube q p).side ^ s)

/-- Dyadic content of `E` with respect to the fixed root, using the infimum
of the genuine side-length cost over finite or countable subcube covers.

Math Workspace anchor: h-d45ec8d67ccc514d
-/
noncomputable def dyadicContent {d : ℕ} (s : ℝ) (q : DyadicEuclideanCube d)
    (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨅ (W : ℕ → Option (DyadicSubcubeCode d)) (_ : E ⊆ ⋃ i, dyadicCoverPiece q (W i)),
    ∑' i, dyadicCoverCost s q (W i)

/-- Every finite or countable choice can be enumerated with the same cost and
union, using empty entries only as needed.

Math Workspace anchor: h-d45ec8d67ccc514d
-/
theorem exists_nat_dyadicCover_of_countable {d : ℕ} {ι : Type*} [Countable ι] (s : ℝ)
    (q : DyadicEuclideanCube d) (W : ι → Option (DyadicSubcubeCode d)) :
    ∃ V : ℕ → Option (DyadicSubcubeCode d),
      (⋃ n, dyadicCoverPiece q (V n)) = ⋃ i, dyadicCoverPiece q (W i) ∧
      (∑' n, dyadicCoverCost s q (V n)) = ∑' i, dyadicCoverCost s q (W i) := by
  classical
  letI : Encodable ι := Encodable.ofCountable ι
  let V (n : ℕ) := (Encodable.decode₂ ι n).bind W
  have hDecode (i : ι) : V (Encodable.encode i) = W i := by simp [V, Encodable.decode₂_encode]
  refine ⟨V, subset_antisymm ?_ ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    cases h : Encodable.decode₂ ι n with
    | none => simp [V, h, dyadicCoverPiece] at hn
    | some i => exact mem_iUnion.2 ⟨i, by simpa [V, h] using hn⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨Encodable.encode i, hDecode i ▸ hi⟩
  · have hSupport : Function.support (fun n => dyadicCoverCost s q (V n)) ⊆ range (Encodable.encode : ι → ℕ) := by
      intro n hn
      cases h : Encodable.decode₂ ι n with
      | none => exact ((Function.mem_support.1 hn) (by simp [V, h, dyadicCoverCost])).elim
      | some i => exact ⟨i, Encodable.decode₂_eq_some.1 h⟩
    rw [← Encodable.encode_injective.tsum_eq hSupport]
    exact tsum_congr fun i => congrArg (dyadicCoverCost s q) (hDecode i)

theorem dyadicContent_le_countableCover {d : ℕ} {ι : Type*} [Countable ι] (s : ℝ)
    (q : DyadicEuclideanCube d) {E : Set (EuclideanSpace ℝ (Fin d))}
    (W : ι → Option (DyadicSubcubeCode d)) (hE : E ⊆ ⋃ i, dyadicCoverPiece q (W i)) :
    dyadicContent s q E ≤ ∑' i, dyadicCoverCost s q (W i) := by
  obtain ⟨V, hUnion, hCost⟩ := exists_nat_dyadicCover_of_countable s q W
  unfold dyadicContent
  exact iInf_le_of_le V (iInf_le_of_le (hUnion ▸ hE) hCost.le)

/-- The precise lower conversion factor cancels the Euclidean diameter cost
factor of each genuine cube.

Math Workspace anchor: h-d45ec8d67ccc514d
-/
theorem dyadic_lower_factor_mul_cube_cost {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (q : DyadicEuclideanCube d) :
    ENNReal.ofReal ((d : ℝ)^(-s/2)) * (ediam q.cell)^s = ENNReal.ofReal (q.side ^ s) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdS : 0 ≤ (d : ℝ)^(-s/2) := Real.rpow_nonneg hdR.le _
  rw [q.ediam_cell, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) q.side_pos.le) hs.le,
    ← ENNReal.ofReal_mul hdS]
  congr 1
  rw [Real.mul_rpow (Real.sqrt_nonneg _) q.side_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hdR.le,
    ← mul_assoc, ← Real.rpow_add hdR, show -s/2 + (1/2 : ℝ)*s = 0 by ring, Real.rpow_zero, one_mul]

/-- The lower content bound holds for the original diameter power and the
infimum over genuine dyadic subcube covers.

Math Workspace anchor: h-d45ec8d67ccc514d
-/
theorem dyadicContent_lower_bound {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (q : DyadicEuclideanCube d) (E : Set (EuclideanSpace ℝ (Fin d))) :
    ENNReal.ofReal ((d : ℝ)^(-s/2)) * hausdorffContent s E ≤ dyadicContent s q E := by
  unfold dyadicContent
  refine le_iInf fun W => le_iInf fun hW => ?_
  have hOne (o : Option (DyadicSubcubeCode d)) :
      ENNReal.ofReal ((d : ℝ)^(-s/2)) * hausdorffContent s (dyadicCoverPiece q o) ≤ dyadicCoverCost s q o := by
    cases o with
    | none => simp [dyadicCoverPiece, dyadicCoverCost]
    | some p =>
      change _ * hausdorffContent s (dyadicSubcube q p).cell ≤ ENNReal.ofReal ((dyadicSubcube q p).side ^ s)
      rw [← dyadic_lower_factor_mul_cube_cost hd hs (dyadicSubcube q p)]
      exact mul_le_mul_right (OuterMeasure.mkMetric'.pre_le le_top) _
  have hCover := (measure_mono (μ := hausdorffContent s) hW).trans (measure_iUnion_le (μ := hausdorffContent s) _)
  exact (mul_le_mul_right hCover _).trans ((ENNReal.tsum_mul_left).symm.le.trans
    (ENNReal.tsum_le_tsum fun i => hOne (W i)))

end MathLibrary.GeometricMeasureTheory
