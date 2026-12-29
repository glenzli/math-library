import MathLibrary.GeometricMeasureTheory.CriticalVectorFibers.RankDeficientImageBox
import MathLibrary.GeometricMeasureTheory.BoxCovers.EuclideanBoxDimension
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal Topology

local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

/-- The factor, independent of mesh, in the rank-deficient image-volume bound. -/
noncomputable def vectorCriticalBoxCoefficient (k : ℕ) (M ε : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * ε) * (ENNReal.ofReal (2 * (M + 1))) ^ (k - 1)

private theorem criticalBox_volume_factor {k : ℕ} (hk : 0 < k) {M ε r : ℝ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε) :
    ENNReal.ofReal (2 * ε * r) * (ENNReal.ofReal (2 * (M + 1) * r)) ^ (k - 1) =
      vectorCriticalBoxCoefficient k M ε * (ENNReal.ofReal r) ^ k := by
  rw [vectorCriticalBoxCoefficient, ENNReal.ofReal_mul (show 0 ≤ 2 * ε by positivity),
    ENNReal.ofReal_mul (show 0 ≤ 2 * (M + 1) by positivity), mul_pow]
  calc
    _ = (ENNReal.ofReal (2 * ε) * (ENNReal.ofReal (2 * (M + 1))) ^ (k - 1)) *
        ((ENNReal.ofReal r) ^ (k - 1) * ENNReal.ofReal r) := by ac_rfl
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hk]

/-- The verified closed Cartesian grid, clipped to the true compact set,
gives compact pieces with the required image-volume bound. Its finite
index set has the exact grid cardinality from the bounding cube.

Math Workspace anchor: h-297ae29bdb8cd8d1
-/
theorem exists_vectorCriticalGrid_cover {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    {f : 𝔼[d] → 𝔼[k]} {K : Set 𝔼[d]} (hK : IsCompact K)
    {R M r ε : ℝ} (hR : 1 ≤ R) (hCoordinates : ∀ p ∈ K, ∀ i, p i ∈ Icc (-R) R)
    (hM : 0 ≤ M) (hr : 0 < r) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hCritical : ∀ x ∈ K, ¬ Surjective (fderiv ℝ f x))
    (hNorm : ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ M)
    (hTaylor : ∀ x ∈ K, ∀ y ∈ K, dist y x ≤ r →
      ‖f y - f x - (fderiv ℝ f x) (y - x)‖ ≤ ε * dist y x) :
    ∃ P : Fin (⌈2 * R * Real.sqrt d / r⌉₊ ^ d) → Set 𝔼[d], K ⊆ ⋃ j, P j ∧
      (∀ j, P j ⊆ K) ∧ (∀ j, IsCompact (P j)) ∧
      (∀ j, ediam (P j) ≤ ENNReal.ofReal r) ∧
      (∀ j, volume (f '' P j) ≤ vectorCriticalBoxCoefficient k M ε * (ENNReal.ofReal r) ^ k) := by
  classical
  obtain ⟨Q, hQ⟩ := exists_euclidean_diameterCover_grid hd hR hr hCoordinates
  let P := fun j => K ∩ closure (Q j)
  have hSubset (j) : P j ⊆ K := inter_subset_left
  have hCompact (j) : IsCompact (P j) := hK.inter_right isClosed_closure
  have hDiam (j) : ediam (P j) ≤ ENNReal.ofReal r := by
    apply (ediam_mono inter_subset_right).trans
    simpa only [ediam_closure] using (hQ.2 j).2
  refine ⟨P, ?_, hSubset, hCompact, hDiam, ?_⟩
  · intro p hp
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hQ.1 hp)
    exact mem_iUnion.2 ⟨j, hp, subset_closure hj⟩
  · intro j
    by_cases hNonempty : (P j).Nonempty
    · obtain ⟨x, hx⟩ := hNonempty
      have hDistance (y : 𝔼[d]) (hy : y ∈ P j) : dist y x ≤ r := by
        have h := (edist_le_ediam_of_mem hy hx).trans (hDiam j)
        rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hr.le] at h
        exact h
      obtain ⟨B, _, hImage, hVolume⟩ := exists_rankDeficient_image_mixed_box
        f (fderiv ℝ f x) (hCritical x hx.1) x (P j) (hNorm x hx.1) hε hε₁ hr.le
        (fun y hy => by simpa only [dist_eq_norm] using hDistance y hy)
        (fun y hy => by simpa only [dist_eq_norm] using hTaylor x hx.1 y hy.1 (hDistance y hy))
      exact (measure_mono hImage).trans_eq (hVolume.trans (criticalBox_volume_factor hk hM hε))
    · simp only [Set.not_nonempty_iff_eq_empty.mp hNonempty, image_empty, measure_empty, zero_le]

/-- Each target point counts only the source pieces whose true image contains it.
This convention also counts one per active cube in codimension zero. -/
noncomputable def vectorFiberGridCost {I X Y : Type*} [Fintype I] (f : X → Y)
    (P : I → Set X) (m : ℕ) (r : ℝ≥0∞) (t : Y) : ℝ≥0∞ :=
  ∑ i, (f '' P i).indicator (fun _ => r ^ m) t

theorem measurable_vectorFiberGridCost {I X Y : Type*} [Fintype I] [MeasurableSpace Y]
    {f : X → Y} {P : I → Set X} (m : ℕ) (r : ℝ≥0∞) (hP : ∀ i, MeasurableSet (f '' P i)) :
    Measurable (vectorFiberGridCost f P m r) := by
  have hMeas (i : I) : Measurable ((f '' P i).indicator (fun _ => r ^ m)) :=
    measurable_const.indicator (hP i)
  simpa only [vectorFiberGridCost, tsum_fintype] using Measurable.ennreal_tsum hMeas

/-- Integrating the explicit measurable active-cube majorant sums the true
Lebesgue volumes of their corresponding projected pieces.

Math Workspace anchor: h-297ae29bdb8cd8d1
-/
theorem lintegral_vectorFiberGridCost {I X Y : Type*} [Fintype I] [MeasurableSpace Y]
    (μ : Measure Y) {f : X → Y} {P : I → Set X} (m : ℕ) (r : ℝ≥0∞)
    (hP : ∀ i, MeasurableSet (f '' P i)) :
    (∫⁻ t, vectorFiberGridCost f P m r t ∂μ) = ∑ i, r ^ m * μ (f '' P i) := by
  have hMeas (i : I) : Measurable ((f '' P i).indicator (fun _ => r ^ m)) :=
    measurable_const.indicator (hP i)
  rw [show vectorFiberGridCost f P m r = (fun t => ∑ i, (f '' P i).indicator (fun _ => r ^ m) t)
    by rfl, lintegral_finset_sum Finset.univ (fun i _ => hMeas i)]
  simp_rw [lintegral_indicator_const (hP _)]

end MathLibrary.GeometricMeasureTheory
