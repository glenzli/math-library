import MathLibrary.GeometricMeasureTheory.CompactTransportAtomicFlatTheorem.CompactTransportAtomicFlatTheorem
import Mathlib.Analysis.Convex.Function

/-! # Dependence of the actual atomic flat norm on the scale -/

open Set
open scoped NNReal ENNReal

namespace MathLibrary.GeometricMeasureTheory

variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem exists_min_atomic_matrix_cost_of_positive_scale
    (p : I → E) (q : J → E) (a : I → ℝ≥0) (b : J → ℝ≥0) {scale : ℝ} (hscale : 0 < scale) :
    ∃ z : I → J → ℝ, FinitePartialTransportFeasible (fun i => (a i : ℝ)) (fun j => (b j : ℝ)) z ∧
      euclideanScaledFlatNorm scale (compactTransportAtomicDifference p q a b) =
        ENNReal.ofReal (compactTransportAtomicMatrixCost scale p q a b z) ∧
      (euclideanScaledFlatNorm scale (compactTransportAtomicDifference p q a b)).toReal =
        compactTransportAtomicMatrixCost scale p q a b z ∧
      ∀ z', FinitePartialTransportFeasible (fun i => (a i : ℝ)) (fun j => (b j : ℝ)) z' →
        compactTransportAtomicMatrixCost scale p q a b z ≤ compactTransportAtomicMatrixCost scale p q a b z' := by
  let L := scale.toNNReal
  have hL : 0 < L := Real.toNNReal_pos.mpr hscale
  obtain ⟨z, _, hz, _, _, hFlat, hReal, _, hMin, _⟩ := exists_compact_transport_atomic_flat_theorem L hL p q a b
  exact ⟨z, hz, by simpa only [L, Real.coe_toNNReal _ hscale.le] using hFlat,
    by simpa only [L, Real.coe_toNNReal _ hscale.le] using hReal,
    by simpa only [L, Real.coe_toNNReal _ hscale.le] using hMin⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem matrix_cost_mono_scale (p : I → E) (q : J → E) (a : I → ℝ≥0) (b : J → ℝ≥0)
    {z : I → J → ℝ} (hz : ∀ i j, 0 ≤ z i j) {s t : ℝ} (hst : s ≤ t) :
    compactTransportAtomicMatrixCost s p q a b z ≤ compactTransportAtomicMatrixCost t p q a b z := by
  have hLength : 0 ≤ ∑ i, ∑ j, dist (p i) (q j) * z i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg dist_nonneg (hz i j)
  unfold compactTransportAtomicMatrixCost
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hst hLength)

/-- The true atomic flat norm is nondecreasing at positive scales. -/
theorem monotoneOn_compact_transport_atomic_flat_scale
    (p : I → E) (q : J → E) (a : I → ℝ≥0) (b : J → ℝ≥0) :
    MonotoneOn (fun scale : ℝ => (euclideanScaledFlatNorm scale
      (compactTransportAtomicDifference p q a b)).toReal) (Ioi 0) := by
  intro s hs t ht hst
  obtain ⟨z, hz, _, hReal, _⟩ := exists_min_atomic_matrix_cost_of_positive_scale p q a b ht
  change (euclideanScaledFlatNorm s (compactTransportAtomicDifference p q a b)).toReal ≤
    (euclideanScaledFlatNorm t (compactTransportAtomicDifference p q a b)).toReal
  rw [hReal]
  exact (euclidean_scaled_flat_norm_toReal_le_atomic_matrix_cost_of_feasible s hs.le p q a b z hz).trans
    (matrix_cost_mono_scale p q a b hz.1 hst)

/-- The flat norm is concave at positive scales: its minimizing matrix at the
interpolated scale is feasible at each endpoint. -/
theorem concaveOn_compact_transport_atomic_flat_scale
    (p : I → E) (q : J → E) (a : I → ℝ≥0) (b : J → ℝ≥0) :
    ConcaveOn ℝ (Ioi 0) (fun scale : ℝ => (euclideanScaledFlatNorm scale
      (compactTransportAtomicDifference p q a b)).toReal) := by
  refine ⟨convex_Ioi 0, ?_⟩
  intro s hs t ht r w hr hw hSum
  have hScale : r * s + w * t ∈ Ioi (0 : ℝ) := (convex_Ioi (0 : ℝ)) hs ht hr hw hSum
  obtain ⟨z, hz, _, hReal, _⟩ := exists_min_atomic_matrix_cost_of_positive_scale p q a b hScale
  have hS := euclidean_scaled_flat_norm_toReal_le_atomic_matrix_cost_of_feasible s hs.le p q a b z hz
  have hT := euclidean_scaled_flat_norm_toReal_le_atomic_matrix_cost_of_feasible t ht.le p q a b z hz
  simp only [smul_eq_mul, hReal]
  refine (add_le_add (mul_le_mul_of_nonneg_left hS hr) (mul_le_mul_of_nonneg_left hT hw)).trans_eq ?_
  unfold compactTransportAtomicMatrixCost
  set C : ℝ := (∑ i, (a i : ℝ)) + (∑ j, (b j : ℝ)) - 2 * ∑ i, ∑ j, z i j
  set D : ℝ := ∑ i, ∑ j, dist (p i) (q j) * z i j
  calc
    r * (C + s * D) + w * (C + t * D) = (r + w) * C + (r * s + w * t) * D := by ring
    _ = _ := by rw [hSum, one_mul]

/-- Positive dilation of the actual point configuration multiplies the scale
in the flat norm and preserves the feasible matrix domain. -/
theorem compact_transport_atomic_scaled_flat_norm_dilation
    (p : I → E) (q : J → E) (a : I → ℝ≥0) (b : J → ℝ≥0)
    {scale t : ℝ} (hscale : 0 < scale) (ht : 0 < t) :
    euclideanScaledFlatNorm scale
      (compactTransportAtomicDifference (fun i => t • p i) (fun j => t • q j) a b) =
      euclideanScaledFlatNorm (scale * t) (compactTransportAtomicDifference p q a b) := by
  let P (i : I) := t • p i
  let Q (j : J) := t • q j
  have hCost (z : I → J → ℝ) : compactTransportAtomicMatrixCost scale P Q a b z =
      compactTransportAtomicMatrixCost (scale * t) p q a b z := by
    simp only [P, Q, compactTransportAtomicMatrixCost, dist_smul₀, Real.norm_eq_abs, abs_of_pos ht,
      mul_assoc, ← Finset.mul_sum]
  obtain ⟨z, hz, hFlatZ, _, hMinZ⟩ := exists_min_atomic_matrix_cost_of_positive_scale P Q a b hscale
  obtain ⟨w, hw, hFlatW, _, hMinW⟩ := exists_min_atomic_matrix_cost_of_positive_scale p q a b (mul_pos hscale ht)
  change euclideanScaledFlatNorm scale (compactTransportAtomicDifference P Q a b) = _
  rw [hFlatZ, hFlatW, hCost z]
  refine congrArg ENNReal.ofReal (le_antisymm ?_ (hMinW z hz))
  simpa only [hCost] using hMinZ w hw

end MathLibrary.GeometricMeasureTheory
