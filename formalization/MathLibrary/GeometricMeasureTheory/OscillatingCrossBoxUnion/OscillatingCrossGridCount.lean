import MathLibrary.GeometricMeasureTheory.OscillatingGridProduct.OscillatingBinaryGridProduct
import MathLibrary.GeometricMeasureTheory.HalfOpenGrids.UnitCubeGridCount

/-!
# Exact half-open grid counts for the crossing union
-/

namespace MathLibrary.GeometricMeasureTheory

open Bornology Filter Set
open scoped Topology

/-- The literal union of the two aligned products. -/
def alignedCrossUnion {d : ℕ} (A B I : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin (d + d))) :=
  alignedEuclideanProduct A I ∪ alignedEuclideanProduct I B

private theorem occupiedGridIndices_union_eq {d : ℕ} {r : ℝ} (hr : 0 < r)
    (S T : Set (EuclideanSpace ℝ (Fin d))) :
    occupiedGridIndices r (S ∪ T) = occupiedGridIndices r S ∪ occupiedGridIndices r T := by
  simp only [occupiedGridIndices_eq_image hr, image_union]

private theorem occupiedGridIndices_mono_of_subset {d : ℕ} {r : ℝ} (hr : 0 < r)
    {S T : Set (EuclideanSpace ℝ (Fin d))} (h : S ⊆ T) :
    occupiedGridIndices r S ⊆ occupiedGridIndices r T := by
  simp only [occupiedGridIndices_eq_image hr]
  exact image_mono h

/-- The overlap of the two collections of occupied cells is exactly the
collection belonging to the smaller product.

Math Workspace anchor: h-128d5565d547e0fe
-/
theorem occupiedGridIndices_cross_inter {d : ℕ} {r : ℝ} (hr : 0 < r)
    {A B I : Set (EuclideanSpace ℝ (Fin d))} (hA : A ⊆ I) (hB : B ⊆ I) :
    occupiedGridIndices r (alignedEuclideanProduct A I) ∩
      occupiedGridIndices r (alignedEuclideanProduct I B) =
      occupiedGridIndices r (alignedEuclideanProduct A B) := by
  have hi : Function.Injective (fun p : (Fin d → ℤ) × (Fin d → ℤ) => Fin.append p.1 p.2) := by
    intro p q h
    apply Prod.ext
    · funext i
      simpa only [Fin.append_left] using congrFun h (Fin.castAdd d i)
    · funext i
      simpa only [Fin.append_right] using congrFun h (Fin.natAdd d i)
  have hAI := occupiedGridIndices_mono_of_subset hr hA
  have hBI := occupiedGridIndices_mono_of_subset hr hB
  simp only [occupiedGridIndices_alignedEuclideanProduct hr]
  rw [← Set.image_inter hi, prod_inter_prod, inter_eq_left.2 hAI, inter_eq_right.2 hBI]

/-- Exact inclusion-exclusion for the finite set of occupied grid cells,
at every positive scale.

Math Workspace anchor: h-128d5565d547e0fe
-/
theorem gridCoverCount_alignedCrossUnion {d : ℕ} {r : ℝ} (hr : 0 < r)
    {A B I : Set (EuclideanSpace ℝ (Fin d))} (hI : IsBounded I) (hA : A ⊆ I) (hB : B ⊆ I) :
    gridCoverCount r (alignedCrossUnion A B I) =
      gridCoverCount r I * (gridCoverCount r A + gridCoverCount r B) -
      gridCoverCount r A * gridCoverCount r B := by
  have hF₁ := finite_occupiedGridIndices hr (alignedEuclideanProduct_isBounded (hI.subset hA) hI)
  have hF₂ := finite_occupiedGridIndices hr (alignedEuclideanProduct_isBounded hI (hI.subset hB))
  have h := ncard_union_add_ncard_inter _ _ hF₁ hF₂
  rw [← occupiedGridIndices_union_eq hr, occupiedGridIndices_cross_inter hr hA hB] at h
  change gridCoverCount r (alignedCrossUnion A B I) + gridCoverCount r (alignedEuclideanProduct A B) =
    gridCoverCount r (alignedEuclideanProduct A I) + gridCoverCount r (alignedEuclideanProduct I B) at h
  simp only [gridCoverCount_alignedEuclideanProduct hr] at h
  rw [mul_comm (gridCoverCount r A) (gridCoverCount r I)] at h
  rw [Nat.mul_add]
  omega

/-- The larger of the two pieces gives the lower estimate. The sum of
both piece counts gives the upper estimate.

Math Workspace anchor: h-128d5565d547e0fe
-/
theorem gridCoverCount_alignedCrossUnion_bounds {d : ℕ} {r : ℝ} (hr : 0 < r)
    {A B I : Set (EuclideanSpace ℝ (Fin d))} (hI : IsBounded I) (hA : A ⊆ I) (hB : B ⊆ I) :
    gridCoverCount r I * max (gridCoverCount r A) (gridCoverCount r B) ≤
      gridCoverCount r (alignedCrossUnion A B I) ∧
    gridCoverCount r (alignedCrossUnion A B I) ≤
      2 * gridCoverCount r I * max (gridCoverCount r A) (gridCoverCount r B) := by
  let a := gridCoverCount r A
  let b := gridCoverCount r B
  let m := gridCoverCount r I
  have ha : a ≤ m := ncard_le_ncard (occupiedGridIndices_mono_of_subset hr hA)
    (finite_occupiedGridIndices hr hI)
  have hb : b ≤ m := ncard_le_ncard (occupiedGridIndices_mono_of_subset hr hB)
    (finite_occupiedGridIndices hr hI)
  rw [gridCoverCount_alignedCrossUnion hr hI hA hB]
  change m * max a b ≤ m * (a + b) - a * b ∧ m * (a + b) - a * b ≤ 2 * m * max a b
  constructor
  · rw [mul_max_of_nonneg _ _ (Nat.zero_le _), Nat.mul_add]
    refine max_le ?_ ?_
    · have h : a * b ≤ m * b := Nat.mul_le_mul_right b ha
      omega
    · have h : a * b ≤ m * a := by
        simpa only [mul_comm] using Nat.mul_le_mul_left a hb
      omega
  · calc
      _ ≤ m * (a + b) := Nat.sub_le _ _
      _ ≤ m * (max a b + max a b) := Nat.mul_le_mul_left m (add_le_add (le_max_left _ _) (le_max_right _ _))
      _ = _ := by ring

/-- The half-open unit interval placed on the one-dimensional Euclidean grid. -/
def oscillatingCrossUnitInterval : Set (EuclideanSpace ℝ (Fin 1)) :=
  realGridSet (Ico 0 1)

/-- The actual union in the exercise, using the already constructed
alternating binary factors.

Math Workspace anchor: h-128d5565d547e0fe
-/
def oscillatingCrossUnion : Set (EuclideanSpace ℝ (Fin 2)) :=
  alignedCrossUnion (realGridSet oscillatingBinaryA) (realGridSet oscillatingBinaryB)
    oscillatingCrossUnitInterval

theorem oscillatingCrossUnitInterval_isBounded : IsBounded oscillatingCrossUnitInterval := by
  refine (closedEuclideanUnitCube_isBounded 1).subset ?_
  rintro _ ⟨x, hx, rfl⟩ i
  exact ⟨hx.1, hx.2.le⟩

theorem oscillatingCross_factors_subset :
    realGridSet oscillatingBinaryA ⊆ oscillatingCrossUnitInterval ∧
    realGridSet oscillatingBinaryB ⊆ oscillatingCrossUnitInterval :=
  ⟨image_mono (restrictedBinarySet_nonempty_subset_Ico
    oscillatingBinaryOddPositions_complement_infinite).2,
    image_mono (restrictedBinarySet_nonempty_subset_Ico
    oscillatingBinaryEvenPositions_complement_infinite).2⟩

theorem oscillatingCrossUnion_isBounded : IsBounded oscillatingCrossUnion := by
  have hI := oscillatingCrossUnitInterval_isBounded
  obtain ⟨hA, hB⟩ := oscillatingCross_factors_subset
  exact (alignedEuclideanProduct_isBounded (hI.subset hA) hI).union
    (alignedEuclideanProduct_isBounded hI (hI.subset hB))

theorem oscillatingCrossUnion_nonempty : oscillatingCrossUnion.Nonempty := by
  have hI : oscillatingCrossUnitInterval.Nonempty :=
    (show (Ico (0 : ℝ) 1).Nonempty from ⟨0, le_rfl, zero_lt_one⟩).image _
  have hA : (realGridSet oscillatingBinaryA).Nonempty :=
    oscillatingBinary_factors_nonempty_compact.1.image _
  exact (alignedEuclideanProduct_nonempty hA hI).mono subset_union_left

theorem gridCoverCount_oscillatingCrossUnion_formula {r : ℝ} (hr : 0 < r) :
    gridCoverCount r oscillatingCrossUnion =
      gridCoverCount r oscillatingCrossUnitInterval *
        (gridCoverCount r (realGridSet oscillatingBinaryA) + gridCoverCount r (realGridSet oscillatingBinaryB)) -
        gridCoverCount r (realGridSet oscillatingBinaryA) * gridCoverCount r (realGridSet oscillatingBinaryB) :=
  gridCoverCount_alignedCrossUnion hr oscillatingCrossUnitInterval_isBounded
    oscillatingCross_factors_subset.1 oscillatingCross_factors_subset.2

/-- At reciprocal integral scales, the half-open unit interval uses exactly
the indices from zero up to but excluding the reciprocal. -/
theorem gridCoverCount_crossUnitInterval_reciprocal {m : ℕ} (hm : 0 < m) :
    gridCoverCount (1 / (m : ℝ)) oscillatingCrossUnitInterval = m := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hr : 0 < 1 / (m : ℝ) := by positivity
  rw [oscillatingCrossUnitInterval, gridCoverCount_realGridSet hr]
  have hIndex : (fun x : ℝ => ⌊x / (1 / (m : ℝ))⌋) = fun x : ℝ => ⌊x * m⌋ := by
    funext x
    rw [one_div, div_inv_eq_mul]
  have hImg : (fun x : ℝ => ⌊x * m⌋) '' Ico 0 1 = Ico (0 : ℤ) (m : ℤ) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Int.floor_nonneg.2 (mul_nonneg hx.1 hmR.le),
        Int.floor_lt.2 (by simpa only [Int.cast_natCast, one_mul] using mul_lt_mul_of_pos_right hx.2 hmR)⟩
    · intro hz
      have hLow : 0 ≤ (z : ℝ) := by exact_mod_cast hz.1
      have hHigh : (z : ℝ) < m := by exact_mod_cast hz.2
      refine ⟨(z : ℝ) / m, ⟨div_nonneg hLow hmR.le, (div_lt_one hmR).2 hHigh⟩, ?_⟩
      change ⌊(z : ℝ) / m * m⌋ = z
      rw [div_mul_cancel₀ _ hmR.ne', Int.floor_intCast]
  rw [hIndex, hImg, ← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico]
  simp

/-- The exact three dyadic counts used in the solution.

Math Workspace anchor: h-128d5565d547e0fe
-/
theorem oscillatingCross_dyadic_counts (k : ℕ) :
    gridCoverCount (geometricBoxScale 2 k) oscillatingCrossUnitInterval = 2^k ∧
    gridCoverCount (geometricBoxScale 2 k) (realGridSet oscillatingBinaryA) =
      2 ^ restrictedBinaryPositionCount oscillatingBinaryOddPositions k ∧
    gridCoverCount (geometricBoxScale 2 k) (realGridSet oscillatingBinaryB) =
      2 ^ (k - restrictedBinaryPositionCount oscillatingBinaryOddPositions k) := by
  have hCount := restrictedBinaryPositionCount_positive_complement_sum
    (rapidBinaryBlockPositions_subset_positive Odd) k
  rw [← oscillatingBinaryOddPositions, ← oscillatingBinaryEvenPositions_eq_complement] at hCount
  have hEven : restrictedBinaryPositionCount oscillatingBinaryEvenPositions k =
      k - restrictedBinaryPositionCount oscillatingBinaryOddPositions k := by omega
  refine ⟨?_, ?_, ?_⟩
  · have hm : 0 < (2 : ℕ)^k := by positivity
    have he : geometricBoxScale 2 k = 1 / ((2^k : ℕ) : ℝ) := by
      rw [geometricBoxScale, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
    rw [he, gridCoverCount_crossUnitInterval_reciprocal hm]
  · exact restrictedBinary_gridCoverCount oscillatingBinaryOddPositions_complement_infinite k
  · rw [show geometricBoxScale 2 k = (2⁻¹ : ℝ)^k from rfl, oscillatingBinaryB,
      restrictedBinary_gridCoverCount oscillatingBinaryEvenPositions_complement_infinite, hEven]

/-- The solution's two bounds on the sampled exponent, with its explicit
error of at most one reciprocal index.

Math Workspace anchor: h-128d5565d547e0fe
-/
theorem oscillatingCross_sampledExponent_bounds {k : ℕ} (hk : 0 < k) :
    1 + max (restrictedBinaryPositionRatio oscillatingBinaryOddPositions k)
      (1 - restrictedBinaryPositionRatio oscillatingBinaryOddPositions k) ≤
      sampledCoveringExponent 2 (fun r => gridCoverCount r oscillatingCrossUnion) k ∧
    sampledCoveringExponent 2 (fun r => gridCoverCount r oscillatingCrossUnion) k ≤
      1 + max (restrictedBinaryPositionRatio oscillatingBinaryOddPositions k)
        (1 - restrictedBinaryPositionRatio oscillatingBinaryOddPositions k) + 1 / (k : ℝ) := by
  let p := restrictedBinaryPositionCount oscillatingBinaryOddPositions k
  let j := max p (k - p)
  have hp : p ≤ k := restrictedBinaryPositionCount_le _ _
  have hr : 0 < geometricBoxScale 2 k := pow_pos (by norm_num : 0 < (2 : ℝ)⁻¹) _
  obtain ⟨hI, hA, hB⟩ := oscillatingCross_dyadic_counts k
  have h := gridCoverCount_alignedCrossUnion_bounds hr oscillatingCrossUnitInterval_isBounded
    oscillatingCross_factors_subset.1 oscillatingCross_factors_subset.2
  change _ ≤ gridCoverCount (geometricBoxScale 2 k) oscillatingCrossUnion ∧
    gridCoverCount (geometricBoxScale 2 k) oscillatingCrossUnion ≤ _ at h
  have hMono : Monotone (fun n : ℕ => (2 : ℕ)^n) := pow_right_mono₀ (by decide)
  have hMax : max ((2 : ℕ)^p) (2^(k - p)) = 2^j :=
    (show (2 : ℕ)^j = max ((2 : ℕ)^p) (2^(k - p)) from hMono.map_max).symm
  rw [hI, hA, hB, hMax] at h
  have hLowNat : (2 : ℕ)^(k + j) ≤ gridCoverCount (geometricBoxScale 2 k) oscillatingCrossUnion := by
    rw [pow_add]
    exact h.1
  have hHighNat : gridCoverCount (geometricBoxScale 2 k) oscillatingCrossUnion ≤ (2 : ℕ)^(k + j + 1) :=
    h.2.trans_eq (by rw [pow_add, pow_one, pow_add]; ring)
  have hlo : (2 : ℝ)^(k + j) ≤ (gridCoverCount (geometricBoxScale 2 k) oscillatingCrossUnion : ℝ) := by
    exact_mod_cast hLowNat
  have hhi : (gridCoverCount (geometricBoxScale 2 k) oscillatingCrossUnion : ℝ) ≤
      (2 : ℝ)^(k + j + 1) := by exact_mod_cast hHighNat
  have hPos : 0 < (gridCoverCount (geometricBoxScale 2 k) oscillatingCrossUnion : ℝ) :=
    (pow_pos (by norm_num) _).trans_le hlo
  have hLog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hDen : 0 < (k : ℝ) * Real.log 2 := mul_pos hkR hLog
  have hRatio : (j : ℝ) / (k : ℝ) = max (restrictedBinaryPositionRatio oscillatingBinaryOddPositions k)
      (1 - restrictedBinaryPositionRatio oscillatingBinaryOddPositions k) := by
    have hComplement : ((k - p : ℕ) : ℝ) / (k : ℝ) = 1 - (p : ℝ) / (k : ℝ) := by
      rw [Nat.cast_sub hp]
      field_simp
    dsimp only [j]
    rw [Nat.cast_max, ← max_div_div_right hkR.le, hComplement]
    rfl
  have hLogRatio (n : ℕ) :
      Real.log ((2 : ℝ)^n) / ((k : ℝ) * Real.log 2) = (n : ℝ) / (k : ℝ) := by
    rw [Real.log_pow, mul_div_mul_right _ _ hLog.ne']
  have hLowRatio := div_le_div_of_nonneg_right (Real.log_le_log (pow_pos (by norm_num) _) hlo) hDen.le
  have hHighRatio := div_le_div_of_nonneg_right (Real.log_le_log hPos hhi) hDen.le
  unfold sampledCoveringExponent
  rw [hLogRatio, Nat.cast_add, add_div, div_self hkR.ne', hRatio] at hLowRatio
  rw [hLogRatio, Nat.cast_add, Nat.cast_add, Nat.cast_one, add_div, add_div, div_self hkR.ne', hRatio]
    at hHighRatio
  exact ⟨hLowRatio, hHighRatio⟩

end MathLibrary.GeometricMeasureTheory
