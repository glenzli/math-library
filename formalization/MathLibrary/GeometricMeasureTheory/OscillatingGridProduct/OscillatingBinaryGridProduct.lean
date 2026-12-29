import MathLibrary.GeometricMeasureTheory.OscillatingGridProduct.RestrictedBinaryDyadicExponent
import MathLibrary.GeometricMeasureTheory.GeometricScales.GridGeometricScales
import MathLibrary.GeometricMeasureTheory.GridProductDimensions.GridProductDimensionBounds
import MathLibrary.GeometricMeasureTheory.LipschitzBoxDimensions.LipschitzBoxCover

namespace MathLibrary.GeometricMeasureTheory

open Set Filter Metric Bornology
open scoped Topology

/-- A selects the odd blocks of the positive binary positions. -/
def oscillatingBinaryOddPositions : Set ℕ := rapidBinaryBlockPositions Odd

/-- B selects the even blocks of the positive binary positions. -/
def oscillatingBinaryEvenPositions : Set ℕ := rapidBinaryBlockPositions Even

/-- The real set from the odd blocks.

Math Workspace anchor: h-e125ed546279387c
-/
def oscillatingBinaryA : Set ℝ := restrictedBinarySet oscillatingBinaryOddPositions

/-- The real set from the even blocks.

Math Workspace anchor: h-e125ed546279387c
-/
def oscillatingBinaryB : Set ℝ := restrictedBinarySet oscillatingBinaryEvenPositions

theorem oscillatingBinaryEvenPositions_eq_complement :
    oscillatingBinaryEvenPositions = Ioi 0 \ oscillatingBinaryOddPositions := by
  simpa only [oscillatingBinaryEvenPositions, oscillatingBinaryOddPositions, Nat.not_odd_iff_even] using
    rapidBinaryBlockPositions_compl_positive Odd

private theorem odd_block_frequently : ∃ᶠ j : ℕ in atTop, Odd j :=
  frequently_atTop.2 fun n => ⟨2 * n + 1, by omega, Nat.odd_iff.2 (by omega)⟩

private theorem even_block_frequently : ∃ᶠ j : ℕ in atTop, Even j :=
  frequently_atTop.2 fun n => ⟨2 * n, by omega, Nat.even_iff.2 (by omega)⟩

private theorem not_odd_block_frequently : ∃ᶠ j : ℕ in atTop, ¬ Odd j :=
  even_block_frequently.mono fun _ hj => Nat.not_odd_iff_even.2 hj

private theorem not_even_block_frequently : ∃ᶠ j : ℕ in atTop, ¬ Even j :=
  odd_block_frequently.mono fun _ hj he => (Nat.not_odd_iff_even.2 he) hj

private theorem rapidBinary_complement_infinite {q : ℕ → Prop}
    (hq : ∃ᶠ j : ℕ in atTop, ¬ q j) : (Ioi 0 \ rapidBinaryBlockPositions q).Infinite := by
  rw [← rapidBinaryBlockPositions_compl_positive]
  exact rapidBinaryBlockPositions_infinite_of_frequently hq

theorem oscillatingBinaryOddPositions_complement_infinite :
    (Ioi 0 \ oscillatingBinaryOddPositions).Infinite :=
  rapidBinary_complement_infinite not_odd_block_frequently

theorem oscillatingBinaryEvenPositions_complement_infinite :
    (Ioi 0 \ oscillatingBinaryEvenPositions).Infinite :=
  rapidBinary_complement_infinite not_even_block_frequently

/-- The two specified real factors are nonempty compact sets.

Math Workspace anchor: h-e125ed546279387c
-/
theorem oscillatingBinary_factors_nonempty_compact :
    oscillatingBinaryA.Nonempty ∧ IsCompact oscillatingBinaryA ∧
      oscillatingBinaryB.Nonempty ∧ IsCompact oscillatingBinaryB :=
  ⟨(restrictedBinarySet_nonempty_subset_Ico oscillatingBinaryOddPositions_complement_infinite).1,
    isCompact_restrictedBinarySet _, (restrictedBinarySet_nonempty_subset_Ico
      oscillatingBinaryEvenPositions_complement_infinite).1, isCompact_restrictedBinarySet _⟩

private def realGridPoint (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ => x)

private theorem realGridPoint_isometry : Isometry realGridPoint :=
  Isometry.of_dist_eq fun x y => by
    rw [EuclideanSpace.dist_eq, Fintype.sum_unique]
    exact Real.sqrt_sq dist_nonneg

private theorem realGridCoordinate_dist (x y : EuclideanSpace ℝ (Fin 1)) :
    dist (x 0) (y 0) = dist x y := by
  rw [EuclideanSpace.dist_eq, Fintype.sum_unique, Real.sqrt_sq dist_nonneg,
    Subsingleton.elim (default : Fin 1) 0]

private theorem isCompact_realGridSet_of_isCompact {S : Set ℝ} (hS : IsCompact S) :
    IsCompact (realGridSet S) :=
  hS.image realGridPoint_isometry.continuous

theorem realGridSet_boxDimensions_eq_of_isCompact {S : Set ℝ} (hS : IsCompact S) (hne : S.Nonempty) :
    lowerBoxDimension (realGridSet S) = lowerBoxDimension S ∧
      upperBoxDimension (realGridSet S) = upperBoxDimension S := by
  have hCount {r : ℝ} (hr : 0 < r) :
      diameterCoveringNumber r (realGridSet S) = diameterCoveringNumber r S := by
    have hF := diameterCoveringNumber_image_le_of_lipschitzOn realGridPoint hS.totallyBounded hne
      (L := 1) zero_le_one hr (fun x _ y _ => by rw [realGridPoint_isometry.dist_eq, one_mul])
    have hB := diameterCoveringNumber_image_le_of_lipschitzOn
      (fun x : EuclideanSpace ℝ (Fin 1) => x 0) (isCompact_realGridSet_of_isCompact hS).totallyBounded
      (hne.image realGridPoint) (L := 1) zero_le_one hr
      (fun x _ y _ => by rw [realGridCoordinate_dist, one_mul])
    have hImage : (fun x : EuclideanSpace ℝ (Fin 1) => x 0) '' realGridSet S = S := by
      rw [realGridSet, image_image]
      exact image_id S
    rw [one_mul, hImage] at hB
    exact le_antisymm (by simpa only [one_mul] using hF) hB
  have hEq : boxCoveringExponent (realGridSet S) =ᶠ[boxScaleFilter] boxCoveringExponent S := by
    filter_upwards [show ∀ᶠ r in boxScaleFilter, r ∈ Ioo (0 : ℝ) 1 from self_mem_nhdsWithin] with r hr
    simp only [boxCoveringExponent, hCount hr.1]
  exact ⟨liminf_congr hEq, limsup_congr hEq⟩

private theorem rapidBinaryFactorGrid_boxDimensions (q : ℕ → Prop)
    (hq : ∃ᶠ j : ℕ in atTop, q j) (hnq : ∃ᶠ j : ℕ in atTop, ¬ q j) :
    lowerBoxDimension (realGridSet (restrictedBinarySet (rapidBinaryBlockPositions q))) = 0 ∧
      upperBoxDimension (realGridSet (restrictedBinarySet (rapidBinaryBlockPositions q))) = 1 := by
  let S := rapidBinaryBlockPositions q
  let A := realGridSet (restrictedBinarySet S)
  have hS := rapidBinary_complement_infinite hnq
  have hAb : IsBounded A :=
    (isCompact_realGridSet_of_isCompact (isCompact_restrictedBinarySet S)).isBounded
  have hAne : A.Nonempty := (restrictedBinarySet_nonempty_subset_Ico hS).1.image realGridPoint
  obtain ⟨hL, hU⟩ := euclidean_boxDimensions_eq_geometric_gridCount (by decide : 0 < 1)
    (by norm_num : (1 : ℝ) < 2) hAb hAne
  have hEq : sampledCoveringExponent 2 (fun r => gridCoverCount r A) = restrictedBinaryPositionRatio S :=
    funext (restrictedBinaryGrid_sampledExponent hS)
  rw [hEq] at hL hU
  have hLim := rapidBinary_density_limits q hq hnq (by norm_num : (0 : ℝ) ≤ 1)
  simp only [one_mul] at hLim
  exact ⟨hL.trans hLim.1, hU.trans hLim.2⟩

/-- Both real factors have lower box dimension zero and upper box dimension
one, with the full definition of the dimensions on the real line.

Math Workspace anchor: h-e125ed546279387c
-/
theorem oscillatingBinary_factors_boxDimensions :
    lowerBoxDimension oscillatingBinaryA = 0 ∧ upperBoxDimension oscillatingBinaryA = 1 ∧
      lowerBoxDimension oscillatingBinaryB = 0 ∧ upperBoxDimension oscillatingBinaryB = 1 := by
  obtain ⟨hneA, hcompA, hneB, hcompB⟩ := oscillatingBinary_factors_nonempty_compact
  obtain ⟨hAL, hAU⟩ := realGridSet_boxDimensions_eq_of_isCompact hcompA hneA
  obtain ⟨hBL, hBU⟩ := realGridSet_boxDimensions_eq_of_isCompact hcompB hneB
  obtain ⟨hLoA, hHiA⟩ := rapidBinaryFactorGrid_boxDimensions Odd odd_block_frequently not_odd_block_frequently
  obtain ⟨hLoB, hHiB⟩ := rapidBinaryFactorGrid_boxDimensions Even even_block_frequently not_even_block_frequently
  exact ⟨hAL.symm.trans hLoA, hAU.symm.trans hHiA, hBL.symm.trans hLoB, hBU.symm.trans hHiB⟩

private theorem oscillatingBinary_positionRatio_add {k : ℕ} (hk : 0 < k) :
    restrictedBinaryPositionRatio oscillatingBinaryOddPositions k +
      restrictedBinaryPositionRatio oscillatingBinaryEvenPositions k = 1 := by
  have hCount := restrictedBinaryPositionCount_positive_complement_sum
    (rapidBinaryBlockPositions_subset_positive Odd) k
  have hCast : (restrictedBinaryPositionCount oscillatingBinaryOddPositions k : ℝ) +
      (restrictedBinaryPositionCount oscillatingBinaryEvenPositions k : ℝ) = (k : ℝ) := by
    rw [oscillatingBinaryEvenPositions_eq_complement]
    exact_mod_cast hCount
  unfold restrictedBinaryPositionRatio
  rw [← add_div, hCast, div_self (Nat.cast_pos.mpr hk).ne']

/-- On each positive dyadic level, the complementary product has exponent
one, while the square has twice the first factor's exponent.

Math Workspace anchor: h-e125ed546279387c
-/
theorem oscillatingBinary_sampledExponents {k : ℕ} (hk : 0 < k) :
    sampledCoveringExponent 2 (fun r => gridCoverCount r (realGridSet oscillatingBinaryA)) k =
      restrictedBinaryPositionRatio oscillatingBinaryOddPositions k ∧
    sampledCoveringExponent 2 (fun r => gridCoverCount r (realGridSet oscillatingBinaryB)) k =
      1 - restrictedBinaryPositionRatio oscillatingBinaryOddPositions k ∧
    sampledCoveringExponent 2
        (fun r => gridCoverCount r (alignedEuclideanProduct
          (realGridSet oscillatingBinaryA) (realGridSet oscillatingBinaryB))) k = 1 ∧
    sampledCoveringExponent 2
        (fun r => gridCoverCount r (alignedEuclideanProduct
          (realGridSet oscillatingBinaryA) (realGridSet oscillatingBinaryA))) k =
      2 * restrictedBinaryPositionRatio oscillatingBinaryOddPositions k := by
  let A := realGridSet oscillatingBinaryA
  let B := realGridSet oscillatingBinaryB
  obtain ⟨hneA, hcompA, hneB, hcompB⟩ := oscillatingBinary_factors_nonempty_compact
  have hAb : IsBounded A := (isCompact_realGridSet_of_isCompact hcompA).isBounded
  have hBb : IsBounded B := (isCompact_realGridSet_of_isCompact hcompB).isBounded
  have hAne : A.Nonempty := hneA.image realGridPoint
  have hBne : B.Nonempty := hneB.image realGridPoint
  have hR : 0 < geometricBoxScale 2 k := by unfold geometricBoxScale; positivity
  have hA : sampledCoveringExponent 2 (fun r => gridCoverCount r A) k =
      restrictedBinaryPositionRatio oscillatingBinaryOddPositions k :=
    restrictedBinaryGrid_sampledExponent oscillatingBinaryOddPositions_complement_infinite k
  have hB : sampledCoveringExponent 2 (fun r => gridCoverCount r B) k =
      restrictedBinaryPositionRatio oscillatingBinaryEvenPositions k :=
    restrictedBinaryGrid_sampledExponent oscillatingBinaryEvenPositions_complement_infinite k
  have hAB : sampledCoveringExponent 2 (fun r => gridCoverCount r (alignedEuclideanProduct A B)) k =
      sampledCoveringExponent 2 (fun r => gridCoverCount r A) k +
        sampledCoveringExponent 2 (fun r => gridCoverCount r B) k := by
    simpa only [sampledCoveringExponent_at_scale, gridCoveringExponent] using
      gridCoveringExponent_alignedEuclideanProduct hR hAb hBb hAne hBne
  have hAA : sampledCoveringExponent 2 (fun r => gridCoverCount r (alignedEuclideanProduct A A)) k =
      sampledCoveringExponent 2 (fun r => gridCoverCount r A) k +
        sampledCoveringExponent 2 (fun r => gridCoverCount r A) k := by
    simpa only [sampledCoveringExponent_at_scale, gridCoveringExponent] using
      gridCoveringExponent_alignedEuclideanProduct hR hAb hAb hAne hAne
  have hAdd := oscillatingBinary_positionRatio_add hk
  exact ⟨hA, by linarith only [hB, hAdd], by rw [hAB, hA, hB, hAdd],
    by rw [hAA, hA]; ring⟩

/-- The actual complementary product has box dimension one.

Math Workspace anchor: h-e125ed546279387c
-/
theorem oscillatingBinary_product_hasBoxDimension :
    HasBoxDimension (alignedEuclideanProduct (realGridSet oscillatingBinaryA) (realGridSet oscillatingBinaryB)) 1 := by
  let A := realGridSet oscillatingBinaryA
  let B := realGridSet oscillatingBinaryB
  let P := alignedEuclideanProduct A B
  obtain ⟨hneA, hcompA, hneB, hcompB⟩ := oscillatingBinary_factors_nonempty_compact
  have hPb : IsBounded P := alignedEuclideanProduct_isBounded
    (isCompact_realGridSet_of_isCompact hcompA).isBounded (isCompact_realGridSet_of_isCompact hcompB).isBounded
  have hPne : P.Nonempty := alignedEuclideanProduct_nonempty (hneA.image realGridPoint) (hneB.image realGridPoint)
  obtain ⟨hL, hU⟩ := euclidean_boxDimensions_eq_geometric_gridCount (by decide : 0 < 2)
    (by norm_num : (1 : ℝ) < 2) hPb hPne
  have hEq : sampledCoveringExponent 2 (fun r => gridCoverCount r P) =ᶠ[atTop] fun _ => (1 : ℝ) :=
    (eventually_gt_atTop (0 : ℕ)).mono fun _ hk => (oscillatingBinary_sampledExponents hk).2.2.1
  exact ⟨hL.trans ((liminf_congr hEq).trans (liminf_const (1 : ℝ))),
    hU.trans ((limsup_congr hEq).trans (limsup_const (1 : ℝ)))⟩

/-- The lower and upper box dimensions of the actual square of the first
factor are zero and two.

Math Workspace anchor: h-e125ed546279387c
-/
theorem oscillatingBinary_square_boxDimensions :
    lowerBoxDimension (alignedEuclideanProduct (realGridSet oscillatingBinaryA) (realGridSet oscillatingBinaryA)) = 0 ∧
      upperBoxDimension (alignedEuclideanProduct (realGridSet oscillatingBinaryA) (realGridSet oscillatingBinaryA)) = 2 := by
  let A := realGridSet oscillatingBinaryA
  let P := alignedEuclideanProduct A A
  obtain ⟨hneA, hcompA, _, _⟩ := oscillatingBinary_factors_nonempty_compact
  have hB : IsBounded A := (isCompact_realGridSet_of_isCompact hcompA).isBounded
  have hNE : A.Nonempty := hneA.image realGridPoint
  have hPne : P.Nonempty := alignedEuclideanProduct_nonempty hNE hNE
  have hPb : IsBounded P := alignedEuclideanProduct_isBounded hB hB
  obtain ⟨hL, hU⟩ := euclidean_boxDimensions_eq_geometric_gridCount (by decide : 0 < 2)
    (by norm_num : (1 : ℝ) < 2) hPb hPne
  have hEq : sampledCoveringExponent 2 (fun r => gridCoverCount r P) =ᶠ[atTop]
      fun k => 2 * restrictedBinaryPositionRatio oscillatingBinaryOddPositions k :=
    (eventually_gt_atTop (0 : ℕ)).mono fun _ hk => (oscillatingBinary_sampledExponents hk).2.2.2
  obtain ⟨hLow, hHigh⟩ := rapidBinary_density_limits Odd odd_block_frequently not_odd_block_frequently
    (by norm_num : (0 : ℝ) ≤ 2)
  exact ⟨hL.trans ((liminf_congr hEq).trans hLow), hU.trans ((limsup_congr hEq).trans hHigh)⟩

/-- The mixed product has both strict inequalities comparing its dimensions
with the sums of the corresponding dimensions of its factors.

Math Workspace anchor: h-e125ed546279387c
-/
theorem oscillatingBinary_product_strict_dimension_inequalities :
    lowerBoxDimension oscillatingBinaryA + lowerBoxDimension oscillatingBinaryB <
        lowerBoxDimension (alignedEuclideanProduct (realGridSet oscillatingBinaryA) (realGridSet oscillatingBinaryB)) ∧
      upperBoxDimension (alignedEuclideanProduct (realGridSet oscillatingBinaryA) (realGridSet oscillatingBinaryB)) <
        upperBoxDimension oscillatingBinaryA + upperBoxDimension oscillatingBinaryB := by
  obtain ⟨hAL, hAU, hBL, hBU⟩ := oscillatingBinary_factors_boxDimensions
  obtain ⟨hL, hU⟩ := oscillatingBinary_product_hasBoxDimension
  rw [hAL, hAU, hBL, hBU, hL, hU]
  norm_num

end MathLibrary.GeometricMeasureTheory
