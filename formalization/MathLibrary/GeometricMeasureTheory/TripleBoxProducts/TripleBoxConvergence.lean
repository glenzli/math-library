import MathLibrary.GeometricMeasureTheory.GeometricScales.BoxGeometricScales
import MathLibrary.GeometricMeasureTheory.GridProductDimensions.GridProductDimensionBounds

/-!
# Recovering triple product dimensions from pairwise products
-/

namespace MathLibrary.GeometricMeasureTheory

open Bornology Filter Set
open scoped Topology

private instance : NeBot boxScaleFilter := by
  rw [show boxScaleFilter = 𝓝[>] (0 : ℝ) from nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
  infer_instance

/-- Existence of the actual box dimension is equivalent to real convergence
of the grid exponent through the whole positive-scale filter. -/
theorem hasBoxDimension_iff_tendsto_gridCoveringExponent {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) (hne : E.Nonempty) {s : ℝ} :
    HasBoxDimension E s ↔ Tendsto (gridCoveringExponent E) boxScaleFilter (𝓝 s) := by
  have hScales : ∀ᶠ r in boxScaleFilter, r ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst d
    letI : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
      ⟨fun _ _ => by
        apply WithLp.ofLp_injective
        funext i
        exact Fin.elim0 i⟩
    have hZeroDim : HasBoxDimension E 0 := hasBoxDimension_zero_of_finite (Set.toFinite E) hne
    have hEq : gridCoveringExponent E =ᶠ[boxScaleFilter] fun _ => (0 : ℝ) := by
      filter_upwards [hScales] with r hr
      obtain ⟨k, hk⟩ := hne.image (halfOpenGridIndex r)
      have hSingleton : halfOpenGridIndex r '' E = {k} := by
        ext w
        have hw : w = k := funext fun i => Fin.elim0 i
        rw [hw]
        exact ⟨fun _ => mem_singleton k, fun _ => hk⟩
      rw [gridCoveringExponent, gridCoverCount, occupiedGridIndices_eq_image hr.1, hSingleton,
        ncard_singleton]
      norm_num
    have hZero : Tendsto (gridCoveringExponent E) boxScaleFilter (𝓝 0) :=
      tendsto_const_nhds.congr' hEq.symm
    constructor
    · intro hs
      rw [hs.1.symm.trans hZeroDim.1]
      exact hZero
    · intro hT
      have hs := tendsto_nhds_unique hT hZero
      simpa only [hs] using hZeroDim
  · constructor
    · intro hDim
      have hSmall (η : ℝ) (hη : 0 < η) : ∀ᶠ r in boxScaleFilter,
          s - η ≤ boxCoveringExponent E r ∧ boxCoveringExponent E r ≤ s + η := by
        have hPow := euclidean_eventually_inverse_power_bounds_of_hasBoxDimension hd hE hne hDim hη
        filter_upwards [hScales, hPow] with r hr hBounds
        have hLog : 0 < Real.log (1 / r) :=
          Real.log_pos ((lt_div_iff₀ hr.1).2 (by simpa only [one_mul] using hr.2))
        have hN : 0 < (diameterCoveringNumber r E : ℝ) := by
          exact_mod_cast diameterCoveringNumber_pos hr.1
            (hE.isCompact_closure.totallyBounded.subset subset_closure) hne
        have hLeft := Real.log_le_log (Real.rpow_pos_of_pos hr.1 _) hBounds.1
        have hRight := Real.log_le_log hN hBounds.2
        have hSimplify (x : ℝ) : Real.log (r ^ (-x)) = x * Real.log (1 / r) := by
          rw [Real.log_rpow hr.1, one_div, Real.log_inv]
          ring
        rw [hSimplify] at hLeft hRight
        exact ⟨(le_div_iff₀ hLog).2 hLeft, (div_le_iff₀ hLog).2 hRight⟩
      have hCover : Tendsto (boxCoveringExponent E) boxScaleFilter (𝓝 s) := by
        refine tendsto_order.2 ⟨?_, ?_⟩
        · intro c hc
          have hη : 0 < (s - c) / 2 := by linarith only [hc]
          exact (hSmall _ hη).mono fun _ h => (show c < s - (s - c) / 2 by
            linarith only [hc]).trans_le h.1
        · intro c hc
          have hη : 0 < (c - s) / 2 := by linarith only [hc]
          exact (hSmall _ hη).mono fun _ h => h.2.trans_lt (show s + (c - s) / 2 < c by
            linarith only [hc])
      have hDelta := gridCoveringExponent_sub_tendsto_zero hd hE hne
      have hSum := (hCover.add hDelta).congr' (Eventually.of_forall fun r =>
        show boxCoveringExponent E r + (gridCoveringExponent E r - boxCoveringExponent E r) =
          gridCoveringExponent E r by ring)
      simpa only [add_zero] using hSum
    · intro hT
      have hCompare := gridBoxDimensions_eq_boxDimensions hd hE hne
      exact ⟨hCompare.1.symm.trans hT.liminf_eq, hCompare.2.symm.trans hT.limsup_eq⟩

/-- The Cartesian product in the original order of the three coordinate blocks. -/
def alignedTripleEuclideanProduct {m n p : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin m))) (B : Set (EuclideanSpace ℝ (Fin n)))
    (C : Set (EuclideanSpace ℝ (Fin p))) :
    Set (EuclideanSpace ℝ (Fin (m + n + p))) :=
  alignedEuclideanProduct (alignedEuclideanProduct A B) C

/-- At the same positive scale the actual triple exponent is the sum of the
three exact factor exponents.

Math Workspace anchor: h-01162e24196d6d94
-/
theorem gridCoveringExponent_alignedTripleEuclideanProduct {m n p : ℕ} {r : ℝ} (hr : 0 < r)
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    {C : Set (EuclideanSpace ℝ (Fin p))}
    (hA : IsBounded A) (hB : IsBounded B) (hC : IsBounded C)
    (hneA : A.Nonempty) (hneB : B.Nonempty) (hneC : C.Nonempty) :
    gridCoveringExponent (alignedTripleEuclideanProduct A B C) r =
      gridCoveringExponent A r + gridCoveringExponent B r + gridCoveringExponent C r := by
  rw [alignedTripleEuclideanProduct,
    gridCoveringExponent_alignedEuclideanProduct hr (alignedEuclideanProduct_isBounded hA hB)
      hC (alignedEuclideanProduct_nonempty hneA hneB) hneC,
    gridCoveringExponent_alignedEuclideanProduct hr hA hB hneA hneB]

/-- The three pairwise dimensions determine all three individual dimensions
and the true triple product dimension.

Math Workspace anchor: h-01162e24196d6d94
-/
theorem hasBoxDimensions_of_pairwise_products {m n p : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} {B : Set (EuclideanSpace ℝ (Fin n))}
    {C : Set (EuclideanSpace ℝ (Fin p))}
    (hA : IsBounded A) (hB : IsBounded B) (hC : IsBounded C)
    (hneA : A.Nonempty) (hneB : B.Nonempty) (hneC : C.Nonempty)
    {s₁₂ s₁₃ s₂₃ : ℝ}
    (h₁₂ : HasBoxDimension (alignedEuclideanProduct A B) s₁₂)
    (h₁₃ : HasBoxDimension (alignedEuclideanProduct A C) s₁₃)
    (h₂₃ : HasBoxDimension (alignedEuclideanProduct B C) s₂₃) :
    HasBoxDimension A ((s₁₂ + s₁₃ - s₂₃) / 2) ∧
    HasBoxDimension B ((s₁₂ + s₂₃ - s₁₃) / 2) ∧
    HasBoxDimension C ((s₁₃ + s₂₃ - s₁₂) / 2) ∧
    HasBoxDimension (alignedTripleEuclideanProduct A B C) ((s₁₂ + s₁₃ + s₂₃) / 2) := by
  have ht₁₂ := (hasBoxDimension_iff_tendsto_gridCoveringExponent
    (alignedEuclideanProduct_isBounded hA hB) (alignedEuclideanProduct_nonempty hneA hneB)).1 h₁₂
  have ht₁₃ := (hasBoxDimension_iff_tendsto_gridCoveringExponent
    (alignedEuclideanProduct_isBounded hA hC) (alignedEuclideanProduct_nonempty hneA hneC)).1 h₁₃
  have ht₂₃ := (hasBoxDimension_iff_tendsto_gridCoveringExponent
    (alignedEuclideanProduct_isBounded hB hC) (alignedEuclideanProduct_nonempty hneB hneC)).1 h₂₃
  have hScales : ∀ᶠ r in boxScaleFilter, r ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  have hFrac : ∀ᶠ r in boxScaleFilter,
      (gridCoveringExponent (alignedEuclideanProduct A B) r +
        gridCoveringExponent (alignedEuclideanProduct A C) r -
        gridCoveringExponent (alignedEuclideanProduct B C) r) / 2 = gridCoveringExponent A r ∧
      (gridCoveringExponent (alignedEuclideanProduct A B) r +
        gridCoveringExponent (alignedEuclideanProduct B C) r -
        gridCoveringExponent (alignedEuclideanProduct A C) r) / 2 = gridCoveringExponent B r ∧
      (gridCoveringExponent (alignedEuclideanProduct A C) r +
        gridCoveringExponent (alignedEuclideanProduct B C) r -
        gridCoveringExponent (alignedEuclideanProduct A B) r) / 2 = gridCoveringExponent C r := by
    filter_upwards [hScales] with r hr
    rw [gridCoveringExponent_alignedEuclideanProduct hr.1 hA hB hneA hneB,
      gridCoveringExponent_alignedEuclideanProduct hr.1 hA hC hneA hneC,
      gridCoveringExponent_alignedEuclideanProduct hr.1 hB hC hneB hneC]
    exact ⟨by ring, by ring, by ring⟩
  have ht₁ := (((ht₁₂.add ht₁₃).sub ht₂₃).div_const 2).congr' (hFrac.mono fun _ h => h.1)
  have ht₂ := (((ht₁₂.add ht₂₃).sub ht₁₃).div_const 2).congr' (hFrac.mono fun _ h => h.2.1)
  have ht₃ := (((ht₁₃.add ht₂₃).sub ht₁₂).div_const 2).congr' (hFrac.mono fun _ h => h.2.2)
  have hTriple := ((ht₁.add ht₂).add ht₃).congr'
    (hScales.mono fun _ hr =>
      (gridCoveringExponent_alignedTripleEuclideanProduct hr.1 hA hB hC hneA hneB hneC).symm)
  have hValue :
      (s₁₂ + s₁₃ - s₂₃) / 2 + (s₁₂ + s₂₃ - s₁₃) / 2 + (s₁₃ + s₂₃ - s₁₂) / 2 =
        (s₁₂ + s₁₃ + s₂₃) / 2 := by ring
  rw [hValue] at hTriple
  exact ⟨(hasBoxDimension_iff_tendsto_gridCoveringExponent hA hneA).2 ht₁,
    (hasBoxDimension_iff_tendsto_gridCoveringExponent hB hneB).2 ht₂,
    (hasBoxDimension_iff_tendsto_gridCoveringExponent hC hneC).2 ht₃,
    (hasBoxDimension_iff_tendsto_gridCoveringExponent
      (alignedEuclideanProduct_isBounded (alignedEuclideanProduct_isBounded hA hB) hC)
      (alignedEuclideanProduct_nonempty (alignedEuclideanProduct_nonempty hneA hneB) hneC)).2 hTriple⟩

end MathLibrary.GeometricMeasureTheory
