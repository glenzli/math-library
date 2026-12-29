import MathLibrary.GeometricMeasureTheory.BoxCovers.DiameterCoveringNumber
import MathLibrary.GeometricMeasureTheory.HalfOpenGrids.HalfOpenGrid
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lemmas

/-!
# A diameter bound controls the number of cells met by a set
-/

namespace MathLibrary.GeometricMeasureTheory

open Set Metric Bornology
open scoped ENNReal

private theorem floor_scale_le_succ_of_abs_sub_le {r x y : ℝ} (hr : 0 < r) (hxy : |x - y| ≤ r) :
    ⌊x / r⌋ ≤ ⌊y / r⌋ + 1 := by
  by_contra! h
  have hGap : ⌊y / r⌋ + 1 + 1 ≤ ⌊x / r⌋ := by omega
  have hcast : (⌊y / r⌋ : ℝ) + 1 + 1 ≤ (⌊x / r⌋ : ℝ) := by exact_mod_cast hGap
  have hy := (div_lt_iff₀ hr).1 (Int.lt_floor_add_one (y / r))
  have hx := (le_div_iff₀ hr).1 (Int.floor_le (x / r))
  have hsep : ((⌊y / r⌋ : ℝ) + 1) * r + r ≤ x := by
    simpa only [add_mul, one_mul] using (mul_le_mul_of_nonneg_right hcast hr.le).trans hx
  linarith only [hy, hsep, (abs_le.mp hxy).2]

/-- Every nonempty set of diameter at most the grid scale meets at most two
indices per coordinate, and therefore at most 2^d actual half-open cells. -/
theorem gridCoverCount_le_two_pow_of_ediam_le {d : ℕ} {r : ℝ} (hr : 0 < r)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hne : U.Nonempty)
    (hU : ediam U ≤ ENNReal.ofReal r) : gridCoverCount r U ≤ 2 ^ d := by
  have hBound : IsBounded U := isBounded_iff_ediam_ne_top.2
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU)
  have hFinite := finite_occupiedGridIndices hr hBound
  have hNonempty : (occupiedGridIndices r U).Nonempty := by
    rw [occupiedGridIndices_eq_image hr]
    exact hne.image _
  have hMin (i : Fin d) :
      ∃ x ∈ occupiedGridIndices r U, ∀ y ∈ occupiedGridIndices r U, x i ≤ y i :=
    exists_min_image _ (fun k : Fin d → ℤ => k i) hFinite hNonempty
  choose w hw hmin using hMin
  let lower : Fin d → ℤ := fun i => w i i
  have hUpper (k : Fin d → ℤ) (hk : k ∈ occupiedGridIndices r U) (i : Fin d) :
      k i ≤ lower i + 1 := by
    have hi := hw i
    rw [occupiedGridIndices_eq_image hr] at hk hi
    obtain ⟨x, hx, hxk⟩ := hk
    obtain ⟨y, hy, hyw⟩ := hi
    have hDist : dist x y ≤ r :=
      ENNReal.ofReal_le_ofReal_iff hr.le |>.1 (by
        rw [← edist_dist]
        exact (edist_le_ediam_of_mem hx hy).trans hU)
    have hCoord : |x i - y i| ≤ r := by rw [← Real.dist_eq]; exact (PiLp.dist_apply_le x y i).trans hDist
    have h := floor_scale_le_succ_of_abs_sub_le hr hCoord
    change halfOpenGridIndex r x i ≤ halfOpenGridIndex r y i + 1 at h
    simpa only [hxk, hyw, lower] using h
  let box := {k : Fin d → ℤ | ∀ i, k i ∈ Icc (lower i) (lower i + 1)}
  have hBoxFinite : box.Finite := Set.Finite.pi' (fun _ => finite_Icc _ _)
  have hSub : occupiedGridIndices r U ⊆ box :=
    fun k hk i => ⟨hmin i k hk, hUpper k hk i⟩
  refine (ncard_le_ncard hSub hBoxFinite).trans ?_
  have hCard (i : Fin d) : (lower i + 1 + 1 - lower i).toNat = 2 := by omega
  have hExact : box.ncard = 2 ^ d := by
    unfold box
    rw [ncard_integer_coordinate_box]
    simp only [hCard, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact hExact.le

/-- Any finite diameter cover controls the count of the cells that meet the
covered set. Every occupied cell meets at least one cover piece. -/
theorem gridCoverCount_le_two_pow_mul_of_diameterCover {d n : ℕ} {r : ℝ} (hr : 0 < r)
    {E : Set (EuclideanSpace ℝ (Fin d))} {U : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hU : DiameterCover r E U) : gridCoverCount r E ≤ 2 ^ d * n := by
  let t := fun j => occupiedGridIndices r (U j)
  have hFinite : (⋃ j, t j).Finite := finite_iUnion fun j =>
    finite_occupiedGridIndices hr (isBounded_iff_ediam_ne_top.2
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hU.2 j).2))
  have hSub : occupiedGridIndices r E ⊆ ⋃ j, t j := by
    rintro k ⟨x, hxk, hxE⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hU.1 hxE)
    exact mem_iUnion.2 ⟨j, x, hxk, hj⟩
  calc
    _ ≤ (⋃ j, t j).ncard := ncard_le_ncard hSub hFinite
    _ ≤ ∑ j, (t j).ncard := ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _ : Fin n, 2 ^ d := Finset.sum_le_sum fun j _ =>
      gridCoverCount_le_two_pow_of_ediam_le hr (hU.2 j).1 (hU.2 j).2
    _ = _ := by simp [mul_comm]

/-- The original grid-to-cover inequality with factor 2^d for the true least
diameter covering number. -/
theorem gridCoverCount_le_two_pow_mul_diameterCoveringNumber {d : ℕ} {r : ℝ} (hr : 0 < r)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) :
    gridCoverCount r E ≤ 2 ^ d * diameterCoveringNumber r E := by
  obtain ⟨U, hU⟩ := exists_minimal_diameterCover hr
    (hE.isCompact_closure.totallyBounded.subset subset_closure)
  exact gridCoverCount_le_two_pow_mul_of_diameterCover hr hU

end MathLibrary.GeometricMeasureTheory
