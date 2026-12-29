import MathLibrary.GeometricMeasureTheory.HalfOpenGrids.GridDiameterComparison
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Half-open subdivisions and diameter covering numbers
-/

namespace MathLibrary.GeometricMeasureTheory

open Bornology Metric Set
open scoped ENNReal

/-- The refined global grid cell at the indicated coordinate subdivision
of the parent half-open cell.

Math Workspace anchor: h-418cf237220a935c
-/
def halfOpenGridSubcell {d q : ℕ} (r : ℝ) (k : Fin d → ℤ) (j : Fin d → Fin q) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  halfOpenGridCell (r / q) (fun i => (q : ℤ) * k i + (j i).val)

theorem mem_halfOpenGridSubcell_iff {d q : ℕ} (hq : 0 < q) {r : ℝ} {k : Fin d → ℤ}
    {j : Fin d → Fin q} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ halfOpenGridSubcell r k j ↔
      ∀ i, x i ∈ Ico ((k i : ℝ) * r + (j i).val * (r / q))
        ((k i : ℝ) * r + ((j i).val + 1) * (r / q)) := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hScale : (q : ℝ) * (r / q) = r := by rw [mul_comm, div_mul_cancel₀ _ hqR.ne']
  have hLeft (i : Fin d) :
      ((q : ℝ) * (k i : ℝ) + (j i).val) * (r / q) = (k i : ℝ) * r + (j i).val * (r / q) := by
    calc
      _ = (k i : ℝ) * ((q : ℝ) * (r / q)) + (j i).val * (r / q) := by ring
      _ = _ := by rw [hScale]
  have hRight (i : Fin d) :
      ((q : ℝ) * (k i : ℝ) + (j i).val + 1) * (r / q) =
        (k i : ℝ) * r + ((j i).val + 1) * (r / q) := by
    calc
      _ = (k i : ℝ) * ((q : ℝ) * (r / q)) + ((j i).val + 1) * (r / q) := by ring
      _ = _ := by rw [hScale]
  simp only [halfOpenGridSubcell, halfOpenGridCell, mem_setOf_eq, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, hLeft, hRight]

/-- The q equal parts in each coordinate partition the actual closed-lower,
open-upper parent, including ownership of every interior cut.

Math Workspace anchor: h-418cf237220a935c
-/
theorem halfOpenGridCell_eq_iUnion_subcells {d q : ℕ} {r : ℝ} (hr : 0 < r) (hq : 0 < q)
    (k : Fin d → ℤ) :
    halfOpenGridCell r k = ⋃ j : Fin d → Fin q, halfOpenGridSubcell r k j := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hStep : 0 < r / (q : ℝ) := div_pos hr hqR
  have hScale : (q : ℝ) * (r / q) = r := by rw [mul_comm, div_mul_cancel₀ _ hqR.ne']
  ext x
  rw [mem_iUnion]
  constructor
  · intro hx
    let z (i : Fin d) := (x i - (k i : ℝ) * r) / (r / q)
    have hz (i : Fin d) : z i ∈ Ico 0 (q : ℝ) := by
      refine ⟨div_nonneg (sub_nonneg.2 (hx i).1) hStep.le, (div_lt_iff₀ hStep).2 ?_⟩
      rw [hScale]
      have h := (hx i).2
      rw [add_mul, one_mul] at h
      linarith only [h]
    let j (i : Fin d) : Fin q := ⟨⌊z i⌋₊, (Nat.floor_lt (hz i).1).2 (hz i).2⟩
    refine ⟨j, (mem_halfOpenGridSubcell_iff hq).2 (fun i => ?_)⟩
    have hlo := (le_div_iff₀ hStep).1 (Nat.floor_le (hz i).1)
    have hhi := (div_lt_iff₀ hStep).1 (Nat.lt_floor_add_one (z i))
    change ((j i).val : ℝ) * (r / q) ≤ x i - (k i : ℝ) * r at hlo
    change x i - (k i : ℝ) * r < ((j i).val + 1) * (r / q) at hhi
    exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
  · rintro ⟨j, hj⟩ i
    have hjCoord := (mem_halfOpenGridSubcell_iff hq).1 hj i
    have hlo := mul_nonneg (Nat.cast_nonneg (j i).val) hStep.le
    have hjQ : ((j i).val : ℝ) + 1 ≤ q := by
      exact_mod_cast Nat.succ_le_of_lt (j i).isLt
    have hhi := mul_le_mul_of_nonneg_right hjQ hStep.le
    rw [hScale] at hhi
    refine ⟨by linarith only [hlo, hjCoord.1], ?_⟩
    rw [add_mul, one_mul]
    exact hjCoord.2.trans_le (by linarith only [hhi])

/-- Distinct coordinate choices give disjoint half-open pieces.

Math Workspace anchor: h-418cf237220a935c
-/
theorem pairwise_disjoint_halfOpenGridSubcells {d q : ℕ} {r : ℝ}
    (hr : 0 < r) (hq : 0 < q) (k : Fin d → ℤ) :
    Pairwise (fun j j' : Fin d → Fin q =>
      Disjoint (halfOpenGridSubcell r k j) (halfOpenGridSubcell r k j')) := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hStep : 0 < r / (q : ℝ) := div_pos hr hqR
  intro j j' hne
  rw [Set.disjoint_left]
  intro x hx hy
  have he := ((mem_halfOpenGridCell_iff hStep).1 hx).symm.trans
    ((mem_halfOpenGridCell_iff hStep).1 hy)
  apply hne
  funext i
  apply Fin.ext
  exact_mod_cast add_left_cancel (congrFun he i)

/-- The Euclidean distance in a half-open cell is bounded by its side
length times the square root of the dimension. -/
theorem dist_le_of_mem_halfOpenGridCell {d : ℕ} {s : ℝ} (hs : 0 ≤ s) {k : Fin d → ℤ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ halfOpenGridCell s k) (hy : y ∈ halfOpenGridCell s k) :
    dist x y ≤ Real.sqrt d * s := by
  have hCoord (i : Fin d) : dist (x i) (y i) ≤ s := by
    rw [Real.dist_eq, abs_le]
    have hrightX := (hx i).2
    have hrightY := (hy i).2
    rw [add_mul, one_mul] at hrightX hrightY
    exact ⟨by linarith only [(hx i).1, hrightY], by linarith only [(hy i).1, hrightX]⟩
  calc
    dist x y = Real.sqrt (∑ i, dist (x i) (y i)^2) := EuclideanSpace.dist_eq x y
    _ ≤ Real.sqrt ((d : ℝ) * s^2) := by
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ ∑ _ : Fin d, s^2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ dist_nonneg (hCoord i) _
        _ = _ := by simp [nsmul_eq_mul]
    _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hs]

theorem ceilSqrtDimension_pos {d : ℕ} (hd : 0 < d) :
    0 < ⌈Real.sqrt d⌉₊ :=
  Nat.ceil_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hd))

/-- Subdividing each occupied cell gives the explicit finite Euclidean
diameter cover with exactly the stated number of pieces.

Math Workspace anchor: h-418cf237220a935c
-/
theorem exists_diameterCover_occupied_grid_subdivision {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) :
    ∃ U : Fin (⌈Real.sqrt d⌉₊ ^ d * gridCoverCount r E) → Set (EuclideanSpace ℝ (Fin d)),
      DiameterCover r E U := by
  classical
  let q := ⌈Real.sqrt d⌉₊
  have hq : 0 < q := ceilSqrtDimension_pos hd
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hStep : 0 < r / (q : ℝ) := div_pos hr hqR
  have hDist : Real.sqrt d * (r / q) ≤ r := by
    calc
      _ ≤ (q : ℝ) * (r / q) := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hStep.le
      _ = _ := by rw [mul_comm, div_mul_cancel₀ _ hqR.ne']
  let O := occupiedGridIndices r E
  letI : Fintype O := (finite_occupiedGridIndices hr hE).fintype
  have hCard : Fintype.card O = gridCoverCount r E := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rfl
  let e : (O × (Fin d → Fin q)) ≃ Fin (q ^ d * gridCoverCount r E) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, hCard, mul_comm])
  let U (n : Fin (q ^ d * gridCoverCount r E)) :=
    halfOpenGridSubcell r (e.symm n).1.val (e.symm n).2
  refine ⟨U, (diameterCover_iff hr.le).2 ⟨?_, ?_⟩⟩
  · intro x hx
    let k := halfOpenGridIndex r x
    have hParent : x ∈ halfOpenGridCell r k := (mem_halfOpenGridCell_iff hr).2 rfl
    have hk : k ∈ O := ⟨x, hParent, hx⟩
    rw [halfOpenGridCell_eq_iUnion_subcells hr hq k] at hParent
    obtain ⟨j, hj⟩ := mem_iUnion.1 hParent
    exact mem_iUnion.2 ⟨e (⟨k, hk⟩, j), by simpa only [U, e.symm_apply_apply] using hj⟩
  · intro n
    have hNonempty : (U n).Nonempty := ⟨_, halfOpenGrid_lattice_corner_mem hStep _⟩
    exact ⟨hNonempty, fun _ hx _ hy => (dist_le_of_mem_halfOpenGridCell hStep.le hx hy).trans hDist⟩

/-- The subdivision inequality for the actual least Euclidean diameter cover.

Math Workspace anchor: h-418cf237220a935c
-/
theorem diameterCoveringNumber_le_ceilSqrt_pow_mul_gridCoverCount {d : ℕ} (hd : 0 < d)
    {r : ℝ} (hr : 0 < r) {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) :
    diameterCoveringNumber r E ≤ ⌈Real.sqrt d⌉₊ ^ d * gridCoverCount r E := by
  obtain ⟨U, hU⟩ := exists_diameterCover_occupied_grid_subdivision hd hr hE
  exact diameterCoveringNumber_le_of_cover hU

/-- Both inequalities in the textbook, including the exact q^(-d) and 2^d factors.

Math Workspace anchor: h-418cf237220a935c
-/
theorem gridCoveringNumber_two_sided {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) :
    (⌈Real.sqrt d⌉₊ : ℝ) ^ (-(d : ℤ)) * (diameterCoveringNumber r E : ℝ) ≤
      (gridCoverCount r E : ℝ) ∧
    (gridCoverCount r E : ℝ) ≤ 2 ^ d * (diameterCoveringNumber r E : ℝ) := by
  have hq : 0 < (⌈Real.sqrt d⌉₊ : ℝ) := by exact_mod_cast ceilSqrtDimension_pos hd
  constructor
  · rw [zpow_neg, zpow_natCast, inv_mul_le_iff₀ (pow_pos hq d)]
    exact_mod_cast diameterCoveringNumber_le_ceilSqrt_pow_mul_gridCoverCount hd hr hE
  · exact_mod_cast gridCoverCount_le_two_pow_mul_diameterCoveringNumber hr hE

end MathLibrary.GeometricMeasureTheory
