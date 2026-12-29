import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card

/-!
# Half-open grid counts in Euclidean space
-/

namespace MathLibrary.GeometricMeasureTheory

open Metric Bornology Set

/-- The closed lower faces and open upper faces fix the ownership of every
lattice boundary in Euclidean space.

Math Workspace anchor: h-32b639b0b481cc18
-/
def halfOpenGridCell {d : ℕ} (r : ℝ) (k : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Ico ((k i : ℝ) * r) (((k i : ℝ) + 1) * r)}

/-- The unique candidate for the coordinate index of a point.

Math Workspace anchor: h-32b639b0b481cc18
-/
noncomputable def halfOpenGridIndex {d : ℕ} (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun i => ⌊x i / r⌋

/-- Membership in a half-open cell is exactly the coordinate-wise real floor
condition, also when the point lies on the lattice.

Math Workspace anchor: h-32b639b0b481cc18
-/
theorem mem_halfOpenGridCell_iff {d : ℕ} {r : ℝ} (hr : 0 < r) {k : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ halfOpenGridCell r k ↔ halfOpenGridIndex r x = k := by
  simp only [halfOpenGridCell, halfOpenGridIndex, mem_setOf_eq, mem_Ico, funext_iff]
  exact forall_congr' fun i => by
    rw [Int.floor_eq_iff, le_div_iff₀ hr, div_lt_iff₀ hr]

theorem existsUnique_halfOpenGridCell {d : ℕ} {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin d)) : ∃! k, x ∈ halfOpenGridCell r k :=
  ⟨halfOpenGridIndex r x, (mem_halfOpenGridCell_iff hr).2 rfl,
    fun _ hk => ((mem_halfOpenGridCell_iff hr).1 hk).symm⟩

/-- The lattice corner belongs to the cell whose lower faces contain it. -/
theorem halfOpenGrid_lattice_corner_mem {d : ℕ} {r : ℝ} (hr : 0 < r) (k : Fin d → ℤ) :
    WithLp.toLp 2 (fun i => (k i : ℝ) * r) ∈ halfOpenGridCell r k := by
  intro i
  exact ⟨le_rfl, mul_lt_mul_of_pos_right (lt_add_one _) hr⟩

/-- The exact index set of the cells that meet the given set.

Math Workspace anchor: h-32b639b0b481cc18
-/
def occupiedGridIndices {d : ℕ} (r : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) : Set (Fin d → ℤ) :=
  {k | (halfOpenGridCell r k ∩ E).Nonempty}

/-- On a bounded set and a positive scale this is the finite number of the
actual occupied cells.

Math Workspace anchor: h-32b639b0b481cc18
-/
noncomputable def gridCoverCount {d : ℕ} (r : ℝ) (E : Set (EuclideanSpace ℝ (Fin d))) : ℕ :=
  (occupiedGridIndices r E).ncard

theorem occupiedGridIndices_eq_image {d : ℕ} {r : ℝ} (hr : 0 < r)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    occupiedGridIndices r E = halfOpenGridIndex r '' E := by
  ext k
  constructor
  · rintro ⟨x, hxCell, hxE⟩
    exact ⟨x, hxE, (mem_halfOpenGridCell_iff hr).1 hxCell⟩
  · rintro ⟨x, hxE, hxk⟩
    exact ⟨x, (mem_halfOpenGridCell_iff hr).2 hxk, hxE⟩

/-- Boundedness bounds every coordinate of every occupied integer index.
Thus the cardinal in the grid count is a finite cardinal.

Math Workspace anchor: h-32b639b0b481cc18
-/
theorem finite_occupiedGridIndices {d : ℕ} {r : ℝ} (hr : 0 < r)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) :
    (occupiedGridIndices r E).Finite := by
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))).1 hE
  have hFinite :
      {k : Fin d → ℤ | ∀ i, k i ∈ Icc ⌊-R / r⌋ ⌊R / r⌋}.Finite :=
    Finite.pi' (fun _ => finite_Icc _ _)
  rw [occupiedGridIndices_eq_image hr]
  apply hFinite.subset
  rintro _ ⟨x, hx, rfl⟩ i
  have hNorm : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hR hx
  have hCoord : |x i| ≤ R := (Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i).trans hNorm
  obtain ⟨hlo, hhi⟩ := abs_le.1 hCoord
  exact ⟨Int.floor_mono ((div_le_div_iff_of_pos_right hr).2 hlo),
    Int.floor_mono ((div_le_div_iff_of_pos_right hr).2 hhi)⟩

theorem gridCoverCount_pos {d : ℕ} {r : ℝ} (hr : 0 < r)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) (hne : E.Nonempty) :
    0 < gridCoverCount r E := by
  apply (ncard_pos (finite_occupiedGridIndices hr hE)).2
  rw [occupiedGridIndices_eq_image hr]
  exact hne.image _

/-- Independent coordinate intervals have the product of their integer counts. -/
theorem ncard_integer_coordinate_box {d : ℕ} (l u : Fin d → ℤ) :
    {k : Fin d → ℤ | ∀ i, k i ∈ Icc (l i) (u i)}.ncard =
      ∏ i, (u i + 1 - l i).toNat := by
  let s := Fintype.piFinset (fun i => Finset.Icc (l i) (u i))
  have he : {k : Fin d → ℤ | ∀ i, k i ∈ Icc (l i) (u i)} = (s : Set (Fin d → ℤ)) := by
    ext k
    simp [s, Pi.le_def, forall_and]
  rw [he, ncard_coe_finset, Fintype.card_piFinset]
  simp only [Int.card_Icc]

end MathLibrary.GeometricMeasureTheory
