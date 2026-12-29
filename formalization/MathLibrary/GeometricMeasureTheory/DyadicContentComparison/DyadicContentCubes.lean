import MathLibrary.GeometricMeasureTheory.DyadicCapacity.DyadicEuclideanCapacity
import Mathlib.Topology.Instances.ENNReal.Lemmas

namespace MathLibrary.GeometricMeasureTheory

open Set Metric
open scoped ENNReal

private theorem halfOpenGridCell_closure {d : ℕ} {r : ℝ} (hr : 0 < r) (k : Fin d → ℤ) :
    closure (halfOpenGridCell r k) =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc ((k i : ℝ)*r) (((k i : ℝ)+1)*r)} := by
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  let box := Set.univ.pi (fun i : Fin d => Ico ((k i : ℝ)*r) (((k i : ℝ)+1)*r))
  have hCell : halfOpenGridCell r k = e ⁻¹' box := by
    ext x
    simp [box, e, halfOpenGridCell, PiLp.homeomorph]
  rw [hCell, ← e.preimage_closure, show box = _ from rfl, closure_pi_set]
  have hIcc (i : Fin d) : closure (Ico ((k i : ℝ)*r) (((k i : ℝ)+1)*r)) =
      Icc ((k i : ℝ)*r) (((k i : ℝ)+1)*r) :=
    closure_Ico (mul_lt_mul_of_pos_right (lt_add_one _) hr).ne
  simp only [hIcc]
  ext x
  simp only [mem_preimage, mem_pi, mem_univ, true_implies, mem_setOf_eq]
  rfl

private theorem sqrt_dimension_mul {r : ℝ} (hr : 0 ≤ r) (d : ℕ) :
    Real.sqrt ((d : ℝ) * r^2) = Real.sqrt (d : ℝ) * r := by
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hr]

private theorem halfOpenGridCell_ediam_exact {d : ℕ} {r : ℝ} (hr : 0 < r) (k : Fin d → ℤ) :
    ediam (halfOpenGridCell r k) = ENNReal.ofReal (Real.sqrt (d : ℝ) * r) := by
  have hSum : (∑ _ : Fin d, r^2) = (d : ℝ) * r^2 := by simp [nsmul_eq_mul]
  have hLe : ediam (halfOpenGridCell r k) ≤ ENNReal.ofReal (Real.sqrt (d : ℝ) * r) := by
    apply ediam_le_of_forall_dist_le
    intro x hx y hy
    rw [EuclideanSpace.dist_eq, ← sqrt_dimension_mul hr.le d, ← hSum]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i _
    have hCoordX := hx i
    have hCoordY := hy i
    have hD : dist (x i) (y i) ≤ r := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith only [hCoordX.1, hCoordX.2, hCoordY.1, hCoordY.2]
    exact pow_le_pow_left₀ dist_nonneg hD 2
  refine le_antisymm hLe ?_
  let a : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => (k i : ℝ)*r)
  let b : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => ((k i : ℝ)+1)*r)
  have ha : a ∈ closure (halfOpenGridCell r k) :=
    subset_closure (halfOpenGrid_lattice_corner_mem hr k)
  have hb : b ∈ closure (halfOpenGridCell r k) := by
    rw [halfOpenGridCell_closure hr]
    intro i
    change (k i : ℝ)*r ≤ ((k i : ℝ)+1)*r ∧ ((k i : ℝ)+1)*r ≤ ((k i : ℝ)+1)*r
    exact ⟨mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le, le_rfl⟩
  have hDist : dist a b = Real.sqrt (d : ℝ) * r := by
    have hCoord (i : Fin d) : dist (a i) (b i) = r := by
      change dist ((k i : ℝ)*r) (((k i : ℝ)+1)*r) = r
      rw [Real.dist_eq, show (k i : ℝ)*r - ((k i : ℝ)+1)*r = -r by ring, abs_neg, abs_of_pos hr]
    rw [EuclideanSpace.dist_eq, ← sqrt_dimension_mul hr.le d, ← hSum]
    simp only [hCoord]
  have h := edist_le_ediam_of_mem ha hb
  rwa [edist_dist, hDist, Metric.ediam_closure] at h

/-- The actual translated half-open cube has Euclidean diameter equal to its
side length times the square root of the dimension.

Math Workspace anchor: h-d45ec8d67ccc514d
-/
theorem DyadicEuclideanCube.ediam_cell {d : ℕ} (q : DyadicEuclideanCube d) :
    ediam q.cell = ENNReal.ofReal (Real.sqrt (d : ℝ) * q.side) := by
  have hIso : Isometry (fun x : EuclideanSpace ℝ (Fin d) => q.origin + x) :=
    Isometry.of_dist_eq fun _ _ => dist_add_left _ _ _
  rw [DyadicEuclideanCube.cell, hIso.ediam_image, halfOpenGridCell_ediam_exact q.side_pos]

/-- A code for an actual node of the original dyadic tree, at any finite depth.

Math Workspace anchor: h-d45ec8d67ccc514d
-/
def DyadicSubcubeCode (d : ℕ) := Σ n : ℕ, PartitionNode (Fin d → Fin 2) n

/-- Interpret the node using the original translated half-open subdivision.

Math Workspace anchor: h-d45ec8d67ccc514d
-/
noncomputable def dyadicSubcube {d : ℕ} (q : DyadicEuclideanCube d) (p : DyadicSubcubeCode d) :
    DyadicEuclideanCube d := (DyadicEuclideanCube.partition 0).label p.1 q p.2

theorem dyadicSubcube_root {d : ℕ} (q : DyadicEuclideanCube d) :
    dyadicSubcube q ⟨0, ()⟩ = q := rfl

private theorem dyadicSubcube_label_origin {d n : ℕ} (q : DyadicEuclideanCube d)
    (p : PartitionNode (Fin d → Fin 2) n) :
    ((DyadicEuclideanCube.partition 0).label n q p).origin = q.origin := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    change Unit ⊕ ((Fin d → Fin 2) × PartitionNode (Fin d → Fin 2) n) at p
    rcases p with ⟨⟩ | ⟨i, u⟩
    · rfl
    · change ((DyadicEuclideanCube.partition 0).label n (q.child i) u).origin = q.origin
      rw [ih]
      rfl

theorem dyadicSubcube_origin {d : ℕ} (q : DyadicEuclideanCube d) (p : DyadicSubcubeCode d) :
    (dyadicSubcube q p).origin = q.origin := dyadicSubcube_label_origin q p.2

private theorem exists_level_partition_node {d : ℕ} (q : DyadicEuclideanCube d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ q.cell) (n : ℕ) :
    ∃ p : PartitionNode (Fin d → Fin 2) n,
      partitionNodeDepth n p = n ∧ x ∈ ((DyadicEuclideanCube.partition 0).label n q p).cell := by
  induction n generalizing q with
  | zero => exact ⟨(), rfl, hx⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ := mem_iUnion.1 (q.cell_eq_iUnion_child ▸ hx)
    obtain ⟨p, hp, hm⟩ := ih (q.child i) hi
    exact ⟨partitionBelow i p, by simp only [partitionBelow, partitionNodeDepth, hp], hm⟩

/-- Every point of the root lies in a real subcube of every exact level, whose
true side length is the root side multiplied by `2⁻ⁿ`.

Math Workspace anchor: h-d45ec8d67ccc514d
-/
theorem exists_dyadicSubcube_at_level {d : ℕ} (q : DyadicEuclideanCube d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ q.cell) (n : ℕ) :
    ∃ p : DyadicSubcubeCode d, (dyadicSubcube q p).side = q.side * (2⁻¹ : ℝ)^n ∧
      x ∈ (dyadicSubcube q p).cell := by
  obtain ⟨p, hp, hMem⟩ := exists_level_partition_node q hx n
  exact ⟨⟨n, p⟩, (dyadic_side_at_node 0 q p).trans (by rw [hp]), hMem⟩

theorem mem_dyadicEuclideanCube_iff_gridIndex {d : ℕ} (q : DyadicEuclideanCube d)
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ q.cell ↔ halfOpenGridIndex q.side (x - q.origin) = q.index := by
  rw [← mem_halfOpenGridCell_iff q.side_pos]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [add_comm q.origin y, add_sub_cancel_right] using hy
  · intro hx
    refine ⟨x - q.origin, hx, ?_⟩
    change q.origin + (x - q.origin) = x
    rw [add_comm, sub_add_cancel]

end MathLibrary.GeometricMeasureTheory
