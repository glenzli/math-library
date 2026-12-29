import MathLibrary.GeometricMeasureTheory.HalfOpenGrids.HalfOpenGrid

/-!
# The exact grid count of the closed unit cube and square
-/

namespace MathLibrary.GeometricMeasureTheory

open Bornology Metric Set

/-- The same closed cube is used at every scale, including all its faces.

Math Workspace anchor: h-26eead03660e10de
-/
def closedEuclideanUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

theorem closedEuclideanUnitCube_nonempty (d : ℕ) : (closedEuclideanUnitCube d).Nonempty :=
  ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩

theorem closedEuclideanUnitCube_isBounded (d : ℕ) : IsBounded (closedEuclideanUnitCube d) := by
  refine (isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))).2 ⟨Real.sqrt d, ?_⟩
  intro x hx
  rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ i : Fin d, (1 : ℝ)^2 := Finset.sum_le_sum fun i _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hx i).1]
      exact pow_le_pow_left₀ (hx i).1 (hx i).2 2
    _ = _ := by simp

/-- An index is occupied exactly when each coordinate ranges from zero to the
floor of the reciprocal scale. For every such index its lattice corner is a
point of the closed cube.

Math Workspace anchor: h-26eead03660e10de
-/
theorem occupiedGridIndices_closedEuclideanUnitCube {d : ℕ} {r : ℝ} (hr : 0 < r) :
    occupiedGridIndices r (closedEuclideanUnitCube d) =
      {k : Fin d → ℤ | ∀ i, k i ∈ Icc 0 ⌊1 / r⌋} := by
  rw [occupiedGridIndices_eq_image hr]
  ext k
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    have hi : 0 ≤ x i / r := div_nonneg (hx i).1 hr.le
    exact ⟨Int.floor_nonneg.2 hi, Int.floor_mono ((div_le_div_iff_of_pos_right hr).2 (hx i).2)⟩
  · intro hk
    have hCorner := halfOpenGrid_lattice_corner_mem hr k
    refine ⟨WithLp.toLp 2 (fun i => (k i : ℝ) * r), ?_, (mem_halfOpenGridCell_iff hr).1 hCorner⟩
    intro i
    have hi : k i ∈ Icc (0 : ℤ) ⌊1 / r⌋ := hk i
    have hlo : 0 ≤ (k i : ℝ) := by exact_mod_cast hi.1
    have hhi : (k i : ℝ) ≤ (⌊1 / r⌋ : ℤ) := by exact_mod_cast hi.2
    exact ⟨mul_nonneg hlo hr.le, (le_div_iff₀ hr).1 (hhi.trans (Int.floor_le _))⟩

theorem gridCoverCount_closedEuclideanUnitCube {d : ℕ} {r : ℝ} (hr : 0 < r) :
    gridCoverCount r (closedEuclideanUnitCube d) = (⌊1 / r⌋ + 1 : ℤ).toNat ^ d := by
  rw [gridCoverCount, occupiedGridIndices_closedEuclideanUnitCube hr]
  calc
    _ = ∏ _ : Fin d, (⌊1 / r⌋ + 1 - 0 : ℤ).toNat :=
      ncard_integer_coordinate_box (fun _ => 0) (fun _ => ⌊1 / r⌋)
    _ = _ := by simp

/-- The closed square occupies exactly the square of the one-coordinate count,
including the index at an integral reciprocal scale.

Math Workspace anchor: h-26eead03660e10de
-/
theorem gridCoverCount_closedUnitSquare {r : ℝ} (hr : 0 < r) :
    gridCoverCount r (closedEuclideanUnitCube 2) = (⌊1 / r⌋ + 1 : ℤ).toNat ^ 2 :=
  gridCoverCount_closedEuclideanUnitCube hr

theorem gridCoverCount_closedUnitSquare_reciprocal_nat {m : ℕ} (hm : 0 < m) :
    gridCoverCount (1 / (m : ℝ)) (closedEuclideanUnitCube 2) = (m + 1)^2 := by
  rw [gridCoverCount_closedUnitSquare (by positivity : 0 < 1 / (m : ℝ)), one_div, one_div, inv_inv,
    Int.floor_natCast]
  have he : ((m : ℤ) + 1).toNat = m + 1 := by omega
  rw [he]

/-- The differing endpoint count changes only a constant in the reciprocal
square estimates.

Math Workspace anchor: h-26eead03660e10de
-/
theorem gridCoverCount_closedUnitSquare_bounds {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    (1 / r)^2 ≤ (gridCoverCount r (closedEuclideanUnitCube 2) : ℝ) ∧
      (gridCoverCount r (closedEuclideanUnitCube 2) : ℝ) ≤ 4 * (1 / r)^2 := by
  have hnonneg : 0 ≤ (⌊1 / r⌋ : ℤ) := Int.floor_nonneg.2 (by positivity)
  have hcast : ((⌊1 / r⌋ + 1 : ℤ).toNat : ℝ) = (⌊1 / r⌋ : ℝ) + 1 := by
    have hi : 0 ≤ (⌊1 / r⌋ + 1 : ℤ) := by omega
    exact_mod_cast Int.toNat_of_nonneg hi
  have hinv1 : 1 ≤ 1 / r := (le_div_iff₀ hr).2 (by simpa only [one_mul] using hr')
  have hfloor := Int.floor_le (1 / r)
  have hfloor' := Int.lt_floor_add_one (1 / r)
  rw [gridCoverCount_closedUnitSquare hr, Nat.cast_pow, hcast]
  refine ⟨pow_le_pow_left₀ (by positivity) hfloor'.le 2, ?_⟩
  calc
    _ ≤ (2 * (1 / r))^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    _ = _ := by ring

end MathLibrary.GeometricMeasureTheory
