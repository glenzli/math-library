import MathLibrary.GeometricMeasureTheory.DyadicCapacity.DyadicEuclideanCapacity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace MathLibrary.GeometricMeasureTheory

open Bornology Filter MeasureTheory Metric Set
open scoped BigOperators Topology

/-- Every actual translated half-open Euclidean dyadic cube is Borel.

Math Workspace anchor: h-4d74a853257db385
-/
theorem DyadicEuclideanCube.measurableSet_cell {d : ℕ} (q : DyadicEuclideanCube d) :
    MeasurableSet q.cell := by
  have hGrid : MeasurableSet (halfOpenGridCell q.side q.index) := by
    have hEq : halfOpenGridCell q.side q.index =
        ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) => x i) ⁻¹'
          Ico ((q.index i : ℝ)*q.side) (((q.index i : ℝ)+1)*q.side) := by
      ext x
      simp [halfOpenGridCell]
    rw [hEq]
    exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable
  have hShift :
      q.cell = (fun x => x-q.origin) ⁻¹' halfOpenGridCell q.side q.index := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa only [mem_preimage,add_comm q.origin z,add_sub_cancel_right] using hz
    · intro hx
      exact ⟨x-q.origin,hx,by
      change q.origin + (x-q.origin) = x
      rw [add_comm,sub_add_cancel]⟩
  rw [hShift]
  exact hGrid.preimage (continuous_id.sub continuous_const).measurable

/-- A closed ball of radius at most the cell side occupies at most three
half-open grid indices per coordinate.

Math Workspace anchor: h-4d74a853257db385
-/
theorem gridCoverCount_closedBall_le_three_pow {d : ℕ} {δ r : ℝ}
    (hδ : 0 < δ) (hr : r ≤ δ) (x : EuclideanSpace ℝ (Fin d)) :
    gridCoverCount δ (closedBall x r) ≤ 3^d := by
  let L (i : Fin d) : ℤ := ⌊(x i-r)/δ⌋
  let U (i : Fin d) : ℤ := L i+2
  have hBox : occupiedGridIndices δ (closedBall x r) ⊆
      {k : Fin d → ℤ | ∀ i, k i ∈ Icc (L i) (U i)} := by
    rw [occupiedGridIndices_eq_image hδ]
    rintro k ⟨y,hy,rfl⟩ i
    have hDist : dist (y i) (x i) ≤ r := (PiLp.dist_apply_le y x i).trans (mem_closedBall.1 hy)
    rw [Real.dist_eq] at hDist
    have hCoord := abs_le.1 hDist
    refine ⟨Int.floor_mono (div_le_div_of_nonneg_right (by linarith only [hCoord.1]) hδ.le),?_⟩
    change (⌊y i/δ⌋ : ℤ) ≤ U i
    calc
      _ ≤ ⌊(x i-r)/δ + ((2 : ℤ) : ℝ)⌋ := by
        apply Int.floor_mono
        apply (div_le_iff₀ hδ).2
        rw [add_mul,div_mul_cancel₀ _ hδ.ne']
        norm_num only [Int.cast_ofNat]
        linarith only [hCoord.2,hr]
      _ = U i := Int.floor_add_intCast _ _
  have hFinite : {k : Fin d → ℤ | ∀ i, k i ∈ Icc (L i) (U i)}.Finite :=
    Finite.pi' fun _ => finite_Icc _ _
  unfold gridCoverCount
  calc
    _ ≤ {k : Fin d → ℤ | ∀ i, k i ∈ Icc (L i) (U i)}.ncard := ncard_le_ncard hBox hFinite
    _ = 3^d := by
      rw [ncard_integer_coordinate_box]
      have hCard (i : Fin d) : (U i+1-L i).toNat = 3 := by
        dsimp [U]
        omega
      simp [hCard]

/-- A bounded Euclidean set is contained in a single translated
half-open cube with a positive margin from its faces.

Math Workspace anchor: h-4d74a853257db385
-/
theorem exists_dyadicEuclideanCube_containing_bounded {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsBounded E) :
    ∃ q : DyadicEuclideanCube d, E ⊆ q.cell := by
  obtain ⟨R,hBound⟩ := (isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))).1 hE
  let A : ℝ := max R 0 + 1
  have hA : 0 < A := by dsimp [A]; positivity
  let q : DyadicEuclideanCube d :=
    { origin := WithLp.toLp 2 (fun _ => -A), side := 2*A
      side_pos := mul_pos (by norm_num) hA, index := fun _ => 0 }
  refine ⟨q,?_⟩
  intro x hx
  refine ⟨x-q.origin,?_,by
      change q.origin + (x-q.origin) = x
      rw [add_comm,sub_add_cancel]⟩
  intro i
  have hxNorm : ‖x‖ ≤ R := by simpa only [mem_closedBall,dist_zero_right] using hBound hx
  have hi : |x i| ≤ R := (Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i).trans hxNorm
  have hR : R < A := (le_max_left R 0).trans_lt (lt_add_one _)
  have hCoord := abs_le.1 hi
  change x i - -A ∈ Ico ((0 : ℤ) * (2*A)) ((((0 : ℤ) : ℝ)+1)*(2*A))
  norm_num only [Int.cast_zero,zero_mul,zero_add,one_mul,mem_Ico]
  exact ⟨by linarith only [hCoord.1,hR],by linarith only [hCoord.2,hR]⟩

end MathLibrary.GeometricMeasureTheory
