import MathLibrary.GeometricMeasureTheory.GridProducts.GridBoundaryExample
import MathLibrary.GeometricMeasureTheory.BoxCovers.DiameterCoveringNumber

namespace MathLibrary.GeometricMeasureTheory

open Set Metric
open scoped ENNReal

/-- The textbook two-point factor.

Math Workspace anchor: h-947e120f316695ff
-/
def gridComparisonFactor : Set ℝ := {-(2/5),2/5}

private def corner (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x,y]

/-- Its aligned square uses the actual Euclidean product.

Math Workspace anchor: h-947e120f316695ff
-/
def gridComparisonSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  alignedEuclideanProduct (realGridSet gridComparisonFactor) (realGridSet gridComparisonFactor)

private theorem scalar_mem_realGridSet_iff (S : Set ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    u ∈ realGridSet S ↔ u 0 ∈ S := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hu
    refine ⟨u 0, hu, ?_⟩
    apply WithLp.ofLp_injective
    funext i
    exact congrArg (fun i => u i) (Subsingleton.elim 0 i)

private theorem square_mem_iff (u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ gridComparisonSquare ↔ u 0 ∈ gridComparisonFactor ∧ u 1 ∈ gridComparisonFactor := by
  change (WithLp.toLp 2 (fun i : Fin 1 => u (Fin.castAdd 1 i)) ∈ realGridSet gridComparisonFactor ∧
    WithLp.toLp 2 (fun i : Fin 1 => u (Fin.natAdd 1 i)) ∈ realGridSet gridComparisonFactor) ↔ _
  rw [scalar_mem_realGridSet_iff,scalar_mem_realGridSet_iff]
  rfl

private theorem corner_eta (u : EuclideanSpace ℝ (Fin 2)) : corner (u 0) (u 1) = u := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> rfl

private def row (y : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {corner (-(2/5)) y,corner (2/5) y}

private theorem square_eq_rows : gridComparisonSquare = row (-(2/5)) ∪ row (2/5) := by
  ext u
  rw [square_mem_iff]
  simp only [gridComparisonFactor, row, mem_insert_iff, mem_singleton_iff, mem_union]
  constructor
  · rintro ⟨hx,hy⟩
    have cover := corner_eta u
    rcases hx with hx|hx <;> rcases hy with hy|hy <;> rw [hx,hy] at cover
    · exact Or.inl (Or.inl cover.symm)
    · exact Or.inr (Or.inl cover.symm)
    · exact Or.inl (Or.inr cover.symm)
    · exact Or.inr (Or.inr cover.symm)
  · rintro ((rfl|rfl)|(rfl|rfl)) <;> simp [corner]

private theorem horiz_dist (y : ℝ) : dist (corner (-(2/5)) y) (corner (2/5) y) = 4/5 := by
  rw [EuclideanSpace.dist_eq,Fin.sum_univ_two]
  change Real.sqrt ((dist (-(2/5) : ℝ) (2/5)) ^ 2 + (dist y y) ^ 2) = _
  rw [dist_self,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero,Real.sqrt_sq dist_nonneg]
  norm_num [Real.dist_eq]

private theorem opposite_dist_gt :
    1 < dist (corner (-(2/5)) (-(2/5))) (corner (2/5) (2/5)) := by
  rw [EuclideanSpace.dist_eq,Fin.sum_univ_two]
  change 1 < Real.sqrt ((dist (-(2/5) : ℝ) (2/5)) ^ 2 + (dist (-(2/5) : ℝ) (2/5)) ^ 2)
  rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num [Real.dist_eq]

private theorem row_ediam_le (y : ℝ) : ediam (row y) ≤ ENNReal.ofReal 1 := by
  rw [row,ediam_pair,edist_dist,horiz_dist]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- True grid counts before any optimization of cover pieces.

Math Workspace anchor: h-947e120f316695ff
-/
theorem gridComparison_counts :
    gridCoverCount 1 (realGridSet gridComparisonFactor) = 2 ∧
    gridCoverCount 1 gridComparisonSquare = 4 := by
  have hFactor : gridCoverCount 1 (realGridSet gridComparisonFactor) = 2 := by
    rw [gridCoverCount_realGridSet (by norm_num : (0 : ℝ) < 1)]
    unfold gridComparisonFactor
    rw [image_insert_eq,image_singleton]
    norm_num
  refine ⟨hFactor,?_⟩
  rw [gridComparisonSquare,gridCoverCount_alignedEuclideanProduct (by norm_num : (0 : ℝ) < 1),hFactor]

/-- Two horizontal pieces achieve the optimum, and the opposite corners
cannot both be in a single permitted piece.

Math Workspace anchor: h-947e120f316695ff
-/
theorem gridComparison_diameterCoveringNumbers :
    diameterCoveringNumber 1 gridComparisonFactor = 1 ∧
    diameterCoveringNumber 1 gridComparisonSquare = 2 := by
  have hr : (0 : ℝ) < 1 := by norm_num
  have hFactorFinite : gridComparisonFactor.Finite := by
    unfold gridComparisonFactor
    exact (finite_singleton _).insert _
  have hFactorNonempty : gridComparisonFactor.Nonempty := ⟨2/5, by simp [gridComparisonFactor]⟩
  have hFactorOne : diameterCoveringNumber 1 gridComparisonFactor = 1 := by
    apply le_antisymm _ (diameterCoveringNumber_pos hr hFactorFinite.totallyBounded hFactorNonempty)
    apply diameterCoveringNumber_le_of_cover (U := fun _ : Fin 1 => gridComparisonFactor)
    refine ⟨fun x hx => mem_iUnion.2 ⟨0,hx⟩,fun _ => ⟨hFactorNonempty,?_⟩⟩
    rw [gridComparisonFactor,ediam_pair,edist_dist]
    exact ENNReal.ofReal_le_ofReal (by norm_num [Real.dist_eq])
  refine ⟨hFactorOne,le_antisymm ?_ ?_⟩
  · let U (j : Fin 2) := if j = 0 then row (-(2/5)) else row (2/5)
    apply diameterCoveringNumber_le_of_cover (U := U)
    refine ⟨?_,?_⟩
    · rw [square_eq_rows]
      intro x hx
      rcases hx with hx|hx
      · exact mem_iUnion.2 ⟨0,by simpa [U] using hx⟩
      · exact mem_iUnion.2 ⟨1,by simpa [U] using hx⟩
    · intro j
      by_cases h : j = 0
      · simpa only [U,if_pos h] using
          And.intro (show (row (-(2/5))).Nonempty from ⟨corner (2/5) (-(2/5)),by simp [row]⟩)
            (row_ediam_le (-(2/5)))
      · simpa only [U,if_neg h] using
          And.intro (show (row (2/5)).Nonempty from ⟨corner (2/5) (2/5),by simp [row]⟩)
            (row_ediam_le (2/5))
  · have hFinite : gridComparisonSquare.Finite := by
      rw [square_eq_rows]
      exact ((finite_singleton _).insert _).union ((finite_singleton _).insert _)
    have hx : corner (-(2/5)) (-(2/5)) ∈ gridComparisonSquare := by
      rw [square_eq_rows]
      simp [row]
    have hy : corner (2/5) (2/5) ∈ gridComparisonSquare := by
      rw [square_eq_rows]
      simp [row]
    have hPos := diameterCoveringNumber_pos hr hFinite.totallyBounded ⟨_,hx⟩
    by_contra! hLt
    have hOne : diameterCoveringNumber 1 gridComparisonSquare = 1 := by omega
    obtain ⟨U,hU⟩ := exists_minimal_diameterCover hr hFinite.totallyBounded
    rw [diameterCover_iff hr.le] at hU
    obtain ⟨i,hi⟩ := mem_iUnion.1 (hU.1 hx)
    obtain ⟨j,hj⟩ := mem_iUnion.1 (hU.1 hy)
    have hEq : i = j := Fin.ext (by
      have hiB := i.isLt
      have hjB := j.isLt
      omega)
    rw [← hEq] at hj
    exact opposite_dist_gt.not_ge (hU.2 i |>.2 _ hi _ hj)

end MathLibrary.GeometricMeasureTheory
