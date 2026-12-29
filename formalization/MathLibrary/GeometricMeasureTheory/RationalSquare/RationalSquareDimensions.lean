import MathLibrary.GeometricMeasureTheory.CountableCover.DenseCountableEndpoints
import MathLibrary.GeometricMeasureTheory.HalfOpenGrids.UnitSquareBoxDimension
import Mathlib.Topology.MetricSpace.HausdorffDimension

namespace MathLibrary.GeometricMeasureTheory

open Set Metric MeasureTheory Bornology

private def gridPoint (u v : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u,v]

/-- The actual rational-coordinate points of the closed Euclidean unit square.

Math Workspace anchor: h-c58c374d7cabd60f
-/
def rationalUnitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun p : ℝ × ℝ => gridPoint p.1 p.2) ''
    (rationalPointsInUnitInterval ×ˢ rationalPointsInUnitInterval)

/-- Math Workspace anchor: h-c58c374d7cabd60f
-/
theorem rationalUnitSquare_countable : rationalUnitSquare.Countable :=
  (rationalPointsInUnitInterval_countable.prod rationalPointsInUnitInterval_countable).image _

private theorem rationalUnitSquare_subset : rationalUnitSquare ⊆ closedEuclideanUnitCube 2 := by
  rintro _ ⟨⟨u,v⟩,h,rfl⟩ i
  fin_cases i
  · exact h.1.2
  · exact h.2.2

private theorem unitSquare_closed : IsClosed (closedEuclideanUnitCube 2) := by
  change IsClosed {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Icc (0 : ℝ) 1}
  rw [show {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Icc (0 : ℝ) 1} =
      ⋂ i : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) => x i) ⁻¹' Icc (0 : ℝ) 1 from by
    ext x
    simp]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

private theorem two_coordinate_dist_le (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ≤ dist (x 0) (y 0) + dist (x 1) (y 1) := by
  rw [EuclideanSpace.dist_eq,Fin.sum_univ_two]
  apply (Real.sqrt_le_iff).2
  have h0 : 0 ≤ dist (x 0) (y 0) := dist_nonneg
  have h1 : 0 ≤ dist (x 1) (y 1) := dist_nonneg
  exact ⟨by positivity, by nlinarith only [mul_nonneg h0 h1]⟩

/-- Math Workspace anchor: h-c58c374d7cabd60f
-/
theorem closure_rationalUnitSquare : closure rationalUnitSquare = closedEuclideanUnitCube 2 := by
  apply le_antisymm (closure_minimal rationalUnitSquare_subset unitSquare_closed)
  intro x hx
  apply Metric.mem_closure_iff.2
  intro ε hε
  have h0 : x 0 ∈ closure rationalPointsInUnitInterval :=
    closure_rationalPointsInUnitInterval.symm ▸ hx 0
  have h1 : x 1 ∈ closure rationalPointsInUnitInterval :=
    closure_rationalPointsInUnitInterval.symm ▸ hx 1
  obtain ⟨u,hu,hd0⟩ := Metric.mem_closure_iff.1 h0 (ε/2) (by positivity)
  obtain ⟨v,hv,hd1⟩ := Metric.mem_closure_iff.1 h1 (ε/2) (by positivity)
  refine ⟨gridPoint u v, ⟨(u,v),⟨hu,hv⟩,rfl⟩,?_⟩
  apply (two_coordinate_dist_le _ _).trans_lt
  change dist (x 0) u + dist (x 1) v < ε
  linarith only [hd0,hd1]

/-- The source's rational points have Hausdorff dimension zero and box
dimension two in the actual Euclidean plane.

Math Workspace anchor: h-c58c374d7cabd60f
-/
theorem rationalUnitSquare_hausdorff_and_boxDimensions :
    dimH rationalUnitSquare = 0 ∧ HasBoxDimension rationalUnitSquare 2 := by
  refine ⟨rationalUnitSquare_countable.dimH_zero,?_⟩
  have hB : IsBounded rationalUnitSquare :=
    (closedEuclideanUnitCube_isBounded 2).subset rationalUnitSquare_subset
  obtain ⟨hLower,hUpper⟩ := boxDimensions_closure
    (hB.isCompact_closure.totallyBounded.subset subset_closure)
  rw [closure_rationalUnitSquare] at hLower hUpper
  exact ⟨hLower.trans hasBoxDimension_closedUnitSquare.1,
    hUpper.trans hasBoxDimension_closedUnitSquare.2⟩

end MathLibrary.GeometricMeasureTheory
