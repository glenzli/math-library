import MathLibrary.GeometricMeasureTheory.HalfOpenGrids.HalfOpenGrid
import Mathlib.Data.Fin.Tuple.Basic

namespace MathLibrary.GeometricMeasureTheory

open Set Bornology

private def leftCoordinates {m n : ℕ} (x : EuclideanSpace ℝ (Fin (m+n))) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => x (Fin.castAdd n i)

private def rightCoordinates {m n : ℕ} (x : EuclideanSpace ℝ (Fin (m+n))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => x (Fin.natAdd m i)

/-- The product of two Euclidean sets using their original coordinate grids,
with the first factor followed by the second one.

Math Workspace anchor: h-21c0b83fef2a6da5
-/
def alignedEuclideanProduct {m n : ℕ} (A : Set (EuclideanSpace ℝ (Fin m)))
    (B : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin (m+n))) :=
  {x | leftCoordinates x ∈ A ∧ rightCoordinates x ∈ B}

private theorem append_gridIndex_injective {m n : ℕ} :
    Function.Injective (fun p : (Fin m → ℤ) × (Fin n → ℤ) => Fin.append p.1 p.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  apply Prod.ext
  · funext i
    simpa only [Fin.append_left] using congrFun h (Fin.castAdd n i)
  · funext i
    simpa only [Fin.append_right] using congrFun h (Fin.natAdd m i)

/-- At the same positive scale, precisely the pairs of occupied factor
indices occur in the actual product grid.

Math Workspace anchor: h-21c0b83fef2a6da5
-/
theorem occupiedGridIndices_alignedEuclideanProduct {m n : ℕ} {r : ℝ} (hr : 0 < r)
    (A : Set (EuclideanSpace ℝ (Fin m))) (B : Set (EuclideanSpace ℝ (Fin n))) :
    occupiedGridIndices r (alignedEuclideanProduct A B) =
      (fun p => Fin.append p.1 p.2) '' (occupiedGridIndices r A ×ˢ occupiedGridIndices r B) := by
  rw [occupiedGridIndices_eq_image hr, occupiedGridIndices_eq_image hr, occupiedGridIndices_eq_image hr]
  ext k
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨(halfOpenGridIndex r (leftCoordinates x),halfOpenGridIndex r (rightCoordinates x)),
      ⟨⟨_,hx.1,rfl⟩,⟨_,hx.2,rfl⟩⟩,?_⟩
    funext i
    induction i using Fin.addCases with
    | left i => simp only [Fin.append_left]; rfl
    | right i => simp only [Fin.append_right]; rfl
  · rintro ⟨⟨a,b⟩,⟨⟨x,hx,ha⟩,⟨y,hy,hb⟩⟩,rfl⟩
    let xy : EuclideanSpace ℝ (Fin (m+n)) := WithLp.toLp 2 (Fin.append x.ofLp y.ofLp)
    have hLeft : leftCoordinates xy = x := by
      apply WithLp.ofLp_injective
      funext i
      exact Fin.append_left _ _ _
    have hRight : rightCoordinates xy = y := by
      apply WithLp.ofLp_injective
      funext i
      exact Fin.append_right _ _ _
    refine ⟨xy,⟨hLeft ▸ hx,hRight ▸ hy⟩,?_⟩
    funext i
    induction i using Fin.addCases with
    | left i =>
      change ⌊Fin.append x.ofLp y.ofLp (Fin.castAdd n i) / r⌋ = Fin.append a b (Fin.castAdd n i)
      rw [Fin.append_left,Fin.append_left]
      exact congrFun ha i
    | right i =>
      change ⌊Fin.append x.ofLp y.ofLp (Fin.natAdd m i) / r⌋ = Fin.append a b (Fin.natAdd m i)
      rw [Fin.append_right,Fin.append_right]
      exact congrFun hb i

/-- The aligned grid count is multiplicative. The finite cardinal convention
also handles either empty factor without an additional assumption.

Math Workspace anchor: h-21c0b83fef2a6da5
-/
theorem gridCoverCount_alignedEuclideanProduct {m n : ℕ} {r : ℝ} (hr : 0 < r)
    (A : Set (EuclideanSpace ℝ (Fin m))) (B : Set (EuclideanSpace ℝ (Fin n))) :
    gridCoverCount r (alignedEuclideanProduct A B) = gridCoverCount r A * gridCoverCount r B := by
  unfold gridCoverCount
  rw [occupiedGridIndices_alignedEuclideanProduct hr,
    Set.ncard_image_of_injective _ append_gridIndex_injective,Set.ncard_prod]

end MathLibrary.GeometricMeasureTheory
