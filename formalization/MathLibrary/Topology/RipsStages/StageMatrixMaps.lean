import MathLibrary.Topology.RipsStages.StageMatrixCoordinates

/-!
# Boundary and filtration maps in the common Rips matrix coordinates
-/

open CategoryTheory
open scoped Matrix

namespace MathLibrary.Topology.RipsStages

open SimplicialPrism Persistence.BoundaryIntervals

universe u

variable {V : Type u} [LinearOrder V] [Fintype V]
variable (d : V → V → ℝ)

noncomputable section

/-- The stage coordinates are the restriction of the global face coordinates. -/
theorem stageMatrixEquiv_value (F : Type u) [Field F] (k : ℕ)
    (t : Fin (critical_levels d).card)
    (x : (((coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (orderedComplex (finite_stages d t))).X k) :
    (stageMatrixEquiv d F k t x).val =
      enumeratedCoordinates d F (stageToTotalField F (finite_stages d t) k x) := by
  have maps : ((ripsFilteredBoundary d F).chains k t.val).subtype.comp
      (stageMatrixEquiv d F k t).toLinearMap =
      (enumeratedCoordinates d F).toLinearMap.comp (stageToTotalField F (finite_stages d t) k).hom := by
    apply (ordinaryOrderedFaceFieldBasis (finite_stages d t) k F).ext
    intro w
    funext i
    change (stageMatrixEquiv d F k t (ordinaryOrderedFaceFieldBasis (finite_stages d t) k F w)).val i =
      enumeratedCoordinates d F
        (stageToTotalField F (finite_stages d t) k (ordinaryOrderedFaceFieldBasis (finite_stages d t) k F w)) i
    rw [stageMatrixEquiv_basis, stageToTotal_field_basis, enumeratedCoordinates_basis]
  exact DFunLike.congr_fun maps x

/-- The matrix sends the coordinates of a chain to the coordinates of its actual boundary.

Math Workspace anchor: h-4c5866f7d8db62e5 -/
theorem stageMatrixEquiv_boundary (F : Type u) [Field F] (k : ℕ)
    (t : Fin (critical_levels d).card)
    (x : (((coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (orderedComplex (finite_stages d t))).X (k + 1)) :
    (stageMatrixEquiv d F k t
      ((((coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (orderedComplex (finite_stages d t))).d (k + 1) k x)).val =
      (ripsFilteredBoundary d F).boundary *ᵥ (stageMatrixEquiv d F (k + 1) t x).val := by
  rw [stageMatrixEquiv_value, stageMatrixEquiv_value]
  have point := congrArg (fun f => f x) (stageToTotalField_boundary F (finite_stages d t) k)
  change stageToTotalField F (finite_stages d t) k
      ((((coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (orderedComplex (finite_stages d t))).d (k + 1) k x) =
    ((coefficients F).map totalBoundaryHom) (stageToTotalField F (finite_stages d t) (k + 1) x) at point
  rw [point, enumeratedCoordinates_boundary]

/-- Increasing the filtration threshold leaves all old global coordinates unchanged.

Math Workspace anchor: h-4c5866f7d8db62e5 -/
theorem stageMatrixEquiv_inclusion (F : Type u) [Field F] (k : ℕ)
    {r s : Fin (critical_levels d).card} (h : r ≤ s)
    (x : (((coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (orderedComplex (finite_stages d r))).X k) :
    (stageMatrixEquiv d F k s
      (((((coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)).map
        (orderedFaceInclusion ((finite_stages d).monotone h))).f k) x)).val =
      (stageMatrixEquiv d F k r x).val := by
  rw [stageMatrixEquiv_value, stageMatrixEquiv_value]
  have point := congrArg (fun f => f x)
    (stageToTotalField_inclusion F ((finite_stages d).monotone h) k)
  change stageToTotalField F (finite_stages d s) k
      (((((coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)).map
        (orderedFaceInclusion ((finite_stages d).monotone h))).f k) x) =
    stageToTotalField F (finite_stages d r) k x at point
  rw [point]

end

end MathLibrary.Topology.RipsStages
