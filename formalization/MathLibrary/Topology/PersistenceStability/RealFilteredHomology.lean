import MathLibrary.Topology.PersistenceStability.RegradedEndpoints
import MathLibrary.Topology.PersistenceComparison.MatrixComplex
import MathLibrary.Topology.RipsStages.RealMatrixIntervals

/-!
# The homology of a real filtration on an ordered matrix
-/

open CategoryTheory
open scoped Classical

namespace MathLibrary.Topology.Persistence.Stability

open BoundaryIntervals RipsStages

variable {F : Type*} [Field F] {n : ℕ}

noncomputable section

/-- Real thresholds map monotonically to the finite ranks of the grades. -/
def gradeRanks (f : Fin n → ℝ) : ℝ →o ℕ :=
  ⟨gradeRank f, gradeRank_mono f⟩

/-- The actual filtered chain subspaces, with multiplication by the given boundary
and the identity on old coordinates for each threshold inclusion. -/
def realFilteredChains (C : FilteredBoundary F n) (f : Fin n → ℝ) (order : Monotone f) :
    ℝ ⥤ ChainComplex (ModuleCat F) ℕ :=
  (gradeRanks f).toFunctor ⋙ (regrade C f order).matrix_chain_diagram

/-- Ordinary homology of the real filtered boundary complex. -/
def realFilteredHomology (C : FilteredBoundary F n) (f : Fin n → ℝ) (order : Monotone f) (k : ℕ) :
    ℝ ⥤ ModuleCat F :=
  realFilteredChains C f order ⋙ HomologicalComplex.homologyFunctor (ModuleCat F) (ComplexShape.down ℕ) k

private def realRegradedQuotientIso {C : FilteredBoundary F n} (output : C.Reduction)
    (f : Fin n → ℝ) (order : Monotone f) (k : ℕ) :
    (gradeRanks f).toFunctor ⋙ (regrade C f order).concrete_homology_diagram k ≅
      realIntervalDiagram F (realBirth output f k) (realDeath output f k) :=
  NatIso.ofComponents
    (fun t => (((regradeReduction output f order).homologyIntervalEquiv k (gradeRank f t)).trans
      (regradedSliceIso output f order k t)).toModuleIso) (by
    intro r s h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have ordered : gradeRank f r ≤ gradeRank f s := gradeRank_mono f (leOfHom h)
    change regradedSliceIso output f order k s
        ((regradeReduction output f order).homologyIntervalEquiv k (gradeRank f s)
          ((regrade C f order).homologyTransition k _ _ ordered x)) =
      realTransition (realBirth output f k) (realDeath output f k) r s
        (regradedSliceIso output f order k r
          ((regradeReduction output f order).homologyIntervalEquiv k (gradeRank f r) x))
    rw [FilteredBoundary.Reduction.homologyInterval_natural _ k _ _ ordered, regradedSliceIso_natural])

/-- A common reduction of one ordered matrix gives the actual real homology interval model
for every assignment of grades that is nondecreasing in that order.

Math Workspace anchor: h-68d75661e2e39544 -/
def realFilteredBarcodeIso {C : FilteredBoundary F n} (output : C.Reduction)
    (f : Fin n → ℝ) (order : Monotone f) (k : ℕ) :
    realFilteredHomology C f order k ≅ realIntervalDiagram F (realBirth output f k) (realDeath output f k) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((regrade C f order).matrix_homology_diagram_iso k) ≪≫
    realRegradedQuotientIso output f order k

end

end MathLibrary.Topology.Persistence.Stability
