import MathLibrary.Topology.RipsStages.StageMatrixMaps
import MathLibrary.Topology.RipsStages.FiniteDiagrams
import MathLibrary.Topology.SimplicialNormalization.ChainComparison
import MathLibrary.Topology.PersistenceComparison.MatrixComplex

/-!
# The filtered boundary matrix computes ordinary Rips homology
-/

open CategoryTheory

namespace MathLibrary.Topology.RipsStages

open SimplicialPrism SimplicialNormalization Persistence.BoundaryIntervals

universe u

variable {V : Type u} [LinearOrder V] [Fintype V]
variable (d : V → V → ℝ)

noncomputable section

private def orderedStageChains :
    Fin (critical_levels d).card ⥤ ChainComplex (ModuleCat ℤ) ℕ where
  obj t := orderedComplex (finite_stages d t)
  map f := orderedFaceInclusion ((finite_stages d).monotone (leOfHom f))
  map_id t := by
    ext k : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext rfl
  map_comp f g := by
    ext k : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext rfl

private def orderedStageChainsIso : orderedStageChains d ≅ finiteRipsChains d :=
  NatIso.ofComponents (fun t => normalization_iso (finite_stages d t))
    (fun f => orderedFaceInclusion_normalization_square ((finite_stages d).monotone (leOfHom f)))

/-- Interpreting a stage index as the threshold of the global matrix. -/
def matrixThreshold : Fin (critical_levels d).card →o ℕ where
  toFun := Fin.val
  monotone' := fun _ _ h => h

private abbrev fieldChains (F : Type u) [Field F] :=
  (coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)

private def orderedStageMatrixIso (F : Type u) [Field F] (t : Fin (critical_levels d).card) :
    ((fieldChains F).obj (orderedComplex (finite_stages d t))) ≅
      (ripsFilteredBoundary d F).matrix_chain_complex t.val := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun k => (stageMatrixEquiv d F k t).toModuleIso) ?_
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (((ripsFilteredBoundary d F).matrix_chain_complex t.val).d (j + 1) j
    (stageMatrixEquiv d F (j + 1) t x)).val =
    (stageMatrixEquiv d F j t (((fieldChains F).obj (orderedComplex (finite_stages d t))).d
      (j + 1) j x)).val
  rw [FilteredBoundary.matrix_chain_complex_d_val, stageMatrixEquiv_boundary]

private def orderedMatrixDiagramIso (F : Type u) [Field F] :
    orderedStageChains d ⋙ fieldChains F ≅
      (matrixThreshold d).toFunctor ⋙ (ripsFilteredBoundary d F).matrix_chain_diagram :=
  NatIso.ofComponents (orderedStageMatrixIso d F) (by
    intro r s h
    ext k : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (stageMatrixEquiv d F k s
      (((fieldChains F).map (orderedFaceInclusion ((finite_stages d).monotone (leOfHom h)))).f k x)).val =
      (((ripsFilteredBoundary d F).matrix_chain_transition r.val s.val (leOfHom h)).f k
        (stageMatrixEquiv d F k r x)).val
    rw [FilteredBoundary.matrix_chain_transition_f_val]
    exact stageMatrixEquiv_inclusion d F k (leOfHom h) x)

/-- Over any field, a single ordered boundary matrix computes the whole finite Rips
chain diagram, with its actual differentials and inclusions.

Math Workspace anchor: h-4c5866f7d8db62e5 -/
def finiteRipsMatrixChainIso (F : Type u) [Field F] :
    finiteRipsChains d ⋙ fieldChains F ≅
      (matrixThreshold d).toFunctor ⋙ (ripsFilteredBoundary d F).matrix_chain_diagram :=
  (Functor.isoWhiskerRight (orderedStageChainsIso d) _).symm ≪≫ orderedMatrixDiagramIso d F

/-- Ordinary Rips homology and the concrete filtered matrix homology quotients are
naturally isomorphic.

Math Workspace anchor: h-4c5866f7d8db62e5 -/
def finiteRipsMatrixHomologyIso (F : Type u) [Field F] (k : ℕ) :
    finiteRipsHomology d F k ≅ (matrixThreshold d).toFunctor ⋙
      (ripsFilteredBoundary d F).concrete_homology_diagram k :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (finiteRipsMatrixChainIso d F) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((ripsFilteredBoundary d F).matrix_homology_diagram_iso k)

end

end MathLibrary.Topology.RipsStages
