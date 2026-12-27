import MathLibrary.Topology.RipsStages.FiniteMatrixComparison
import MathLibrary.Topology.RipsStages.RipsIntervalEndpoints

/-!
# Real interval decomposition of the actual Rips homology diagram
-/

open CategoryTheory

namespace MathLibrary.Topology.RipsStages

open SimplicialNormalization Persistence.BoundaryIntervals

universe u

variable {V : Type u} [LinearOrder V] [Fintype V]
variable {d : V → V → ℝ} {F : Type u} [Field F]

noncomputable section

/-- The finite family of real half-open intervals, with the usual persistence maps.
An equal pair of endpoints contributes no coordinate at any threshold. -/
def realIntervalDiagram {ι : Type*} (F : Type u) [Field F] (birth : ι → ℝ) (death : ι → WithTop ℝ) :
    ℝ ⥤ ModuleCat F where
  obj t := ModuleCat.of F (RealSlice F birth death t)
  map {r s} _ := ModuleCat.ofHom (realTransition birth death r s)
  map_id t := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    funext i
    change realTransition birth death t t v i = _
    simp [realTransition, i.property]
  map_comp {r s t} f g := by
    classical
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    funext i
    change realTransition birth death r t v i =
      realTransition birth death s t (realTransition birth death r s v) i
    by_cases at_r : realAlive birth death r i.val
    · have at_s : realAlive birth death s i.val :=
        ⟨at_r.1.trans (leOfHom f), (WithTop.coe_le_coe.mpr (leOfHom g)).trans_lt i.property.2⟩
      simp [realTransition, at_r, at_s]
    · by_cases at_s : realAlive birth death s i.val <;> simp [realTransition, at_r, at_s]

private def realMatrixHomologyIso (d : V → V → ℝ) (F : Type u) [Field F] (k : ℕ) :
    ripsHomology d F k ≅ ((stage_index d).toFunctor ⋙ (matrixThreshold d).toFunctor) ⋙
      (ripsFilteredBoundary d F).concrete_homology_diagram k :=
  (finiteRipsHomologyIso d F k).symm ≪≫
    Functor.isoWhiskerLeft _ (finiteRipsMatrixHomologyIso d F k) ≪≫ (Functor.associator _ _ _).symm

private def realMatrixQuotientIntervals (output : (ripsFilteredBoundary d F).Reduction) (k : ℕ) :
    ((stage_index d).toFunctor ⋙ (matrixThreshold d).toFunctor) ⋙
        (ripsFilteredBoundary d F).concrete_homology_diagram k ≅
      realIntervalDiagram F (intervalBirth output k) (intervalDeath output k) :=
  NatIso.ofComponents
    (fun t => ((output.homologyIntervalEquiv k (stage_index d t).val).trans
      (matrixIntervalsAtReal output k t)).toModuleIso) (by
    intro r s f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hrs : (stage_index d r).val ≤ (stage_index d s).val :=
      (stage_index d).monotone (leOfHom f)
    change matrixIntervalsAtReal output k s
        (output.homologyIntervalEquiv k (stage_index d s).val
          ((ripsFilteredBoundary d F).homologyTransition k _ _ hrs x)) =
      realTransition (intervalBirth output k) (intervalDeath output k) r s
        (matrixIntervalsAtReal output k r (output.homologyIntervalEquiv k (stage_index d r).val x))
    rw [output.homologyInterval_natural k _ _ hrs, matrixIntervalsAtReal_natural])

/-- Every valid reduction of the actual Rips matrix presents the ordinary real-parameter
homology diagram as a finite family of real half-open intervals. All finite endpoints
are actual pairwise thresholds; no representation of the input diagram is assumed.

Math Workspace anchor: h-91329d4c303c6b9f -/
def ripsIntervalDecomposition (output : (ripsFilteredBoundary d F).Reduction) (k : ℕ) :
    ripsHomology d F k ≅ realIntervalDiagram F (intervalBirth output k) (intervalDeath output k) :=
  realMatrixHomologyIso d F k ≪≫ realMatrixQuotientIntervals output k

end

end MathLibrary.Topology.RipsStages
