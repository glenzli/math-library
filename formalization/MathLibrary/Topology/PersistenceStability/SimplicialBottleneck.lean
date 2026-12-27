import MathLibrary.Topology.PersistenceStability.SimplicialGradeChains

/-!
# Bottleneck stability for ordinary sublevel simplicial homology
-/

set_option autoImplicit false
set_option warningAsError true

open CategoryTheory
open scoped Classical Matrix

namespace MathLibrary.Topology.Persistence.Stability

open RipsStages SimplicialPrism SimplicialNormalization Persistence.BoundaryIntervals
open MathLibrary.Topology.PersistenceStability

universe u

variable {V : Type u} [LinearOrder V]

noncomputable section

variable (K : PreAbstractSimplicialComplex V) (f : SimplicialFaces K → ℝ)
  (monotone : FaceMonotone K f)

private def orderedStageChains : ℝ ⥤ ChainComplex (ModuleCat ℤ) ℕ where
  obj t := orderedComplex (simplicialAtGrade K f monotone t)
  map h := orderedFaceInclusion (simplicialAtGrade_mono K f monotone (leOfHom h))
  map_id _ := by
    ext k : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext rfl
  map_comp _ _ := by
    ext k : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext rfl

/-- The ordinary simplicial chain diagram uses genuine face inclusions at real thresholds. -/
def simplicialStageChains : ℝ ⥤ ChainComplex (ModuleCat ℤ) ℕ where
  obj t := orientedComplex (simplicialAtGrade K f monotone t)
  map h := oriented_chain_map id
    (orderedFaceInclusion_simplicial (simplicialAtGrade_mono K f monotone (leOfHom h)))
  map_id _ := oriented_chain_map_id _
  map_comp _ _ := by
    rw [oriented_chain_map_comp]
    rfl

private def normalizeStageChains : orderedStageChains K f monotone ≅
    simplicialStageChains K f monotone :=
  NatIso.ofComponents (fun t => normalization_iso (simplicialAtGrade K f monotone t))
    (fun h => orderedFaceInclusion_normalization_square
      (simplicialAtGrade_mono K f monotone (leOfHom h)))

variable (F : Type u) [Field F]

/-- Ordinary persistent homology with maps induced by the actual inclusions of subcomplexes.

Math Workspace anchor: h-bd79a7fe315ad2b2 -/
def simplicialPersistentHomology (k : ℕ) : ℝ ⥤ ModuleCat F :=
  (simplicialStageChains K f monotone ⋙ simplicialFieldChains F) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat F) (ComplexShape.down ℕ) k

variable [Fintype V]

private abbrev matrixChainDiagram := realFilteredChains (simplicialOrderedBoundary K F f monotone)
  (simplicialOrderedGrades K F f monotone) (simplicialOrderedGrades_mono K F f monotone)

private def stageMatrixIso (t : ℝ) :
    (simplicialFieldChains F).obj (orderedComplex (simplicialAtGrade K f monotone t)) ≅
      (matrixChainDiagram K f monotone F).obj t := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun k => (simplicialGradeChainEquiv K F f monotone k t).toModuleIso) ?_
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let C := regrade (simplicialOrderedBoundary K F f monotone) (simplicialOrderedGrades K F f monotone)
    (simplicialOrderedGrades_mono K F f monotone)
  let threshold := gradeRank (simplicialOrderedGrades K F f monotone) t
  change ((C.matrix_chain_complex threshold).d (j + 1) j
    (simplicialGradeChainEquiv K F f monotone (j + 1) t x)).val =
    (simplicialGradeChainEquiv K F f monotone j t
      (((simplicialFieldChains F).obj (orderedComplex (simplicialAtGrade K f monotone t))).d
        (j + 1) j x)).val
  rw [FilteredBoundary.matrix_chain_complex_d_val]
  exact (simplicialGradeChainEquiv_boundary K F f monotone j t x).symm

private def orderedMatrixDiagramIso :
    orderedStageChains K f monotone ⋙ simplicialFieldChains F ≅ matrixChainDiagram K f monotone F :=
  NatIso.ofComponents (stageMatrixIso K f monotone F) (by
    intro r s h
    ext k : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (simplicialGradeChainEquiv K F f monotone k s
      ((((simplicialFieldChains F).map
        (orderedFaceInclusion (simplicialAtGrade_mono K f monotone (leOfHom h)))).f k) x)).val =
      (simplicialGradeChainEquiv K F f monotone k r x).val
    exact simplicialGradeChainEquiv_inclusion K F f monotone k (leOfHom h) x)

/-- The actual chain diagram is naturally isomorphic to the fixed oriented boundary matrix
at all real grades, with no change to the maps between stages.

Math Workspace anchor: h-bd79a7fe315ad2b2 -/
def simplicialPersistentChainIso :
    simplicialStageChains K f monotone ⋙ simplicialFieldChains F ≅ matrixChainDiagram K f monotone F :=
  Functor.isoWhiskerRight (normalizeStageChains K f monotone).symm _ ≪≫
    orderedMatrixDiagramIso K f monotone F

private abbrev reduction :=
  (simplicialFixedBoundary K F).reductionIn (simplicialGradeBasis K F f monotone)

/-- The intervals read from the canonical reduction give the ordinary real persistence diagram.

Math Workspace anchor: h-bd79a7fe315ad2b2 -/
def simplicialPersistentIntervalIso (k : ℕ) :
    simplicialPersistentHomology K f monotone F k ≅
      realIntervalDiagram F
        (realBirth (reduction K f monotone F) (simplicialOrderedGrades K F f monotone) k)
        (realDeath (reduction K f monotone F) (simplicialOrderedGrades K F f monotone) k) :=
  Functor.isoWhiskerRight (simplicialPersistentChainIso K f monotone F) _ ≪≫
    realFilteredBarcodeIso (reduction K f monotone F) (simplicialOrderedGrades K F f monotone)
      (simplicialOrderedGrades_mono K F f monotone) k

variable (g : SimplicialFaces K → ℝ) (monotoneG : FaceMonotone K g)

/-- A common face order gives the real barcode matching bound, with empty intervals discarded.

Math Workspace anchor: h-3305dc5f994bc3fa -/
theorem simplicial_common_order_hasMatching
    (basis : OrderedBasis (simplicialFixedBoundary K F).matrix)
    (orderF : Monotone (f ∘ basis.enumerate)) (orderG : Monotone (g ∘ basis.enumerate)) (k : ℕ) :
    HasMatching
      ((simplicialFixedBoundary K F).barcode f (simplicialFaceMonotone_admissible K F f monotone) k)
      ((simplicialFixedBoundary K F).barcode g (simplicialFaceMonotone_admissible K F g monotoneG) k)
      (maxGradeChange f g) :=
  (simplicialFixedBoundary K F).common_basis_match basis f g
    (simplicialFaceMonotone_admissible K F f monotone)
    (simplicialFaceMonotone_admissible K F g monotoneG) orderF orderG k
    (maxGradeChange_nonneg f g) (abs_grade_diff_le_max f g)

/-- The optimum matching distance for ordinary persistence on the same finite simplicial
complex is at most the maximum displacement of its faces.

Math Workspace anchor: h-bd79a7fe315ad2b2 -/
theorem simplicial_bottleneck_stability (k : ℕ) :
    bottleneck
      ((simplicialFixedBoundary K F).barcode f (simplicialFaceMonotone_admissible K F f monotone) k)
      ((simplicialFixedBoundary K F).barcode g (simplicialFaceMonotone_admissible K F g monotoneG) k)
      ≤ (maxGradeChange f g : WithTop ℝ) :=
  (simplicialFixedBoundary K F).bottleneck_stability f g
    (simplicialFaceMonotone_admissible K F f monotone)
    (simplicialFaceMonotone_admissible K F g monotoneG) k

/-- With actual faces present, the bound is the finite maximum of their grade changes.

Math Workspace anchor: h-bd79a7fe315ad2b2 -/
theorem simplicial_bottleneck_stability_nonempty [Nonempty (SimplicialFaces K)] (k : ℕ) :
    bottleneck
      ((simplicialFixedBoundary K F).barcode f (simplicialFaceMonotone_admissible K F f monotone) k)
      ((simplicialFixedBoundary K F).barcode g (simplicialFaceMonotone_admissible K F g monotoneG) k)
      ≤ (((Finset.univ : Finset (SimplicialFaces K)).sup' Finset.univ_nonempty
        (fun face => |f face - g face|) : ℝ) : WithTop ℝ) := by
  rw [← maxGradeChange_eq_finset_max f g]
  exact simplicial_bottleneck_stability K f monotone F g monotoneG k

/-- With no faces, the ordinary barcodes have bottleneck distance zero.

Math Workspace anchor: h-bd79a7fe315ad2b2 -/
theorem simplicial_bottleneck_eq_zero_of_no_faces [IsEmpty (SimplicialFaces K)] (k : ℕ) :
    bottleneck
      ((simplicialFixedBoundary K F).barcode f (simplicialFaceMonotone_admissible K F f monotone) k)
      ((simplicialFixedBoundary K F).barcode g (simplicialFaceMonotone_admissible K F g monotoneG) k) = 0 := by
  have gradeChange : maxGradeChange f g = 0 := by
    simp [maxGradeChange, Finset.univ_eq_empty, Finset.max'_singleton]
  apply le_antisymm
  · simpa only [gradeChange, WithTop.coe_zero] using
      simplicial_bottleneck_stability K f monotone F g monotoneG k
  · exact bottleneck_nonneg _ _

end

end MathLibrary.Topology.Persistence.Stability
