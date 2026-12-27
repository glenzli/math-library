import MathLibrary.Topology.PersistenceStability.SimplicialFixedBoundary
import MathLibrary.Topology.RipsStages.StageToTotal

/-!
# Oriented simplicial chains in the coordinates of the fixed boundary
-/

set_option autoImplicit false
set_option warningAsError true

open CategoryTheory
open scoped Classical Matrix

namespace MathLibrary.Topology.Persistence.Stability

open RipsStages SimplicialPrism Persistence.BoundaryIntervals

universe u

variable {V : Type u} [LinearOrder V] [Fintype V]

noncomputable section

abbrev simplicialFieldChains (F : Type u) [Field F] :=
  (coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)

variable (K : PreAbstractSimplicialComplex V) (F : Type u) [Field F]
variable (f : SimplicialFaces K → ℝ) (monotone : FaceMonotone K f)

abbrev simplicialGradeBasis :=
  (simplicialFixedBoundary K F).basisAt f (simplicialFaceMonotone_admissible K F f monotone)

private abbrev faceAtIndex :=
  (simplicialGradeBasis K F f monotone).enumerate

abbrev simplicialOrderedGrades := f ∘ faceAtIndex K F f monotone

abbrev simplicialOrderedBoundary :=
  (simplicialFixedBoundary K F).matrixIn (simplicialGradeBasis K F f monotone)

theorem simplicialOrderedGrades_mono : Monotone (simplicialOrderedGrades K F f monotone) :=
  (simplicialFixedBoundary K F).basisAt_monotone f
    (simplicialFaceMonotone_admissible K F f monotone)

private abbrev filteredBoundary :=
  regrade (simplicialOrderedBoundary K F f monotone) (simplicialOrderedGrades K F f monotone)
    (simplicialOrderedGrades_mono K F f monotone)

private def available (k : ℕ) (t : ℝ) (i : Fin (Fintype.card (SimplicialFaces K))) : Prop :=
  (faceAtIndex K F f monotone i).val.degree = k ∧ f (faceAtIndex K F f monotone i) ≤ t

private def wordsEquiv (k : ℕ) (t : ℝ) :
    OrderedFaceWord (simplicialAtGrade K f monotone t) (k + 1) ≃
      {i : Fin (Fintype.card (SimplicialFaces K)) // available K F f monotone k t i} where
  toFun w := by
    let s := stageFaceLabel (simplicialAtGrade K f monotone t) k w
    have entered : s.vertices ∈ (simplicialAtGrade K f monotone t).faces :=
      w.property.2.2.resolve_left s.property.1
    let face : SimplicialFaces K :=
      ⟨s, simplicialAtGrade_le K f monotone t entered⟩
    refine ⟨(faceAtIndex K F f monotone).symm face, ?_⟩
    unfold available
    rw [Equiv.apply_symm_apply]
    exact ⟨stageFaceLabel_degree _ _ _, (mem_simplicialAtGrade_iff K f monotone t face).mp entered⟩
  invFun j := by
    let face := faceAtIndex K F f monotone j.val
    exact ⟨face.val.val, face.val.length_eq_degree_add_one.trans (congrArg (· + 1) j.property.1),
      face.val.property.2, Or.inr ((mem_simplicialAtGrade_iff K f monotone t face).mpr j.property.2)⟩
  left_inv w := by
    apply Subtype.ext
    change ((faceAtIndex K F f monotone) ((faceAtIndex K F f monotone).symm _)).val.val = w.val
    rw [Equiv.apply_symm_apply]
    rfl
  right_inv j := by
    apply Subtype.ext
    exact (faceAtIndex K F f monotone).symm_apply_apply j.val

private theorem wordsEquiv_label (k : ℕ) (t : ℝ)
    (w : OrderedFaceWord (simplicialAtGrade K f monotone t) (k + 1)) :
    (faceAtIndex K F f monotone (wordsEquiv K F f monotone k t w).val).val =
      stageFaceLabel (simplicialAtGrade K f monotone t) k w := by
  change ((faceAtIndex K F f monotone) ((faceAtIndex K F f monotone).symm _)).val = _
  rw [Equiv.apply_symm_apply]

private theorem mem_filtered_chains (k : ℕ) (t : ℝ) (x : Fin (Fintype.card (SimplicialFaces K)) → F) :
    x ∈ (filteredBoundary K F f monotone).chains k (gradeRank (simplicialOrderedGrades K F f monotone) t) ↔
      ∀ i, ¬available K F f monotone k t i → x i = 0 := by
  rw [mem_regrade_chains_iff]
  change ((∀ i, (faceAtIndex K F f monotone i).val.degree ≠ k → x i = 0) ∧
    (∀ i, t < f (faceAtIndex K F f monotone i) → x i = 0)) ↔ _
  constructor
  · rintro ⟨degree, grade⟩ i absent
    by_cases same : (faceAtIndex K F f monotone i).val.degree = k
    · exact grade i (lt_of_not_ge fun le => absent ⟨same, le⟩)
    · exact degree i same
  · intro zero
    exact ⟨fun i not_degree => zero i (not_degree ∘ And.left),
      fun i not_grade => zero i (fun included => (not_le_of_gt not_grade) included.2)⟩

private def extendAvailable (k : ℕ) (t : ℝ)
    (x : {i : Fin (Fintype.card (SimplicialFaces K)) // available K F f monotone k t i} → F)
    (j : Fin (Fintype.card (SimplicialFaces K))) : F :=
  if h : available K F f monotone k t j then x ⟨j, h⟩ else 0

private def availableCoordinates (k : ℕ) (t : ℝ) :
    ({i : Fin (Fintype.card (SimplicialFaces K)) // available K F f monotone k t i} → F) ≃ₗ[F]
      (filteredBoundary K F f monotone).chains k (gradeRank (simplicialOrderedGrades K F f monotone) t) where
  toFun x := ⟨extendAvailable K F f monotone k t x, (mem_filtered_chains K F f monotone k t _).mpr
    (fun i absent => by simp [extendAvailable, absent])⟩
  invFun x i := x.val i.val
  left_inv x := funext (fun i => by simp [extendAvailable, i.property])
  right_inv x := by
    apply Subtype.ext
    funext i
    by_cases h : available K F f monotone k t i
    · simp [extendAvailable, h]
    · simp [extendAvailable, h, (mem_filtered_chains K F f monotone k t _).mp x.property i h]
  map_add' x y := by
    apply Subtype.ext
    funext i
    by_cases h : available K F f monotone k t i <;> simp [extendAvailable, h]
  map_smul' a x := by
    apply Subtype.ext
    funext i
    by_cases h : available K F f monotone k t i <;> simp [extendAvailable, h]

/-- The actual oriented stage chains in the common matrix coordinates.

Math Workspace anchor: h-bd79a7fe315ad2b2 -/
def simplicialGradeChainEquiv (k : ℕ) (t : ℝ) :
    ((simplicialFieldChains F).obj (orderedComplex (simplicialAtGrade K f monotone t))).X k ≃ₗ[F]
      (filteredBoundary K F f monotone).chains k (gradeRank (simplicialOrderedGrades K F f monotone) t) :=
  (ordinaryOrderedFaceFieldBasis (simplicialAtGrade K f monotone t) k F).equivFun.trans
    ((LinearEquiv.funCongrLeft F F (wordsEquiv K F f monotone k t).symm).trans
      (availableCoordinates K F f monotone k t))

private abbrev stageAmbientCoordinates (k : ℕ) (t : ℝ) :=
  (totalFieldBasis (V := V) F).equivFun.toLinearMap.comp
    (stageToTotalField F (simplicialAtGrade K f monotone t) k).hom

private theorem simplicialGradeChainEquiv_basis (k : ℕ) (t : ℝ)
    (w : OrderedFaceWord (simplicialAtGrade K f monotone t) (k + 1))
    (i : Fin (Fintype.card (SimplicialFaces K))) :
    (simplicialGradeChainEquiv K F f monotone k t
      (ordinaryOrderedFaceFieldBasis (simplicialAtGrade K f monotone t) k F w)).val i =
      if stageFaceLabel (simplicialAtGrade K f monotone t) k w =
          (faceAtIndex K F f monotone i).val then 1 else 0 := by
  let e := wordsEquiv K F f monotone k t
  have same_index : (e w).val = i ↔ stageFaceLabel (simplicialAtGrade K f monotone t) k w =
      (faceAtIndex K F f monotone i).val := by
    rw [← wordsEquiv_label K F f monotone k t w]
    exact ⟨fun eq => by rw [eq], fun eq => (faceAtIndex K F f monotone).injective (Subtype.ext eq)⟩
  change extendAvailable K F f monotone k t
    (fun j => (ordinaryOrderedFaceFieldBasis (simplicialAtGrade K f monotone t) k F).equivFun
      (ordinaryOrderedFaceFieldBasis (simplicialAtGrade K f monotone t) k F w) (e.symm j)) i = _
  by_cases enabled : available K F f monotone k t i
  · have equal_word : w = e.symm ⟨i, enabled⟩ ↔ (e w).val = i := by
      rw [e.eq_symm_apply]
      exact Subtype.ext_iff
    simp only [extendAvailable, dif_pos enabled, Module.Basis.equivFun_self, equal_word, ← same_index]
  · have absent : (e w).val ≠ i := fun equal => enabled (equal ▸ (e w).property)
    have absent_label : stageFaceLabel (simplicialAtGrade K f monotone t) k w ≠
        (faceAtIndex K F f monotone i).val := fun equal => absent (same_index.mpr equal)
    simp only [extendAvailable, dif_neg enabled, if_neg absent_label]

/-- Reading coordinates of an actual chain is the restriction of reading its global face vector. -/
theorem simplicialGradeChainEquiv_value (k : ℕ) (t : ℝ)
    (x : ((simplicialFieldChains F).obj (orderedComplex (simplicialAtGrade K f monotone t))).X k)
    (i : Fin (Fintype.card (SimplicialFaces K))) :
    (simplicialGradeChainEquiv K F f monotone k t x).val i =
      stageAmbientCoordinates K F f monotone k t x (faceAtIndex K F f monotone i).val := by
  let target := (filteredBoundary K F f monotone).chains k (gradeRank (simplicialOrderedGrades K F f monotone) t)
  let left := (LinearMap.proj i).comp (target.subtype.comp
    (simplicialGradeChainEquiv K F f monotone k t).toLinearMap)
  let right := (LinearMap.proj (faceAtIndex K F f monotone i).val).comp
    (stageAmbientCoordinates K F f monotone k t)
  have same : left = right := by
    apply (ordinaryOrderedFaceFieldBasis (simplicialAtGrade K f monotone t) k F).ext
    intro w
    change (simplicialGradeChainEquiv K F f monotone k t
      (ordinaryOrderedFaceFieldBasis (simplicialAtGrade K f monotone t) k F w)).val i =
      (totalFieldBasis (V := V) F).equivFun (stageToTotalField F (simplicialAtGrade K f monotone t) k
        (ordinaryOrderedFaceFieldBasis (simplicialAtGrade K f monotone t) k F w))
        (faceAtIndex K F f monotone i).val
    rw [simplicialGradeChainEquiv_basis, stageToTotal_field_basis, Module.Basis.equivFun_self]
  exact DFunLike.congr_fun same x

private theorem stageAmbientCoordinates_support (k : ℕ) (t : ℝ)
    (x : ((simplicialFieldChains F).obj (orderedComplex (simplicialAtGrade K f monotone t))).X k)
    (i : FaceLabel V) (outside : i.vertices ∉ K.faces) :
    stageAmbientCoordinates K F f monotone k t x i = 0 := by
  let read := (LinearMap.proj i).comp (stageAmbientCoordinates K F f monotone k t)
  have zero : read = 0 := by
    apply (ordinaryOrderedFaceFieldBasis (simplicialAtGrade K f monotone t) k F).ext
    intro w
    let label := stageFaceLabel (simplicialAtGrade K f monotone t) k w
    have entered : label.vertices ∈ (simplicialAtGrade K f monotone t).faces :=
      w.property.2.2.resolve_left label.property.1
    have absent : label ≠ i := fun same =>
      outside (simplicialAtGrade_le K f monotone t (same ▸ entered))
    change (totalFieldBasis F).equivFun (stageToTotalField F (simplicialAtGrade K f monotone t) k
      (ordinaryOrderedFaceFieldBasis (simplicialAtGrade K f monotone t) k F w)) i = 0
    rw [stageToTotal_field_basis, Module.Basis.equivFun_self, if_neg absent]
  exact DFunLike.congr_fun zero x

private theorem ambientCoordinates_boundary
    (x : (coefficients F).obj (ModuleCat.of ℤ (TotalFaceChains V))) :
    (totalFieldBasis F).equivFun (((coefficients F).map totalBoundaryHom) x) =
      totalFieldMatrix F *ᵥ ((totalFieldBasis F).equivFun x) := by
  rw [totalFieldMatrix_eq_toMatrix]
  simpa only [Module.Basis.equivFun_apply] using
    (LinearMap.toMatrix_mulVec_repr (totalFieldBasis F) (totalFieldBasis F)
      (((coefficients F).map totalBoundaryHom).hom) x).symm

/-- In these common coordinates the actual simplicial differential is the fixed incidence matrix.

Math Workspace anchor: h-bd79a7fe315ad2b2 -/
theorem simplicialGradeChainEquiv_boundary (k : ℕ) (t : ℝ)
    (x : ((simplicialFieldChains F).obj (orderedComplex (simplicialAtGrade K f monotone t))).X (k + 1)) :
    (simplicialGradeChainEquiv K F f monotone k t
      (((simplicialFieldChains F).obj (orderedComplex (simplicialAtGrade K f monotone t))).d (k + 1) k x)).val =
      (simplicialOrderedBoundary K F f monotone).boundary *ᵥ
        (simplicialGradeChainEquiv K F f monotone (k + 1) t x).val := by
  funext i
  rw [simplicialGradeChainEquiv_value]
  have commutes := congrArg (fun h => h x)
    (stageToTotalField_boundary F (simplicialAtGrade K f monotone t) k)
  change stageToTotalField F (simplicialAtGrade K f monotone t) k
      (((simplicialFieldChains F).obj (orderedComplex (simplicialAtGrade K f monotone t))).d (k + 1) k x) =
    ((coefficients F).map totalBoundaryHom)
      (stageToTotalField F (simplicialAtGrade K f monotone t) (k + 1) x) at commutes
  change (totalFieldBasis F).equivFun (stageToTotalField F (simplicialAtGrade K f monotone t) k
      (((simplicialFieldChains F).obj (orderedComplex (simplicialAtGrade K f monotone t))).d (k + 1) k x)) _ = _
  rw [commutes, ambientCoordinates_boundary]
  let read := stageAmbientCoordinates K F f monotone (k + 1) t x
  let entry (a : FaceLabel V) := totalFieldMatrix F (faceAtIndex K F f monotone i).val a * read a
  change (∑ a, entry a) = ∑ j, totalFieldMatrix F (faceAtIndex K F f monotone i).val
      (faceAtIndex K F f monotone j).val * (simplicialGradeChainEquiv K F f monotone (k + 1) t x).val j
  have outside : ∀ a, a.vertices ∉ K.faces → entry a = 0 := by
    intro a absent
    exact mul_eq_zero.mpr (Or.inr
      (stageAmbientCoordinates_support K F f monotone (k + 1) t x a absent))
  have filtered : (∑ a ∈ Finset.univ.filter (fun a : FaceLabel V => a.vertices ∈ K.faces), entry a) =
      ∑ a, entry a :=
    Finset.sum_subset (Finset.filter_subset _ _) (fun a _ miss => outside a (by simpa using miss))
  have supported := Finset.sum_subtype (F := (inferInstance : Fintype (SimplicialFaces K)))
    (Finset.univ.filter (fun a : FaceLabel V => a.vertices ∈ K.faces)) (fun a => by simp) entry
  calc
    (∑ a, entry a) = ∑ a : SimplicialFaces K, entry a.val := filtered.symm.trans supported
    _ = ∑ j, entry (faceAtIndex K F f monotone j).val :=
      ((faceAtIndex K F f monotone).sum_comp (fun a => entry a.val)).symm
    _ = _ := Finset.sum_congr rfl (fun j _ => by rw [simplicialGradeChainEquiv_value])

/-- The actual inclusion of simplicial chains fixes every coordinate already in the filtration.

Math Workspace anchor: h-bd79a7fe315ad2b2 -/
theorem simplicialGradeChainEquiv_inclusion (k : ℕ) {r s : ℝ} (h : r ≤ s)
    (x : ((simplicialFieldChains F).obj (orderedComplex (simplicialAtGrade K f monotone r))).X k) :
    (simplicialGradeChainEquiv K F f monotone k s
      ((((simplicialFieldChains F).map
        (orderedFaceInclusion (simplicialAtGrade_mono K f monotone h))).f k) x)).val =
      (simplicialGradeChainEquiv K F f monotone k r x).val := by
  funext i
  rw [simplicialGradeChainEquiv_value, simplicialGradeChainEquiv_value]
  have commutes := congrArg (fun h => h x)
    (stageToTotalField_inclusion F (simplicialAtGrade_mono K f monotone h) k)
  change stageToTotalField F (simplicialAtGrade K f monotone s) k
      ((((simplicialFieldChains F).map (orderedFaceInclusion (simplicialAtGrade_mono K f monotone h))).f k) x) =
    stageToTotalField F (simplicialAtGrade K f monotone r) k x at commutes
  exact congrArg (fun y => (totalFieldBasis F).equivFun y (faceAtIndex K F f monotone i).val) commutes

end

end MathLibrary.Topology.Persistence.Stability
