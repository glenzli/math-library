import MathLibrary.Topology.RipsStages.TotalBoundary
import MathLibrary.Topology.PersistenceComparison.IntervalDecomposition
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# An ordered, graded boundary matrix for a finite Rips filtration
-/

namespace MathLibrary.Topology.RipsStages

open CategoryTheory Matrix SimplicialPrism
open Persistence.BoundaryIntervals

universe u

variable {V : Type u} [LinearOrder V] [Fintype V]
variable (d : V → V → ℝ)

noncomputable section

abbrev FaceIndex (V : Type u) [LinearOrder V] [Fintype V] :=
  Fin (Fintype.card (FaceLabel V))

private structure GradeOrderedFace (d : V → V → ℝ) where
  face : FaceLabel V

private def gradeOrderedFaceEquiv : GradeOrderedFace d ≃ FaceLabel V where
  toFun := GradeOrderedFace.face
  invFun := GradeOrderedFace.mk
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance : Fintype (GradeOrderedFace d) :=
  Fintype.ofEquiv _ (gradeOrderedFaceEquiv d).symm

private instance : LinearOrder (GradeOrderedFace d) :=
  LinearOrder.lift' (fun f => FaceLabel.grade_key d f.face)
    ((FaceLabel.grade_key_injective d).comp (gradeOrderedFaceEquiv d).injective)

private def orderedIndex :
    FaceIndex V ≃o (Finset.univ : Finset (GradeOrderedFace d)) :=
  (Finset.univ : Finset (GradeOrderedFace d)).orderIsoOfFin
    (Finset.card_univ.trans (Fintype.card_congr (gradeOrderedFaceEquiv d)))

/-- Enumerate the faces by filtration grade, then chain degree, then the finite key. -/
def enumerateFaces : FaceIndex V ≃ FaceLabel V :=
  (orderedIndex d).toEquiv.trans ((Equiv.subtypeUnivEquiv fun x => Finset.mem_univ x).trans
    (gradeOrderedFaceEquiv d))

theorem enumerateFaces_key_le_iff (i j : FaceIndex V) :
    FaceLabel.grade_key d (enumerateFaces d i) ≤ FaceLabel.grade_key d (enumerateFaces d j) ↔
      i ≤ j := by
  exact (orderedIndex d).le_iff_le

theorem enumerateFaces_key_lt_iff (i j : FaceIndex V) :
    FaceLabel.grade_key d (enumerateFaces d i) < FaceLabel.grade_key d (enumerateFaces d j) ↔
      i < j := by
  exact (orderedIndex d).lt_iff_lt

/-- The actual face boundary matrix with the textbook's filtration-first enumeration. -/
def filteredFaceMatrix (F : Type u) [Field F] :
    Matrix (FaceIndex V) (FaceIndex V) F :=
  Matrix.reindexAlgEquiv F F (enumerateFaces d).symm (totalFieldMatrix F)

theorem filteredFaceMatrix_entry (F : Type u) [Field F] (i j : FaceIndex V) :
    filteredFaceMatrix d F i j = totalFieldMatrix F (enumerateFaces d i) (enumerateFaces d j) :=
  rfl

/-- The Rips matrix satisfies the actual assumptions of the filtered reduction theorem.

Math Workspace anchor: h-9f38e920c4522c52 -/
def ripsFilteredBoundary (F : Type u) [Field F] :
    FilteredBoundary F (Fintype.card (FaceLabel V)) where
  boundary := filteredFaceMatrix d F
  degree i := (enumerateFaces d i).degree
  grade i := (enumerateFaces d i).grade d |>.val
  square_zero := by
    unfold filteredFaceMatrix
    rw [← map_mul, totalFieldMatrix_squared, map_zero]
  boundary_degree i j h := by
    rw [filteredFaceMatrix_entry] at h
    have face := totalFieldMatrix_nonzero_face F (enumerateFaces d i) (enumerateFaces d j) h
    exact (FaceLabel.degree_succ_of_length (faceWords_sublist_length face).2).symm
  boundary_upper i j h := by
    by_contra hn
    rw [filteredFaceMatrix_entry] at hn
    have face := totalFieldMatrix_nonzero_face F (enumerateFaces d i) (enumerateFaces d j) hn
    obtain ⟨sub, length⟩ := faceWords_sublist_length face
    have key := FaceLabel.grade_key_lt_of_sublist_of_length_lt d sub (by omega)
    exact (not_lt_of_ge h) ((enumerateFaces_key_lt_iff d i j).1 key)
  monotone_grade := by
    intro i j h
    exact FaceLabel.grade_le_of_grade_key_le d ((enumerateFaces_key_le_iff d i j).2 h)

/-- A face coordinate is available at a finite stage exactly when its matrix grade is entered.

Math Workspace anchor: h-9f38e920c4522c52 -/
theorem face_in_stage_iff_matrix_grade (F : Type u) [Field F] (i : FaceIndex V)
    (t : Fin (critical_levels d).card) :
    (enumerateFaces d i).vertices ∈ (finite_stages d t).faces ↔
      (ripsFilteredBoundary d F).grade i ≤ t.val :=
  FaceLabel.mem_finite_stage_iff_grade_le d (enumerateFaces d i) t

/-- Field coordinates in the lexicographically enumerated face basis. -/
def enumeratedFieldBasis (F : Type u) [Field F] :
    Module.Basis (FaceIndex V) F ((coefficients F).obj (ModuleCat.of ℤ (TotalFaceChains V))) :=
  (totalFieldBasis F).reindex (enumerateFaces d).symm

def enumeratedCoordinates (F : Type u) [Field F] :
    (coefficients F).obj (ModuleCat.of ℤ (TotalFaceChains V)) ≃ₗ[F] (FaceIndex V → F) :=
  (enumeratedFieldBasis d F).equivFun

theorem enumeratedCoordinates_basis (F : Type u) [Field F] (i : FaceLabel V) (j : FaceIndex V) :
    enumeratedCoordinates d F (totalFieldBasis F i) j =
      if enumerateFaces d j = i then 1 else 0 := by
  have cond : j = (enumerateFaces d).symm i ↔ i = (enumerateFaces d) j := by
    constructor
    · intro h
      simp only [h, Equiv.apply_symm_apply]
    · intro h
      apply (enumerateFaces d).injective
      rw [Equiv.apply_symm_apply, ← h]
  simp [enumeratedCoordinates, enumeratedFieldBasis, Module.Basis.equivFun_apply,
    Finsupp.single_apply, eq_comm, cond]

/-- The filtered face matrix is that of the actual total differential in these coordinates. -/
theorem filteredFaceMatrix_eq_toMatrix (F : Type u) [Field F] :
    filteredFaceMatrix d F = LinearMap.toMatrix (enumeratedFieldBasis d F) (enumeratedFieldBasis d F)
      (((coefficients F).map totalBoundaryHom).hom) := by
  ext i j
  rw [filteredFaceMatrix_entry, totalFieldMatrix_eq_toMatrix, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  simp [enumeratedFieldBasis]

theorem enumeratedCoordinates_boundary (F : Type u) [Field F]
    (x : (coefficients F).obj (ModuleCat.of ℤ (TotalFaceChains V))) :
    enumeratedCoordinates d F (((coefficients F).map totalBoundaryHom) x) =
      (ripsFilteredBoundary d F).boundary *ᵥ enumeratedCoordinates d F x := by
  change enumeratedCoordinates d F (((coefficients F).map totalBoundaryHom) x) =
    filteredFaceMatrix d F *ᵥ enumeratedCoordinates d F x
  rw [filteredFaceMatrix_eq_toMatrix]
  simpa only [enumeratedCoordinates, Module.Basis.equivFun_apply] using
    (LinearMap.toMatrix_mulVec_repr (enumeratedFieldBasis d F) (enumeratedFieldBasis d F)
      (((coefficients F).map totalBoundaryHom).hom) x).symm

end

end MathLibrary.Topology.RipsStages
