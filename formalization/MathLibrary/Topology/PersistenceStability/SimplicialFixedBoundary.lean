import MathLibrary.Topology.PersistenceStability.FixedComplexStability
import MathLibrary.Topology.RipsStages.TotalBoundary

/-!
# The fixed oriented boundary of a finite simplicial complex
-/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.Topology.Persistence.Stability

open RipsStages SimplicialPrism PersistenceStability
open scoped Classical Matrix

universe u

variable {V : Type u} [LinearOrder V]

/-- The nonempty faces of a simplicial complex, labeled by their increasing vertex words. -/
abbrev SimplicialFaces (K : PreAbstractSimplicialComplex V) :=
  {s : FaceLabel V // s.vertices ∈ K.faces}

noncomputable instance [Fintype V] (K : PreAbstractSimplicialComplex V) :
    Fintype (SimplicialFaces K) :=
  Fintype.ofFinite _

/-- Real grades on the actual faces that are monotone for inclusion of faces. -/
def FaceMonotone (K : PreAbstractSimplicialComplex V) (f : SimplicialFaces K → ℝ) : Prop :=
  ∀ ⦃s t : SimplicialFaces K⦄, s.val.vertices ⊆ t.val.vertices → f s ≤ f t

/-- The actual sublevel simplicial complex at a real threshold.

Math Workspace anchor: h-bd79a7fe315ad2b2 -/
def simplicialAtGrade (K : PreAbstractSimplicialComplex V) (f : SimplicialFaces K → ℝ)
    (monotone : FaceMonotone K f) (grade : ℝ) : PreAbstractSimplicialComplex V where
  faces := {vertices | ∃ s : SimplicialFaces K, s.val.vertices = vertices ∧ f s ≤ grade}
  isRelLowerSet_faces := by
    rintro _ ⟨s, rfl, grade_le⟩
    refine ⟨s.val.vertices_nonempty, ?_⟩
    intro vertices subset nonempty
    let word := FaceLabel.of_vertices vertices nonempty
    have vertices_eq : word.vertices = vertices := FaceLabel.vertices_of_vertices _ _
    have present : word.vertices ∈ K.faces := by
      rw [vertices_eq]
      exact (K.isRelLowerSet_faces s.property).2 subset nonempty
    let face : SimplicialFaces K := ⟨word, present⟩
    have face_le : face.val.vertices ⊆ s.val.vertices := by
      rw [show face.val.vertices = vertices from vertices_eq]
      exact subset
    exact ⟨face, vertices_eq, (monotone face_le).trans grade_le⟩

theorem simplicialAtGrade_le (K : PreAbstractSimplicialComplex V) (f : SimplicialFaces K → ℝ)
    (monotone : FaceMonotone K f) (grade : ℝ) : simplicialAtGrade K f monotone grade ≤ K := by
  rintro _ ⟨s, rfl, _⟩
  exact s.property

theorem simplicialAtGrade_mono (K : PreAbstractSimplicialComplex V) (f : SimplicialFaces K → ℝ)
    (monotone : FaceMonotone K f) : Monotone (simplicialAtGrade K f monotone) := by
  intro a b ordered
  rintro vertices ⟨s, same, grade_le⟩
  exact ⟨s, same, grade_le.trans ordered⟩

/-- Every labeled face enters at exactly its assigned real grade.

Math Workspace anchor: h-bd79a7fe315ad2b2 -/
theorem mem_simplicialAtGrade_iff (K : PreAbstractSimplicialComplex V) (f : SimplicialFaces K → ℝ)
    (monotone : FaceMonotone K f) (grade : ℝ) (s : SimplicialFaces K) :
    s.val.vertices ∈ (simplicialAtGrade K f monotone grade).faces ↔ f s ≤ grade := by
  constructor
  · rintro ⟨t, same, ht⟩
    have equal : t = s := Subtype.ext (FaceLabel.vertices_injective same)
    rwa [equal] at ht
  · intro h
    exact ⟨s, rfl, h⟩

variable [Fintype V]

/-- No coefficient of a supported column can land on a face outside the complex. -/
theorem totalFieldMatrix_zero_outside (K : PreAbstractSimplicialComplex V)
    (F : Type u) [Field F] {s t : FaceLabel V}
    (hs : s.vertices ∉ K.faces) (ht : t.vertices ∈ K.faces) :
    totalFieldMatrix F s t = 0 := by
  by_contra nonzero
  have deleted := (faceWords_sublist_length (totalFieldMatrix_nonzero_face F s t nonzero)).1
  exact hs ((K.isRelLowerSet_faces ht).2
    (FaceLabel.vertices_subset_of_sublist deleted) s.vertices_nonempty)

/-- The actual oriented boundary restricted to the nonempty faces of the complex.

Math Workspace anchor: h-bd79a7fe315ad2b2 -/
noncomputable def simplicialFixedBoundary (K : PreAbstractSimplicialComplex V)
    (F : Type u) [Field F] : FixedBoundary (SimplicialFaces K) F where
  matrix := (totalFieldMatrix F).submatrix Subtype.val Subtype.val
  degree := fun s => s.val.degree
  square_zero := by
    ext s t
    let A : Matrix (FaceLabel V) (FaceLabel V) F := totalFieldMatrix F
    let support (x : FaceLabel V) := x.vertices ∈ K.faces
    let entry (x : FaceLabel V) := A s.val x * A x t.val
    have full_sum : ∑ x, entry x = 0 := by
      have square := congrArg (fun M : Matrix (FaceLabel V) (FaceLabel V) F => M s.val t.val)
        (totalFieldMatrix_squared F)
      simpa only [Matrix.mul_apply, Matrix.zero_apply, A, entry] using square
    have subset_sum : (∑ x ∈ Finset.univ.filter support, entry x) = ∑ x, entry x := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x _ absent
      have missing : x.vertices ∉ K.faces := fun h => absent (by simp [support, h])
      have zero : A x t.val = 0 := totalFieldMatrix_zero_outside K F missing t.property
      simp [entry, zero]
    have restricted := Finset.sum_subtype (F := (inferInstance : Fintype (SimplicialFaces K)))
      (Finset.univ.filter support) (fun x => by simp [support]) entry
    have result := restricted.symm.trans (subset_sum.trans full_sum)
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.zero_apply, entry, A] using result
  degree_step := by
    intro s t nonzero
    exact (FaceLabel.degree_succ_of_length
      (faceWords_sublist_length (totalFieldMatrix_nonzero_face F s.val t.val nonzero)).2).symm

/-- An enumeration that puts each proper face first is a legal order for the oriented boundary.

Math Workspace anchor: h-3305dc5f994bc3fa -/
noncomputable def simplicialBasisOfFaceOrder (K : PreAbstractSimplicialComplex V)
    (F : Type u) [Field F]
    (enumeration : Fin (Fintype.card (SimplicialFaces K)) ≃ SimplicialFaces K)
    (proper_first : ∀ i j, (enumeration i).val.vertices ⊂ (enumeration j).val.vertices → i < j) :
    OrderedBasis (simplicialFixedBoundary K F).matrix where
  enumerate := enumeration
  nonzero_lt := by
    intro i j nonzero
    have boundary := (simplicialFixedBoundary K F).degree_step _ _ nonzero
    have proper : (enumeration i).val.vertices ⊂ (enumeration j).val.vertices := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_, ?_⟩
      · exact FaceLabel.vertices_subset_of_sublist
          (faceWords_sublist_length (totalFieldMatrix_nonzero_face F _ _ nonzero)).1
      · intro same_vertices
        have same_face := FaceLabel.vertices_injective same_vertices
        change (enumeration j).val.degree = (enumeration i).val.degree + 1 at boundary
        rw [same_face] at boundary
        exact (Nat.ne_of_lt (Nat.lt_succ_self _)) boundary
    exact proper_first i j proper

/-- Math Workspace anchor: h-bd79a7fe315ad2b2 -/
theorem simplicialFaceMonotone_admissible (K : PreAbstractSimplicialComplex V)
    (F : Type u) [Field F] (f : SimplicialFaces K → ℝ) (monotone : FaceMonotone K f) :
    (simplicialFixedBoundary K F).Admissible f := by
  intro s t nonzero
  exact monotone (FaceLabel.vertices_subset_of_sublist
    (faceWords_sublist_length (totalFieldMatrix_nonzero_face F s.val t.val nonzero)).1)

end MathLibrary.Topology.Persistence.Stability
