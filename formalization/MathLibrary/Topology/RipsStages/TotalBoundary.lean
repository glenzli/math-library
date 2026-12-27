import MathLibrary.Topology.RipsStages.FaceGrades
import MathLibrary.Topology.RipsStages.OrderedFaceBasis
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The total ordinary simplicial boundary on ordered nonempty words
-/

namespace MathLibrary.Topology.RipsStages

open CategoryTheory SimplicialPrism
open scoped TensorProduct

universe u

variable {V : Type u} [LinearOrder V]

abbrev TotalFaceChains (V : Type*) [LinearOrder V] :=
  FreeAbelianGroup (FaceLabel V)

/-- Include a face generator as its underlying strictly increasing word. -/
def totalInclude : TotalFaceChains V →+ Chains V :=
  FreeAbelianGroup.lift fun i : FaceLabel V => word i.val

@[simp] theorem totalInclude_of (i : FaceLabel V) :
    totalInclude (FreeAbelianGroup.of i) = word i.val :=
  FreeAbelianGroup.lift_apply_of _ _

/-- Read only the nonempty increasing words. -/
def totalRead : Chains V →+ TotalFaceChains V :=
  FreeAbelianGroup.lift fun xs =>
    if h : xs ≠ [] ∧ xs.Pairwise (· < ·) then FreeAbelianGroup.of ⟨xs, h⟩ else 0

@[simp] theorem totalRead_of (i : FaceLabel V) :
    totalRead (word i.val) = FreeAbelianGroup.of i := by
  simp [totalRead, i.property]

/-- The ordinary boundary deletes the empty-word augmentation term. -/
def totalBoundary : TotalFaceChains V →+ TotalFaceChains V :=
  (totalRead.comp boundary).comp totalInclude

private def dropEmpty : Chains V →+ Chains V :=
  FreeAbelianGroup.lift fun xs => if xs = [] then 0 else word xs

omit [LinearOrder V] in
private theorem boundary_dropEmpty (c : Chains V) : boundary (dropEmpty c) = boundary c := by
  have equal : (boundary : Chains V →+ Chains V).comp dropEmpty = boundary := by
    apply FreeAbelianGroup.lift_ext
    intro xs
    cases xs <;> simp [dropEmpty, boundaryOn]
  exact DFunLike.congr_fun equal c

private theorem total_read_agrees_on_faces (w : FaceLabel V) :
    totalInclude (totalRead (boundary (word w.val))) = dropEmpty (boundary (word w.val)) := by
  rw [boundary_word, boundaryOn_alternating, ← alternating_map totalRead,
    ← alternating_map totalInclude, ← alternating_map dropEmpty]
  apply congrArg alternating
  simp only [List.map_map]
  apply List.map_congr_left
  intro xs hface
  obtain ⟨sub, _⟩ := faceWords_sublist_length hface
  have sorted := w.property.2.sublist sub
  by_cases empty_word : xs = []
  · simp [Function.comp_def, totalRead, dropEmpty, empty_word]
  · have valid : xs ≠ [] ∧ xs.Pairwise (· < ·) := ⟨empty_word, sorted⟩
    simp [Function.comp_def, totalRead, dropEmpty, valid]

theorem total_include_boundary (c : TotalFaceChains V) :
    totalInclude (totalBoundary c) = dropEmpty (boundary (totalInclude c)) := by
  have eq : (totalInclude : TotalFaceChains V →+ Chains V).comp totalBoundary =
      (dropEmpty.comp boundary).comp totalInclude := by
    apply FreeAbelianGroup.lift_ext
    intro j
    simp only [AddMonoidHom.comp_apply, totalBoundary, totalInclude_of]
    exact total_read_agrees_on_faces j
  exact DFunLike.congr_fun eq c

/-- Cancelling the two possible orders of deleting vertices gives square zero on the
ordinary chains, after dropping the augmentation term.

Math Workspace anchor: h-9f38e920c4522c52 -/
theorem totalBoundary_squared (c : TotalFaceChains V) : totalBoundary (totalBoundary c) = 0 := by
  change totalRead (boundary (totalInclude (totalBoundary c))) = 0
  rw [total_include_boundary, boundary_dropEmpty, boundary_squared, map_zero]

/-- Coefficient of an individual basis label in the integral total chain. -/
def totalCoefficient (i : FaceLabel V) : TotalFaceChains V →+ ℤ :=
  FreeAbelianGroup.lift fun j => if j = i then 1 else 0

/-- Only an actual deletion face can have a nonzero boundary coefficient. -/
theorem totalBoundary_coefficient_of_no_face (i j : FaceLabel V)
    (h : i.val ∉ faceWords j.val) :
    totalCoefficient i (totalBoundary (FreeAbelianGroup.of j)) = 0 := by
  classical
  change totalCoefficient i (totalRead (boundary (totalInclude (FreeAbelianGroup.of j)))) = 0
  rw [totalInclude_of, boundary_word, boundaryOn_alternating, ← alternating_map totalRead,
    ← alternating_map (totalCoefficient i)]
  change alternating (((faceWords j.val).map word).map totalRead |>.map (totalCoefficient i)) ∈
    (⊥ : AddSubgroup ℤ)
  apply alternating_mem
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hb
  by_cases valid : xs ≠ [] ∧ xs.Pairwise (· < ·)
  · have unequal : (⟨xs, valid⟩ : FaceLabel V) ≠ i := by
      intro eq
      exact h ((congrArg Subtype.val eq) ▸ hxs)
    simp [totalRead, valid, totalCoefficient, unequal]
  · simp [totalRead, valid]

/-- The standard integral basis on the total set of nonempty face labels. -/
noncomputable def totalIntegerBasis :
    Module.Basis (FaceLabel V) ℤ (TotalFaceChains V) :=
  Finsupp.basisSingleOne.map (FreeAbelianGroup.equivFinsupp (FaceLabel V)).symm.toIntLinearEquiv

@[simp] theorem totalIntegerBasis_apply (i : FaceLabel V) :
    totalIntegerBasis i = FreeAbelianGroup.of i := by
  simp [totalIntegerBasis]

private theorem totalCoefficient_eq_repr (i : FaceLabel V) (c : TotalFaceChains V) :
    totalCoefficient i c = totalIntegerBasis.repr c i := by
  let coordinate : TotalFaceChains V →+ ℤ :=
    (Finsupp.applyAddHom i).comp totalIntegerBasis.repr.toAddMonoidHom
  have eq : totalCoefficient i = coordinate := by
    apply FreeAbelianGroup.lift_ext
    intro j
    change FreeAbelianGroup.lift (fun k : FaceLabel V => if k = i then 1 else 0)
        (FreeAbelianGroup.of j) = totalIntegerBasis.repr (FreeAbelianGroup.of j) i
    rw [FreeAbelianGroup.lift_apply_of, ← totalIntegerBasis_apply, Module.Basis.repr_self]
    simp [Finsupp.single_apply, eq_comm]
  exact DFunLike.congr_fun eq c

/-- The ordinary boundary matrix over the integers, in the standard basis of faces. -/
noncomputable def totalIntegralMatrix [Fintype V] : Matrix (FaceLabel V) (FaceLabel V) ℤ :=
  LinearMap.toMatrixAlgEquiv totalIntegerBasis totalBoundary.toIntLinearMap

theorem totalIntegralMatrix_entry [Fintype V] (i j : FaceLabel V) :
    totalIntegralMatrix i j = totalCoefficient i (totalBoundary (FreeAbelianGroup.of j)) := by
  rw [totalIntegralMatrix, LinearMap.toMatrixAlgEquiv_apply', totalIntegerBasis_apply,
    totalCoefficient_eq_repr]
  rfl

theorem totalIntegralMatrix_squared [Fintype V] :
    (totalIntegralMatrix : Matrix (FaceLabel V) (FaceLabel V) ℤ) * totalIntegralMatrix = 0 := by
  rw [totalIntegralMatrix, ← LinearMap.toMatrixAlgEquiv_comp]
  have square :
      (totalBoundary.toIntLinearMap : TotalFaceChains V →ₗ[ℤ] TotalFaceChains V).comp
        totalBoundary.toIntLinearMap = 0 := LinearMap.ext totalBoundary_squared
  rw [square, map_zero]

/-- Scalar extension of the integral boundary matrix. -/
noncomputable def totalFieldMatrix [Fintype V] (F : Type u) [Field F] :
    Matrix (FaceLabel V) (FaceLabel V) F :=
  (Int.castRingHom F).mapMatrix totalIntegralMatrix

theorem totalFieldMatrix_squared [Fintype V] (F : Type u) [Field F] :
    (totalFieldMatrix F : Matrix (FaceLabel V) (FaceLabel V) F) * totalFieldMatrix F = 0 := by
  rw [totalFieldMatrix, ← map_mul, totalIntegralMatrix_squared, map_zero]

theorem totalFieldMatrix_nonzero_face [Fintype V] (F : Type u) [Field F] (i j : FaceLabel V)
    (h : totalFieldMatrix F i j ≠ 0) : i.val ∈ faceWords j.val := by
  by_contra beyond
  exact h (by simp [totalFieldMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, totalIntegralMatrix_entry,
    totalBoundary_coefficient_of_no_face i j beyond])

/-- The total boundary considered as an integral module morphism.

Math Workspace anchor: h-9f38e920c4522c52 -/
def totalBoundaryHom :
    ModuleCat.of ℤ (TotalFaceChains V) ⟶ ModuleCat.of ℤ (TotalFaceChains V) :=
  ModuleCat.ofHom totalBoundary.toIntLinearMap

set_option backward.isDefEq.respectTransparency false in
/-- The same face basis under the actual coefficient extension. -/
noncomputable def totalFieldBasis (F : Type u) [Field F] :
    Module.Basis (FaceLabel V) F ((coefficients F).obj (ModuleCat.of ℤ (TotalFaceChains V))) := by
  letI : Algebra ℤ F := (Int.castRingHom F).toAlgebra
  exact totalIntegerBasis.baseChange F

set_option backward.isDefEq.respectTransparency false in
/-- The matrix entries are those of the actual coefficient-extended boundary in the face basis.

Math Workspace anchor: h-9f38e920c4522c52 -/
theorem totalFieldMatrix_eq_toMatrix [Fintype V] (F : Type u) [Field F] :
    (totalFieldMatrix F : Matrix (FaceLabel V) (FaceLabel V) F) =
      LinearMap.toMatrix (totalFieldBasis F) (totalFieldBasis F)
        (((coefficients F).map totalBoundaryHom).hom) := by
  letI : Algebra ℤ F := (Int.castRingHom F).toAlgebra
  ext i j
  rw [LinearMap.toMatrix_apply, totalFieldMatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
    totalIntegralMatrix, LinearMap.toMatrixAlgEquiv_apply']
  change ((Int.castRingHom F) (totalIntegerBasis.repr (totalBoundary (totalIntegerBasis j)) i)) =
    (totalIntegerBasis.baseChange F).repr
      (((ModuleCat.extendScalars (Int.castRingHom F)).map totalBoundaryHom)
        (totalIntegerBasis.baseChange F j)) i
  rw [Module.Basis.baseChange_apply, ModuleCat.ExtendScalars.map_tmul, Module.Basis.baseChange_repr_tmul]
  simp [totalBoundaryHom, Algebra.smul_def]

end MathLibrary.Topology.RipsStages
