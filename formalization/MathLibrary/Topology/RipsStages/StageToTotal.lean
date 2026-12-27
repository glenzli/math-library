import MathLibrary.Topology.RipsStages.FaceBasisInclusions
import MathLibrary.Topology.RipsStages.TotalBoundary
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Embedding the ordinary face chains into the total face group

The inclusion is independent of the chosen filtration. The only omitted word is the empty
word, which would be the augmentation target of the degree-zero boundary.
-/

set_option autoImplicit false
set_option warningAsError true

open CategoryTheory
open scoped ChangeOfRings

namespace MathLibrary.Topology.RipsStages

open SimplicialPrism

universe u

variable {V : Type u} [LinearOrder V]
variable {K L : PreAbstractSimplicialComplex V}

/-- The total label of a degree-`k` face word keeps the underlying word. -/
def stageFaceLabel (K : PreAbstractSimplicialComplex V) (k : ℕ)
    (xs : OrderedFaceWord K (k + 1)) : FaceLabel V :=
  ⟨xs.val, ordinary_face_word_ne_nil K k xs, xs.property.2.1⟩

@[simp] theorem stageFaceLabel_val (K : PreAbstractSimplicialComplex V) (k : ℕ)
    (xs : OrderedFaceWord K (k + 1)) : (stageFaceLabel K k xs).val = xs.val :=
  rfl

@[simp] theorem stageFaceLabel_degree (K : PreAbstractSimplicialComplex V) (k : ℕ)
    (xs : OrderedFaceWord K (k + 1)) : (stageFaceLabel K k xs).degree = k := by
  change xs.val.length - 1 = k
  rw [xs.property.1, Nat.add_sub_cancel]

theorem stageFaceLabel_injective (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    Function.Injective (stageFaceLabel K k) := by
  intro a b same
  apply Subtype.ext
  exact congrArg (fun i : FaceLabel V => i.val) same

/-- The actual ordinary degree-`k` group first includes into all words, then reads face labels. -/
noncomputable def stageToTotal (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    (orderedComplex K).X k ⟶ ModuleCat.of ℤ (TotalFaceChains V) :=
  ModuleCat.ofHom
    ((totalRead : Chains V →+ TotalFaceChains V).comp
      (orderedFaceChains K (k + 1)).subtype).toIntLinearMap

@[simp] theorem stageToTotal_apply (K : PreAbstractSimplicialComplex V) (k : ℕ)
    (c : orderedFaceChains K (k + 1)) : stageToTotal K k c = totalRead c.val :=
  rfl

/-- Reading and including back fixes every ordered chain in an ordinary degree. -/
theorem totalInclude_stageToTotal (K : PreAbstractSimplicialComplex V) (k : ℕ)
    (c : orderedFaceChains K (k + 1)) : totalInclude (stageToTotal K k c) = c.val := by
  have fixed : orderedFaceChains K (k + 1) ≤
      ((totalInclude.comp totalRead) - AddMonoidHom.id (Chains V)).ker := by
    apply (AddSubgroup.closure_le _).2
    rintro _ ⟨xs, size, sorted, support, rfl⟩
    let label : FaceLabel V := stageFaceLabel K k ⟨xs, size, sorted, support⟩
    change totalInclude (totalRead (word label.val)) - word label.val = 0
    rw [totalRead_of, totalInclude_of, sub_self]
  exact sub_eq_zero.mp (fixed c.property)

/-- The linear map into the total group is injective. -/
theorem stageToTotal_injective (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    Function.Injective (stageToTotal K k).hom := by
  intro c e same
  apply Subtype.ext
  calc
    c.val = totalInclude (stageToTotal K k c) := (totalInclude_stageToTotal K k c).symm
    _ = totalInclude (stageToTotal K k e) := congrArg totalInclude same
    _ = e.val := totalInclude_stageToTotal K k e

/-- The degreewise integral basis maps to the same labels in the total integral basis. -/
theorem stageToTotal_integer_basis (K : PreAbstractSimplicialComplex V) (k : ℕ)
    (xs : OrderedFaceWord K (k + 1)) :
    stageToTotal K k (ordinaryOrderedFaceBasis K k xs) =
      totalIntegerBasis (stageFaceLabel K k xs) := by
  change totalRead (orderedFaceBasis K (k + 1) xs).val = totalIntegerBasis (stageFaceLabel K k xs)
  rw [orderedFaceBasis_apply, totalIntegerBasis_apply]
  exact totalRead_of (stageFaceLabel K k xs)

private theorem totalRead_kills_length_zero (K : PreAbstractSimplicialComplex V)
    {c : Chains V} (hc : c ∈ orderedFaceChains K 0) : totalRead c = 0 := by
  have annihilates : orderedFaceChains K 0 ≤ (totalRead : Chains V →+ TotalFaceChains V).ker := by
    apply (AddSubgroup.closure_le _).2
    rintro _ ⟨xs, size, _, _, rfl⟩
    have h_empty : xs = [] := List.length_eq_zero_iff.mp size
    change totalRead (word xs) = 0
    simp [totalRead, h_empty]
  exact annihilates hc

/-- The actual ordinary differential from `k + 1` to `k` agrees with the total boundary. -/
theorem stageToTotal_boundary (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    (orderedComplex K).d (k + 1) k ≫ stageToTotal K k =
      stageToTotal K (k + 1) ≫ totalBoundaryHom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  simp only [orderedComplex, ChainComplex.of_d]
  change totalRead (boundary c.val) =
    totalRead (boundary (totalInclude (stageToTotal K (k + 1) c)))
  rw [totalInclude_stageToTotal]

/-- Degree-zero ordinary chains have zero total boundary because the augmentation is omitted. -/
theorem stageToTotal_zero_boundary (K : PreAbstractSimplicialComplex V) :
    stageToTotal K 0 ≫ totalBoundaryHom = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change totalRead (boundary (totalInclude (stageToTotal K 0 c))) = 0
  rw [totalInclude_stageToTotal]
  exact totalRead_kills_length_zero K (boundary_mem_ordered_faces 0 c.property)

/-- Taking total coordinates gives the same map before or after including a complex. -/
theorem stageToTotal_inclusion (h : K ≤ L) (k : ℕ) :
    (orderedFaceInclusion h).f k ≫ stageToTotal L k = stageToTotal K k := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change totalRead (((orderedFaceInclusion h).f k) c).val = totalRead c.val
  rw [orderedFaceInclusion_f_val]

/-- The embedding on the actual ordinary chains after changing coefficients to a field. -/
noncomputable def stageToTotalField (F : Type u) [Field F]
    (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    (((coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)).obj (orderedComplex K)).X k ⟶
      (coefficients F).obj (ModuleCat.of ℤ (TotalFaceChains V)) :=
  (coefficients F).map (stageToTotal K k)

set_option backward.isDefEq.respectTransparency false in
private theorem totalFieldBasis_tmul (F : Type u) [Field F] (i : FaceLabel V) :
    totalFieldBasis F i = (1 : F) ⊗ₜ[ℤ, Int.castRingHom F] totalIntegerBasis i := by
  letI : Algebra ℤ F := (Int.castRingHom F).toAlgebra
  exact Module.Basis.baseChange_apply F totalIntegerBasis i

set_option backward.isDefEq.respectTransparency false in
/-- The actual field coefficient embedding again sends every basis vector to the same label. -/
theorem stageToTotal_field_basis (F : Type u) [Field F]
    (K : PreAbstractSimplicialComplex V) (k : ℕ) (xs : OrderedFaceWord K (k + 1)) :
    stageToTotalField F K k (ordinaryOrderedFaceFieldBasis K k F xs) =
      totalFieldBasis F (stageFaceLabel K k xs) := by
  change (coefficients F).map (stageToTotal K k) (ordinaryOrderedFaceFieldBasis K k F xs) =
    totalFieldBasis F (stageFaceLabel K k xs)
  rw [ordinaryOrderedFaceFieldBasis_apply, totalFieldBasis_tmul]
  unfold coefficients
  rw [ModuleCat.ExtendScalars.map_tmul, stageToTotal_integer_basis]

/-- The field map is injective because it maps a basis to a subfamily of a basis. -/
theorem stageToTotalField_injective (F : Type u) [Field F]
    (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    Function.Injective (stageToTotalField F K k).hom := by
  apply LinearMap.injective_of_linearIndependent (ordinaryOrderedFaceFieldBasis K k F).span_eq
  have independent := (totalFieldBasis (V := V) F).linearIndependent.comp
    (stageFaceLabel K k) (stageFaceLabel_injective K k)
  simpa only [Function.comp_def, stageToTotal_field_basis] using independent

/-- The ordinary differential square commutes after applying the actual coefficient functor. -/
theorem stageToTotalField_boundary (F : Type u) [Field F]
    (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    (((coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (orderedComplex K)).d (k + 1) k ≫ stageToTotalField F K k =
        stageToTotalField F K (k + 1) ≫ (coefficients F).map totalBoundaryHom := by
  change (coefficients F).map ((orderedComplex K).d (k + 1) k) ≫
      (coefficients F).map (stageToTotal K k) =
    (coefficients F).map (stageToTotal K (k + 1)) ≫ (coefficients F).map totalBoundaryHom
  rw [← Functor.map_comp, stageToTotal_boundary, Functor.map_comp]

/-- The total boundary of the degree-zero field chains is zero.

Math Workspace anchor: h-4c5866f7d8db62e5 -/
theorem stageToTotalField_zero_boundary (F : Type u) [Field F]
    (K : PreAbstractSimplicialComplex V) :
    stageToTotalField F K 0 ≫ (coefficients F).map totalBoundaryHom = 0 := by
  change (coefficients F).map (stageToTotal K 0) ≫ (coefficients F).map totalBoundaryHom = 0
  rw [← Functor.map_comp, stageToTotal_zero_boundary, Functor.map_zero]

/-- The field embeddings agree under the genuine inclusion of ordinary chains. -/
theorem stageToTotalField_inclusion (F : Type u) [Field F] (h : K ≤ L) (k : ℕ) :
    (((coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)).map
      (orderedFaceInclusion h)).f k ≫ stageToTotalField F L k = stageToTotalField F K k := by
  change (coefficients F).map ((orderedFaceInclusion h).f k) ≫
    (coefficients F).map (stageToTotal L k) = (coefficients F).map (stageToTotal K k)
  rw [← Functor.map_comp, stageToTotal_inclusion]

end MathLibrary.Topology.RipsStages
