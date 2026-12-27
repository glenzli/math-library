import MathLibrary.Topology.RipsStages.OrderedFaceBasis
import MathLibrary.Topology.SimplicialNormalization.VertexMaps

/-!
# Inclusions in the ordered face bases

A complex inclusion induces the inclusion of the corresponding chain subgroups. On the
integral and coefficient-extended bases, it sends a word to the same word.
-/

set_option autoImplicit false
set_option warningAsError true

open CategoryTheory
open scoped ChangeOfRings

namespace MathLibrary.Topology.RipsStages

open SimplicialPrism SimplicialNormalization

universe u

variable {V : Type u} [LinearOrder V]
variable {K L : PreAbstractSimplicialComplex V}

/-- On the basis indices an inclusion keeps the word and widens the face condition. -/
def orderedFaceWordInclusion (h : K ≤ L) {m : ℕ} (xs : OrderedFaceWord K m) :
    OrderedFaceWord L m :=
  ⟨xs.val, xs.property.1, xs.property.2.1,
    xs.property.2.2.elim Or.inl (fun face => Or.inr (h face))⟩

@[simp] theorem orderedFaceWordInclusion_val (h : K ≤ L) {m : ℕ} (xs : OrderedFaceWord K m) :
    (orderedFaceWordInclusion h xs).val = xs.val :=
  rfl

theorem orderedFaceWordInclusion_injective (h : K ≤ L) (m : ℕ) :
    Function.Injective (orderedFaceWordInclusion h : OrderedFaceWord K m → OrderedFaceWord L m) := by
  intro x y e
  apply Subtype.ext
  exact congrArg (fun word : OrderedFaceWord L m => word.val) e

/-- The ordered subgroups of the ambient word group are monotone in the faces. -/
theorem ordered_face_chains_mono (h : K ≤ L) (m : ℕ) :
    orderedFaceChains K m ≤ orderedFaceChains L m := by
  apply (AddSubgroup.closure_le _).2
  rintro _ ⟨xs, size, sorted, support, rfl⟩
  exact AddSubgroup.subset_closure
    ⟨xs, size, sorted, support.elim Or.inl (fun face => Or.inr (h face)), rfl⟩

private noncomputable def orderedInclusionComponent (h : K ≤ L) (k : ℕ) :
    (orderedComplex K).X k ⟶ (orderedComplex L).X k :=
  ModuleCat.ofHom
    (AddSubgroup.inclusion (ordered_face_chains_mono h (k + 1))).toIntLinearMap

/-- Complex inclusion commutes with the common alternating word boundary. -/
noncomputable def orderedFaceInclusion (h : K ≤ L) : orderedComplex K ⟶ orderedComplex L :=
  ChainComplex.ofHom _ _ _ _ _ _ (orderedInclusionComponent h) (fun _ => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    rfl)

@[simp] theorem orderedFaceInclusion_f_val (h : K ≤ L) (k : ℕ)
    (c : orderedFaceChains K (k + 1)) :
    (((orderedFaceInclusion h).f k) c).val = c.val :=
  rfl

/-- Every integral basis vector maps to the basis vector of the same word.

Math Workspace anchor: h-e8fc136cbd251aa4 -/
theorem orderedFaceInclusion_integer_basis (h : K ≤ L) (k : ℕ) (xs : OrderedFaceWord K (k + 1)) :
    ((orderedFaceInclusion h).f k) (ordinaryOrderedFaceBasis K k xs) =
      ordinaryOrderedFaceBasis L k (orderedFaceWordInclusion h xs) := by
  apply Subtype.ext
  calc
    _ = (orderedFaceBasis K (k + 1) xs).val := orderedFaceInclusion_f_val h k _
    _ = word xs.val := orderedFaceBasis_apply K (k + 1) xs
    _ = _ := (orderedFaceBasis_apply L (k + 1) (orderedFaceWordInclusion h xs)).symm

set_option backward.isDefEq.respectTransparency false in
/-- A basis vector after changing coefficients is one tensored with the integral basis vector. -/
theorem ordinaryOrderedFaceFieldBasis_apply (K : PreAbstractSimplicialComplex V) (k : ℕ)
    (F : Type u) [Field F] (xs : OrderedFaceWord K (k + 1)) :
    ordinaryOrderedFaceFieldBasis K k F xs =
      (1 : F) ⊗ₜ[ℤ, Int.castRingHom F] ordinaryOrderedFaceBasis K k xs := by
  letI : Algebra ℤ F := (Int.castRingHom F).toAlgebra
  exact Module.Basis.baseChange_apply F (ordinaryOrderedFaceBasis K k) xs

set_option backward.isDefEq.respectTransparency false in
/-- The actual coefficient functor preserves the same-word basis formula over every field.

Math Workspace anchor: h-e8fc136cbd251aa4 -/
theorem orderedFaceInclusion_field_basis (h : K ≤ L) (k : ℕ) (F : Type u) [Field F]
    (xs : OrderedFaceWord K (k + 1)) :
    ((((coefficients F).mapHomologicalComplex (ComplexShape.down ℕ)).map
        (orderedFaceInclusion h)).f k) (ordinaryOrderedFaceFieldBasis K k F xs) =
      ordinaryOrderedFaceFieldBasis L k F (orderedFaceWordInclusion h xs) := by
  change (coefficients F).map ((orderedFaceInclusion h).f k)
      (ordinaryOrderedFaceFieldBasis K k F xs) =
    ordinaryOrderedFaceFieldBasis L k F (orderedFaceWordInclusion h xs)
  rw [ordinaryOrderedFaceFieldBasis_apply, ordinaryOrderedFaceFieldBasis_apply]
  unfold coefficients
  rw [ModuleCat.ExtendScalars.map_tmul, orderedFaceInclusion_integer_basis]

/-- A complex inclusion is simplicial with the identity vertex map. -/
theorem orderedFaceInclusion_simplicial (h : K ≤ L) :
    ∀ σ ∈ K.faces, σ.image id ∈ L.faces := by
  intro σ face
  simpa using (h face : σ ∈ L.faces)

/-- The ordered inclusion and the identity-vertex oriented inclusion commute with normalization.

Math Workspace anchor: h-e8fc136cbd251aa4 -/
theorem orderedFaceInclusion_normalization_square (h : K ≤ L) :
    orderedFaceInclusion h ≫ normalize_chain_map L =
      normalize_chain_map K ≫ oriented_chain_map id (orderedFaceInclusion_simplicial h) := by
  rw [normalize_chain_map_comp]
  ext k : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  rfl

end MathLibrary.Topology.RipsStages
