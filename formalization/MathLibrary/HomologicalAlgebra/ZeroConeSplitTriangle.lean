import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.Pretriangulated HomologicalComplex CochainComplex.HomComplex
open CochainComplex.mappingCone

namespace MathLibrary.HomologicalAlgebra.ZeroConeSplitTriangle

variable {A : Type*} [Category A] [Abelian A] (X Y : CochainComplex A ℤ)

abbrev zeroMap : X ⟶ Y := 0
noncomputable abbrev cone := CochainComplex.mappingCone (zeroMap X Y)
noncomputable abbrev tri := triangle (zeroMap X Y)

noncomputable def inclY : Y ⟶ cone X Y := inr (zeroMap X Y)

/-- The second-factor projection, with the standard triangle sign undone. -/
noncomputable def projX : cone X Y ⟶ X⟦(1:ℤ)⟧ := -(tri X Y).mor₃

/-- The Y projection is an actual chain map when the cross differential is zero. -/
noncomputable def projY : cone X Y ⟶ Y :=
  desc (zeroMap X Y) 0 (𝟙 Y) (by simp)

/-- The X[1] inclusion, constructed from the actual unit cocycle. -/
noncomputable def inclX : X⟦(1:ℤ)⟧ ⟶ cone X Y :=
  lift (zeroMap X Y) (Cocycle.equivHomShift (𝟙 (X⟦(1:ℤ)⟧))) 0 (by simp)

theorem inclY_projY : inclY X Y ≫ projY X Y = 𝟙 _ := by simp [inclY,projY]

theorem inclY_projX : inclY X Y ≫ projX X Y = 0 := by simp [inclY,projX,comp_neg]

theorem projY_component (p : ℤ) :
    (projY X Y).f p = (snd (zeroMap X Y)).v p p (add_zero p) := by
  simp [projY, desc_f _ _ _ _ p (p+1) rfl]

theorem inclX_component (p : ℤ) :
    (inclX X Y).f p = (X.shiftFunctorObjXIso 1 p (p+1) rfl).hom ≫
      (inl (zeroMap X Y)).v (p+1) p (by omega) := by
  simp [inclX, lift_f _ _ _ _ p (p+1) rfl, Cocycle.equivHomShift_apply, Cochain.rightUnshift_v]

theorem inclX_projY : inclX X Y ≫ projY X Y = 0 := by
  ext p
  simp [HomologicalComplex.comp_f,inclX_component,projY_component]

theorem inclX_projX : inclX X Y ≫ projX X Y = 𝟙 _ := by
  ext p
  simp [HomologicalComplex.comp_f, inclX_component, projX, HomologicalComplex.neg_f_apply,
    HomologicalComplex.id_f, comp_neg]

theorem split_identity : projY X Y ≫ inclY X Y + projX X Y ≫ inclX X Y = 𝟙 _ := by
  ext p
  apply (ext_from_iff (zeroMap X Y) (p+1) p rfl _ _).2
  constructor
  · simp [HomologicalComplex.add_f_apply,HomologicalComplex.comp_f,projY_component,
      projX,inclX_component,inclY]
  · simp [HomologicalComplex.add_f_apply,HomologicalComplex.comp_f,projY_component,
      projX,inclX_component,inclY]

/-- The actual zero cone is isomorphic as a complex to Y ⊞ X[1]. -/
noncomputable def splitIso : cone X Y ≅ Y ⊞ X⟦(1:ℤ)⟧ where
  hom := biprod.lift (projY X Y) (projX X Y)
  inv := biprod.desc (inclY X Y) (inclX X Y)
  hom_inv_id := by rw [biprod.lift_desc,split_identity]
  inv_hom_id := by
    apply biprod.hom_ext
    · apply biprod.hom_ext'
      · simp [inclY_projY,Category.assoc]
      · simp [inclX_projY,Category.assoc]
    · apply biprod.hom_ext'
      · simp [inclY_projX,Category.assoc]
      · simp [inclX_projX,Category.assoc]

/-- The actual second arrow becomes the Y inclusion under the split isomorphism. -/
theorem second_arrow : (tri X Y).mor₂ ≫ (splitIso X Y).hom = biprod.inl := by
  change inclY X Y ≫ _ = _
  apply biprod.hom_ext
  · simp [splitIso, inclY_projY,Category.assoc]
  · simp [splitIso, inclY_projX,Category.assoc]

/-- The actual third arrow becomes precisely the negative X[1] projection. -/
theorem third_arrow : (splitIso X Y).hom ≫ (-biprod.snd) = (tri X Y).mor₃ := by
  simp [splitIso,projX,comp_neg]

noncomputable def splitTriangle : Triangle (CochainComplex A ℤ) :=
  Triangle.mk (0 : X ⟶ Y) biprod.inl (-biprod.snd)

/-- The strict triangle isomorphism, with the signs as in the source. -/
noncomputable def splitTriangleIso : tri X Y ≅ splitTriangle X Y :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (splitIso X Y)
    (by simp [tri,splitTriangle])
    (by simpa [splitTriangle] using second_arrow X Y)
    (by simpa [splitTriangle] using (third_arrow X Y).symm)

noncomputable def rotatedSplit : Triangle (CochainComplex A ℤ) :=
  (splitTriangle X Y).rotate

theorem rotated_first : (rotatedSplit X Y).mor₁ = biprod.inl := rfl
theorem rotated_second : (rotatedSplit X Y).mor₂ = -biprod.snd := rfl
theorem rotated_third : (rotatedSplit X Y).mor₃ = 0 := by simp [rotatedSplit,splitTriangle,Triangle.rotate]

noncomputable def rotatedIso : (tri X Y).rotate ≅ rotatedSplit X Y :=
  (rotate (CochainComplex A ℤ)).mapIso (splitTriangleIso X Y)

attribute [local instance] HasDerivedCategory.standard

/-- The actual corresponding split triangle is distinguished in the derived category. -/
theorem derived_split_distinguished :
    DerivedCategory.Q.mapTriangle.obj (splitTriangle X Y) ∈ distTriang _ := by
  exact isomorphic_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished (zeroMap X Y)) _
    (DerivedCategory.Q.mapTriangle.mapIso (splitTriangleIso X Y).symm)

/-- Its rotation remains a true distinguished triangle in the derived category. -/
theorem derived_rotated_distinguished :
    DerivedCategory.Q.mapTriangle.obj (rotatedSplit X Y) ∈ distTriang _ := by
  have h : (DerivedCategory.Q.mapTriangle.obj (splitTriangle X Y)).rotate ∈ distTriang _ :=
    (rotate_distinguished_triangle _).mp (derived_split_distinguished X Y)
  exact isomorphic_distinguished _ h _ ((DerivedCategory.Q.mapTriangleRotateIso.app
    (splitTriangle X Y)).symm)

end MathLibrary.HomologicalAlgebra.ZeroConeSplitTriangle
