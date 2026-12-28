import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

set_option autoImplicit false
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive
open CochainComplex.HomComplex
open CochainComplex.mappingCone

namespace MathLibrary.HomologicalAlgebra.HomotopicConeShear

variable {A : Type*} [Category A] [Preadditive A] [HasBinaryBiproducts A]
  {C D : CochainComplex A ℤ} {f g : C ⟶ D}

/-- The identity square commutes up to the given actual chain homotopy. -/
def squareHomotopy (h : Homotopy f g) : Homotopy (f ≫ 𝟙 D) (𝟙 C ≫ g) :=
  (Homotopy.ofEq (Category.comp_id f)).trans
    (h.trans (Homotopy.ofEq (Category.id_comp g).symm))

omit [HasBinaryBiproducts A] in
theorem squareHomotopy_hom (h : Homotopy f g) (i j : ℤ) :
    (squareHomotopy h).hom i j = h.hom i j := by
  simp [squareHomotopy]

/-- The map of genuine mapping cones provided by Mathlib for that homotopy square. -/
noncomputable def shear (h : Homotopy f g) :
    CochainComplex.mappingCone f ⟶ CochainComplex.mappingCone g :=
  mapOfHomotopy (squareHomotopy h)

/-- On the D summand the map is the identity inclusion. -/
@[reassoc]
theorem shear_inr (h : Homotopy f g) (p : ℤ) :
    (inr f).f p ≫ (shear h).f p = (inr g).f p := by
  simp [shear, mapOfHomotopy]

/-- On the shifted C summand it is the identity plus the h-cross term. -/
@[reassoc]
theorem shear_inl (h : Homotopy f g) (p : ℤ) :
    (inl f).v (p+1) p (by omega) ≫ (shear h).f p =
      (inl g).v (p+1) p (by omega) + h.hom (p+1) p ≫ (inr g).f p := by
  simp [shear, mapOfHomotopy, Cochain.ofHomotopy, squareHomotopy_hom]

/-- For every test object, the formula in the textbook literally holds on the
two summands: the D component is x+h(y), the shifted C component is y. -/
theorem shear_formula (h : Homotopy f g) (p : ℤ) {K : A}
    (x : K ⟶ D.X p) (y : K ⟶ C.X (p+1)) :
    (x ≫ (inr f).f p + y ≫ (inl f).v (p+1) p (by omega)) ≫ (shear h).f p =
      (x + y ≫ h.hom (p+1) p) ≫ (inr g).f p +
        y ≫ (inl g).v (p+1) p (by omega) := by
  simp only [add_comp, Category.assoc, shear_inr, shear_inl, comp_add]
  abel

/-- Negating h gives the inverse shear. -/
theorem inverse_formula (h : Homotopy f g) (p : ℤ) {K : A}
    (x : K ⟶ D.X p) (y : K ⟶ C.X (p+1)) :
    (x ≫ (inr g).f p + y ≫ (inl g).v (p+1) p (by omega)) ≫ (shear h.symm).f p =
      (x - y ≫ h.hom (p+1) p) ≫ (inr f).f p +
        y ≫ (inl f).v (p+1) p (by omega) := by
  simpa [Homotopy.symm_hom, sub_eq_add_neg] using shear_formula h.symm p x y

/-- The two shears are inverse as actual chain maps, not just in the homotopy category. -/
theorem shear_comp_symm (h : Homotopy f g) : shear h ≫ shear h.symm = 𝟙 _ := by
  ext p
  apply (ext_from_iff f (p+1) p rfl _ _).2
  constructor
  · simp only [HomologicalComplex.comp_f, shear_inl_assoc, add_comp, shear_inl,
      Category.assoc, shear_inr, Homotopy.symm_hom, neg_comp,
      HomologicalComplex.id_f, Category.comp_id]
    abel
  · simp only [HomologicalComplex.comp_f, shear_inr_assoc, shear_inr,
      HomologicalComplex.id_f, Category.comp_id]

theorem shear_symm_comp (h : Homotopy f g) : shear h.symm ≫ shear h = 𝟙 _ := by
  have hh : h.symm.symm = h := by
    ext i j
    simp
  simpa only [hh] using shear_comp_symm h.symm

/-- The literal shear is a strict isomorphism of actual complexes. -/
noncomputable def coneIso (h : Homotopy f g) :
    CochainComplex.mappingCone f ≅ CochainComplex.mappingCone g where
  hom := shear h
  inv := shear h.symm
  hom_inv_id := shear_comp_symm h
  inv_hom_id := shear_symm_comp h

end MathLibrary.HomologicalAlgebra.HomotopicConeShear
