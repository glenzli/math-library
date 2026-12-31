import MathLibrary.SheafTheory.SheafEtaleEquivalence
import Mathlib.Topology.Sheaves.LocallySurjective

/-! # The universal property of sheafification by continuous sections of the germ space -/

namespace MathLibrary.SheafTheory

open CategoryTheory Opposite TopCat TopologicalSpace

universe u

variable {X : TopCat.{u}}

/-- The geometric sheafification is the sheaf of sections of the germ-space projection.

Math Workspace anchor: h-b8ccf60261362fa9 -/
def etaleSheafification (F : X.Presheaf (Type u)) : X.Sheaf (Type u) :=
  sectionsSheaf (GermSpace.point : GermSpace F → X)

/-- The germ-section unit admits local representatives everywhere.

Math Workspace anchor: h-b8ccf60261362fa9 -/
theorem toSections_isLocallySurjective (F : X.Presheaf (Type u)) :
    TopCat.Presheaf.IsLocallySurjective (GermSpace.toSections F) :=
  (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks (GermSpace.toSections F)).mpr
    (fun x => (GermSpace.toSections_stalk_bijective F x).2)

/-- Extend a presheaf morphism into a sheaf across the geometric sheafification.

Math Workspace anchor: h-b8ccf60261362fa9 -/
noncomputable def etaleSheafificationLift {F : X.Presheaf (Type u)} {G : X.Sheaf (Type u)}
    (φ : F ⟶ G.presheaf) : etaleSheafification F ⟶ G := by
  letI : IsIso (sheafToEtaleSections G) := isIso_sheafToEtaleSections G
  exact ObjectProperty.homMk (sectionsMap (GermSpace.map φ) (GermSpace.continuous_map φ)
    (fun _ => rfl) ≫ (inv (sheafToEtaleSections G)).1)

/-- The extended morphism agrees with the original one after applying the unit.

Math Workspace anchor: h-b8ccf60261362fa9 -/
theorem etaleSheafificationLift_fac {F : X.Presheaf (Type u)} {G : X.Sheaf (Type u)}
    (φ : F ⟶ G.presheaf) :
    GermSpace.toSections F ≫ (etaleSheafificationLift φ).1 = φ := by
  letI : IsIso (sheafToEtaleSections G) := isIso_sheafToEtaleSections G
  have h : GermSpace.toSections G.presheaf ≫ (inv (sheafToEtaleSections G)).1 =
      𝟙 G.presheaf :=
    congrArg (fun f : G ⟶ G => f.1) (IsIso.hom_inv_id (sheafToEtaleSections G))
  change GermSpace.toSections F ≫ sectionsMap (GermSpace.map φ) (GermSpace.continuous_map φ)
    (fun _ => rfl) ≫ (inv (sheafToEtaleSections G)).1 = φ
  rw [← Category.assoc, GermSpace.toSections_naturality, Category.assoc, h, Category.comp_id]

/-- Two morphisms from the geometric sheafification into a sheaf agree as soon as
they agree on the original sections.

Math Workspace anchor: h-b8ccf60261362fa9 -/
theorem etaleSheafification_hom_ext {F : X.Presheaf (Type u)} {G : X.Sheaf (Type u)}
    {g h : etaleSheafification F ⟶ G}
    (condition : GermSpace.toSections F ≫ g.1 = GermSpace.toSections F ≫ h.1) : g = h := by
  let B := (etaleSheafification F).presheaf
  let η := GermSpace.toSections F
  have hloc := (TopCat.Presheaf.isLocallySurjective_iff η).mp (toSections_isLocallySurjective F)
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U s
  apply TopCat.Presheaf.section_ext G U.unop
  intro x hx
  obtain ⟨V, hVU, ⟨t, ht⟩, hxV⟩ := hloc U.unop s x hx
  let i : V ⟶ U.unop := homOfLE hVU
  have hrep : η.app (op V) t = B.map i.op s := ht
  apply G.presheaf.germ_ext V hxV i i
  calc
    G.presheaf.map i.op (g.1.app U s) = g.1.app (op V) (B.map i.op s) :=
      (FunctorToTypes.naturality B G.presheaf g.1 i.op s).symm
    _ = g.1.app (op V) (η.app (op V) t) := congrArg (g.1.app (op V)) hrep.symm
    _ = h.1.app (op V) (η.app (op V) t) :=
      congrArg (fun k : F ⟶ G.presheaf => k.app (op V) t) condition
    _ = h.1.app (op V) (B.map i.op s) := congrArg (h.1.app (op V)) hrep
    _ = G.presheaf.map i.op (h.1.app U s) :=
      FunctorToTypes.naturality B G.presheaf h.1 i.op s

/-- The universal property of the geometric sheafification, with its actual germ unit.

Math Workspace anchor: h-b8ccf60261362fa9 -/
theorem etaleSheafification_existsUnique {F : X.Presheaf (Type u)} {G : X.Sheaf (Type u)}
    (φ : F ⟶ G.presheaf) :
    ∃! g : etaleSheafification F ⟶ G, GermSpace.toSections F ≫ g.1 = φ :=
  ⟨etaleSheafificationLift φ, etaleSheafificationLift_fac φ,
    fun _ hg => etaleSheafification_hom_ext (hg.trans (etaleSheafificationLift_fac φ).symm)⟩

/-- If the original morphism to a sheaf is bijective on stalks, its extension from
the geometric sheafification is an isomorphism.

Math Workspace anchor: h-b8ccf60261362fa9 -/
theorem isIso_etaleSheafificationLift_of_stalk_bijective
    {F : X.Presheaf (Type u)} {G : X.Sheaf (Type u)} (φ : F ⟶ G.presheaf)
    (hφ : ∀ x : X, Function.Bijective ((TopCat.Presheaf.stalkFunctor (Type u) x).map φ)) :
    IsIso (etaleSheafificationLift φ) := by
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).mpr
  intro x
  apply (CategoryTheory.isIso_iff_bijective _).mpr
  let T := TopCat.Presheaf.stalkFunctor (Type u) x
  have hcomp : T.map (GermSpace.toSections F) ≫ T.map (etaleSheafificationLift φ).1 = T.map φ :=
    (T.map_comp _ _).symm.trans (congrArg T.map (etaleSheafificationLift_fac φ))
  apply (Function.Bijective.of_comp_iff _ (GermSpace.toSections_stalk_bijective F x)).mp
  change Function.Bijective (T.map (GermSpace.toSections F) ≫ T.map (etaleSheafificationLift φ).1)
  rw [hcomp]
  exact hφ x

end MathLibrary.SheafTheory
