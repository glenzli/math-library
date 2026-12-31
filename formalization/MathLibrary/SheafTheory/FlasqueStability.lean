import MathLibrary.SheafTheory.DerivedGlobalSections
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.Topology.Sheaves.Flasque

/-! # Products, open restrictions, and retracts of flasque abelian sheaves -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

universe u

noncomputable section

variable {X : TopCat.{u}}

/-- For abelian sheaves the flasque condition is exactly surjectivity of all restrictions.

Math Workspace anchor: h-6c9286f70cc2fa0e -/
theorem isFlasque_iff_surjective_restrictions (F : X.Sheaf AddCommGrpCat.{u}) :
    F.IsFlasque ↔ ∀ ⦃U V : (Opens X)ᵒᵖ⦄ (i : U ⟶ V), Function.Surjective (F.presheaf.map i) := by
  constructor
  · intro hF U V i
    exact (AddCommGrpCat.epi_iff_surjective _).mp (hF.epi i)
  · exact fun hF => ⟨fun i => (AddCommGrpCat.epi_iff_surjective _).mpr (hF i)⟩

private abbrev sectionsAt (U : (Opens X)ᵒᵖ) : X.Sheaf AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj U

private abbrev sectionsAtType (U : (Opens X)ᵒᵖ) :=
  sectionsAt U ⋙ CategoryTheory.forget AddCommGrpCat.{u}

variable {ι : Type u} (P : ι → X.Sheaf AddCommGrpCat.{u})

private theorem sectionsAt_preservesProduct (U : (Opens X)ᵒᵖ) :
    PreservesLimit (Discrete.functor P) (sectionsAt U) :=
  @comp_preservesLimit _ _ _ _ _ _ (Discrete.functor P) _ _ (TopCat.Sheaf.forget AddCommGrpCat.{u} X)
    ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj U) (by infer_instance)
    (evaluation_preservesLimitsOfShape (J := Discrete ι) U).preservesLimit

private instance (U : (Opens X)ᵒᵖ) : PreservesLimit (Discrete.functor P) (sectionsAtType U) :=
  @comp_preservesLimit _ _ _ _ _ _ (Discrete.functor P) _ _ (sectionsAt U)
    (CategoryTheory.forget AddCommGrpCat.{u}) (sectionsAt_preservesProduct P U) (by infer_instance)

/-- A section of a product of abelian sheaves on any open is a family of sections of its factors.

Math Workspace anchor: h-48605fa1f0c30ae0 -/
def productSheafSectionsIso (U : (Opens X)ᵒᵖ) :
    (sectionsAtType U).obj (∏ᶜ P) ≅ (∀ j : ι, (sectionsAtType U).obj (P j)) :=
  PreservesProduct.iso (sectionsAtType U) P ≪≫ Types.productIso (fun j => (sectionsAtType U).obj (P j))

/-- The section comparison projects to the given sheaf-product coordinate.

Math Workspace anchor: h-48605fa1f0c30ae0 -/
theorem productSheafSectionsIso_apply (U : (Opens X)ᵒᵖ)
    (s : (∏ᶜ P).presheaf.obj U) (j : ι) :
    (productSheafSectionsIso P U).hom s j = (Pi.π P j).hom.app U s := by
  let Γ := sectionsAtType U
  let Q (j : ι) := Γ.obj (P j)
  let e := PreservesProduct.iso Γ P
  have h : (productSheafSectionsIso P U).hom s j = (Pi.π Q j) (e.hom s) :=
    congrFun (Types.productIso_hom_comp_eval Q j) (e.hom s)
  have h' := congrFun (piComparison_comp_π Γ P j) s
  exact h.trans h'

/-- A product of any small family of flasque abelian sheaves is flasque.

Math Workspace anchor: h-48605fa1f0c30ae0 -/
theorem isFlasque_product (hP : ∀ j, (P j).IsFlasque) : (∏ᶜ P).IsFlasque := by
  apply (isFlasque_iff_surjective_restrictions _).mpr
  intro U V i s
  let G := ∏ᶜ P
  let p (j : ι) : G ⟶ P j := Pi.π P j
  choose t ht using fun j => (isFlasque_iff_surjective_restrictions (P j)).mp (hP j) i (p j |>.hom.app V s)
  let eU := productSheafSectionsIso P U
  let eV := productSheafSectionsIso P V
  refine ⟨eU.inv t, ?_⟩
  have hU (j : ι) : (p j).hom.app U (eU.inv t) = t j :=
    (productSheafSectionsIso_apply P U (eU.inv t) j).symm.trans
      (congrFun (congrFun eU.inv_hom_id t) j)
  have hV : eV.hom (G.presheaf.map i (eU.inv t)) = eV.hom s := by
    funext j
    rw [productSheafSectionsIso_apply, productSheafSectionsIso_apply]
    have h := CategoryTheory.congr_fun ((p j).hom.naturality i) (eU.inv t)
    change (p j).hom.app V (G.presheaf.map i (eU.inv t)) =
      (P j).presheaf.map i ((p j).hom.app U (eU.inv t)) at h
    exact h.trans ((congrArg ((P j).presheaf.map i) (hU j)).trans (ht j))
  exact (congrFun eV.hom_inv_id _).symm.trans
    ((congrArg eV.inv hV).trans (congrFun eV.hom_inv_id _))

/-- A retract, in particular a direct summand, of a flasque abelian sheaf is flasque.

Math Workspace anchor: h-48605fa1f0c30ae0 -/
theorem isFlasque_retract {A B : X.Sheaf AddCommGrpCat.{u}} (ι : A ⟶ B) (r : B ⟶ A)
    (h : ι ≫ r = 𝟙 A) (hB : B.IsFlasque) : A.IsFlasque := by
  apply (isFlasque_iff_surjective_restrictions A).mpr
  intro U V i s
  obtain ⟨t, ht⟩ := (isFlasque_iff_surjective_restrictions B).mp hB i (ι.hom.app V s)
  refine ⟨r.hom.app U t, ?_⟩
  have hn := CategoryTheory.congr_fun (r.hom.naturality i) t
  change r.hom.app V (B.presheaf.map i t) = A.presheaf.map i (r.hom.app U t) at hn
  have hs := CategoryTheory.congr_fun (congrArg (fun g : A ⟶ A => g.hom.app V) h) s
  exact hn.symm.trans ((congrArg (r.hom.app V) ht).trans hs)

/-- Restriction of a flasque abelian sheaf to an open subspace is flasque.

Math Workspace anchor: h-48605fa1f0c30ae0 -/
theorem isFlasque_openRestriction (U : Opens X) (F : X.Sheaf AddCommGrpCat.{u}) (hF : F.IsFlasque) :
    TopCat.Sheaf.IsFlasque ((TopCat.Sheaf.pullback AddCommGrpCat.{u} U.inclusion').obj F) := by
  let e := (U.isOpenEmbedding.sheafPullbackIso AddCommGrpCat.{u}).app F
  apply isFlasque_retract e.hom e.inv e.hom_inv_id
  constructor
  intro V W i
  exact hF.epi (U.isOpenEmbedding.functor.op.map i)

end

end MathLibrary.SheafTheory
