import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Skyscraper

/-! # Injective presentations of abelian sheaves by products of skyscraper sheaves -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

universe u

noncomputable section

variable {X : TopCat.{u}}

local instance pointOpenMembership (x : X) (U : Opens X) : Decidable (x ∈ U) :=
  Classical.propDecidable _

private abbrev Stalk (x : X) :=
  TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ Presheaf.stalkFunctor AddCommGrpCat.{u} x

/-- A skyscraper sheaf with injective value is injective.

Math Workspace anchor: h-57d8e440659770ff -/
theorem injective_skyscraperSheaf (x : X) (A : AddCommGrpCat.{u}) (hA : Injective A) :
    Injective (skyscraperSheaf x A) :=
  (stalkSkyscraperSheafAdjunction x).map_injective A hA

private abbrev skyscrapers (I : X → AddCommGrpCat.{u}) (x : X) := skyscraperSheaf x (I x)

variable (F : X.Sheaf AddCommGrpCat.{u}) (I : X → AddCommGrpCat.{u})
variable (ι : ∀ x : X, (Stalk x).obj F ⟶ I x)

/-- The map to the product of skyscrapers obtained by transposing the stalk maps.

Math Workspace anchor: h-57d8e440659770ff -/
def skyscraperProductMap : F ⟶ ∏ᶜ skyscrapers I :=
  Pi.lift fun x => (stalkSkyscraperSheafAdjunction x).homEquiv F (I x) (ι x)

/-- The component at `x`, after applying the stalk at `x` and the skyscraper counit, is the
specified map on that stalk.

Math Workspace anchor: h-57d8e440659770ff -/
theorem skyscraperProductMap_stalk_projection (x : X) :
    (Stalk x).map (skyscraperProductMap F I ι) ≫
      (Stalk x).map (Pi.π (skyscrapers I) x) ≫
        (stalkSkyscraperSheafAdjunction x).counit.app (I x) = ι x := by
  let a := stalkSkyscraperSheafAdjunction (C := AddCommGrpCat.{u}) x
  rw [← Category.assoc, ← Functor.map_comp, skyscraperProductMap, Pi.lift_π]
  change (Stalk x).map (a.homEquiv F (I x) (ι x)) ≫ a.counit.app (I x) = ι x
  change (a.homEquiv F (I x)).symm (a.homEquiv F (I x) (ι x)) = ι x
  exact (a.homEquiv F (I x)).symm_apply_apply (ι x)

/-- On any neighborhood of `x`, the `x`-coordinate of the diagonal map sends a section
to the image of its germ under the specified stalk map.

Math Workspace anchor: h-57d8e440659770ff -/
theorem skyscraperProductMap_section_projection (x : X) (U : Opens X) (hx : x ∈ U) :
    (skyscraperProductMap F I ι ≫ Pi.π (skyscrapers I) x).hom.app (op U) ≫
      eqToHom (show (skyscrapers I x).presheaf.obj (op U) = I x from if_pos hx) =
      F.presheaf.germ U x hx ≫ ι x := by
  let f := skyscraperProductMap F I ι ≫ Pi.π (skyscrapers I) x
  have h : (Stalk x).map f ≫ (stalkSkyscraperSheafAdjunction x).counit.app (I x) = ι x :=
    by rw [Functor.map_comp, Category.assoc, skyscraperProductMap_stalk_projection]
  have h' := congrArg (fun g => F.presheaf.germ U x hx ≫ g) h
  change F.presheaf.germ U x hx ≫ (Presheaf.stalkFunctor AddCommGrpCat.{u} x).map f.hom ≫
    (skyscraperPresheafStalkOfSpecializes x (I x) specializes_rfl).hom = _ at h'
  rw [Presheaf.stalkFunctor_map_germ_assoc] at h'
  change f.hom.app (op U) ≫ (skyscraperPresheaf x (I x)).germ U x hx ≫
    (skyscraperPresheafStalkOfSpecializes x (I x) specializes_rfl).hom = _ at h'
  have he := germ_skyscraperPresheafStalkOfSpecializes_hom x (I x) specializes_rfl U hx
  exact (congrArg (fun g => f.hom.app (op U) ≫ g) he).symm.trans h'

/-- Embedding every stalk into an injective group gives an injective presentation of
the whole sheaf by the product of its associated skyscraper sheaves.

Math Workspace anchor: h-57d8e440659770ff -/
def injectivePresentationOfSkyscraperProduct (hI : ∀ x, Injective (I x))
    (hι : ∀ x, Mono (ι x)) : InjectivePresentation F where
  J := ∏ᶜ skyscrapers I
  injective := by
    letI (x : X) : Injective (skyscrapers I x) := injective_skyscraperSheaf x (I x) (hI x)
    infer_instance
  f := skyscraperProductMap F I ι
  mono := by
    apply (Presheaf.mono_iff_stalk_mono _).2
    intro x
    exact @mono_of_mono_fac _ _ _ _ _ _ _ _ (hι x)
      (skyscraperProductMap_stalk_projection F I ι x)

/-- The category of abelian sheaves on any topological space has enough injectives,
using stalkwise presentations into products of skyscrapers.

Math Workspace anchor: h-57d8e440659770ff -/
theorem abelianSheavesEnoughInjectives (X : TopCat.{u}) :
    EnoughInjectives (X.Sheaf AddCommGrpCat.{u}) where
  presentation F := by
    classical
    let P (x : X) := (EnoughInjectives.presentation ((Stalk x).obj F)).some
    exact ⟨injectivePresentationOfSkyscraperProduct F (fun x => (P x).J) (fun x => (P x).f)
      (fun x => (P x).injective) (fun x => (P x).mono)⟩

end

end MathLibrary.SheafTheory
