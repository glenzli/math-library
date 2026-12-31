import MathLibrary.SheafTheory.FlasqueStability
import Mathlib.Algebra.Category.Grp.Zero

/-! # The Godement embedding and flasqueness of injective abelian sheaves -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

universe u

noncomputable section

variable {X : TopCat.{u}}

local instance godementPointOpenMembership (x : X) (U : Opens X) : Decidable (x ∈ U) :=
  Classical.propDecidable _

/-- Every abelian skyscraper sheaf is flasque. Its restrictions are either isomorphisms
on the specified value or maps to the zero group.

Math Workspace anchor: h-41fbd7ed6f4367cd -/
theorem isFlasque_skyscraper (x : X) (A : AddCommGrpCat.{u}) :
    (skyscraperSheaf x A).IsFlasque := by
  constructor
  intro U V f
  change Epi ((skyscraperPresheaf x A).map f)
  by_cases hx : x ∈ V.unop
  · rw [skyscraperPresheaf_map, dif_pos hx]
    let p : (skyscraperPresheaf x A).obj U = (skyscraperPresheaf x A).obj V :=
      (if_pos (f.unop.le hx)).trans (if_pos hx).symm
    change Epi (eqToHom p)
    exact @IsIso.epi_of_iso _ _ _ _ (eqToHom p) (eqToIso p).isIso_hom
  · have hZ : IsZero ((skyscraperPresheaf x A).obj V) :=
      (IsTerminal.ofIso terminalIsTerminal (eqToIso (if_neg hx)).symm).isZero
    exact epi_of_target_iso_zero _ hZ.isoZero

variable (F : X.Sheaf AddCommGrpCat.{u})

private abbrev godementFactor (x : X) := skyscraperSheaf x (F.presheaf.stalk x)

/-- The Godement sheaf consists of arbitrary families of stalk values.

Math Workspace anchor: h-41fbd7ed6f4367cd -/
def godementSheaf : X.Sheaf AddCommGrpCat.{u} := ∏ᶜ godementFactor F

/-- The canonical map to the Godement sheaf transposes the identity of each stalk.

Math Workspace anchor: h-41fbd7ed6f4367cd -/
def godementIncl : F ⟶ godementSheaf F :=
  skyscraperProductMap F (fun x => F.presheaf.stalk x) (fun _ => 𝟙 _)

/-- The canonical map from a sheaf to its Godement sheaf is a monomorphism.

Math Workspace anchor: h-41fbd7ed6f4367cd -/
theorem godementIncl_mono : Mono (godementIncl F) := by
  apply (Presheaf.mono_iff_stalk_mono _).mpr
  intro x
  exact @mono_of_mono_fac _ _ _ _ _ _ _ _ (inferInstance : Mono (𝟙 (F.presheaf.stalk x)))
    (skyscraperProductMap_stalk_projection F (fun y => F.presheaf.stalk y) (fun _ => 𝟙 _) x)

/-- The Godement sheaf of any abelian sheaf is flasque.

Math Workspace anchor: h-41fbd7ed6f4367cd -/
theorem godementSheaf_isFlasque : (godementSheaf F).IsFlasque :=
  isFlasque_product (godementFactor F) (fun x => isFlasque_skyscraper x (F.presheaf.stalk x))

private def godementCoordinate (U : Opens X) (x : U) :
    (godementSheaf F).presheaf.obj (op U) ⟶ F.presheaf.stalk x.1 :=
  (Pi.π (godementFactor F) x.1).hom.app (op U) ≫ eqToHom (if_pos x.2)

/-- Over an open set, the Godement sheaf is the product of the original stalks at its points.

Math Workspace anchor: h-41fbd7ed6f4367cd -/
def godementSectionsEquiv (U : Opens X) :
    (godementSheaf F).presheaf.obj (op U) ≃+ (∀ x : U, F.presheaf.stalk x.1) := by
  let e := productSheafSectionsIso (godementFactor F) (op U)
  let φ : (godementSheaf F).presheaf.obj (op U) →+ (∀ x : U, F.presheaf.stalk x.1) :=
    { toFun := fun s x => godementCoordinate F U x s
      map_zero' := funext (fun x => map_zero (godementCoordinate F U x).hom)
      map_add' := fun s t => funext (fun x => map_add (godementCoordinate F U x).hom s t) }
  apply AddEquiv.ofBijective φ
  constructor
  · intro s t h
    have hst : e.hom s = e.hom t := by
      funext x
      rw [productSheafSectionsIso_apply, productSheafSectionsIso_apply]
      by_cases hx : x ∈ U
      · let p : (godementFactor F x).presheaf.obj (op U) = F.presheaf.stalk x := if_pos hx
        have hp : Function.Injective (eqToHom p) :=
          (ConcreteCategory.isIso_iff_bijective (eqToHom p)).mp inferInstance |>.1
        exact hp (congrFun h ⟨x, hx⟩)
      · have hZ : IsZero ((godementFactor F x).presheaf.obj (op U)) :=
          (IsTerminal.ofIso terminalIsTerminal (eqToIso (if_neg hx)).symm).isZero
        exact @Subsingleton.elim ((godementFactor F x).presheaf.obj (op U))
          (AddCommGrpCat.subsingleton_of_isZero hZ) _ _
    exact (congrFun e.hom_inv_id s).symm.trans
      ((congrArg e.inv hst).trans (congrFun e.hom_inv_id t))
  · intro t
    let values (x : X) : (godementFactor F x).presheaf.obj (op U) :=
      if hx : x ∈ U then
        let p : (godementFactor F x).presheaf.obj (op U) = F.presheaf.stalk x := if_pos hx
        eqToHom p.symm (t ⟨x, hx⟩)
      else 0
    refine ⟨e.inv values, funext (fun x => ?_)⟩
    have hx : (Pi.π (godementFactor F) x.1).hom.app (op U) (e.inv values) = values x.1 :=
      (productSheafSectionsIso_apply (godementFactor F) (op U) (e.inv values) x.1).symm.trans
        (congrFun (congrFun e.inv_hom_id values) x.1)
    let p : (godementFactor F x.1).presheaf.obj (op U) = F.presheaf.stalk x.1 := if_pos x.2
    change eqToHom p ((Pi.π (godementFactor F) x.1).hom.app (op U) (e.inv values)) = t x
    have hv : values x.1 = eqToHom p.symm (t x) := dif_pos x.2
    rw [hx, hv]
    change (eqToHom p.symm ≫ eqToHom p) (t x) = t x
    have hp : eqToHom p.symm ≫ eqToHom p = 𝟙 _ := (eqToHom_trans p.symm p).trans (by rfl)
    rw [hp]
    rfl

/-- Under the description by stalk values, the Godement embedding sends a section to its germs.

Math Workspace anchor: h-41fbd7ed6f4367cd -/
theorem godementIncl_section_eq_germs (U : Opens X) (s : F.presheaf.obj (op U)) (x : U) :
    godementSectionsEquiv F U ((godementIncl F).hom.app (op U) s) x = F.presheaf.germ U x.1 x.2 s := by
  have h := skyscraperProductMap_section_projection F (fun y => F.presheaf.stalk y)
    (fun _ => 𝟙 _) x.1 U x.2
  exact CategoryTheory.congr_fun (h.trans (Category.comp_id _)) s

/-- The restriction of a Godement section retains the coordinates belonging to the smaller open.

Math Workspace anchor: h-41fbd7ed6f4367cd -/
theorem godementSectionsEquiv_restrict {U V : Opens X} (i : U ⟶ V)
    (s : (godementSheaf F).presheaf.obj (op V)) (x : U) :
    godementSectionsEquiv F U ((godementSheaf F).presheaf.map i.op s) x =
      godementSectionsEquiv F V s ⟨x.1, i.le x.2⟩ := by
  let π := Pi.π (godementFactor F) x.1
  have h : (godementFactor F x.1).presheaf.map i.op ≫ eqToHom (if_pos x.2) =
      eqToHom (if_pos (i.le x.2)) := by
    change (skyscraperPresheaf x.1 (F.presheaf.stalk x.1)).map i.op ≫ eqToHom (if_pos x.2) = _
    rw [skyscraperPresheaf_map, dif_pos x.2]
    exact eqToHom_trans _ _
  change ((godementSheaf F).presheaf.map i.op ≫ π.hom.app (op U) ≫ eqToHom (if_pos x.2)) s =
    (π.hom.app (op V) ≫ eqToHom (if_pos (i.le x.2))) s
  have hn : (godementSheaf F).presheaf.map i.op ≫ π.hom.app (op U) =
      π.hom.app (op V) ≫ (godementFactor F x.1).presheaf.map i.op := π.hom.naturality i.op
  rw [← Category.assoc, hn]
  exact CategoryTheory.congr_fun ((Category.assoc _ _ _).trans
    (congrArg (fun g => π.hom.app (op V) ≫ g) h)) s

/-- Every injective abelian sheaf is flasque, as a retract of its Godement sheaf.

Math Workspace anchor: h-41fbd7ed6f4367cd -/
theorem injective_isFlasque (hF : Injective F) : F.IsFlasque := by
  letI : Injective F := hF
  letI : Mono (godementIncl F) := godementIncl_mono F
  let r := Injective.factorThru (𝟙 F) (godementIncl F)
  exact isFlasque_retract (godementIncl F) r (Injective.comp_factorThru _ _) (godementSheaf_isFlasque F)

end

end MathLibrary.SheafTheory
