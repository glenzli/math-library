import MathLibrary.SheafTheory.ClosedOpenExactSequence
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! # Sheaves supported on the closed complement -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace

universe u

noncomputable section

variable {X : TopCat.{u}} (U : Opens X)

private abbrev closedPush :=
  TopCat.Sheaf.pushforward AddCommGrpCat.{u} (closedComplementInclusion U)

private abbrev closedPull :=
  TopCat.Sheaf.pullback AddCommGrpCat.{u} (closedComplementInclusion U)

private abbrev closedAdj :=
  TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (closedComplementInclusion U)

private abbrev stalkAt {Y : TopCat.{u}} (x : Y) :=
  TopCat.Sheaf.forget AddCommGrpCat.{u} Y ⋙ Presheaf.stalkFunctor AddCommGrpCat.{u} x

/-- An abelian-group sheaf with zero stalks on the open subspace is recovered by restricting
to the closed complement and taking direct image.

Math Workspace anchor: h-fa57ae263a6264e3 -/
theorem closedComplementUnit_isIso_of_open_stalks_zero (G : X.Sheaf AddCommGrpCat.{u})
    (hG : ∀ x ∈ U, IsZero (G.presheaf.stalk x)) : IsIso ((closedAdj U).unit.app G) := by
  apply (Presheaf.isIso_iff_stalkFunctor_map_iso _).mpr
  intro x
  by_cases hx : x ∈ U
  · exact isIso_of_source_target_iso_zero _ (hG x hx).isoZero
      (closedComplementPushforward_isZero_stalk U ((closedPull U).obj G) hx).isoZero
  · exact closedComplementUnit_stalk_isIso U G ⟨x, hx⟩

/-- Restricting the direct image of a sheaf on the closed complement recovers that sheaf
by the adjunction counit.

Math Workspace anchor: h-fa57ae263a6264e3 -/
theorem closedComplementCounit_isIso (F : (closedComplement U).Sheaf AddCommGrpCat.{u}) :
    IsIso ((closedAdj U).counit.app F) := by
  apply (Presheaf.isIso_iff_stalkFunctor_map_iso _).mpr
  intro z
  let a := closedAdj U
  let T := stalkAt (closedComplementInclusion U z)
  let S := stalkAt z
  let P := closedPush U
  let c := a.counit.app F
  let α := T.map (a.unit.app (P.obj F))
  let β := T.map (P.map c)
  have h : α ≫ β = 𝟙 _ :=
    (T.map_comp _ _).symm.trans ((congrArg T.map (a.right_triangle_components F)).trans
      (T.map_id _))
  have hα : IsIso α := closedComplementUnit_stalk_isIso U (P.obj F) z
  have hαβ : IsIso (α ≫ β) := h.symm ▸ IsIso.id _
  have hβ : IsIso β := @IsIso.of_isIso_comp_left _ _ _ _ _ α β hα hαβ
  let e := closedComplementPushforwardStalkNatIso U z
  let γ := e.hom.app ((closedPull U).obj (P.obj F))
  let δ := S.map c
  have hnat : β ≫ e.hom.app F = γ ≫ δ := e.hom.naturality c
  have hγδ : IsIso (γ ≫ δ) := hnat ▸ IsIso.comp_isIso' hβ (e.app F).isIso_hom
  have hγ : IsIso γ := (e.app ((closedPull U).obj (P.obj F))).isIso_hom
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ γ δ hγ hγδ

/-- Direct image from the closed complement is fully faithful.

Math Workspace anchor: h-fa57ae263a6264e3 -/
def closedComplementPushforwardFullyFaithful : (closedPush U).FullyFaithful := by
  let a := closedAdj U
  haveI (F : (closedComplement U).Sheaf AddCommGrpCat.{u}) : IsIso (a.counit.app F) :=
    closedComplementCounit_isIso U F
  letI : IsIso a.counit := NatIso.isIso_of_isIso_app a.counit
  exact a.fullyFaithfulROfIsIsoCounit

/-- The essential image consists exactly of the sheaves whose stalks on the open subspace are zero.

Math Workspace anchor: h-fa57ae263a6264e3 -/
theorem closedComplementPushforward_essImage_iff (G : X.Sheaf AddCommGrpCat.{u}) :
    (closedPush U).essImage G ↔ ∀ x ∈ U, IsZero (G.presheaf.stalk x) := by
  constructor
  · rintro ⟨F, ⟨e⟩⟩ x hx
    exact (closedComplementPushforward_isZero_stalk U F hx).of_iso
      ((stalkAt x).mapIso e).symm
  · intro hG
    haveI : IsIso ((closedAdj U).unit.app G) := closedComplementUnit_isIso_of_open_stalks_zero U G hG
    exact ⟨(closedPull U).obj G, ⟨(asIso ((closedAdj U).unit.app G)).symm⟩⟩

end

end MathLibrary.SheafTheory
