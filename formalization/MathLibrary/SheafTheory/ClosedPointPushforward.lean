import MathLibrary.SheafTheory.StalksAndSeparation
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.Topology.Sheaves.Abelian

/-! # Direct image from the closed point of the Sierpiński space -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace Topology
open scoped ZeroObject

/-- The map of the one-point space onto the closed point of the Sierpiński space.

Math Workspace anchor: h-7abe1b8c535552b9 -/
def sierpinskiClosedPointEmbedding : TopCat.of PUnit ⟶ TopCat.of Prop :=
  TopCat.ofHom (ContinuousMap.const _ False)

/-- The image of the one-point map is the closed singleton.

Math Workspace anchor: h-7abe1b8c535552b9 -/
theorem isClosedEmbedding_sierpinskiClosedPoint :
    IsClosedEmbedding sierpinskiClosedPointEmbedding := by
  have heq : ({False} : Set Prop)ᶜ = {True} := by
    ext x
    change (¬ x = False) ↔ x = True
    by_cases h : x <;> simp [h]
  have hclosed : IsClosed ({False} : Set Prop) := by
    rw [← isOpen_compl_iff, heq]
    exact isOpen_singleton_true
  let e : PUnit ≃ₜ ↥({False} : Set Prop) :=
    { toFun := fun _ => ⟨False, rfl⟩
      invFun := fun _ => PUnit.unit
      left_inv := fun x => by cases x; rfl
      right_inv := fun x => Subtype.ext (show x.1 = False from x.2).symm
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  exact hclosed.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding

/-- The Sierpiński space has exactly the empty set, the open singleton, and the full
space as opens.

Math Workspace anchor: h-7abe1b8c535552b9 -/
theorem sierpinski_open_cases (U : Opens Prop) :
    U = ⊥ ∨ U = sierpinskiOpenPoint ∨ U = ⊤ := by
  by_cases hf : False ∈ U
  · have h := U.isOpen.mem_nhds hf
    rw [nhds_false] at h
    exact Or.inr (Or.inr (SetLike.coe_injective (Filter.mem_top.mp h)))
  · by_cases ht : True ∈ U
    · right
      left
      ext p
      change p ∈ U ↔ p = True
      by_cases hp : p
      · simpa [propext (iff_true_intro hp)] using ht
      · simpa [propext (iff_false_intro hp)] using hf
    · left
      ext p
      change p ∈ U ↔ False
      by_cases hp : p
      · simpa [propext (iff_true_intro hp)] using ht
      · simpa [propext (iff_false_intro hp)] using hf

noncomputable section

local instance closedPointDecidable (U : Opens Prop) : Decidable (False ∈ U) :=
  Classical.propDecidable _

local instance unitPointDecidable (U : Opens (TopCat.of PUnit)) : Decidable (PUnit.unit ∈ U) :=
  Classical.propDecidable _

/-- The direct image of the one-point sheaf with value `A` along the closed embedding.

Math Workspace anchor: h-7abe1b8c535552b9 -/
def sierpinskiClosedPointPushforward (A : AddCommGrpCat.{0}) :
    (TopCat.of Prop).Sheaf AddCommGrpCat.{0} :=
  (TopCat.Sheaf.pushforward AddCommGrpCat sierpinskiClosedPointEmbedding).obj
    (skyscraperSheaf (X := TopCat.of PUnit) PUnit.unit A)

/-- Mathlib identifies the actual direct image with the skyscraper presheaf at the closed point.

Math Workspace anchor: h-7abe1b8c535552b9 -/
theorem sierpinskiClosedPointPushforward_presheaf (A : AddCommGrpCat.{0}) :
    (sierpinskiClosedPointPushforward A).presheaf =
      skyscraperPresheaf (X := TopCat.of Prop) False A :=
  (skyscraperPresheaf_eq_pushforward (X := TopCat.of Prop) False A).symm

/-- An open set containing the closed point has the group `A` of sections.

Math Workspace anchor: h-7abe1b8c535552b9 -/
def sierpinskiClosedPointSections_of_mem (A : AddCommGrpCat.{0}) (U : Opens Prop)
    (hU : False ∈ U) : (sierpinskiClosedPointPushforward A).presheaf.obj (op U) ≅ A :=
  (eqToIso (congrArg (fun F : (TopCat.of Prop).Presheaf AddCommGrpCat =>
    F.obj (op U)) (sierpinskiClosedPointPushforward_presheaf A))).trans (eqToIso (if_pos hU))

/-- An open set omitting the closed point has the zero group of sections.

Math Workspace anchor: h-7abe1b8c535552b9 -/
def sierpinskiClosedPointSections_of_not_mem (A : AddCommGrpCat.{0}) (U : Opens Prop)
    (hU : False ∉ U) : (sierpinskiClosedPointPushforward A).presheaf.obj (op U) ≅ 0 :=
  (eqToIso ((congrArg (fun F : (TopCat.of Prop).Presheaf AddCommGrpCat =>
    F.obj (op U)) (sierpinskiClosedPointPushforward_presheaf A)).trans (if_neg hU))).trans
      (terminalIsTerminal.uniqueUpToIso (isZero_zero AddCommGrpCat).isTerminal)

/-- The whole space has section group `A`.

Math Workspace anchor: h-7abe1b8c535552b9 -/
def sierpinskiClosedPointSections_top (A : AddCommGrpCat.{0}) :
    (sierpinskiClosedPointPushforward A).presheaf.obj (op ⊤) ≅ A :=
  sierpinskiClosedPointSections_of_mem A ⊤ (by trivial)

/-- The open singleton has zero section group.

Math Workspace anchor: h-7abe1b8c535552b9 -/
def sierpinskiClosedPointSections_openPoint (A : AddCommGrpCat.{0}) :
    (sierpinskiClosedPointPushforward A).presheaf.obj (op sierpinskiOpenPoint) ≅ 0 :=
  sierpinskiClosedPointSections_of_not_mem A sierpinskiOpenPoint (by
    change (False : Prop) ≠ True
    simp)

/-- The empty open has zero section group.

Math Workspace anchor: h-7abe1b8c535552b9 -/
def sierpinskiClosedPointSections_empty (A : AddCommGrpCat.{0}) :
    (sierpinskiClosedPointPushforward A).presheaf.obj (op ⊥) ≅ 0 :=
  sierpinskiClosedPointSections_of_not_mem A ⊥ (by intro h; exact h)

/-- Every restriction to a proper subopen is the zero homomorphism.

Math Workspace anchor: h-7abe1b8c535552b9 -/
theorem sierpinskiClosedPointPushforward_map_zero_of_ne (A : AddCommGrpCat.{0})
    {U V : Opens Prop} (i : V ⟶ U) (h : V ≠ U) :
    (sierpinskiClosedPointPushforward A).presheaf.map i.op = 0 := by
  have hV : False ∉ V := by
    intro hv
    have hnhds := V.isOpen.mem_nhds hv
    rw [nhds_false] at hnhds
    have htop : V = ⊤ := SetLike.coe_injective (Filter.mem_top.mp hnhds)
    exact h (le_antisymm i.le (by rw [htop]; exact fun _ _ => trivial))
  have hzero := (isZero_zero AddCommGrpCat).of_iso
    (sierpinskiClosedPointSections_of_not_mem A V hV)
  exact hzero.eq_of_tgt _ _

/-- The stalk at the closed point is the original group.

Math Workspace anchor: h-7abe1b8c535552b9 -/
def sierpinskiClosedPointStalk (A : AddCommGrpCat.{0}) :
    (sierpinskiClosedPointPushforward A).presheaf.stalk False ≅ A :=
  ((Presheaf.stalkFunctor AddCommGrpCat (X := TopCat.of Prop) False).mapIso
    (eqToIso (sierpinskiClosedPointPushforward_presheaf A))).trans
      (skyscraperPresheafStalkOfSpecializes (X := TopCat.of Prop) False A specializes_rfl)

/-- The stalk at the other point is zero.

Math Workspace anchor: h-7abe1b8c535552b9 -/
def sierpinskiOpenPointStalk (A : AddCommGrpCat.{0}) :
    (sierpinskiClosedPointPushforward A).presheaf.stalk True ≅ 0 := by
  have h : ¬False ⤳ True :=
    not_specializes_iff_exists_open.mpr ⟨{True}, isOpen_singleton_true, rfl, by simp⟩
  exact ((Presheaf.stalkFunctor AddCommGrpCat (X := TopCat.of Prop) True).mapIso
    (eqToIso (sierpinskiClosedPointPushforward_presheaf A))).trans
      ((skyscraperPresheafStalkOfNotSpecializes (X := TopCat.of Prop) False A h).trans
        (terminalIsTerminal.uniqueUpToIso (isZero_zero AddCommGrpCat).isTerminal))

end

end MathLibrary.SheafTheory
