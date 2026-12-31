import MathLibrary.SheafTheory.OpenExtensionByZeroAdjunction

/-! # Stalks of the direct image from a closed complement -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

universe u

noncomputable section

variable {X : TopCat.{u}} (U : Opens X)

/-- The closed complement of an open subspace with its subspace topology.

Math Workspace anchor: h-9ab8153b9d015514 -/
def closedComplement : TopCat.{u} := TopCat.of ↥((U : Set X)ᶜ)

/-- The inclusion of the closed complement into the ambient space.

Math Workspace anchor: h-9ab8153b9d015514 -/
def closedComplementInclusion : closedComplement U ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The complementary inclusion is a closed embedding.

Math Workspace anchor: h-9ab8153b9d015514 -/
theorem isClosedEmbedding_closedComplementInclusion :
    Topology.IsClosedEmbedding (closedComplementInclusion U) :=
  U.isOpen.isClosed_compl.isClosedEmbedding_subtypeVal

private abbrev closedImage := TopCat.Sheaf.pushforward AddCommGrpCat.{u} (closedComplementInclusion U)

private abbrev closedSourceStalk (z : closedComplement U) :=
  TopCat.Sheaf.forget AddCommGrpCat.{u} (closedComplement U) ⋙ Presheaf.stalkFunctor AddCommGrpCat.{u} z

private abbrev ambientStalk (x : X) :=
  TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ Presheaf.stalkFunctor AddCommGrpCat.{u} x

/-- The canonical stalk map for direct image is natural on additive presheaf morphisms.

Math Workspace anchor: h-9ab8153b9d015514 -/
theorem additiveStalkPushforward_naturality {Z : TopCat.{u}} (i : Z ⟶ X) (z : Z)
    {F G : Z.Presheaf AddCommGrpCat.{u}} (f : F ⟶ G) :
    (Presheaf.stalkFunctor AddCommGrpCat.{u} (i z)).map
        ((Presheaf.pushforward AddCommGrpCat.{u} i).map f) ≫
      G.stalkPushforward AddCommGrpCat.{u} i z =
      F.stalkPushforward AddCommGrpCat.{u} i z ≫
        (Presheaf.stalkFunctor AddCommGrpCat.{u} z).map f := by
  apply Presheaf.stalk_hom_ext
  intro V hxV
  let P := Presheaf.pushforward AddCommGrpCat.{u} i
  let W := (Opens.map i).obj V
  have h₁ := Presheaf.stalkFunctor_map_germ_assoc V (i z) hxV (P.map f)
    (G.stalkPushforward AddCommGrpCat.{u} i z)
  have h₂ := congrArg (fun k => (P.map f).app (op V) ≫ k)
    (Presheaf.stalkPushforward_germ AddCommGrpCat.{u} i G V z hxV)
  have h₃ := Presheaf.stalkFunctor_map_germ W z hxV f
  have h₄ := Presheaf.stalkPushforward_germ_assoc AddCommGrpCat.{u} i F V z hxV
    ((Presheaf.stalkFunctor AddCommGrpCat.{u} z).map f)
  exact h₁.trans (h₂.trans (h₃.symm.trans h₄.symm))

/-- On the closed complement, direct image preserves the stalk naturally in the sheaf.

Math Workspace anchor: h-9ab8153b9d015514 -/
def closedComplementPushforwardStalkNatIso (z : closedComplement U) :
    closedImage U ⋙ ambientStalk (closedComplementInclusion U z) ≅ closedSourceStalk U z := by
  let i := closedComplementInclusion U
  let e (F : (closedComplement U).Sheaf AddCommGrpCat.{u}) :=
    F.presheaf.stalkPushforward AddCommGrpCat.{u} i z
  let eIso (F : (closedComplement U).Sheaf AddCommGrpCat.{u}) := by
    haveI : IsIso (e F) :=
      Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing _
        (isClosedEmbedding_closedComplementInclusion U).isInducing F.presheaf z
    exact asIso (e F)
  exact NatIso.ofComponents eIso (fun f => additiveStalkPushforward_naturality i z f.1)

/-- At each point in the complementary open, the direct image has zero stalk.

Math Workspace anchor: h-9ab8153b9d015514 -/
theorem closedComplementPushforward_isZero_stalk (F : (closedComplement U).Sheaf AddCommGrpCat.{u})
    {x : X} (hx : x ∈ U) : IsZero ((ambientStalk x).obj ((closedImage U).obj F)) := by
  let P := ((closedImage U).obj F).presheaf
  apply (IsZero.iff_id_eq_zero _).mpr
  apply AddCommGrpCat.ext
  intro s
  change P.stalk x at s
  change s = 0
  obtain ⟨V, hxV, t, rfl⟩ := P.germ_exist x s
  let W := V ⊓ U
  let i := Opens.infLELeft V U
  have hW : x ∈ W := ⟨hxV, hx⟩
  have he : (Opens.map (closedComplementInclusion U)).obj W = ⊥ := by
    ext z
    exact ⟨fun hz => z.2 hz.2, fun hz => hz.elim⟩
  have hzero : IsZero (P.obj (op W)) := (F.isTerminalOfEqEmpty he).isZero
  have hr : P.map i.op t = 0 := by
    rw [hzero.eq_zero_of_tgt (P.map i.op)]
    rfl
  rw [← P.germ_res_apply i x hW, hr, map_zero]

/-- Direct image from a closed complement preserves exactness of abelian-group sheaves.

Math Workspace anchor: h-9ab8153b9d015514 -/
theorem closedComplementPushforward_exact
    (S : ShortComplex ((closedComplement U).Sheaf AddCommGrpCat.{u})) (hS : S.Exact) :
    letI : (closedImage U).Additive :=
      abelianSheafPushforward_additive (closedComplementInclusion U)
    (S.map (closedImage U)).Exact := by
  letI : (closedImage U).Additive := abelianSheafPushforward_additive (closedComplementInclusion U)
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
  intro x
  by_cases hx : x ∈ U
  · exact ShortComplex.exact_of_isZero_X₂ _ (closedComplementPushforward_isZero_stalk U S.X₂ hx)
  · let z : closedComplement U := ⟨x, hx⟩
    exact ShortComplex.exact_of_iso (S.mapNatIso (closedComplementPushforwardStalkNatIso U z).symm)
      ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS z)

end

end MathLibrary.SheafTheory
