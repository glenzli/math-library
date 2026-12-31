import MathLibrary.SheafTheory.ClosedComplementPushforward

/-! # The exact sequence of an open subspace and its closed complement -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

universe u

noncomputable section

variable {X : TopCat.{u}} (U : Opens X)

private abbrev stalkAt (x : X) :=
  TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ Presheaf.stalkFunctor AddCommGrpCat.{u} x

private abbrev openAdj :=
  openExtensionByZeroAdjunction U

private abbrev closedAdj :=
  TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (closedComplementInclusion U)

private abbrev closedPush :=
  TopCat.Sheaf.pushforward AddCommGrpCat.{u} (closedComplementInclusion U)

private abbrev closedPull :=
  TopCat.Sheaf.pullback AddCommGrpCat.{u} (closedComplementInclusion U)

private abbrev openPull :=
  TopCat.Sheaf.pullback AddCommGrpCat.{u} U.inclusion'

private theorem sheafHom_eq_of_stalks_eq {F G : X.Sheaf AddCommGrpCat.{u}} (f g : F ⟶ G)
    (h : ∀ x, (stalkAt x).map f = (stalkAt x).map g) : f = g := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext V
  apply AddCommGrpCat.ext
  intro s
  apply Presheaf.section_ext G V.unop
  intro x hx
  rw [← Presheaf.stalkFunctor_map_germ_apply V.unop x hx f.1,
    ← Presheaf.stalkFunctor_map_germ_apply V.unop x hx g.1]
  exact ConcreteCategory.congr_hom (h x) (F.presheaf.germ V.unop x hx s)

/-- The unit into the closed complement direct image is an isomorphism on closed-side stalks.

Math Workspace anchor: h-255a5ceb23a1dbc1 -/
theorem closedComplementUnit_stalk_isIso
    (G : X.Sheaf AddCommGrpCat.{u}) (z : closedComplement U) :
    IsIso ((stalkAt (closedComplementInclusion U z)).map ((closedAdj U).unit.app G)) := by
  let A := AddCommGrpCat.{u}
  let i := closedComplementInclusion U
  let J := Opens.grothendieckTopology X
  let K := Opens.grothendieckTopology (closedComplement U)
  let T := Presheaf.stalkFunctor A (i z)
  let T' := Presheaf.stalkFunctor A z
  let P := Presheaf.pullback A i
  let R := Presheaf.pushforward A i
  let adjP := Presheaf.pullbackPushforwardAdjunction A i
  let adjQ := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map i) A J K
  let Q := P.obj G.presheaf
  let Q' : (closedComplement U).Presheaf A := sheafify K Q
  let η := CategoryTheory.toSheafify K Q
  have hunit : (adjQ.unit.app G).1 = adjP.unit.app G.presheaf ≫ R.map η := by
    let l := Functor.sheafPullbackConstruction.sheafPullback (Opens.map i) A J K
    let r := (Opens.map i).sheafPushforwardContinuous A J K
    let c₁ : sheafToPresheaf J A ⋙ (P ⋙ presheafToSheaf K A) ≅ l ⋙ 𝟭 _ := Iso.refl _
    let c₂ : 𝟭 _ ⋙ (sheafToPresheaf K A ⋙ R) ≅ r ⋙ sheafToPresheaf J A := Iso.refl _
    have h := ((adjP.comp (sheafificationAdjunction K A)).map_restrictFullyFaithful_unit_app
      (fullyFaithfulSheafToPresheaf J A) (Functor.FullyFaithful.id _) c₁ c₂ G)
    apply h.trans
    change _ ≫ R.map (𝟙 _) ≫ 𝟙 _ = _
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id, Adjunction.comp_unit_app]
    rfl
  let g := T.map (adjQ.unit.app G).1
  let k := Q'.stalkPushforward A i z
  have hg : g ≫ k = Presheaf.stalkPullbackHom A i G.presheaf z ≫ T'.map η := by
    have hgmap : g = T.map (adjP.unit.app G.presheaf) ≫ T.map (R.map η) :=
      (congrArg T.map hunit).trans (T.map_comp _ _)
    rw [hgmap]
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun h => T.map (adjP.unit.app G.presheaf) ≫ h)
        (additiveStalkPushforward_naturality i z η)).trans (Category.assoc _ _ _).symm)
  have hpre : IsIso (Presheaf.stalkPullbackHom A i G.presheaf z) :=
    (Presheaf.stalkPullbackIso A i G.presheaf z).isIso_hom
  have heta : IsIso (T'.map η) := Presheaf.stalkFunctor_map_unit_toSheafify_isIso z A Q
  have hgk : IsIso (g ≫ k) := by
    rw [hg]
    exact IsIso.comp_isIso' hpre heta
  have hk : IsIso k := Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing A
    (isClosedEmbedding_closedComplementInclusion U).isInducing _ z
  have hgiso : IsIso g := @IsIso.of_isIso_comp_right _ _ _ _ _ g k hk hgk
  let c := (TopCat.Sheaf.pullbackIso A i).hom.app G
  have hc : (closedAdj U).unit.app G ≫ (closedPush U).map c = adjQ.unit.app G :=
    Adjunction.unit_leftAdjointUniq_hom_app (closedAdj U) adjQ G
  let S := stalkAt (i z)
  let m := S.map ((closedAdj U).unit.app G)
  let n := S.map ((closedPush U).map c)
  have hmn : m ≫ n = g :=
    (S.map_comp _ _).symm.trans (congrArg S.map hc)
  have hcomp : IsIso (m ≫ n) := hmn.symm ▸ hgiso
  haveI : IsIso c := ((TopCat.Sheaf.pullbackIso A i).app G).isIso_hom
  have hn : IsIso n := (S.mapIso ((closedPush U).mapIso (asIso c))).isIso_hom
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ m n hn hcomp

/-- The counit from open extension by zero is an isomorphism on open-side stalks.

Math Workspace anchor: h-255a5ceb23a1dbc1 -/
theorem openExtensionCounit_stalk_isIso (G : X.Sheaf AddCommGrpCat.{u})
    (x : (Opens.toTopCat X).obj U) :
    IsIso ((stalkAt (U.inclusion' x)).map ((openAdj U).counit.app G)) := by
  let I := openPull U
  let a := openAdj U
  let e := a.unit.app (I.obj G)
  let g := a.counit.app G
  have he : e = (openExtensionByZeroPullbackNatIso U).inv.app (I.obj G) := rfl
  have heiso : IsIso e := by
    rw [he]
    exact ((openExtensionByZeroPullbackNatIso U).app (I.obj G)).isIso_inv
  have htri : e ≫ I.map g = 𝟙 _ := a.right_triangle_components G
  have hcomp : IsIso (e ≫ I.map g) := by
    rw [htri]
    exact IsIso.id _
  haveI : IsIso (I.map g) := by
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ e (I.map g) heiso hcomp
  let n := sheafPullbackStalkNatIso AddCommGrpCat.{u} U.inclusion' x
  let T' := TopCat.Sheaf.forget AddCommGrpCat.{u} ((Opens.toTopCat X).obj U) ⋙
    Presheaf.stalkFunctor AddCommGrpCat.{u} x
  have h : T'.map (I.map g) ≫ n.hom.app G =
      n.hom.app ((openExtensionByZeroFunctor U).obj (I.obj G)) ≫
        (stalkAt (U.inclusion' x)).map g := n.hom.naturality g
  let m := n.hom.app ((openExtensionByZeroFunctor U).obj (I.obj G))
  let r := (stalkAt (U.inclusion' x)).map g
  have hm : IsIso m := (n.app ((openExtensionByZeroFunctor U).obj (I.obj G))).isIso_hom
  have hT : IsIso (T'.map (I.map g)) := (T'.mapIso (asIso (I.map g))).isIso_hom
  have hmr : IsIso (m ≫ r) := h ▸ IsIso.comp_isIso' hT (n.app G).isIso_hom
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ m r hm hmr

/-- The two adjunction morphisms from the open extension and to the closed direct image
compose to zero.

Math Workspace anchor: h-255a5ceb23a1dbc1 -/
theorem closedOpenSequence_comp_zero (G : X.Sheaf AddCommGrpCat.{u}) :
    (openAdj U).counit.app G ≫ (closedAdj U).unit.app G = 0 := by
  apply sheafHom_eq_of_stalks_eq
  intro x
  rw [CategoryTheory.Functor.map_comp, Functor.map_zero]
  by_cases hx : x ∈ U
  · have hg : (stalkAt x).map ((closedAdj U).unit.app G) = 0 :=
      (closedComplementPushforward_isZero_stalk U ((closedPull U).obj G) hx).eq_zero_of_tgt _
    rw [hg]
    exact comp_zero
  · have hf : (stalkAt x).map ((openAdj U).counit.app G) = 0 :=
      (openExtensionByZero_isZero_stalk ((openPull U).obj G) hx).eq_zero_of_src _
    rw [hf]
    exact zero_comp

/-- The textbook complex consists of the counit from open extension by zero and the unit
to the direct image from the closed complement.

Math Workspace anchor: h-255a5ceb23a1dbc1 -/
def closedOpenSequence (G : X.Sheaf AddCommGrpCat.{u}) :
    ShortComplex (X.Sheaf AddCommGrpCat.{u}) :=
  ShortComplex.mk ((openAdj U).counit.app G) ((closedAdj U).unit.app G)
    (closedOpenSequence_comp_zero U G)

/-- The open–closed exact sequence is natural in the abelian-group sheaf.

Math Workspace anchor: h-255a5ceb23a1dbc1 -/
def closedOpenSequenceFunctor :
    X.Sheaf AddCommGrpCat.{u} ⥤ ShortComplex (X.Sheaf AddCommGrpCat.{u}) where
  obj := closedOpenSequence U
  map f := ShortComplex.homMk ((openPull U ⋙ openExtensionByZeroFunctor U).map f) f
    ((closedPull U ⋙ closedPush U).map f) ((openAdj U).counit.naturality f)
    ((closedAdj U).unit.naturality f)
  map_id G := ShortComplex.hom_ext _ _ ((openPull U ⋙ openExtensionByZeroFunctor U).map_id G)
    rfl ((closedPull U ⋙ closedPush U).map_id G)
  map_comp f g := ShortComplex.hom_ext _ _ ((openPull U ⋙ openExtensionByZeroFunctor U).map_comp f g)
    rfl ((closedPull U ⋙ closedPush U).map_comp f g)

private theorem stalk_mono_open_extension_counit (G : X.Sheaf AddCommGrpCat.{u}) (x : X) :
    Mono ((stalkAt x).map ((openAdj U).counit.app G)) := by
  by_cases hx : x ∈ U
  · haveI : IsIso ((stalkAt x).map ((openAdj U).counit.app G)) :=
      openExtensionCounit_stalk_isIso U G ⟨x, hx⟩
    infer_instance
  · exact ⟨fun {_} f g _ =>
      (openExtensionByZero_isZero_stalk ((openPull U).obj G) hx).eq_of_tgt f g⟩

private theorem stalk_epi_closed_image_unit (G : X.Sheaf AddCommGrpCat.{u}) (x : X) :
    Epi ((stalkAt x).map ((closedAdj U).unit.app G)) := by
  by_cases hx : x ∈ U
  · exact ⟨fun {_} f g _ =>
      (closedComplementPushforward_isZero_stalk U ((closedPull U).obj G) hx).eq_of_src f g⟩
  · haveI : IsIso ((stalkAt x).map ((closedAdj U).unit.app G)) :=
      closedComplementUnit_stalk_isIso U G ⟨x, hx⟩
    infer_instance

private theorem closed_image_unit_epi (G : X.Sheaf AddCommGrpCat.{u}) :
    Epi ((closedAdj U).unit.app G) := by
  refine ⟨fun {_} f g h => ?_⟩
  apply sheafHom_eq_of_stalks_eq
  intro x
  let I := stalkAt x
  haveI := stalk_epi_closed_image_unit U G x
  apply (cancel_epi (I.map ((closedAdj U).unit.app G))).mp
  rw [← I.map_comp, ← I.map_comp, h]

/-- The canonical open–closed complex of any abelian-group sheaf is short exact.

Math Workspace anchor: h-255a5ceb23a1dbc1 -/
theorem closedOpenSequence_shortExact (G : X.Sheaf AddCommGrpCat.{u}) :
    (closedOpenSequence U G).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_
    ((Presheaf.mono_iff_stalk_mono ((openAdj U).counit.app G)).mpr
      (stalk_mono_open_extension_counit U G)) (closed_image_unit_epi U G)
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
  intro x
  by_cases hx : x ∈ U
  · haveI : IsIso ((stalkAt x).map ((openAdj U).counit.app G)) :=
      openExtensionCounit_stalk_isIso U G ⟨x, hx⟩
    have hzero : ((closedOpenSequence U G).map (stalkAt x)).g = 0 :=
      (closedComplementPushforward_isZero_stalk U ((closedPull U).obj G) hx).eq_zero_of_tgt _
    exact (ShortComplex.exact_iff_epi _ hzero).mpr (inferInstance :
      Epi ((stalkAt x).map ((openAdj U).counit.app G)))
  · haveI : IsIso ((stalkAt x).map ((closedAdj U).unit.app G)) :=
      closedComplementUnit_stalk_isIso U G ⟨x, hx⟩
    have hzero : ((closedOpenSequence U G).map (stalkAt x)).f = 0 :=
      (openExtensionByZero_isZero_stalk ((openPull U).obj G) hx).eq_zero_of_src _
    exact (ShortComplex.exact_iff_mono _ hzero).mpr (inferInstance :
      Mono ((stalkAt x).map ((closedAdj U).unit.app G)))

end

end MathLibrary.SheafTheory
