import MathLibrary.SheafTheory.GodementResolution
import MathLibrary.SheafTheory.ClosedPointPushforward
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Topology.Sheaves.Sheafify

/-! # The first Godement quotient on the Sierpiński space -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace Topology
open scoped ZeroObject

noncomputable section

private abbrev sierpinski := TopCat.of Prop
private abbrev abelianGroup := AddCommGrpCat.{0}
private abbrev sierpinskiTopology := Opens.grothendieckTopology sierpinski

local instance sierpinskiOpenMembership (x : sierpinski) (U : Opens sierpinski) : Decidable (x ∈ U) :=
  Classical.propDecidable _

private theorem sierpinski_true_mem_of_mem {U : Opens sierpinski} {x : sierpinski} (hx : x ∈ U) :
    True ∈ U := by
  rcases sierpinski_open_cases U with rfl | rfl | rfl
  · exact hx.elim
  · rfl
  · trivial

private abbrev openSkyscraper (A : abelianGroup) : sierpinski.Sheaf abelianGroup :=
  skyscraperSheaf True A

private abbrev constantPresheaf (A : abelianGroup) : sierpinski.Presheaf abelianGroup :=
  (Functor.const (Opens sierpinski)ᵒᵖ).obj A

private def constantPresheafToOpenSkyscraper (A : abelianGroup) :
    constantPresheaf A ⟶ (openSkyscraper A).presheaf where
  app U := if hU : True ∈ U.unop then eqToHom (if_pos hU).symm
    else (IsTerminal.ofIso terminalIsTerminal (eqToIso (if_neg hU)).symm).from _
  naturality {U V} i := by
    change _ = _ ≫ (skyscraperPresheaf (X := sierpinski) True A).map i
    by_cases hv : True ∈ V.unop
    · have hu : True ∈ U.unop := i.unop.le hv
      simp only [dif_pos hv, dif_pos hu, skyscraperPresheaf_map, Functor.const_obj_map]
      let pU : (openSkyscraper A).presheaf.obj U = A := if_pos hu
      let pV : (openSkyscraper A).presheaf.obj V = A := if_pos hv
      change (𝟙 A) ≫ eqToHom pV.symm = eqToHom pU.symm ≫ eqToHom (pU.trans pV.symm)
      exact (Category.id_comp _).trans (eqToHom_trans pU.symm (pU.trans pV.symm)).symm
    · exact (IsTerminal.ofIso terminalIsTerminal (eqToIso (if_neg hv)).symm).hom_ext _ _

private theorem constantPresheafToOpenSkyscraper_stalkIso (A : abelianGroup) (x : sierpinski) :
    IsIso ((Presheaf.stalkFunctor abelianGroup x).map (constantPresheafToOpenSkyscraper A)) := by
  let φ := Functor.whiskerLeft (OpenNhds.inclusion x).op (constantPresheafToOpenSkyscraper A)
  have h (U : (OpenNhds x)ᵒᵖ) : IsIso (φ.app U) := by
    let V := U.unop.1
    have hV : True ∈ V := sierpinski_true_mem_of_mem U.unop.2
    change IsIso ((constantPresheafToOpenSkyscraper A).app (op V))
    simp only [constantPresheafToOpenSkyscraper, unop_op, dif_pos hV]
    let e : A = (openSkyscraper A).presheaf.obj (op V) := (if_pos hV).symm
    exact (eqToIso e).isIso_hom
  letI : IsIso φ := @NatIso.isIso_of_isIso_app _ _ _ _ _ _ φ h
  exact (colim (C := abelianGroup)).map_isIso φ

private abbrev constantModel (A : abelianGroup) : sierpinski.Sheaf abelianGroup :=
  (CategoryTheory.constantSheaf sierpinskiTopology abelianGroup).obj A

private def constantModelToOpenSkyscraper (A : abelianGroup) : constantModel A ⟶ openSkyscraper A :=
  ((sheafificationAdjunction sierpinskiTopology abelianGroup).homEquiv
    (constantPresheaf A) (openSkyscraper A)).symm (constantPresheafToOpenSkyscraper A)

/-- On the Sierpiński space the constant abelian sheaf is the skyscraper sheaf at the dense open point.

Math Workspace anchor: h-7365f77f7bf970d7 -/
def sierpinskiConstantSheafIso (A : abelianGroup) : constantModel A ≅ openSkyscraper A := by
  let f := constantModelToOpenSkyscraper A
  have hf : ∀ x : sierpinski, IsIso ((Presheaf.stalkFunctor abelianGroup x).map f.hom) := by
    intro x
    let T := Presheaf.stalkFunctor abelianGroup x
    let unit := CategoryTheory.toSheafify sierpinskiTopology (constantPresheaf A)
    have he : unit ≫ f.hom = constantPresheafToOpenSkyscraper A :=
      ((sheafificationAdjunction sierpinskiTopology abelianGroup).homEquiv
        (constantPresheaf A) (openSkyscraper A)).apply_symm_apply (constantPresheafToOpenSkyscraper A)
    have hmul : T.map unit ≫ T.map f.hom = T.map (constantPresheafToOpenSkyscraper A) :=
      (T.map_comp unit f.hom).symm.trans (congrArg T.map he)
    letI : IsIso (T.map unit) := Presheaf.stalkFunctor_map_unit_toSheafify_isIso
      x abelianGroup (constantPresheaf A)
    letI : IsIso (T.map unit ≫ T.map f.hom) := hmul.symm ▸ constantPresheafToOpenSkyscraper_stalkIso A x
    exact IsIso.of_isIso_comp_left (T.map unit) (T.map f.hom)
  letI : IsIso f := (Presheaf.isIso_iff_stalkFunctor_map_iso f).mpr hf
  exact asIso f

private theorem sierpinski_true_specializes (x : sierpinski) : (True : sierpinski) ⤳ x :=
  specializes_iff_forall_open.mpr fun U hU hx => sierpinski_true_mem_of_mem (U := ⟨U, hU⟩) hx

/-- Both stalks of the constant abelian sheaf are isomorphic to its coefficient group.

Math Workspace anchor: h-7365f77f7bf970d7 -/
def sierpinskiConstantStalkIso (A : abelianGroup) (x : sierpinski) :
    (constantModel A).presheaf.stalk x ≅ A :=
  ((TopCat.Sheaf.forget abelianGroup sierpinski ⋙ Presheaf.stalkFunctor abelianGroup x).mapIso
    (sierpinskiConstantSheafIso A)) ≪≫
      skyscraperPresheafStalkOfSpecializes (X := sierpinski) True A (sierpinski_true_specializes x)

private def constantSectionsIso (A : abelianGroup) (U : Opens sierpinski) (hU : True ∈ U) :
    (constantModel A).presheaf.obj (op U) ≅ A :=
  ((TopCat.Sheaf.forget abelianGroup sierpinski ⋙
    (evaluation (Opens sierpinski)ᵒᵖ abelianGroup).obj (op U)).mapIso (sierpinskiConstantSheafIso A)) ≪≫
    eqToIso (if_pos hU)

set_option maxHeartbeats 800000 in
private theorem constantStalkIso_germ (A : abelianGroup) (U : Opens sierpinski) (x : U) :
    (constantModel A).presheaf.germ U x.1 x.2 ≫ (sierpinskiConstantStalkIso A x.1).hom =
      (constantSectionsIso A U (sierpinski_true_mem_of_mem x.2)).hom := by
  let φ := (sierpinskiConstantSheafIso A).hom.hom
  let h := sierpinski_true_specializes x.1
  let e := skyscraperPresheafStalkOfSpecializes (X := sierpinski) True A h
  change (constantModel A).presheaf.germ U x.1 x.2 ≫
    (Presheaf.stalkFunctor abelianGroup x.1).map φ ≫ e.hom =
    φ.app (op U) ≫ eqToHom (if_pos (sierpinski_true_mem_of_mem x.2))
  exact (Presheaf.stalkFunctor_map_germ_assoc U x.1 x.2 φ e.hom).trans
    (congrArg (fun f => φ.app (op U) ≫ f) (germ_skyscraperPresheafStalkOfSpecializes_hom True A h U x.2))

private def constantGodementCoordinates (A : abelianGroup) (U : Opens sierpinski) :
    (godementSheaf (constantModel A)).presheaf.obj (op U) ≃+ (U → A) :=
  (godementSectionsEquiv (constantModel A) U).trans
    (AddEquiv.piCongrRight fun x => (sierpinskiConstantStalkIso A x.1).addCommGroupIsoToAddEquiv)

private theorem constantGodementIncl_coordinate (A : abelianGroup) (U : Opens sierpinski)
    (s : (constantModel A).presheaf.obj (op U)) (x : U) :
    constantGodementCoordinates A U ((godementIncl (constantModel A)).hom.app (op U) s) x =
      (constantSectionsIso A U (sierpinski_true_mem_of_mem x.2)).hom s := by
  change (sierpinskiConstantStalkIso A x.1).hom
    (godementSectionsEquiv (constantModel A) U ((godementIncl (constantModel A)).hom.app (op U) s) x) = _
  rw [godementIncl_section_eq_germs]
  exact CategoryTheory.congr_fun (constantStalkIso_germ A U x) s

private theorem constantGodementCoordinates_restrict (A : abelianGroup) {U V : Opens sierpinski}
    (i : U ⟶ V) (s : (godementSheaf (constantModel A)).presheaf.obj (op V)) (x : U) :
    constantGodementCoordinates A U ((godementSheaf (constantModel A)).presheaf.map i.op s) x =
      constantGodementCoordinates A V s ⟨x.1, i.le x.2⟩ :=
  congrArg (fun z => (sierpinskiConstantStalkIso A x.1).hom z)
    (godementSectionsEquiv_restrict (constantModel A) i s x)

private def allPointCoordinates (A : abelianGroup) :
    ((⊤ : Opens sierpinski) → A) ≃+ A × A := by
  classical
  exact
    { toFun := fun f => (f ⟨False, trivial⟩, f ⟨True, trivial⟩)
      invFun := fun v x => if x.1 then v.2 else v.1
      left_inv := fun f => funext (fun x => by
        by_cases h : x.1
        · have hx : x = ⟨True, trivial⟩ := Subtype.ext (propext (iff_true_intro h))
          rw [hx]
          simp only [if_pos trivial]
        · have hx : x = ⟨False, trivial⟩ := Subtype.ext (propext (iff_false_intro h))
          rw [hx]
          simp only [if_neg not_false])
      right_inv := fun v => by
        simp only [if_neg not_false, if_pos trivial, Prod.eta]
      map_add' := fun _ _ => rfl }

private def openPointCoordinate (A : abelianGroup) : (sierpinskiOpenPoint → A) ≃+ A where
  toFun f := f ⟨True, rfl⟩
  invFun a := fun _ => a
  left_inv f := funext (fun x => congrArg f (Subtype.ext (show x.1 = True from x.2).symm))
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The Godement sections on the whole two-point space are a pair of elements in the coefficient
abelian group, with the closed point first.

Math Workspace anchor: h-7365f77f7bf970d7 -/
def sierpinskiGodementSections_top (A : abelianGroup) :
    (godementSheaf (constantModel A)).presheaf.obj (op (⊤ : Opens sierpinski)) ≃+ A × A :=
  (constantGodementCoordinates A ⊤).trans (allPointCoordinates A)

/-- The Godement sections on the open singleton are the coefficient abelian group.

Math Workspace anchor: h-7365f77f7bf970d7 -/
def sierpinskiGodementSections_openPoint (A : abelianGroup) :
    (godementSheaf (constantModel A)).presheaf.obj (op sierpinskiOpenPoint) ≃+ A :=
  (constantGodementCoordinates A sierpinskiOpenPoint).trans (openPointCoordinate A)

set_option maxHeartbeats 800000 in
/-- The restriction from the whole space to the open singleton is the second projection.

Math Workspace anchor: h-7365f77f7bf970d7 -/
theorem sierpinskiGodementSections_restrict (A : abelianGroup)
    (s : (godementSheaf (constantModel A)).presheaf.obj (op (⊤ : Opens sierpinski))) :
    sierpinskiGodementSections_openPoint A
      ((godementSheaf (constantModel A)).presheaf.map (Opens.leTop sierpinskiOpenPoint).op s) =
    (sierpinskiGodementSections_top A s).2 := by
  change constantGodementCoordinates A sierpinskiOpenPoint
      ((godementSheaf (constantModel A)).presheaf.map (Opens.leTop sierpinskiOpenPoint).op s) ⟨True, rfl⟩ =
    constantGodementCoordinates A ⊤ s ⟨True, trivial⟩
  exact constantGodementCoordinates_restrict A (Opens.leTop sierpinskiOpenPoint) s ⟨True, rfl⟩

set_option maxHeartbeats 1200000 in
/-- On the whole space, the embedding of the constant sheaf is the diagonal inclusion.

Math Workspace anchor: h-7365f77f7bf970d7 -/
theorem sierpinskiGodementIncl_top (A : abelianGroup)
    (s : (constantModel A).presheaf.obj (op (⊤ : Opens sierpinski))) :
    sierpinskiGodementSections_top A ((godementIncl (constantModel A)).hom.app (op ⊤) s) =
    ((constantSectionsIso A ⊤ (by trivial)).hom s, (constantSectionsIso A ⊤ (by trivial)).hom s) := by
  apply Prod.ext
  · change constantGodementCoordinates A ⊤ ((godementIncl (constantModel A)).hom.app (op ⊤) s)
      ⟨False, trivial⟩ = _
    exact constantGodementIncl_coordinate A ⊤ s ⟨False, trivial⟩
  · change constantGodementCoordinates A ⊤ ((godementIncl (constantModel A)).hom.app (op ⊤) s)
      ⟨True, trivial⟩ = _
    exact constantGodementIncl_coordinate A ⊤ s ⟨True, trivial⟩

/-- On the open singleton, the embedding is the identity in the coefficient coordinates.

Math Workspace anchor: h-7365f77f7bf970d7 -/
theorem sierpinskiGodementIncl_openPoint (A : abelianGroup)
    (s : (constantModel A).presheaf.obj (op sierpinskiOpenPoint)) :
    sierpinskiGodementSections_openPoint A ((godementIncl (constantModel A)).hom.app (op sierpinskiOpenPoint) s) =
    (constantSectionsIso A sierpinskiOpenPoint rfl).hom s :=
  constantGodementIncl_coordinate A sierpinskiOpenPoint s ⟨True, rfl⟩

private theorem sierpinski_sections_epi {F G : sierpinski.Sheaf abelianGroup} (f : F ⟶ G)
    [Epi f] (U : Opens sierpinski) : Epi (f.hom.app (op U)) := by
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro t
  have hlocal := (TopCat.Presheaf.isLocallySurjective_iff f.hom).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi f).mpr inferInstance)
  have liftAt (x : U) (hmin : ∀ W : Opens sierpinski, W ≤ U → x.1 ∈ W → W = U) :
      ∃ s : F.presheaf.obj (op U), f.hom.app (op U) s = t := by
    obtain ⟨W, hWU, ⟨s, hs⟩, hx⟩ := hlocal U t x.1 x.2
    have hEq := hmin W hWU hx
    subst W
    refine ⟨s, hs.trans ?_⟩
    change G.presheaf.map (homOfLE hWU).op t = t
    rw [Subsingleton.elim (homOfLE hWU : U ⟶ U) (𝟙 U), op_id]
    exact CategoryTheory.congr_fun (G.presheaf.map_id (op U)) t
  rcases sierpinski_open_cases U with rfl | rfl | rfl
  · refine ⟨0, ?_⟩
    exact @Subsingleton.elim (G.presheaf.obj (op (⊥ : Opens sierpinski)))
      (AddCommGrpCat.subsingleton_of_isZero (TopCat.Sheaf.isTerminalOfEmpty G).isZero) _ _
  · apply liftAt ⟨True, rfl⟩
    intro W hW hx
    ext p
    exact ⟨fun hp => hW hp, fun hp => (show p = True from hp).symm ▸ hx⟩
  · apply liftAt ⟨False, trivial⟩
    intro W _ hx
    have h := W.isOpen.mem_nhds hx
    rw [nhds_false] at h
    exact SetLike.coe_injective (Filter.mem_top.mp h)

private abbrev sierpinskiSections (U : Opens sierpinski) : sierpinski.Sheaf abelianGroup ⥤ abelianGroup :=
  TopCat.Sheaf.forget abelianGroup sierpinski ⋙ (evaluation (Opens sierpinski)ᵒᵖ abelianGroup).obj (op U)

private instance (U : Opens sierpinski) : (sierpinskiSections U).Additive where
  map_add := by intros; rfl

private theorem sierpinskiSections_shortExact (U : Opens sierpinski)
    (S : ShortComplex (sierpinski.Sheaf abelianGroup)) (hS : S.ShortExact) :
    (S.map (sierpinskiSections U)).ShortExact := by
  let eval := (evaluation (Opens sierpinski)ᵒᵖ abelianGroup).obj (op U)
  have hPreserves : PreservesFiniteLimits (sierpinskiSections U) :=
    @comp_preservesFiniteLimits _ _ _ _ _ _ (TopCat.Sheaf.forget abelianGroup sierpinski) eval
      inferInstance (PreservesLimits.preservesFiniteLimits eval)
  have h := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono (sierpinskiSections U)).mp
    hPreserves S hS
  exact { exact := h.1
          mono_f := h.2
          epi_g := @sierpinski_sections_epi _ _ S.g hS.epi_g U }

private instance (U : Opens sierpinski) : PreservesFiniteColimits (sierpinskiSections U) := by
  have h (S : ShortComplex (sierpinski.Sheaf abelianGroup)) (hS : S.ShortExact) :
      (S.map (sierpinskiSections U)).Exact ∧ Epi ((sierpinskiSections U).map S.g) :=
    ⟨(sierpinskiSections_shortExact U S hS).exact, (sierpinskiSections_shortExact U S hS).epi_g⟩
  exact ((Functor.preservesFiniteColimits_tfae (sierpinskiSections U)).out 0 3).mp h

/-- On the Sierpiński space, the presheaf cokernel of a map of abelian sheaves coincides
with the underlying presheaf of its sheaf cokernel.

Math Workspace anchor: h-7365f77f7bf970d7 -/
def sierpinskiCokernelPresheafIso {F G : sierpinski.Sheaf abelianGroup} (f : F ⟶ G) :
    (cokernel f).presheaf ≅ cokernel f.hom := by
  let G₀ := TopCat.Sheaf.forget abelianGroup sierpinski
  have h (U : (Opens sierpinski)ᵒᵖ) : PreservesColimit (parallelPair f 0)
      (G₀ ⋙ (evaluation (Opens sierpinski)ᵒᵖ abelianGroup).obj U) := by
    change PreservesColimit (parallelPair f 0) (sierpinskiSections U.unop)
    infer_instance
  letI : PreservesColimit (parallelPair f 0) G₀ := preservesColimit_of_evaluation G₀ _ h
  exact PreservesCokernel.iso G₀ f

/-- The presheaf quotient is already a sheaf in the Sierpiński example.

Math Workspace anchor: h-7365f77f7bf970d7 -/
theorem sierpinski_presheaf_cokernel_isSheaf {F G : sierpinski.Sheaf abelianGroup} (f : F ⟶ G) :
    TopCat.Presheaf.IsSheaf (cokernel f.hom) :=
  (Presheaf.isSheaf_iso_iff (sierpinskiCokernelPresheafIso f)).mp (cokernel f).property

private abbrev firstGodementQuotient (A : abelianGroup) := cokernel (godementIncl (constantModel A))

private def topDifference (A : abelianGroup) :
    (godementSheaf (constantModel A)).presheaf.obj (op (⊤ : Opens sierpinski)) ⟶ A :=
  AddCommGrpCat.ofHom ((AddMonoidHom.snd A A - AddMonoidHom.fst A A).comp
    (sierpinskiGodementSections_top A).toAddMonoidHom)

private theorem topDifference_apply (A : abelianGroup)
    (s : (godementSheaf (constantModel A)).presheaf.obj (op (⊤ : Opens sierpinski))) :
    topDifference A s = (sierpinskiGodementSections_top A s).2 - (sierpinskiGodementSections_top A s).1 := rfl

private def topGodementSequence (A : abelianGroup) : ShortComplex abelianGroup :=
  ShortComplex.mk ((godementIncl (constantModel A)).hom.app (op (⊤ : Opens sierpinski))) (topDifference A) (by
    apply AddCommGrpCat.hom_ext
    apply DFunLike.ext
    intro s
    change topDifference A ((godementIncl (constantModel A)).hom.app (op (⊤ : Opens sierpinski)) s) = 0
    rw [topDifference_apply, sierpinskiGodementIncl_top, sub_self])

private theorem topGodementSequence_shortExact (A : abelianGroup) : (topGodementSequence A).ShortExact := by
  let S := topGodementSequence A
  let e := sierpinskiGodementSections_top A
  let eF := (constantSectionsIso A ⊤ (by trivial)).addCommGroupIsoToAddEquiv
  refine { exact := (S.ab_exact_iff).mpr ?_
           mono_f := (AddCommGrpCat.mono_iff_injective _).mpr ?_
           epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr ?_ }
  · intro x hx
    change (e x).2 - (e x).1 = 0 at hx
    let a := eF.symm (e x).1
    refine ⟨a, e.injective ?_⟩
    change sierpinskiGodementSections_top A ((godementIncl (constantModel A)).hom.app (op ⊤) a) = e x
    rw [sierpinskiGodementIncl_top]
    have ha : (constantSectionsIso A ⊤ (by trivial)).hom a = (e x).1 := eF.apply_symm_apply _
    rw [ha]
    exact Prod.ext rfl (sub_eq_zero.mp hx).symm
  · intro x y h
    apply eF.injective
    have h' := congrArg (fun a => (e a).1) h
    change (sierpinskiGodementSections_top A ((godementIncl (constantModel A)).hom.app (op ⊤) x)).1 =
      (sierpinskiGodementSections_top A ((godementIncl (constantModel A)).hom.app (op ⊤) y)).1 at h'
    rw [sierpinskiGodementIncl_top, sierpinskiGodementIncl_top] at h'
    exact h'
  · intro y
    refine ⟨e.symm (0, y), ?_⟩
    change (e (e.symm (0, y))).2 - (e (e.symm (0, y))).1 = y
    rw [e.apply_symm_apply, sub_zero]

/-- The first Godement quotient on the full space is the coefficient group via the difference
of the two coordinates.

Math Workspace anchor: h-7365f77f7bf970d7 -/
def sierpinskiGodementQuotientSections_top (A : abelianGroup) :
    (firstGodementQuotient A).presheaf.obj (op (⊤ : Opens sierpinski)) ≅ A :=
  PreservesCokernel.iso (sierpinskiSections ⊤) (godementIncl (constantModel A)) ≪≫
    (cokernelIsCokernel (topGodementSequence A).f).coconePointUniqueUpToIso
      (topGodementSequence_shortExact A).gIsCokernel

/-- On whole-space sections, the quotient morphism really sends `(a,b)` to `b-a`.

Math Workspace anchor: h-7365f77f7bf970d7 -/
theorem sierpinskiGodementQuotientProjection_top (A : abelianGroup)
    (s : (godementSheaf (constantModel A)).presheaf.obj (op (⊤ : Opens sierpinski))) :
    (sierpinskiGodementQuotientSections_top A).hom
      ((cokernel.π (godementIncl (constantModel A))).hom.app (op (⊤ : Opens sierpinski)) s) =
    (sierpinskiGodementSections_top A s).2 - (sierpinskiGodementSections_top A s).1 := by
  let G := sierpinskiSections ⊤
  let f := godementIncl (constantModel A)
  let e := PreservesCokernel.iso G f
  let S := topGodementSequence A
  let e' := (cokernelIsCokernel S.f).coconePointUniqueUpToIso (topGodementSequence_shortExact A).gIsCokernel
  have h : G.map (cokernel.π f) ≫ e.hom ≫ e'.hom = topDifference A := by
    have he : G.map (cokernel.π f) ≫ e.hom = cokernel.π S.f := PreservesCokernel.π_iso_hom G f
    have he' : cokernel.π S.f ≫ e'.hom = S.g :=
      IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel S.f)
        (topGodementSequence_shortExact A).gIsCokernel WalkingParallelPair.one
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun k => k ≫ e'.hom) he).trans he')
  exact CategoryTheory.congr_fun h s

/-- The first Godement quotient has zero sections on the open singleton.

Math Workspace anchor: h-7365f77f7bf970d7 -/
def sierpinskiGodementQuotientSections_openPoint (A : abelianGroup) :
    (firstGodementQuotient A).presheaf.obj (op sierpinskiOpenPoint) ≅ (0 : AddCommGrpCat) := by
  let G := sierpinskiSections sierpinskiOpenPoint
  let f := godementIncl (constantModel A)
  let e := (sierpinskiGodementSections_openPoint A).toAddCommGrpIso
  let eF := constantSectionsIso A sierpinskiOpenPoint rfl
  have h : G.map f ≫ e.hom = eF.hom :=
    AddCommGrpCat.hom_ext (DFunLike.ext _ _ (sierpinskiGodementIncl_openPoint A))
  have hIso : IsIso (G.map f ≫ e.hom) := h.symm ▸ eF.isIso_hom
  have hIso' : IsIso (G.map f) := @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ e.isIso_hom hIso
  letI : Epi (G.map f) := @IsIso.epi_of_iso _ _ _ _ _ hIso'
  exact PreservesCokernel.iso G f ≪≫
    (CokernelCofork.IsColimit.isZero_of_epi (cokernelIsCokernel (G.map f))).isoZero

/-- The first Godement quotient has zero sections on the empty open.

Math Workspace anchor: h-7365f77f7bf970d7 -/
def sierpinskiGodementQuotientSections_empty (A : abelianGroup) :
    (firstGodementQuotient A).presheaf.obj (op (⊥ : Opens sierpinski)) ≅ (0 : AddCommGrpCat) :=
  (TopCat.Sheaf.isTerminalOfEmpty (firstGodementQuotient A)).isZero.isoZero

end

end MathLibrary.SheafTheory
