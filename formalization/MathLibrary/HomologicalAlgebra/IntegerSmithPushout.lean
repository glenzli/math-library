import MathLibrary.HomologicalAlgebra.IntegerSmithExt

/-!
# The pushed-out extension of the integral Smith presentation

The relation quotient realizes the pushout of the old row. The cone triangle and
the two-term resolution give an explicit comparison between the extension class
and the cochain representative.
-/

set_option autoImplicit false
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open MathLibrary.HomologicalAlgebra.IntegerSmithTor MathLibrary.HomologicalAlgebra.IntegerSmithExt

namespace MathLibrary.HomologicalAlgebra.IntegerSmithPushout

private abbrev Z₂ := ℤ × ℤ
private abbrev F₂ := ModuleCat.of ℤ Z₂
private abbrev N := ModuleCat.of ℤ (ZMod 6)

private def relations : Z₂ →ₗ[ℤ] ZMod 6 × Z₂ :=
  (-oldFunctional.hom).prod (A ℤ)

def middle : ModuleCat ℤ := ModuleCat.of ℤ ((ZMod 6 × Z₂) ⧸ relations.range)

def coefficientInclusion : N ⟶ middle :=
  ModuleCat.ofHom (relations.range.mkQ.comp (LinearMap.inl ℤ (ZMod 6) Z₂))

def generatorLift : F₂ ⟶ middle :=
  ModuleCat.ofHom (relations.range.mkQ.comp (LinearMap.inr ℤ (ZMod 6) Z₂))

private def projectionLinear : ZMod 6 × Z₂ →ₗ[ℤ] presented :=
  sequence.g.hom.comp (LinearMap.snd ℤ (ZMod 6) Z₂)

private theorem relations_annihilated : relations.range ≤ projectionLinear.ker := by
  intro x hx
  obtain ⟨u, rfl⟩ := hx
  change sequence.g.hom (A ℤ u) = 0
  exact congrArg (fun f : F₂ ⟶ presented => f.hom u) sequence.zero

def quotientProjection : middle ⟶ presented :=
  ModuleCat.ofHom (relations.range.liftQ projectionLinear relations_annihilated)

theorem relation (v : Z₂) : generatorLift.hom (A ℤ v) = coefficientInclusion.hom (oldFunctional.hom v) := by
  change relations.range.mkQ (0, A ℤ v) = relations.range.mkQ (oldFunctional.hom v, 0)
  apply sub_eq_zero.1
  rw [← map_sub]
  change relations.range.mkQ ((0, A ℤ v) - (oldFunctional.hom v, 0)) = 0
  have h : ((0, A ℤ v) - (oldFunctional.hom v, 0)) = relations v := by
    exact Prod.ext (zero_sub _) (sub_zero _)
  rw [h]
  exact (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ _)

theorem square : sequence.f ≫ generatorLift = oldFunctional ≫ coefficientInclusion := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext relation

private theorem projects_generator (v : Z₂) : quotientProjection.hom (generatorLift.hom v) = sequence.g.hom v := rfl

private theorem projects_coefficient (b : ZMod 6) : quotientProjection.hom (coefficientInclusion.hom b) = 0 := by
  change sequence.g.hom (0 : Z₂) = 0
  exact map_zero _

def extension : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk coefficientInclusion quotientProjection (ModuleCat.hom_ext (LinearMap.ext projects_coefficient))

private theorem A_injective : Function.Injective (A ℤ) :=
  (ModuleCat.mono_iff_injective sequence.f).1 sequence_shortExact.mono_f

private theorem coefficientInclusion_ker (b : ZMod 6) (hb : coefficientInclusion.hom b = 0) : b = 0 := by
  change relations.range.mkQ (b, 0) = 0 at hb
  obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 hb
  have hA : A ℤ x = 0 := congrArg Prod.snd hx
  have hx₀ := A_injective (hA.trans (map_zero _).symm)
  subst x
  simpa using (congrArg Prod.fst hx).symm

theorem extension_shortExact : extension.ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change ∀ e : middle, quotientProjection.hom e = 0 ↔ ∃ b, coefficientInclusion.hom b = e
    intro e
    constructor
    · obtain ⟨⟨b, q⟩, rfl⟩ := Submodule.mkQ_surjective relations.range e
      intro hq
      change (A ℤ).range.mkQ q = 0 at hq
      obtain ⟨x, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 hq
      refine ⟨b + oldFunctional.hom x, ?_⟩
      change relations.range.mkQ (b + oldFunctional.hom x, 0) =
        relations.range.mkQ (b, A ℤ x)
      have h := relation x
      change relations.range.mkQ (0, A ℤ x) = relations.range.mkQ (oldFunctional.hom x, 0) at h
      calc
        _ = relations.range.mkQ (b, 0) + relations.range.mkQ (oldFunctional.hom x, 0) := by
          rw [← map_add]
          rfl
        _ = relations.range.mkQ (b, 0) + relations.range.mkQ (0, A ℤ x) :=
          congrArg (relations.range.mkQ (b, 0) + ·) h.symm
        _ = _ := by rw [← map_add]; simp
    · rintro ⟨b, rfl⟩
      exact projects_coefficient b
  · rw [ModuleCat.mono_iff_injective]
    change Function.Injective coefficientInclusion.hom
    intro x y h
    apply sub_eq_zero.1
    apply coefficientInclusion_ker
    rw [map_sub, h, sub_self]
  · rw [ModuleCat.epi_iff_surjective]
    change Function.Surjective quotientProjection.hom
    intro m
    obtain ⟨q, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 sequence_shortExact.epi_g m
    exact ⟨generatorLift.hom q, projects_generator q⟩

def firstLift : middle := generatorLift.hom (1, 2)

def secondLift : middle := generatorLift.hom (0, -1)

theorem firstLift_relation : (2 : ℤ) • firstLift = coefficientInclusion.hom (1 : ZMod 6) := by
  have hA : A ℤ (1, 0) = (2 : ℤ) • ((1, 2) : Z₂) := by decide
  have hcoeff : oldFunctional.hom (1, 0) = (1 : ZMod 6) :=
    congrArg Prod.fst oldFunctional_old_coordinates
  calc
    _ = generatorLift.hom ((2 : ℤ) • ((1, 2) : Z₂)) :=
      (map_zsmul generatorLift.hom.toAddMonoidHom (2 : ℤ) (1, 2)).symm
    _ = _ := by rw [← hA, relation, hcoeff]

theorem secondLift_relation : (6 : ℤ) • secondLift = coefficientInclusion.hom (-2 : ZMod 6) := by
  have hA : A ℤ (-2, 1) = (6 : ℤ) • ((0, -1) : Z₂) := by decide
  have hcoeff : oldFunctional.hom (-2, 1) = (-2 : ZMod 6) :=
    congrArg Prod.snd oldFunctional_new_coordinates
  calc
    _ = generatorLift.hom ((6 : ℤ) • ((0, -1) : Z₂)) :=
      (map_zsmul generatorLift.hom.toAddMonoidHom (6 : ℤ) (0, -1)).symm
    _ = _ := by rw [← hA, relation, hcoeff]

set_option backward.isDefEq.respectTransparency false in
theorem no_first_order_two_lift (e : middle)
    (he : quotientProjection.hom e = sequence.g.hom (1, 2)) : (2 : ℤ) • e ≠ 0 := by
  intro hzero
  have hdiff : quotientProjection.hom (e - firstLift) = 0 := by
    rw [map_sub, he, firstLift, projects_generator, sub_self]
  obtain ⟨b, hb⟩ :=
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      extension_shortExact.exact (e - firstLift)).1 hdiff
  let c : ZMod 6 := b
  have hc : coefficientInclusion.hom c = e - firstLift := hb
  have he' : e = firstLift + coefficientInclusion.hom c := by
    rw [hc]
    abel
  have hb' : coefficientInclusion.hom (1 + (2 : ℤ) • c) = 0 := by
    calc
      _ = coefficientInclusion.hom 1 + (2 : ℤ) • coefficientInclusion.hom c := by
        exact (map_add coefficientInclusion.hom 1 _).trans
          (congrArg (coefficientInclusion.hom 1 + ·)
            (map_zsmul coefficientInclusion.hom.toAddMonoidHom (2 : ℤ) c))
      _ = _ := by rw [← firstLift_relation, ← smul_add, ← he', hzero]
  exact (show ∀ b : ZMod 6, 1 + (2 : ℤ) • b ≠ 0 by decide) c (coefficientInclusion_ker _ hb')

private def coconeLinear (s : PushoutCocone sequence.f oldFunctional) :
    ZMod 6 × Z₂ →ₗ[ℤ] s.pt :=
  s.inr.hom.coprod s.inl.hom

private theorem coconeLinear_ker (s : PushoutCocone sequence.f oldFunctional) :
    relations.range ≤ (coconeLinear s).ker := by
  intro x hx
  obtain ⟨v, rfl⟩ := hx
  have hv := congrArg (fun q : F₂ ⟶ s.pt => q.hom v) s.condition
  change s.inl.hom (A ℤ v) = s.inr.hom (oldFunctional.hom v) at hv
  change s.inr.hom (-(oldFunctional.hom v)) + s.inl.hom (A ℤ v) = 0
  rw [map_neg, hv, neg_add_cancel]

private def coconeDesc (s : PushoutCocone sequence.f oldFunctional) : middle ⟶ s.pt :=
  ModuleCat.ofHom (relations.range.liftQ (coconeLinear s) (coconeLinear_ker s))

set_option backward.isDefEq.respectTransparency false in
/-- The literal relation quotient is the pushout along the old row functional. -/
theorem isPushout : IsPushout sequence.f oldFunctional generatorLift coefficientInclusion := by
  refine { w := square, isColimit' := ⟨?_⟩ }
  refine PushoutCocone.IsColimit.mk square coconeDesc ?_ ?_ ?_
  · intro s
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    change s.inr.hom (0 : ZMod 6) + s.inl.hom q = s.inl.hom q
    rw [map_zero, zero_add]
  · intro s
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    change s.inr.hom b + s.inl.hom (0 : Z₂) = s.inr.hom b
    rw [map_zero, add_zero]
  · intro s k h₁ h₂
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro e
    obtain ⟨⟨b, q⟩, rfl⟩ := Submodule.mkQ_surjective relations.range e
    have hb : k.hom (coefficientInclusion.hom b) = s.inr.hom b :=
      congrArg (fun i : N ⟶ s.pt => i.hom b) h₂
    have hq : k.hom (generatorLift.hom q) = s.inl.hom q :=
      congrArg (fun i : F₂ ⟶ s.pt => i.hom q) h₁
    have he : relations.range.mkQ (b, q) = coefficientInclusion.hom b + generatorLift.hom q := by
      change relations.range.mkQ (b, q) =
        relations.range.mkQ (b, 0) + relations.range.mkQ (0, q)
      rw [← map_add]
      simp
    have hd : (coconeDesc s).hom (relations.range.mkQ (b, q)) =
        s.inr.hom b + s.inl.hom q := rfl
    change k.hom (relations.range.mkQ (b, q)) = (coconeDesc s).hom (relations.range.mkQ (b, q))
    rw [he, map_add, hb, hq]
    exact hd.symm.trans (congrArg (coconeDesc s).hom he)

private def extensionComparison : sequence ⟶ extension where
  τ₁ := oldFunctional
  τ₂ := generatorLift
  τ₃ := 𝟙 _
  comm₁₂ := square.symm
  comm₂₃ := by
    calc
      generatorLift ≫ quotientProjection = sequence.g :=
        ModuleCat.hom_ext (LinearMap.ext projects_generator)
      _ = _ := (Category.comp_id sequence.g).symm

theorem extension_extClass_pushforward :
    extension_shortExact.extClass =
      sequence_shortExact.extClass.comp (Abelian.Ext.mk₀ oldFunctional) (add_zero 1) := by
  have h := ShortComplex.ShortExact.extClass_naturality
      sequence_shortExact extension_shortExact extensionComparison
  change _ = (Abelian.Ext.mk₀ (𝟙 presented)).comp
    extension_shortExact.extClass (zero_add 1) at h
  rw [Abelian.Ext.mk₀_id_comp] at h
  exact h.symm

theorem extension_nonsplit :
    ¬ ∃ s : presented ⟶ middle, s ≫ quotientProjection = 𝟙 presented := by
  rintro ⟨s, hs⟩
  let m := sequence.g.hom (1, 2)
  have hm : (2 : ℤ) • m = 0 := by
    have hA : A ℤ (1, 0) = (2 : ℤ) • ((1, 2) : Z₂) := by decide
    calc
      _ = sequence.g.hom ((2 : ℤ) • ((1, 2) : Z₂)) :=
        (map_zsmul sequence.g.hom.toAddMonoidHom (2 : ℤ) (1, 2)).symm
      _ = _ := by
        rw [← hA]
        exact congrArg (fun f : F₂ ⟶ presented => f.hom (1, 0)) sequence.zero
  have hs_m : quotientProjection.hom (s.hom m) = m :=
    congrArg (fun f : presented ⟶ presented => f.hom m) hs
  have hm' : (2 : ℤ) • (s.hom m) = 0 := by
    calc
      _ = s.hom ((2 : ℤ) • m) := (map_zsmul s.hom.toAddMonoidHom (2 : ℤ) m).symm
      _ = _ := (congrArg s.hom hm).trans (map_zero s.hom)
  exact (no_first_order_two_lift (s.hom m) hs_m) hm'


section DerivedSign

open CochainComplex CochainComplex.HomComplex
open MathLibrary.HomologicalAlgebra

local notation "C" => ModuleCat ℤ
private abbrev S := MathLibrary.HomologicalAlgebra.IntegerSmithTor.sequence
private noncomputable abbrev P := MathLibrary.HomologicalAlgebra.IntegerSmithTor.projectiveResolution
private noncomputable abbrev S' := S.map (CochainComplex.singleFunctor C 0)

private noncomputable def firstComponent : P.cochainComplex.X (-1) ⟶ S.X₁ :=
  (P.cochainComplexXIso (-1) 1).hom

private noncomputable def zeroComponent : P.cochainComplex.X 0 ⟶ S.X₂ :=
  (P.cochainComplexXIso 0 0).hom

set_option backward.isDefEq.respectTransparency false in
private theorem component_d :
    P.cochainComplex.d (-1) 0 ≫ zeroComponent =
      firstComponent ≫ S.f := by
  rw [P.cochainComplex_d (-1) 0 1 0 (by simp) (by simp)]
  rw [show P.complex.d 1 0 = S.f from rfl]
  simp [zeroComponent, firstComponent]

private noncomputable def firstCocycle :
    Cocycle P.cochainComplex S'.X₁ 1 :=
  Cocycle.toSingleMk (firstComponent) (by decide) (-2) (by decide) (by
    rw [P.cochainComplex_d (-2) (-1) 2 1 (by simp) (by simp)]
    rw [show P.complex.d 2 1 = 0 from rfl]
    simp)

private noncomputable def zeroCochain :
    Cochain P.cochainComplex S'.X₂ 0 :=
  Cochain.toSingleMk (zeroComponent) (by decide)

set_option backward.isDefEq.respectTransparency false in
private theorem coneCondition :
    δ 0 1 (zeroCochain) +
      (firstCocycle).1.comp (Cochain.ofHom S'.f) (add_zero 1) = 0 := by
  unfold zeroCochain firstCocycle
  change δ 0 1 (Cochain.toSingleMk (q := 0) (zeroComponent) rfl) +
    (Cochain.toSingleMk (q := 0) (firstComponent) (by decide)).comp
      (Cochain.ofHom ((CochainComplex.singleFunctor C 0).map S.f)) (add_zero 1) = 0
  rw [Cochain.δ_toSingleMk _ _ 1 (-1) (by decide), ← Cochain.toSingleMk_postcomp,
    component_d]
  simp

private noncomputable def coneLift : P.cochainComplex ⟶ mappingCone S'.f :=
  mappingCone.lift _ (firstCocycle) (zeroCochain) (coneCondition)

set_option backward.isDefEq.respectTransparency false in
private theorem coneLift_desc :
    coneLift ≫ mappingCone.descShortComplex S' = P.π' := by
  ext i : 1
  by_cases hi : i = 0
  swap
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_tgt _ _
  subst i
  rw [HomologicalComplex.comp_f]
  unfold coneLift
  rw [mappingCone.lift_f _ _ _ _ 0 1 (by decide)]
  simp only [Preadditive.add_comp, assoc, mappingCone.inl_v_descShortComplex_f,
    mappingCone.inr_f_descShortComplex_f, comp_zero, zero_add]
  rw [zeroCochain, Cochain.toSingleMk_v, ProjectiveResolution.π'_f_zero]
  have hπ : P.π.f 0 = S.g := by
    simp [MathLibrary.HomologicalAlgebra.IntegerSmithTor.projectiveResolution, twoTermProjectiveResolution]
  rw [hπ, zeroComponent]
  have hg : S'.g.f 0 = ((HomologicalComplex.single C (.up ℤ) 0).map S.g).f 0 := rfl
  rw [hg]
  simp only [HomologicalComplex.single_map_f_self, assoc, Iso.inv_hom_id_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem coneLift_fst :
    ((mappingCone.fst S'.f).precomp (coneLift)) = firstCocycle := by
  ext : 1
  exact mappingCone.lift_fst S'.f _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem coneLift_mor₃ :
    coneLift ≫ (mappingCone.triangle S'.f).mor₃ =
      -Cocycle.equivHomShift.symm (firstCocycle) := by
  change coneLift ≫
    Cocycle.equivHomShift.symm (-mappingCone.fst S'.f) = _
  rw [map_neg, Preadditive.comp_neg, ← Cocycle.equivHomShift_symm_precomp, coneLift_fst]

private theorem zeroBeforeFirst : P.complex.d 2 1 ≫ 𝟙 S.X₁ = 0 := by
  rw [show P.complex.d 2 1 = 0 from rfl, zero_comp]

set_option backward.isDefEq.respectTransparency false in
theorem presentation_extClass_signed :
    MathLibrary.HomologicalAlgebra.IntegerSmithTor.sequence_shortExact.extClass =
      -P.extMk (𝟙 S.X₁) 2 rfl zeroBeforeFirst := by
  letI := HasDerivedCategory.standard C
  let hS := MathLibrary.HomologicalAlgebra.IntegerSmithTor.sequence_shortExact
  let F : CochainComplex C ℤ ⥤ DerivedCategory C := DerivedCategory.Q
  let q := mappingCone.descShortComplex S'
  let d := (mappingCone.triangle S'.f).mor₃
  let p := Cocycle.equivHomShift.symm firstCocycle
  haveI : QuasiIso q := mappingCone.quasiIso_descShortComplex
    (hS.map_of_exact (HomologicalComplex.single C (ComplexShape.up ℤ) 0))
  haveI : IsIso (F.map q) := (DerivedCategory.isIso_Q_map_iff_quasiIso C q).2 inferInstance
  have hc : F.map coneLift ≫ F.map q = F.map P.π' := by
    rw [← F.map_comp, coneLift_desc]
  have hprefix : inv (F.map P.π') ≫ F.map coneLift = inv (F.map q) := by
    apply (cancel_mono (F.map q)).1
    rw [assoc, hc, IsIso.inv_hom_id, IsIso.inv_hom_id]
  have hproject : F.map coneLift ≫ F.map d = - F.map p := by
    rw [← F.map_comp]
    exact (congrArg F.map coneLift_mor₃).trans (F.map_neg (f := p))
  have hroof : inv (F.map q) ≫ F.map d = -(inv (F.map P.π') ≫ F.map p) := by
    rw [← hprefix, assoc, hproject, Preadditive.comp_neg]
  apply Abelian.Ext.ext
  rw [Abelian.Ext.neg_hom, ShortComplex.ShortExact.extClass_hom, ProjectiveResolution.extMk_hom]
  simp only [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, ShiftedHom.map]
  simp only [DerivedCategory.singleFunctorIsoCompQ, Iso.refl_hom, Iso.refl_inv,
    NatTrans.id_app, id_comp]
  dsimp [ShortComplex.ShortExact.singleδ, DerivedCategory.triangleOfSESδ]
  rw [assoc, assoc, assoc, DerivedCategory.singleFunctorsPostcompQIso_hom_hom,
    DerivedCategory.singleFunctorsPostcompQIso_inv_hom, NatTrans.id_app, id_comp, NatTrans.id_app]
  simp only [SingleFunctors.postcomp, Functor.comp_obj]
  unfold CochainComplex.singleFunctors
  let c₁ : Cocycle P.cochainComplex S'.X₁ 1 :=
    Cocycle.toSingleMk (firstComponent ≫ 𝟙 S.X₁) (by decide) (-2) (by decide) (by
      rw [P.cochainComplex_d (-2) (-1) 2 1 (by simp) (by simp),
        show P.complex.d 2 1 = 0 from rfl]
      simp)
  let p' := Cocycle.equivHomShift.symm c₁
  let Y := (DerivedCategory.singleFunctor C 0).obj S.X₁
  let tail := (CategoryTheory.shiftFunctor (DerivedCategory C) (↑(1 : ℕ) : ℤ)).map (𝟙 Y)
  have hc₁ : c₁ = firstCocycle := by
    unfold c₁ firstCocycle
    simp
  have hp : p' = p := congrArg Cocycle.equivHomShift.symm hc₁
  change inv (F.map q) ≫ F.map d ≫ (F.commShiftIso (1 : ℤ)).hom.app S'.X₁ ≫ tail =
    -(inv (F.map P.π') ≫ F.map p' ≫ (F.commShiftIso (1 : ℤ)).hom.app S'.X₁ ≫ tail)
  rw [hp]
  simpa only [assoc, Preadditive.neg_comp] using
    congrArg (fun m => m ≫ (F.commShiftIso (1 : ℤ)).hom.app S'.X₁ ≫ tail) hroof


end DerivedSign

set_option backward.isDefEq.respectTransparency false in
/-- The mapping-cone convention sends the pushed-out extension to the negative of the
cochain class given by the old relation row. -/
theorem extension_extClass_signed : extension_shortExact.extClass = -oldFunctionalClass := by
  rw [extension_extClass_pushforward, presentation_extClass_signed, Abelian.Ext.neg_comp,
    ProjectiveResolution.extMk_comp_mk₀]
  let j : (F₂ ⟶ N) → Abelian.Ext presented N 1 := fun f =>
    P.extMk f 2 rfl (by rw [show P.complex.d 2 1 = 0 from rfl, zero_comp])
  change -j (𝟙 S.X₁ ≫ oldFunctional) = -j oldFunctional
  exact congrArg (fun f => -j f) (Category.id_comp oldFunctional)

/-- Changing from the cone sign to the cochain sign recovers the displayed relation row. -/
theorem extension_extClass_cochain : -extension_shortExact.extClass = oldFunctionalClass := by
  rw [extension_extClass_signed]
  exact neg_neg _

theorem extension_extClass_ne_zero : extension_shortExact.extClass ≠ 0 := by
  rw [extension_extClass_signed]
  exact neg_ne_zero.mpr oldFunctionalClass_ne_zero

/-- The two signs give different classes for this particular extension. -/
theorem extension_extClass_ne_cochain : extension_shortExact.extClass ≠ oldFunctionalClass := by
  rw [extension_extClass_signed]
  intro h
  have hz : oldFunctionalClass + oldFunctionalClass = 0 := by
    calc
      _ = -oldFunctionalClass + oldFunctionalClass := congrArg (· + oldFunctionalClass) h.symm
      _ = 0 := neg_add_cancel _
  let z : ZMod 6 × ZMod 6 := (1, -2)
  have hz' : extRow N (z + z) = 0 := by
    rw [map_add]
    exact (congrArg₂ (· + ·) oldFunctionalClass_extRow.symm oldFunctionalClass_extRow.symm).trans hz
  obtain ⟨x, hx⟩ := (extRow_eq_zero_iff N _).1 hz'
  have hx₂ : (6 : ℤ) • (x.2 : ZMod 6) = (-2 : ZMod 6) + (-2) := congrArg Prod.snd hx
  exact (show ∀ x : ZMod 6, (6 : ℤ) • x ≠ (-2 : ZMod 6) + (-2) by decide) x.2 hx₂

end MathLibrary.HomologicalAlgebra.IntegerSmithPushout
