import MathLibrary.HomologicalAlgebra.IntegerSmithTor
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Hom and Ext of the integral Smith presentation

The row coordinates on the same two-term free resolution give the degree-zero
Hom group and the actual first Ext group. The chosen relation functional is
computed in the new coordinates.
-/

set_option autoImplicit false
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits MathLibrary.HomologicalAlgebra.IntegerSmithTor

namespace MathLibrary.HomologicalAlgebra.IntegerSmithExt

private abbrev F₂ := ModuleCat.of ℤ (ℤ × ℤ)

private def uBasis : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ) :=
  LinearEquiv.ofLinear _ _ U_squared U_squared

private def vBasis : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ) :=
  LinearEquiv.ofLinear _ _ V_Vinv Vinv_V

private def rowEvalLinear (B : ModuleCat ℤ) : ((ℤ × ℤ) →ₗ[ℤ] B) ≃+ B × B :=
  (LinearMap.coprodEquiv (R := ℤ) ℕ).symm.toAddEquiv.trans
    ((LinearMap.ringLmapEquivSelf ℤ ℕ B).toAddEquiv.prodCongr
      (LinearMap.ringLmapEquivSelf ℤ ℕ B).toAddEquiv)

/-- Generator rows are transported by the inverse of the target basis change U. -/
def generatorsEval (B : ModuleCat ℤ) : (F₂ ⟶ B) ≃+ B × B :=
  ModuleCat.homAddEquiv.trans ((uBasis.arrowCongrAddEquiv (LinearEquiv.refl ℤ B)).trans
    (rowEvalLinear B))

/-- Relation rows are transported by the source basis change V. -/
def relationsEval (B : ModuleCat ℤ) : (F₂ ⟶ B) ≃+ B × B :=
  ModuleCat.homAddEquiv.trans ((vBasis.symm.arrowCongrAddEquiv (LinearEquiv.refl ℤ B)).trans
    (rowEvalLinear B))

theorem generatorsEval_apply (B : ModuleCat ℤ) (f : F₂ ⟶ B) :
    generatorsEval B f = (f.hom (U ℤ (1, 0)), f.hom (U ℤ (0, 1))) := rfl

theorem relationsEval_apply (B : ModuleCat ℤ) (f : F₂ ⟶ B) :
    relationsEval B f = (f.hom (V ℤ (1, 0)), f.hom (V ℤ (0, 1))) := rfl

private theorem smith_preimages (x : ℤ × ℤ) : A ℤ (V ℤ x) = U ℤ (D ℤ x) := by
  apply uBasis.injective
  have h₁ : U ℤ (A ℤ (V ℤ x)) = D ℤ x := DFunLike.congr_fun (smith (B := ℤ)) x
  have h₂ : U ℤ (U ℤ (D ℤ x)) = D ℤ x := DFunLike.congr_fun (U_squared (B := ℤ)) (D ℤ x)
  exact h₁.trans h₂.symm

theorem relationDifferential (B : ModuleCat ℤ) (f : F₂ ⟶ B) :
    relationsEval B (sequence.f ≫ f) =
      ((2 : ℤ) • (generatorsEval B f).1, (6 : ℤ) • (generatorsEval B f).2) := by
  change (f.hom (A ℤ (V ℤ (1, 0))), f.hom (A ℤ (V ℤ (0, 1)))) =
    ((2 : ℤ) • f.hom (U ℤ (1, 0)), (6 : ℤ) • f.hom (U ℤ (0, 1)))
  rw [smith_preimages, smith_preimages]
  change (f.hom (U ℤ ((2 : ℤ) • ((1, 0) : ℤ × ℤ))),
    f.hom (U ℤ ((6 : ℤ) • ((0, 1) : ℤ × ℤ)))) = _
  have h₁ : f.hom (U ℤ ((2 : ℤ) • ((1, 0) : ℤ × ℤ))) =
      (2 : ℤ) • f.hom (U ℤ (1, 0)) := map_zsmul (f.hom.comp (U ℤ)).toAddMonoidHom (2 : ℤ) (1, 0)
  have h₂ : f.hom (U ℤ ((6 : ℤ) • ((0, 1) : ℤ × ℤ))) =
      (6 : ℤ) • f.hom (U ℤ (0, 1)) := map_zsmul (f.hom.comp (U ℤ)).toAddMonoidHom (6 : ℤ) (0, 1)
  exact congrArg₂ Prod.mk h₁ h₂

private noncomputable abbrev P := MathLibrary.HomologicalAlgebra.IntegerSmithTor.projectiveResolution

private theorem noDegreeTwoBoundary {B : ModuleCat ℤ} (f : P.complex.X 1 ⟶ B) :
    P.complex.d 2 1 ≫ f = 0 := by
  rw [show P.complex.d 2 1 = 0 from rfl, zero_comp]

/-- A row in the new relation coordinates, regarded as a class in degree one. -/
noncomputable def extRow (B : ModuleCat ℤ) :
    B × B →+ Abelian.Ext presented B 1 where
  toFun b := P.extMk (n := 1) ((relationsEval B).symm b) 2 rfl (noDegreeTwoBoundary _)
  map_zero' := by
    change P.extMk (n := 1) ((relationsEval B).symm 0) 2 rfl (noDegreeTwoBoundary _) = 0
    simp only [map_zero]
    exact P.extMk_zero (Y := B) (n := 1) 2 rfl
  map_add' x y := by
    change P.extMk (n := 1) ((relationsEval B).symm (x + y)) 2 rfl (noDegreeTwoBoundary _) = _
    simp only [map_add]
    exact (P.add_extMk (n := 1) ((relationsEval B).symm x) ((relationsEval B).symm y) 2 rfl
      (noDegreeTwoBoundary _) (noDegreeTwoBoundary _)).symm

theorem extRow_surjective (B : ModuleCat ℤ) : Function.Surjective (extRow B) := by
  intro e
  obtain ⟨f, hf, rfl⟩ := P.extMk_surjective e 2 rfl
  refine ⟨relationsEval B f, ?_⟩
  change P.extMk ((relationsEval B).symm (relationsEval B f)) 2 rfl (noDegreeTwoBoundary _) =
    P.extMk f 2 rfl hf
  simp

theorem extRow_eq_zero_iff (B : ModuleCat ℤ) (b : B × B) :
    extRow B b = 0 ↔ ∃ x : B × B, ((2 : ℤ) • x.1, (6 : ℤ) • x.2) = b := by
  change P.extMk (n := 1) ((relationsEval B).symm b) 2 rfl (noDegreeTwoBoundary _) = 0 ↔ _
  rw [P.extMk_eq_zero_iff  _ 2 rfl (noDegreeTwoBoundary _) 0 rfl]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨generatorsEval B f, ?_⟩
    have hd : sequence.f ≫ f = (relationsEval B).symm b := hf
    calc
      _ = relationsEval B (sequence.f ≫ f) := (relationDifferential B f).symm
      _ = relationsEval B ((relationsEval B).symm b) := congrArg (relationsEval B) hd
      _ = b := (relationsEval B).apply_symm_apply b
  · rintro ⟨x, hx⟩
    refine ⟨(generatorsEval B).symm x, (relationsEval B).injective ?_⟩
    change relationsEval B (sequence.f ≫ (generatorsEval B).symm x) = _
    rw [relationDifferential, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hx]

private abbrev multiplied (B : ModuleCat ℤ) (n : ℤ) : B →+ B :=
  n • AddMonoidHom.id B

private abbrev termQuotient (B : ModuleCat ℤ) (n : ℤ) :=
  B ⧸ (multiplied B n).range

private def rowsQuotient (B : ModuleCat ℤ) : B × B →+ termQuotient B 2 × termQuotient B 6 :=
  (QuotientAddGroup.mk' ((multiplied B 2).range)).prodMap
    (QuotientAddGroup.mk' ((multiplied B 6).range))

private theorem rowsQuotient_surjective (B : ModuleCat ℤ) :
    Function.Surjective (rowsQuotient B) := by
  rintro ⟨x, y⟩
  obtain ⟨p, hp⟩ := QuotientAddGroup.mk'_surjective ((multiplied B 2).range) x
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk'_surjective ((multiplied B 6).range) y
  exact ⟨(p, q), Prod.ext hp hq⟩

private theorem rows_same_ker (B : ModuleCat ℤ) :
    (extRow B).ker = (rowsQuotient B).ker := by
  ext b
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, extRow_eq_zero_iff]
  change (∃ x : B × B, ((2 : ℤ) • x.1, (6 : ℤ) • x.2) = b) ↔
    (QuotientAddGroup.mk' ((multiplied B 2).range) b.1,
      QuotientAddGroup.mk' ((multiplied B 6).range) b.2) = 0
  constructor
  · rintro ⟨x, rfl⟩
    exact Prod.ext
      ((QuotientAddGroup.eq_zero_iff _).2 ⟨x.1, rfl⟩)
      ((QuotientAddGroup.eq_zero_iff _).2 ⟨x.2, rfl⟩)
  · intro h
    obtain ⟨x, hx⟩ := (QuotientAddGroup.eq_zero_iff _).1 (congrArg Prod.fst h)
    obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff _).1 (congrArg Prod.snd h)
    exact ⟨(x, y), Prod.ext hx hy⟩

/-- Quotient the relation rows by precomposition with the presentation differential. -/
noncomputable def extCoordinate (B : ModuleCat ℤ) :
    Abelian.Ext presented B 1 ≃+ termQuotient B 2 × termQuotient B 6 :=
  (QuotientAddGroup.quotientKerEquivOfSurjective (extRow B) (extRow_surjective B)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (rows_same_ker B)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (rowsQuotient B) (rowsQuotient_surjective B)))

theorem extCoordinate_row (B : ModuleCat ℤ) (x : B × B) :
    extCoordinate B (extRow B x) = rowsQuotient B x := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective (extRow B) (extRow_surjective B)
  change ((QuotientAddGroup.quotientKerEquivOfSurjective (rowsQuotient B) (rowsQuotient_surjective B))
      ((QuotientAddGroup.quotientAddEquivOfEq (rows_same_ker B)) (e.symm (e x)))) = _
  rw [AddEquiv.symm_apply_apply]
  rfl

private abbrev N₆ := ModuleCat.of ℤ (ZMod 6)

def oldFunctional : F₂ ⟶ N₆ :=
  ModuleCat.ofHom ((LinearMap.toSpanSingleton ℤ (ZMod 6) 1).comp (LinearMap.fst ℤ ℤ ℤ))

theorem oldFunctional_old_coordinates : rowEvalLinear N₆ oldFunctional.hom = (1, 0) := by
  change ((oldFunctional.hom (1, 0), oldFunctional.hom (0, 1)) : ZMod 6 × ZMod 6) = _
  decide

theorem oldFunctional_new_coordinates : relationsEval N₆ oldFunctional = (1, -2) := by
  change ((oldFunctional.hom (V ℤ (1, 0)), oldFunctional.hom (V ℤ (0, 1))) : ZMod 6 × ZMod 6) = _
  decide

noncomputable def oldFunctionalClass : Abelian.Ext presented N₆ 1 :=
  P.extMk (n := 1) oldFunctional 2 rfl (noDegreeTwoBoundary oldFunctional)

theorem oldFunctionalClass_extRow : oldFunctionalClass = extRow N₆ (1, -2) := by
  rw [← oldFunctional_new_coordinates]
  change P.extMk oldFunctional 2 rfl (noDegreeTwoBoundary _) =
    P.extMk ((relationsEval N₆).symm (relationsEval N₆ oldFunctional)) 2 rfl (noDegreeTwoBoundary _)
  simp

theorem oldFunctionalClass_coordinate :
    extCoordinate N₆ oldFunctionalClass = rowsQuotient N₆ (1, -2) := by
  rw [oldFunctionalClass_extRow, extCoordinate_row]

theorem oldFunctionalClass_ne_zero : oldFunctionalClass ≠ 0 := by
  rw [oldFunctionalClass_extRow]
  intro h
  obtain ⟨x, hx⟩ := (extRow_eq_zero_iff N₆ _).1 h
  have h₁ : (2 : ℤ) • x.1 = (1 : ZMod 6) := congrArg Prod.fst hx
  exact (show ∀ z : ZMod 6, (2 : ℤ) • z ≠ 1 by decide) x.1 h₁

private def diagonalRow (B : ModuleCat ℤ) : B × B →+ B × B :=
  (multiplied B 2).prodMap (multiplied B 6)

set_option backward.isDefEq.respectTransparency false in
private def homToDiagonalKernel (B : ModuleCat ℤ) : (presented ⟶ B) →+ (diagonalRow B).ker where
  toFun f := ⟨generatorsEval B (sequence.g ≫ f), by
    have hz : sequence.f ≫ sequence.g ≫ f = 0 := by rw [← assoc, sequence.zero, zero_comp]
    change ((2 : ℤ) • (generatorsEval B (sequence.g ≫ f)).1,
      (6 : ℤ) • (generatorsEval B (sequence.g ≫ f)).2) = 0
    rw [← relationDifferential, hz, map_zero]⟩
  map_zero' := Subtype.ext (by
    change generatorsEval B (sequence.g ≫ 0) = 0
    rw [comp_zero, map_zero])
  map_add' f g := Subtype.ext (by
    change generatorsEval B (sequence.g ≫ (f + g)) =
      generatorsEval B (sequence.g ≫ f) + generatorsEval B (sequence.g ≫ g)
    rw [Preadditive.comp_add, map_add])

private theorem homToDiagonalKernel_injective (B : ModuleCat ℤ) :
    Function.Injective (homToDiagonalKernel B) := by
  intro f g h
  haveI : Epi sequence.g := sequence_shortExact.epi_g
  apply (cancel_epi sequence.g).1
  exact (generatorsEval B).injective (congrArg Subtype.val h)

set_option backward.isDefEq.respectTransparency false in
private theorem homToDiagonalKernel_surjective (B : ModuleCat ℤ) :
    Function.Surjective (homToDiagonalKernel B) := by
  rintro ⟨x, hx⟩
  let f := (generatorsEval B).symm x
  have hf : sequence.f ≫ f = 0 := by
    apply (relationsEval B).injective
    rw [map_zero, relationDifferential]
    have hh := (generatorsEval B).apply_symm_apply x
    change generatorsEval B f = x at hh
    rw [hh]
    exact hx
  have hAnn : (A ℤ).range ≤ LinearMap.ker f.hom := by
    intro y hy
    obtain ⟨t, rfl⟩ := hy
    exact congrArg (fun u : F₂ ⟶ B => u.hom t) hf
  let g : presented ⟶ B := ModuleCat.ofHom ((A ℤ).range.liftQ f.hom hAnn)
  have hg : sequence.g ≫ g = f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    exact (A ℤ).range.liftQ_apply f.hom (h := hAnn) t
  refine ⟨g, Subtype.ext ?_⟩
  change generatorsEval B (sequence.g ≫ g) = x
  rw [hg]
  exact (generatorsEval B).apply_symm_apply x

private def diagonalKernelFactors (B : ModuleCat ℤ) :
    (diagonalRow B).ker ≃+ ((multiplied B 2).ker × (multiplied B 6).ker) where
  toFun x := (⟨x.val.1, congrArg Prod.fst x.property⟩, ⟨x.val.2, congrArg Prod.snd x.property⟩)
  invFun x := ⟨(x.1, x.2), Prod.ext x.1.property x.2.property⟩
  left_inv _ := Subtype.ext (Prod.eta _)
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_add' _ _ := rfl

/-- A map out of the presentation cokernel is a generator row killed by the differential. -/
noncomputable def homCoordinate (B : ModuleCat ℤ) :
    (presented ⟶ B) ≃+ ((multiplied B 2).ker × (multiplied B 6).ker) :=
  (AddEquiv.ofBijective (homToDiagonalKernel B)
    ⟨homToDiagonalKernel_injective B, homToDiagonalKernel_surjective B⟩).trans
    (diagonalKernelFactors B)

theorem homCoordinate_on_generators (B : ModuleCat ℤ) (f : presented ⟶ B) :
    ((homCoordinate B f).1.val, (homCoordinate B f).2.val) =
      generatorsEval B (sequence.g ≫ f) := by
  exact Prod.eta _

theorem extRow_boundary (B : ModuleCat ℤ) (f : F₂ ⟶ B) :
    extRow B (relationsEval B (sequence.f ≫ f)) = 0 :=
  (extRow_eq_zero_iff B _).2 ⟨generatorsEval B f, (relationDifferential B f).symm⟩

set_option backward.isDefEq.respectTransparency false in
theorem extRow_add_boundary (B : ModuleCat ℤ) (f g : F₂ ⟶ B) :
    extRow B (relationsEval B (f + (sequence.f ≫ g : F₂ ⟶ B))) =
      extRow B (relationsEval B f) := by
  rw [map_add, map_add, extRow_boundary, add_zero]

end MathLibrary.HomologicalAlgebra.IntegerSmithExt
