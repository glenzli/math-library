import MathLibrary.HomologicalAlgebra.CyclicModules
import Mathlib.CategoryTheory.Abelian.Projective.Ext

set_option autoImplicit false
open CategoryTheory CategoryTheory.Category
open CategoryTheory.Abelian CategoryTheory.Limits
open HomologicalComplex CochainComplex.HomComplex

namespace MathLibrary.HomologicalAlgebra.CyclicDerivedRoofs

abbrev C := ModuleCat.{0} ℤ
abbrev Z := ModuleCat.of ℤ ℤ
abbrev A (m : ℕ) := ModuleCat.of ℤ (ZMod m)

noncomputable def P (m : ℕ) (hm : m ≠ 0) : ProjectiveResolution (A m) := by
  let S := cyclicIntegerSequence m
  letI : Projective S.X₁ := by change Projective Z; infer_instance
  letI : Projective S.X₂ := by change Projective Z; infer_instance
  exact twoTermProjectiveResolution S (cyclicIntegerSequence_shortExact hm)

theorem P_d (m : ℕ) (hm : m ≠ 0) : (P m hm).complex.d 1 0 = (cyclicIntegerSequence m).f := rfl
theorem P_d₂₁ (m : ℕ) (hm : m ≠ 0) : (P m hm).complex.d 2 1 = 0 := rfl

/-- Evaluation at the integral generator identifies maps from either free term with residues. -/
noncomputable def ev (n : ℕ) : (Z ⟶ A n) ≃+ ZMod n :=
  ModuleCat.homAddEquiv.trans (LinearMap.ringLmapEquivSelf ℤ ℕ (A n)).toAddEquiv

theorem ev_apply (n : ℕ) (u : Z ⟶ A n) : ev n u = u 1 := rfl

noncomputable def rep (n : ℕ) (a : ZMod n) : Z ⟶ A n := (ev n).symm a

theorem rep_apply (n : ℕ) (a : ZMod n) : rep n a 1 = a := (ev n).apply_symm_apply a

theorem eval_precomp (m n : ℕ) (u : Z ⟶ A n) :
    ev n ((cyclicIntegerSequence m).f ≫ u) = (m : ℤ) • ev n u := by
  change u.hom ((m : ℤ) • (1 : ℤ)) = (m : ℤ) • u.hom 1
  exact map_zsmul u.hom.toAddMonoidHom _ _

/-- The actual Ext class associated to the map in degree one of the free resolution. -/
noncomputable def roofClass (m n : ℕ) (hm : m ≠ 0) (a : ZMod n) : Ext (A m) (A n) 1 :=
  (P m hm).extMk (rep n a) 2 rfl (by rw [P_d₂₁,zero_comp])

/-- Its actual degree-one cocycle, with cochain source degree -1 and target degree zero. -/
noncomputable def roofCocycle (m n : ℕ) (hm : m ≠ 0) (a : ZMod n) :
    Cocycle (P m hm).cochainComplex ((CochainComplex.singleFunctor C 0).obj (A n)) 1 :=
  Cocycle.toSingleMk (((P m hm).cochainComplexXIso (-1) 1 rfl).hom ≫ rep n a)
    (by decide) (-2) (by decide) (by
      rw [(P m hm).cochainComplex_d (-2) (-1) 2 1 rfl rfl]
      simp [P_d₂₁])

/-- The actual chain map from the free resolution into the shifted single complex. -/
noncomputable def roofChain (m n : ℕ) (hm : m ≠ 0) (a : ZMod n) :
    (P m hm).cochainComplex ⟶ ((CochainComplex.singleFunctor C 0).obj (A n))⟦(1 : ℤ)⟧ :=
  Cocycle.equivHomShift.symm (roofCocycle m n hm a)

theorem roofCocycle_component (m n : ℕ) (hm : m ≠ 0) (a : ZMod n) :
    (roofCocycle m n hm a).1.v (-1) 0 (by decide) =
      ((P m hm).cochainComplexXIso (-1) 1 rfl).hom ≫ rep n a ≫
        (singleObjXSelf (ComplexShape.up ℤ) 0 (A n)).inv := by
  simp [roofCocycle,Category.assoc]

theorem roofCocycle_other (m n : ℕ) (hm : m ≠ 0) (a : ZMod n) (i j : ℤ)
    (hij : i + 1 = j) (hi : i ≠ -1) : (roofCocycle m n hm a).1.v i j hij = 0 :=
  Cochain.toSingleMk_v_eq_zero _ (by decide) _ _ hij hi

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem roofClass_cocycle (m n : ℕ) (hm : m ≠ 0) (a : ZMod n) :
    (P m hm).extEquivCohomologyClass (roofClass m n hm a) =
      CohomologyClass.mk (roofCocycle m n hm a) := by
  unfold roofClass roofCocycle
  rw [(P m hm).extEquivCohomologyClass_extMk]
  rfl

/-- Every true Ext class is represented by an actual integer generator image. -/
theorem roofClass_surjective (m n : ℕ) (hm : m ≠ 0) :
    Function.Surjective (roofClass m n hm) := by
  intro x
  obtain ⟨f,hf,rfl⟩ := (P m hm).extMk_surjective x 2 rfl
  refine ⟨ev n f,?_⟩
  have h : rep n (ev n f) = f := (ev n).symm_apply_apply f
  simp only [roofClass,h]

/-- The exact representative relation: equality modulo a change m·b. -/
theorem roofClass_eq_iff (m n : ℕ) (hm : m ≠ 0) (a a' : ZMod n) :
    roofClass m n hm a = roofClass m n hm a' ↔ ∃ b : ZMod n, (m : ℤ) • b = a-a' := by
  have hf (u : Z ⟶ A n) : (P m hm).complex.d 2 1 ≫ u = 0 := by rw [P_d₂₁,zero_comp]
  rw [← sub_eq_zero]
  change (P m hm).extMk (rep n a) 2 rfl (hf _) -
    (P m hm).extMk (rep n a') 2 rfl (hf _) = 0 ↔ _
  rw [(P m hm).sub_extMk,(P m hm).extMk_eq_zero_iff _ 2 rfl _ 0 rfl]
  have hr : ev n (rep n a - rep n a') = a - a' := by
    exact (map_sub (ev n) _ _).trans (congrArg₂ (· - ·)
      ((ev n).apply_symm_apply a) ((ev n).apply_symm_apply a'))
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨ev n u,?_⟩
    rw [P_d] at hu
    have h := congrArg (ev n) hu
    exact (eval_precomp m n u).symm.trans (h.trans hr)
  · rintro ⟨b,hb⟩
    refine ⟨rep n b,?_⟩
    rw [P_d]
    apply (ev n).injective
    exact (eval_precomp m n (rep n b)).trans
      ((congrArg ((m:ℤ) • ·) ((ev n).apply_symm_apply b)).trans (hb.trans hr.symm))

/-- These are actual chain homotopies, not a weaker equal-cohomology relation. -/
theorem roofChain_homotopy_iff (m n : ℕ) (hm : m ≠ 0) (a a' : ZMod n) :
    Nonempty (Homotopy (roofChain m n hm a) (roofChain m n hm a')) ↔
      ∃ b : ZMod n, (m : ℤ) • b = a-a' := by
  let e : CohomologyClass (P m hm).cochainComplex ((CochainComplex.singleFunctor C 0).obj (A n)) 1 ≃+
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj (P m hm).cochainComplex ⟶
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj (((CochainComplex.singleFunctor C 0).obj (A n))⟦(1:ℤ)⟧)) :=
    CohomologyClass.homAddEquiv
  have eq (u : ZMod n) :
      e ((P m hm).extEquivCohomologyClass (roofClass m n hm u)) =
        (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (roofChain m n hm u) := by
    rw [roofClass_cocycle]
    rfl
  rw [← roofClass_eq_iff m n hm]
  constructor
  · rintro ⟨h⟩
    apply (P m hm).extEquivCohomologyClass.injective
    apply e.injective
    rw [eq,eq]
    exact HomotopyCategory.eq_of_homotopy _ _ h
  · intro h
    have he := congrArg (fun u => e ((P m hm).extEquivCohomologyClass u)) h
    change e ((P m hm).extEquivCohomologyClass (roofClass m n hm a)) =
      e ((P m hm).extEquivCohomologyClass (roofClass m n hm a')) at he
    rw [eq,eq] at he
    exact ⟨HomotopyCategory.homotopyOfEq _ _ he⟩

/-- Any actual homotopy between the roof chain maps has at most the component
from source degree zero to target degree -1. -/
theorem homotopy_zero_except (m n : ℕ) (hm : m ≠ 0) (a a' : ZMod n)
    (h : Homotopy (roofChain m n hm a) (roofChain m n hm a'))
    (i j : ℤ) (hij : i ≠ 0 ∨ j ≠ -1) : h.hom i j = 0 := by
  by_cases hj : j = -1
  · subst j
    apply h.zero
    change -1 + 1 ≠ i
    omega
  · let S := (CochainComplex.singleFunctor C 0).obj (A n)
    have hz : IsZero ((S⟦(1:ℤ)⟧).X j) :=
      (isZero_single_obj_X (ComplexShape.up ℤ) 0 (A n) (j+1) (by omega)).of_iso
        (S.shiftFunctorObjXIso 1 j (j+1) rfl)
    exact hz.eq_of_tgt _ _

attribute [local instance] HasDerivedCategory.standard

noncomputable instance augmentation_isIso (m : ℕ) (hm : m ≠ 0) :
    IsIso (DerivedCategory.Q.map (P m hm).π') :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso C _).2 (by infer_instance)

/-- True morphisms in the derived category from A[m] concentrated in degree zero
to A[n] shifted by one. -/
abbrev DerivedHom (m n : ℕ) := ShiftedHom ((DerivedCategory.singleFunctor C 0).obj (A m))
  ((DerivedCategory.singleFunctor C 0).obj (A n)) (1 : ℤ)

noncomputable def roof (m n : ℕ) (hm : m ≠ 0) (a : ZMod n) : DerivedHom m n :=
  Abelian.Ext.homEquiv (roofClass m n hm a)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The actual roof formula: invert the augmentation, apply the actual chain map,
then identify the shifted target single object. -/
theorem roof_formula (m n : ℕ) (hm : m ≠ 0) (a : ZMod n) :
    roof m n hm a =
      (ShiftedHom.mk₀ _ rfl ((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app (A m) ≫
        inv (DerivedCategory.Q.map (P m hm).π'))).comp
        ((ShiftedHom.map (roofChain m n hm a) DerivedCategory.Q).comp
          (.mk₀ _ rfl ((DerivedCategory.singleFunctorIsoCompQ C 0).inv.app (A n)))
            (zero_add _)) (add_zero _) := by
  change (roofClass m n hm a).hom = _
  unfold roofClass roofChain roofCocycle
  rw [(P m hm).extMk_hom]
  rfl

theorem roof_surjective (m n : ℕ) (hm : m ≠ 0) : Function.Surjective (roof m n hm) :=
  Abelian.Ext.homEquiv.surjective.comp (roofClass_surjective m n hm)

theorem roof_eq_iff (m n : ℕ) (hm : m ≠ 0) (a a' : ZMod n) :
    roof m n hm a = roof m n hm a' ↔ ∃ b : ZMod n, (m : ℤ) • b = a-a' :=
  (Abelian.Ext.homEquiv.injective.eq_iff).trans (roofClass_eq_iff m n hm a a')

/-- Actual additive group of derived morphisms computed using the existing
verified cyclic Ext quotient equivalence. -/
noncomputable def derivedHomGcd (m n : ℕ) (hm : m ≠ 0) :
    DerivedHom m n ≃+ ZMod (m.gcd n) :=
  Abelian.Ext.homAddEquiv.symm.trans (zmod_ext_one_gcd m n hm)

end MathLibrary.HomologicalAlgebra.CyclicDerivedRoofs
