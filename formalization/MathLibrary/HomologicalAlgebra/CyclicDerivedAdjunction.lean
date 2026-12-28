import MathLibrary.HomologicalAlgebra.CyclicExtConnecting
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex ZeroObject
open scoped TensorProduct

namespace MathLibrary.HomologicalAlgebra.CyclicDerivedAdjunction

local notation "A" => ModuleCat ℤ
local notation "K" => CochainComplex A ℤ
local notation "Z" => ModuleCat.of ℤ ℤ
abbrev S (p : ℕ) := ModuleCat.of ℤ (ZMod p)

noncomputable def resolution (p : ℕ) (hp : p ≠ 0) : ProjectiveResolution (S p) := by
  let T := cyclicIntegerSequence p
  letI : Projective T.X₁ := by change Projective Z; infer_instance
  letI : Projective T.X₂ := by change Projective Z; infer_instance
  exact twoTermProjectiveResolution T (cyclicIntegerSequence_shortExact hp)

noncomputable abbrev P (p : ℕ) (hp : p ≠ 0) := (resolution p hp).cochainComplex

theorem P_KProjective (p : ℕ) (hp : p ≠ 0) : (P p hp).IsKProjective :=
  CochainComplex.isKProjective_of_projective _ 0

theorem P_quasiIso (p : ℕ) (hp : p ≠ 0) : QuasiIso (resolution p hp).π' := inferInstance

noncomputable def Pzero (p : ℕ) (hp : p ≠ 0) : (P p hp).X 0 ≅ Z :=
  (resolution p hp).cochainComplexXIso 0 0

noncomputable def Pneg (p : ℕ) (hp : p ≠ 0) : (P p hp).X (-1) ≅ Z :=
  (resolution p hp).cochainComplexXIso (-1) 1

theorem Poutside (p : ℕ) (hp : p ≠ 0) (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ -1) :
    IsZero ((P p hp).X i) := by
  by_cases hi : i ≤ 0
  · let j : ℕ := (-i).toNat
    have hj : -(j:ℤ) = i := by dsimp [j]; omega
    have h2 : j ≥ 2 := by dsimp [j]; omega
    have hz : IsZero ((resolution p hp).complex.X j) := by
      obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le h2
      rw [hb,Nat.add_comm]
      change IsZero (0 : A)
      exact isZero_zero _
    exact hz.of_iso ((resolution p hp).cochainComplexXIso i j hj)
  · exact (P p hp).isZero_of_isStrictlyLE 0 i (by omega)

theorem Pd (p : ℕ) (hp : p ≠ 0) :
    (P p hp).d (-1) 0 ≫ (Pzero p hp).hom =
      (Pneg p hp).hom ≫ ModuleCat.ofHom ((p:ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := by
  rw [(resolution p hp).cochainComplex_d (-1) 0 1 0]
  change (Pneg p hp).hom ≫ (cyclicIntegerSequence p).f ≫ (Pzero p hp).inv ≫
    (Pzero p hp).hom = _
  rw [Iso.inv_hom_id,comp_id]
  rfl

/-- The actual projective-resolution derived tensor model, tensoring the
zero-concentrated residue module with the chosen free replacement. -/
noncomputable def tensorModel (p : ℕ) (hp : p ≠ 0) : K :=
  ((tensorLeft (S p)).mapHomologicalComplex (ComplexShape.up ℤ)).obj (P p hp)

noncomputable def tensorUnit (p : ℕ) : (tensorLeft (S p)).obj Z ≅ S p :=
  (TensorProduct.rid ℤ (ZMod p)).toModuleIso

noncomputable def tensorZero (p : ℕ) (hp : p ≠ 0) : (tensorModel p hp).X 0 ≅ S p :=
  (tensorLeft (S p)).mapIso (Pzero p hp) ≪≫ tensorUnit p

noncomputable def tensorNeg (p : ℕ) (hp : p ≠ 0) : (tensorModel p hp).X (-1) ≅ S p :=
  (tensorLeft (S p)).mapIso (Pneg p hp) ≪≫ tensorUnit p

theorem tensorOutside (p : ℕ) (hp : p ≠ 0) (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ -1) :
    IsZero ((tensorModel p hp).X i) :=
  (tensorLeft (S p)).map_isZero (Poutside p hp i h0 h1)

theorem tensorMultiplicationZero (p : ℕ) :
    (tensorLeft (S p)).map (ModuleCat.ofHom ((p:ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))) = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  change (a ⊗ₜ[ℤ] ((p:ℤ)*b) : ZMod p ⊗[ℤ] ℤ) = 0
  rw [← smul_eq_mul,← TensorProduct.smul_tmul,zsmul_eq_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,TensorProduct.zero_tmul]

theorem tensorDifferentialZero (p : ℕ) (hp : p ≠ 0) (i j : ℤ) :
    (tensorModel p hp).d i j = 0 := by
  by_cases hi : i = -1
  · subst i
    by_cases hj : j = 0
    · subst j
      change (tensorLeft (S p)).map ((P p hp).d (-1) 0) = 0
      apply (cancel_mono ((tensorLeft (S p)).mapIso (Pzero p hp)).hom).1
      change (tensorLeft (S p)).map ((P p hp).d (-1) 0) ≫ (tensorLeft (S p)).map (Pzero p hp).hom = 0 ≫ _
      rw [← Functor.map_comp,Pd,Functor.map_comp,tensorMultiplicationZero,comp_zero,zero_comp]
    · by_cases hj' : j = -1
      · subst j; exact (tensorModel p hp).shape (-1) (-1) (by decide)
      · exact (tensorOutside p hp j hj hj').eq_of_tgt _ _
  · by_cases hi0 : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j; exact (tensorModel p hp).shape 0 0 (by decide)
      · by_cases hj' : j = -1
        · subst j; exact (tensorModel p hp).shape 0 (-1) (by decide)
        · exact (tensorOutside p hp j hj hj').eq_of_tgt _ _
    · exact (tensorOutside p hp i hi0 hi).eq_of_src _ _

noncomputable abbrev singleTerm (p : ℕ) (i : ℤ) : K :=
  (CochainComplex.singleFunctor A i).obj (S p)

theorem splitDifferentialZero (p : ℕ) (i j : ℤ) :
    (singleTerm p (-1) ⊞ singleTerm p 0).d i j = 0 := by
  apply HomologicalComplex.biprodX_ext_from
  · rw [(biprod.inl : singleTerm p (-1) ⟶ _).comm, show (singleTerm p (-1)).d i j = 0 from rfl,zero_comp,comp_zero]
  · rw [(biprod.inr : singleTerm p 0 ⟶ _).comm, show (singleTerm p 0).d i j = 0 from rfl,zero_comp,comp_zero]

/-- Actual split model for the derived tensor, with two single complexes. -/
noncomputable def tensorSplit (p : ℕ) (hp : p ≠ 0) :
    tensorModel p hp ≅ singleTerm p (-1) ⊞ singleTerm p 0 :=
  HomologicalComplex.Hom.isoOfComponents (fun i =>
    if h : i = -1 then by
      subst i
      exact tensorNeg p hp ≪≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) (S p)).symm ≪≫
        (isoBiprodZero (isZero_single_obj_X (ComplexShape.up ℤ) 0 (S p) (-1) (by decide))) ≪≫
        (HomologicalComplex.biprodXIso _ _ (-1)).symm
    else if h' : i = 0 then by
      subst i
      exact tensorZero p hp ≪≫ (singleObjXSelf (ComplexShape.up ℤ) 0 (S p)).symm ≪≫
        (isoZeroBiprod (isZero_single_obj_X (ComplexShape.up ℤ) (-1) (S p) 0 (by decide))) ≪≫
        (HomologicalComplex.biprodXIso _ _ 0).symm
    else by
      refine (tensorOutside p hp i h' h).iso ?_
      apply IsZero.of_iso _ (HomologicalComplex.biprodXIso _ _ i)
      exact (biprod_isZero_iff _ _).2 ⟨isZero_single_obj_X _ (-1) _ i h,isZero_single_obj_X _ 0 _ i h'⟩)
    (by intro i j hij; rw [tensorDifferentialZero,splitDifferentialZero,zero_comp,comp_zero])



section HomModel

open CochainComplex.HomComplex
noncomputable abbrev integralTarget : K := (CochainComplex.singleFunctor A 0).obj Z

/-- The literal module-valued complex of homomorphisms from the bounded
projective replacement to Z[0], with Mathlib's genuine cochain differential. -/
noncomputable def dualModel (p : ℕ) (hp : p ≠ 0) : K where
  X n := ModuleCat.of ℤ (Cochain (P p hp) integralTarget n)
  d n m := ModuleCat.ofHom (δ_hom ℤ (P p hp) integralTarget n m)
  shape n m hn := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact δ_shape n m hn z
  d_comp_d' n m k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact δ_δ n m k z

noncomputable def precompAddEquiv {C : Type*} [Category C] [Preadditive C]
    {U V W : C} (e : U ≅ V) : (U ⟶ W) ≃+ (V ⟶ W) where
  toFun f := e.inv ≫ f
  invFun f := e.hom ≫ f
  left_inv f := by dsimp; rw [← assoc,e.hom_inv_id,id_comp]
  right_inv f := by dsimp; rw [← assoc,e.inv_hom_id,id_comp]
  map_add' f g := by rw [Preadditive.comp_add]

noncomputable def postcompAddEquiv {C : Type*} [Category C] [Preadditive C]
    {U V W : C} (e : V ≅ W) : (U ⟶ V) ≃+ (U ⟶ W) where
  toFun f := f ≫ e.hom
  invFun f := f ≫ e.inv
  left_inv f := by dsimp; rw [assoc,e.hom_inv_id,comp_id]
  right_inv f := by dsimp; rw [assoc,e.inv_hom_id,comp_id]
  map_add' f g := by rw [Preadditive.add_comp]

noncomputable def dualCoordinate (p : ℕ) (hp : p ≠ 0) (n : ℤ)
    (e : (P p hp).X (-n) ≅ Z) : (dualModel p hp).X n ≃+ ℤ :=
  (Cochain.toSingleEquiv (p := -n) (q := 0) (n := n) (by omega) :
    Cochain (P p hp) integralTarget n ≃+ ((P p hp).X (-n) ⟶ Z)).trans
    ((precompAddEquiv e).trans
      (ModuleCat.homAddEquiv.trans (LinearMap.ringLmapEquivSelf ℤ ℕ ℤ).toAddEquiv))

noncomputable def dualZero (p : ℕ) (hp : p ≠ 0) : (dualModel p hp).X 0 ≅ Z :=
  (dualCoordinate p hp 0 (Pzero p hp)).toIntLinearEquiv.toModuleIso

noncomputable def dualOne (p : ℕ) (hp : p ≠ 0) : (dualModel p hp).X 1 ≅ Z :=
  (dualCoordinate p hp 1 (Pneg p hp)).toIntLinearEquiv.toModuleIso

theorem dualOutside (p : ℕ) (hp : p ≠ 0) (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    IsZero ((dualModel p hp).X i) := by
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change z = (0 : Cochain (P p hp) integralTarget i)
  apply (Cochain.toSingleEquiv (p := -i) (q := 0) (n := i) (by omega) :
    Cochain (P p hp) integralTarget i ≃+ ((P p hp).X (-i) ⟶ Z)).injective
  exact (Poutside p hp (-i) (by omega) (by omega)).eq_of_src _ _

theorem dualCoordinate_single (p : ℕ) (hp : p ≠ 0) (n : ℤ)
    (e : (P p hp).X (-n) ≅ Z) (f : (P p hp).X (-n) ⟶ Z) :
    dualCoordinate p hp n e (Cochain.toSingleMk f (by omega : -n+n=0)) =
      (e.inv ≫ f).hom 1 := by
  unfold dualCoordinate
  rw [AddEquiv.trans_apply]
  have h := Cochain.toSingleEquiv_toSingleMk f (by omega : -n+n=0)
  convert congrArg ((precompAddEquiv e).trans
    (ModuleCat.homAddEquiv.trans (LinearMap.ringLmapEquivSelf ℤ ℕ ℤ).toAddEquiv)) h using 1

theorem dual_d_formula (p : ℕ) (hp : p ≠ 0) :
    (dualModel p hp).d 0 1 ≫ (dualOne p hp).hom =
      (dualZero p hp).hom ≫ ModuleCat.ofHom (-(p:ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨f,rfl⟩ := Cochain.toSingleMk_surjective z 0 (by decide : (0:ℤ)+0=0)
  change dualCoordinate p hp 1 (Pneg p hp) (δ 0 1 (Cochain.toSingleMk f (by decide : (0:ℤ)+0=0))) =
    -(p:ℤ) * dualCoordinate p hp 0 (Pzero p hp) (Cochain.toSingleMk f (by decide : (0:ℤ)+0=0))
  rw [Cochain.δ_toSingleMk f _ 1 (-1) (by decide)]
  simp only [Int.negOnePow_one,Units.neg_smul,one_smul,map_neg]
  rw [dualCoordinate_single,dualCoordinate_single]
  have he : (Pneg p hp).inv ≫ (P p hp).d (-1) 0 =
      ModuleCat.ofHom ((p:ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ≫ (Pzero p hp).inv := by
    apply (cancel_mono (Pzero p hp).hom).1
    rw [assoc,Pd,← assoc,Iso.inv_hom_id,id_comp,assoc,Iso.inv_hom_id,comp_id]
  rw [← assoc,he,assoc]
  change -((Pzero p hp).inv ≫ f).hom ((p:ℤ)*1) = _
  rw [mul_one]
  have hh : (p:ℤ) = (p:ℤ) • (1:ℤ) := by simp
  conv_lhs => rw [hh,map_zsmul]
  rw [zsmul_eq_mul]
  norm_cast
  rw [neg_mul]
  rfl

noncomputable abbrev shiftedResolution (p : ℕ) (hp : p ≠ 0) : K := (P p hp)⟦(-1:ℤ)⟧

noncomputable def shiftedZero (p : ℕ) (hp : p ≠ 0) :
    (shiftedResolution p hp).X 0 ≅ Z :=
  (P p hp).shiftFunctorObjXIso (-1) 0 (-1) (by decide) ≪≫ Pneg p hp

noncomputable def shiftedOne (p : ℕ) (hp : p ≠ 0) :
    (shiftedResolution p hp).X 1 ≅ Z :=
  (P p hp).shiftFunctorObjXIso (-1) 1 0 (by decide) ≪≫ Pzero p hp

theorem shiftedOutside (p : ℕ) (hp : p ≠ 0) (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    IsZero ((shiftedResolution p hp).X i) :=
  (Poutside p hp (i-1) (by omega) (by omega)).of_iso
    ((P p hp).shiftFunctorObjXIso (-1) i (i-1) (by omega))

theorem shifted_d_formula (p : ℕ) (hp : p ≠ 0) :
    (shiftedResolution p hp).d 0 1 ≫ (shiftedOne p hp).hom =
      (shiftedZero p hp).hom ≫ ModuleCat.ofHom (-(p:ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := by
  change ((-1:ℤ).negOnePow • (P p hp).d (-1) 0) ≫ (Pzero p hp).hom =
    (Pneg p hp).hom ≫ ModuleCat.ofHom (-(p:ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
  simp only [Int.negOnePow_neg,Int.negOnePow_one,Units.neg_smul,one_smul]
  rw [Preadditive.neg_comp,Pd,← Preadditive.comp_neg]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp

noncomputable def dualComponent (p : ℕ) (hp : p ≠ 0) (i : ℤ) :
    (dualModel p hp).X i ≅ (shiftedResolution p hp).X i :=
  if hi : i=0 then by subst i; exact dualZero p hp ≪≫ (shiftedZero p hp).symm
  else if hi' : i=1 then by subst i; exact dualOne p hp ≪≫ (shiftedOne p hp).symm
  else (dualOutside p hp i hi hi').iso (shiftedOutside p hp i hi hi')

/-- The actual derived internal Hom model is the actual shifted free
resolution, including the sign on the differential. -/
noncomputable def dualSplit (p : ℕ) (hp : p ≠ 0) :
    dualModel p hp ≅ shiftedResolution p hp :=
  HomologicalComplex.Hom.isoOfComponents (dualComponent p hp) (by
    intro i j hij
    by_cases hi : i=0
    · subst i
      have hj : j=1 := by simpa [ComplexShape.up_Rel,eq_comm] using hij
      subst j
      apply (cancel_mono (shiftedOne p hp).hom).1
      change (dualZero p hp).hom ≫ (shiftedZero p hp).inv ≫
        (shiftedResolution p hp).d 0 1 ≫ (shiftedOne p hp).hom =
        (dualModel p hp).d 0 1 ≫ (dualOne p hp).hom ≫ (shiftedOne p hp).inv ≫ (shiftedOne p hp).hom
      rw [shifted_d_formula,Iso.inv_hom_id_assoc,Iso.inv_hom_id,comp_id,dual_d_formula]
    · by_cases hi' : i=1
      · subst i
        have hj : j=2 := by simpa [ComplexShape.up_Rel,eq_comm] using hij
        subst j
        exact (shiftedOutside p hp 2 (by decide) (by decide)).eq_of_tgt _ _
      · exact (dualOutside p hp i hi hi').eq_of_src _ _)

end HomModel

section DerivedCalculation

attribute [local instance] HasDerivedCategory.standard
local notation "D" => DerivedCategory A
noncomputable abbrev sd (p : ℕ) : D := (DerivedCategory.singleFunctor A 0).obj (S p)
noncomputable abbrev zd : D := (DerivedCategory.singleFunctor A 0).obj Z
noncomputable abbrev tensorD (p : ℕ) (hp : p ≠ 0) : D := DerivedCategory.Q.obj (tensorModel p hp)
noncomputable abbrev dualD (p : ℕ) (hp : p ≠ 0) : D := DerivedCategory.Q.obj (dualModel p hp)

/-- Actual derived tensor decomposition, obtained from its split complex. -/
noncomputable def tensorDerivedSplit (p : ℕ) (hp : p ≠ 0) :
    tensorD p hp ≅ (sd p⟦(1:ℤ)⟧) ⊞ sd p := by
  letI := preservesBinaryBiproducts_of_preservesBiproducts (DerivedCategory.Q (C := A))
  exact DerivedCategory.Q.mapIso (tensorSplit p hp) ≪≫
    DerivedCategory.Q.mapBiprod (singleTerm p (-1)) (singleTerm p 0) ≪≫
    biprod.mapIso
      (((DerivedCategory.singleFunctorIsoCompQ A (-1)).app (S p)).symm ≪≫
        ((DerivedCategory.singleFunctors A).shiftIso 1 (-1) 0 (by decide)).symm.app (S p))
      ((DerivedCategory.singleFunctorIsoCompQ A 0).app (S p)).symm

/-- The actual derived internal Hom complex is identified by the shift
comparison and the quasi-isomorphism of the projective replacement. -/
noncomputable def dualDerivedIso (p : ℕ) (hp : p ≠ 0) :
    dualD p hp ≅ (sd p)⟦(-1:ℤ)⟧ := by
  letI : IsIso (DerivedCategory.Q.map (resolution p hp).π') :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso A _).2 inferInstance
  let e : DerivedCategory.Q.obj (P p hp) ≅ sd p :=
    asIso (DerivedCategory.Q.map (resolution p hp).π') ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ A 0).app (S p)).symm
  exact DerivedCategory.Q.mapIso (dualSplit p hp) ≪≫
    (DerivedCategory.Q.commShiftIso (-1:ℤ)).app (P p hp) ≪≫
    (shiftFunctor D (-1:ℤ)).mapIso e

noncomputable def dualShiftIso (p : ℕ) (hp : p ≠ 0) :
    (dualD p hp)⟦(2:ℤ)⟧ ≅ (sd p)⟦(1:ℤ)⟧ :=
  (shiftFunctor D (2:ℤ)).mapIso (dualDerivedIso p hp) ≪≫
    (shiftFunctorAdd' D (-1:ℤ) 2 1 (by decide)).symm.app (sd p)

noncomputable def biprodHomCoordinate {U V W : D} :
    (U ⊞ V ⟶ W) ≃+ ((U ⟶ W) × (V ⟶ W)) where
  toFun f := ⟨biprod.inl ≫ f,biprod.inr ≫ f⟩
  invFun f := biprod.desc f.1 f.2
  left_inv f := by apply biprod.hom_ext' <;> simp
  right_inv f := by simp
  map_add' f g := by simp [Preadditive.comp_add]

noncomputable def shiftHomCoordinate (U V : D) (n : ℤ) :
    (U ⟶ V) ≃+ ((U⟦n⟧) ⟶ (V⟦n⟧)) :=
  AddEquiv.ofBijective ((shiftFunctor D n).mapAddHom)
    ⟨(shiftFunctor D n).map_injective,(shiftFunctor D n).map_surjective⟩

noncomputable def firstSummandCoordinate (p : ℕ) (hp : p ≠ 0) :
    ((sd p)⟦(1:ℤ)⟧ ⟶ zd⟦(2:ℤ)⟧) ≃+ ZMod p :=
  (postcompAddEquiv ((shiftFunctorAdd' D (1:ℤ) 1 2 (by decide)).app zd)).trans
    ((shiftHomCoordinate (sd p) (zd⟦(1:ℤ)⟧) 1).symm.trans
      ((Abelian.Ext.homAddEquiv (X := S p) (Y := Z) (n := 1)).symm.trans
        (cyclicIntegralExtCoordinate p hp)))

theorem secondSummandZero (p : ℕ) (hp : p ≠ 0) :
    Subsingleton (sd p ⟶ zd⟦(2:ℤ)⟧) := by
  letI := zmod_higher_ext_subsingleton Z hp (by decide : 2 ≤ 2)
  exact (Abelian.Ext.homAddEquiv (X := S p) (Y := Z) (n := 2)).symm.toEquiv.subsingleton

noncomputable def fstCoordinate (U V : Type*) [AddGroup U] [AddGroup V]
    [Subsingleton V] : U × V ≃+ U where
  toFun f := f.1
  invFun f := (f,0)
  left_inv _ := Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The left-hand Hom group in the exercise, in the actual derived category,
is additively isomorphic to Z/p. -/
noncomputable def leftHomCoordinate (p : ℕ) (hp : p ≠ 0) :
    (tensorD p hp ⟶ zd⟦(2:ℤ)⟧) ≃+ ZMod p := by
  letI := secondSummandZero p hp
  exact (precompAddEquiv (tensorDerivedSplit p hp)).trans
    (biprodHomCoordinate.trans (fstCoordinate _ _ |>.trans (firstSummandCoordinate p hp)))

/-- The right-hand Hom group in the exercise, in the actual derived category,
is additively isomorphic to Z/p. -/
noncomputable def rightHomCoordinate (p : ℕ) (hp : p ≠ 0) :
    (sd p ⟶ (dualD p hp)⟦(2:ℤ)⟧) ≃+ ZMod p :=
  (postcompAddEquiv (dualShiftIso p hp)).trans
    ((Abelian.Ext.homAddEquiv (X := S p) (Y := S p) (n := 1)).symm.trans
      ((zmod_ext_one_gcd p p hp).trans (ZMod.ringEquivCongr (Nat.gcd_self p)).toAddEquiv))

/-- The two concrete computed Hom groups agree through their residue
coordinates; this does not assert a construction of general derived adjunction. -/
noncomputable def concreteAdjunctionComparison (p : ℕ) (hp : p ≠ 0) :
    (tensorD p hp ⟶ zd⟦(2:ℤ)⟧) ≃+ (sd p ⟶ (dualD p hp)⟦(2:ℤ)⟧) :=
  (leftHomCoordinate p hp).trans (rightHomCoordinate p hp).symm

end DerivedCalculation

end MathLibrary.HomologicalAlgebra.CyclicDerivedAdjunction
