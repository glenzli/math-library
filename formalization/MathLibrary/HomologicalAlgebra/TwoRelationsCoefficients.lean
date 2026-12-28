import MathLibrary.HomologicalAlgebra.CyclicTorConnecting
import MathLibrary.HomologicalAlgebra.CyclicModules
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Algebra.Homology.Augment
import Mathlib.CategoryTheory.Abelian.Ext
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.MonoidalCategory
open HomologicalComplex Opposite ZeroObject
open scoped TensorProduct

namespace MathLibrary.HomologicalAlgebra.TwoRelationsCoefficients

local notation "Mod" => ModuleCat ℤ
local notation "I" => ModuleCat.of ℤ ℤ
local notation "N" => ModuleCat.of ℤ (ZMod 4)
local notation "Z" m => ModuleCat.of ℤ (ZMod m)

noncomputable abbrev P (m : ℕ) (hm : m ≠ 0) := (cyclicTorLeftResolution hm).complex

/-- The second summand is the genuine two-term resolution of Z/2 translated
one degree to the right by adjoining a zero term. -/
noncomputable def Q : ChainComplex Mod ℕ :=
  (P 2 (by decide)).augment (0 : I ⟶ 0) (by simp)

/-- The integral chain complex in exercise 7.4, represented by its literal
two resolution summands: (a,g) and (c,b). -/
noncomputable def C : ChainComplex Mod ℕ :=
  P 6 (by decide) ⊞ Q

noncomputable def evalSplit (i : ℕ) :
    C.X i ≅ (P 6 (by decide)).X i ⊞ Q.X i :=
  (HomologicalComplex.eval Mod (ComplexShape.down ℕ) i).mapBiprod _ _

noncomputable def degreeZero : C.X 0 ≅ I :=
  evalSplit 0 ≪≫ (isoBiprodZero (isZero_zero Mod)).symm

noncomputable def degreeOne : C.X 1 ≅ ModuleCat.of ℤ (ℤ × ℤ) :=
  evalSplit 1 ≪≫ ModuleCat.biprodIsoProd _ _

noncomputable def degreeTwo : C.X 2 ≅ I :=
  evalSplit 2 ≪≫ (isoZeroBiprod (isZero_zero Mod)).symm

theorem degreeAboveZero (i : ℕ) : IsZero (C.X (i+3)) := by
  apply IsZero.of_iso _ (evalSplit (i+3))
  rw [biprod_isZero_iff]
  exact ⟨isZero_zero Mod,isZero_zero Mod⟩

/-- The chosen evaluation splitting intertwines the actual differential with
the two block diagonal differentials. -/
theorem evalSplit_d (i j : ℕ) :
    C.d i j ≫ (evalSplit j).hom =
    (evalSplit i).hom ≫ biprod.map ((P 6 (by decide)).d i j) (Q.d i j) := by
  apply biprod.hom_ext
  · simp only [assoc,evalSplit,Functor.mapBiprod_hom,biprod.map_fst]
    erw [biprod.lift_fst,biprod.lift_fst_assoc]
    exact ((biprod.fst : C ⟶ P 6 (by decide)).comm i j).symm
  · simp only [assoc,evalSplit,Functor.mapBiprod_hom,biprod.map_snd]
    erw [biprod.lift_snd,biprod.lift_snd_assoc]
    exact ((biprod.snd : C ⟶ Q).comm i j).symm

theorem differential_a_g_morphism :
    degreeOne.inv ≫ C.d 1 0 ≫ degreeZero.hom =
      ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ) ≫ (cyclicIntegerSequence 6).f := by
  change ((ModuleCat.biprodIsoProd I I).inv ≫ (evalSplit 1).inv) ≫
      C.d 1 0 ≫ (evalSplit 0).hom ≫ biprod.fst = _
  simp only [assoc]
  rw [reassoc_of% (evalSplit_d 1 0),Iso.inv_hom_id_assoc,biprod.map_fst,
    ← assoc]
  erw [ModuleCat.biprodIsoProd_inv_comp_fst]
  rfl

theorem differential_a_g (x y : ℤ) :
    (degreeZero.hom : C.X 0 ⟶ I) (C.d 1 0 (degreeOne.inv (x,y))) = 6*x :=
  ConcreteCategory.congr_hom differential_a_g_morphism (x,y)

theorem differential_c_b_morphism :
    degreeTwo.inv ≫ C.d 2 1 ≫ degreeOne.hom =
      (cyclicIntegerSequence 2).f ≫ ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ) := by
  apply (cancel_mono (ModuleCat.biprodIsoProd I I).inv).1
  change (((biprod.inr : I ⟶ (P 6 (by decide)).X 2 ⊞ Q.X 2) ≫
    (evalSplit 2).inv) ≫ C.d 2 1 ≫ (evalSplit 1).hom ≫
    (ModuleCat.biprodIsoProd I I).hom) ≫ (ModuleCat.biprodIsoProd I I).inv = _
  simp only [assoc,Iso.hom_inv_id,comp_id]
  rw [evalSplit_d 2 1, Iso.inv_hom_id_assoc, biprod.inr_map]
  apply biprod.hom_ext
  · simp only [assoc,biprod.inr_fst,comp_zero]
    erw [ModuleCat.biprodIsoProd_inv_comp_fst]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  · simp only [assoc,biprod.inr_snd,comp_id]
    erw [ModuleCat.biprodIsoProd_inv_comp_snd]
    rfl

theorem differential_c_b (x : ℤ) :
    degreeOne.hom (C.d 2 1 (degreeTwo.inv x)) = (0,2*x) :=
  ConcreteCategory.congr_hom differential_c_b_morphism x

section General

variable {D : Type*} [Category D] [Abelian D] (F : Mod ⥤ D) [F.Additive]

noncomputable abbrev PF (m : ℕ) (hm : m ≠ 0) :=
  (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (P m hm)

noncomputable abbrev QF := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q

noncomputable abbrev CF := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj C

/-- Natural homology splitting of the true termwise image of the textbook
complex, with the first summand the (a,g) two-term resolution. -/
noncomputable def homologySplit (i : ℕ) :
    (CF F).homology i ≅ (PF F 6 (by decide)).homology i ⊞ (QF F).homology i := by
  letI : PreservesBinaryBiproducts (F.mapHomologicalComplex (ComplexShape.down ℕ)) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  letI : PreservesBinaryBiproducts (HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) i) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  exact (HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) i).mapIso
    ((F.mapHomologicalComplex (ComplexShape.down ℕ)).mapBiprod _ _) ≪≫
  (HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) i).mapBiprod _ _

/-- The first summand of the natural homology splitting is induced by the
literal resolution projection. -/
theorem homologySplit_fst (i : ℕ) :
    (homologySplit F i).hom ≫ biprod.fst =
      homologyMap ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map
        (biprod.fst : C ⟶ P 6 (by decide))) i := by
  simp only [homologySplit,Iso.trans_hom,assoc,Functor.mapBiprod_hom]
  simp
  rw [← homologyMap_comp]
  erw [biprod.lift_fst]

/-- In degree zero the genuine image of Pₘ computes the cokernel of the
mapped multiplication by m. -/
noncomputable def pH0 (m : ℕ) (hm : m ≠ 0) :
    (PF F m hm).homology 0 ≅ cokernel (F.map (cyclicIntegerSequence m).f) :=
  (PF F m hm).isoHomologyι 0 0 (by simp) (by simp) ≪≫
    ((PF F m hm).opcyclesIsCokernel (i := 1) (j := 0) (by simp)).coconePointUniqueUpToIso
      (colimit.isColimit _)

/-- Degree one computes the actual kernel of the mapped differential. -/
noncomputable def pH1 (m : ℕ) (hm : m ≠ 0) :
    (PF F m hm).homology 1 ≅ kernel (F.map (cyclicIntegerSequence m).f) :=
  ((PF F m hm).isoHomologyπ 2 1 (by simp) (by
    change F.map (0 : (0 : Mod) ⟶ I) = 0
    simp)).symm ≪≫
    ((PF F m hm).cyclesIsKernel 1 0 (by simp)).conePointUniqueUpToIso (limit.isLimit _)

theorem pHAboveZero (m : ℕ) (hm : m ≠ 0) (i : ℕ) :
    IsZero ((PF F m hm).homology (i+2)) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact ShortComplex.exact_of_isZero_X₂ _ (F.map_isZero (isZero_zero Mod))

theorem qH0Zero : IsZero ((QF F).homology 0) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact ShortComplex.exact_of_isZero_X₂ _ (F.map_isZero (isZero_zero Mod))

/-- The shifted summand in degree one computes the mapped 2-cokernel. -/
noncomputable def qH1 :
    (QF F).homology 1 ≅ cokernel (F.map (cyclicIntegerSequence 2).f) :=
  (QF F).isoHomologyι 1 0 (by simp) (by
    change F.map (0 : I ⟶ (0 : Mod)) = 0
    simp) ≪≫
      ((QF F).opcyclesIsCokernel (i := 2) (j := 1) (by simp)).coconePointUniqueUpToIso
        (colimit.isColimit _)

/-- Degree two computes the mapped 2-kernel. -/
noncomputable def qH2 :
    (QF F).homology 2 ≅ kernel (F.map (cyclicIntegerSequence 2).f) :=
  ((QF F).isoHomologyπ 3 2 (by simp) (by
    change F.map (0 : (0 : Mod) ⟶ I) = 0
    simp)).symm ≪≫
      ((QF F).cyclesIsKernel 2 1 (by simp)).conePointUniqueUpToIso (limit.isLimit _)

theorem qHAboveZero (i : ℕ) : IsZero ((QF F).homology (i+3)) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact ShortComplex.exact_of_isZero_X₂ _ (F.map_isZero (isZero_zero Mod))

noncomputable def cH0 :
    (CF F).homology 0 ≅ cokernel (F.map (cyclicIntegerSequence 6).f) :=
  homologySplit F 0 ≪≫ (isoBiprodZero (qH0Zero F)).symm ≪≫ pH0 F 6 (by decide)

noncomputable def cH1 :
    (CF F).homology 1 ≅
      kernel (F.map (cyclicIntegerSequence 6).f) ⊞ cokernel (F.map (cyclicIntegerSequence 2).f) :=
  homologySplit F 1 ≪≫ biprod.mapIso (pH1 F 6 (by decide)) (qH1 F)

noncomputable def cH2 :
    (CF F).homology 2 ≅ kernel (F.map (cyclicIntegerSequence 2).f) :=
  homologySplit F 2 ≪≫ (isoZeroBiprod (pHAboveZero F 6 (by decide) 0)).symm ≪≫ qH2 F

theorem cHAboveZero (i : ℕ) : IsZero ((CF F).homology (i+3)) := by
  apply IsZero.of_iso _ (homologySplit F (i+3))
  rw [biprod_isZero_iff]
  exact ⟨pHAboveZero F 6 (by decide) (i+1),qHAboveZero F i⟩

end General



section Integral

noncomputable def idHomology (i : ℕ) : C.homology i ≅ (CF (𝟭 Mod)).homology i :=
  (HomologicalComplex.homologyFunctor Mod (ComplexShape.down ℕ) i).mapIso
    (((Functor.mapHomologicalComplexIdIso Mod (ComplexShape.down ℕ)).app C).symm)

noncomputable def integralCokernel (m : ℕ) (hm : m ≠ 0) :
    cokernel (cyclicIntegerSequence m).f ≅ Z m :=
  (colimit.isColimit _).coconePointUniqueUpToIso (cyclicIntegerSequence_shortExact hm).gIsCokernel

theorem integralKernelZero (m : ℕ) (hm : m ≠ 0) :
    IsZero (kernel (cyclicIntegerSequence m).f) := by
  letI := (cyclicIntegerSequence_shortExact hm).mono_f
  exact isZero_kernel_of_mono _

/-- The literal integral H₀ = Z/6. -/
noncomputable def integralH0 : C.homology 0 ≅ Z 6 :=
  idHomology 0 ≪≫ cH0 (𝟭 Mod) ≪≫ integralCokernel 6 (by decide)

/-- The literal integral H₁ = Z/2, generated by b. -/
noncomputable def integralH1 : C.homology 1 ≅ Z 2 :=
  idHomology 1 ≪≫ cH1 (𝟭 Mod) ≪≫
    (isoZeroBiprod (integralKernelZero 6 (by decide))).symm ≪≫ integralCokernel 2 (by decide)

theorem integralH2Zero : IsZero (C.homology 2) :=
  (integralKernelZero 2 (by decide)).of_iso (idHomology 2 ≪≫ cH2 (𝟭 Mod))

theorem integralHAboveZero (i : ℕ) : IsZero (C.homology (i+3)) :=
  (cHAboveZero (𝟭 Mod) i).of_iso (idHomology (i+3))

end Integral

section Coefficients

noncomputable def double : N ⟶ N := (2 : ℤ) • 𝟙 N

/-- N[2] and N/2N are actual kernel and cokernel objects. -/
noncomputable abbrev torsion := kernel double
noncomputable abbrev quotient := cokernel double

theorem six_eq_double : (6 : ℤ) • 𝟙 N = double := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  change ∀ x : ZMod 4, (6 : ℤ) • x = (2 : ℤ) • x
  decide

noncomputable def torsionIso : torsion ≅ Z 2 :=
  ModuleCat.kernelIsoKer double ≪≫
    ((zmod_multiplication_kernel_gcd 2 4 (by decide)).symm.toIntLinearEquiv.toModuleIso)

noncomputable def quotientIso : quotient ≅ Z 2 :=
  ModuleCat.cokernelIsoRangeQuotient double ≪≫
    (zmod_multiplication_cokernel_gcd 2 4).toIntLinearEquiv.toModuleIso

/-- Under any additive functor and an identification of its value at Z,
the image of multiplication by m is multiplication by m. -/
theorem mulCoordinate {D : Type*} [Category D] [Preadditive D]
    (F : Mod ⥤ D) [F.Additive] {M : D} (e : F.obj I ≅ M) (m : ℕ) :
    F.map (cyclicIntegerSequence m).f ≫ e.hom = e.hom ≫ ((m : ℤ) • 𝟙 M) := by
  change F.map ((m : ℤ) • 𝟙 I) ≫ e.hom = _
  rw [F.map_zsmul,F.map_id,Preadditive.zsmul_comp,Preadditive.comp_zsmul,id_comp,comp_id]

noncomputable abbrev tensorFunctor : Mod ⥤ Mod := tensorRight N

noncomputable abbrev tensorChains := CF tensorFunctor

noncomputable def tensorKernel2 : kernel (tensorFunctor.map (cyclicIntegerSequence 2).f) ≅ torsion :=
  kernel.mapIso _ double (λ_ N) (λ_ N) (mulCoordinate tensorFunctor (λ_ N) 2)

noncomputable def tensorKernel6 : kernel (tensorFunctor.map (cyclicIntegerSequence 6).f) ≅ torsion :=
  kernel.mapIso _ double (λ_ N) (λ_ N) (by
    rw [← six_eq_double]
    exact mulCoordinate tensorFunctor (λ_ N) 6)

noncomputable def tensorCokernel2 :
    cokernel (tensorFunctor.map (cyclicIntegerSequence 2).f) ≅ quotient :=
  cokernel.mapIso _ double (λ_ N) (λ_ N) (mulCoordinate tensorFunctor (λ_ N) 2)

noncomputable def tensorCokernel6 :
    cokernel (tensorFunctor.map (cyclicIntegerSequence 6).f) ≅ quotient :=
  cokernel.mapIso _ double (λ_ N) (λ_ N) (by
    rw [← six_eq_double]
    exact mulCoordinate tensorFunctor (λ_ N) 6)

noncomputable def tensorH0 : tensorChains.homology 0 ≅ quotient :=
  cH0 tensorFunctor ≪≫ tensorCokernel6

/-- Degree-one tensor homology: torsion in the a-coordinate and the
quotient in the b-coordinate, in the literal direct-sum order. -/
noncomputable def tensorH1 : tensorChains.homology 1 ≅ torsion ⊞ quotient :=
  cH1 tensorFunctor ≪≫ biprod.mapIso tensorKernel6 tensorCokernel2

noncomputable def tensorH2 : tensorChains.homology 2 ≅ torsion :=
  cH2 tensorFunctor ≪≫ tensorKernel2

theorem tensorHAboveZero (i : ℕ) : IsZero (tensorChains.homology (i+3)) :=
  cHAboveZero tensorFunctor i

/-- The actual first-variable Tor, computed on the (a,g) projective resolution,
is exactly the first summand. -/
noncomputable def torSummand : ((Tor' Mod 1).obj (Z 6)).obj N ≅ torsion :=
  (cyclicTorLeftResolution (n := 6) (by decide)).isoLeftDerivedObj tensorFunctor 1 ≪≫
    pH1 tensorFunctor 6 (by decide) ≪≫ tensorKernel6

noncomputable def tensorTorProduct :
    tensorChains.homology 1 ≅ ((Tor' Mod 1).obj (Z 6)).obj N ⊞ quotient :=
  tensorH1 ≪≫ biprod.mapIso torSummand.symm (Iso.refl _)

/-- The map to Tor is literally homology of the projection onto the
first resolution, followed by the actual left-derived comparison. -/
noncomputable def tensorTorProjection :
    tensorChains.homology 1 ⟶ ((Tor' Mod 1).obj (Z 6)).obj N :=
  homologyMap ((tensorFunctor.mapHomologicalComplex (ComplexShape.down ℕ)).map
    (biprod.fst : C ⟶ P 6 (by decide))) 1 ≫
      ((cyclicTorLeftResolution (n := 6) (by decide)).isoLeftDerivedObj tensorFunctor 1).inv

theorem tensorTorProjection_coordinate :
    tensorTorProduct.hom ≫ biprod.fst = tensorTorProjection := by
  simp only [tensorTorProduct,tensorH1,cH1,torSummand,Iso.trans_hom,Iso.symm_hom,
    Iso.trans_inv,assoc,biprod.mapIso_hom,biprod.map_fst]
  -- The mapped biproduct's first projection is the actual mapped projection.
  simp only [homologySplit,Iso.trans_hom,assoc,Functor.mapBiprod_hom]
  -- cancel the two coordinate isomorphisms.
  simp
  rw [← assoc,← homologyMap_comp]
  erw [biprod.lift_fst]
  rfl

end Coefficients

section Dual

/-- Actual Hom into N, as a covariant functor to the opposite category. -/
noncomputable abbrev homFunctor : Mod ⥤ Modᵒᵖ :=
  ((linearYoneda ℤ Mod).obj N).rightOp

noncomputable abbrev cochains := C.linearYonedaObj ℤ N

noncomputable def homEval : (homFunctor.obj I).unop ≅ N :=
  (ModuleCat.homAddEquiv.trans (LinearMap.ringLmapEquivSelf ℤ ℕ N).toAddEquiv).toIntLinearEquiv.toModuleIso

noncomputable def unopKernel {X Y : Modᵒᵖ} (f : X ⟶ Y) :
    (kernel f).unop ≅ cokernel f.unop := by
  let h := KernelFork.IsLimit.ofιUnop (kernel.ι f) (kernel.condition f) (kernelIsKernel f)
  exact h.coconePointUniqueUpToIso (colimit.isColimit _)

noncomputable def unopCokernel {X Y : Modᵒᵖ} (f : X ⟶ Y) :
    (cokernel f).unop ≅ kernel f.unop := by
  let h := CokernelCofork.IsColimit.ofπUnop (cokernel.π f) (cokernel.condition f) (cokernelIsCokernel f)
  exact h.conePointUniqueUpToIso (limit.isLimit _)

noncomputable def unopBiprod (X Y : Modᵒᵖ) :
    (X ⊞ Y).unop ≅ X.unop ⊞ Y.unop where
  hom := biprod.lift (biprod.inl : X ⟶ X ⊞ Y).unop (biprod.inr : Y ⟶ X ⊞ Y).unop
  inv := biprod.desc (biprod.fst : X ⊞ Y ⟶ X).unop (biprod.snd : X ⊞ Y ⟶ Y).unop
  hom_inv_id := by
    rw [biprod.lift_desc]
    apply Quiver.Hom.op_inj
    simp only [op_add,op_comp,Quiver.Hom.op_unop,op_id]
    exact biprod.total
  inv_hom_id := by
    apply biprod.hom_ext'
    · apply biprod.hom_ext
      · rw [assoc,assoc,biprod.lift_fst,biprod.inl_desc_assoc,← unop_comp,biprod.inl_fst,unop_id,
          comp_id,biprod.inl_fst]
      · rw [assoc,assoc,biprod.lift_snd,biprod.inl_desc_assoc,← unop_comp,biprod.inr_fst,unop_zero,
          comp_id,biprod.inl_snd]
    · apply biprod.hom_ext
      · rw [assoc,assoc,biprod.lift_fst,biprod.inr_desc_assoc,← unop_comp,biprod.inl_snd,unop_zero,
          comp_id,biprod.inr_fst]
      · rw [assoc,assoc,biprod.lift_snd,biprod.inr_desc_assoc,← unop_comp,biprod.inr_snd,unop_id,
          comp_id,biprod.inr_snd]

theorem homMulCoordinate (m : ℕ) :
    (homFunctor.map (cyclicIntegerSequence m).f).unop ≫ homEval.hom =
      homEval.hom ≫ ((m : ℤ) • 𝟙 N) := by
  change (homFunctor.map ((m : ℤ) • 𝟙 I)).unop ≫ homEval.hom = _
  rw [Functor.map_zsmul,homFunctor.map_id,unop_zsmul,unop_id,
    Preadditive.zsmul_comp,Preadditive.comp_zsmul,id_comp,comp_id]

noncomputable def dualKernel2 :
    kernel (homFunctor.map (cyclicIntegerSequence 2).f).unop ≅ torsion :=
  kernel.mapIso _ double homEval homEval (homMulCoordinate 2)

noncomputable def dualKernel6 :
    kernel (homFunctor.map (cyclicIntegerSequence 6).f).unop ≅ torsion :=
  kernel.mapIso _ double homEval homEval (by rw [← six_eq_double]; exact homMulCoordinate 6)

noncomputable def dualCokernel2 :
    cokernel (homFunctor.map (cyclicIntegerSequence 2).f).unop ≅ quotient :=
  cokernel.mapIso _ double homEval homEval (homMulCoordinate 2)

noncomputable def dualCokernel6 :
    cokernel (homFunctor.map (cyclicIntegerSequence 6).f).unop ≅ quotient :=
  cokernel.mapIso _ double homEval homEval (by rw [← six_eq_double]; exact homMulCoordinate 6)

noncomputable def cohomologyCompare (i : ℕ) :
    cochains.homology i ≅ ((CF homFunctor).homology i).unop :=
  HomologicalComplex.homologyUnop (CF homFunctor) i

noncomputable def cohomologyH0 : cochains.homology 0 ≅ torsion :=
  cohomologyCompare 0 ≪≫ (cH0 homFunctor).unop.symm ≪≫ unopCokernel _ ≪≫ dualKernel6

/-- Dual degree-one homology: quotient of the a-evaluation, kernel of
the b-evaluation, from actual Hom on the literal two summands. -/
noncomputable def cohomologyH1 : cochains.homology 1 ≅ quotient ⊞ torsion :=
  cohomologyCompare 1 ≪≫ (cH1 homFunctor).unop.symm ≪≫ unopBiprod _ _ ≪≫
    biprod.mapIso (unopKernel _ ≪≫ dualCokernel6) (unopCokernel _ ≪≫ dualKernel2)

noncomputable def cohomologyH2 : cochains.homology 2 ≅ quotient :=
  cohomologyCompare 2 ≪≫ (cH2 homFunctor).unop.symm ≪≫ unopKernel _ ≪≫ dualCokernel2

theorem cohomologyAboveZero (i : ℕ) : IsZero (cochains.homology (i+3)) :=
  (cHAboveZero homFunctor i).unop.of_iso (cohomologyCompare (i+3))

/-- Actual Ext¹ of H₀, from the same projective resolution, not an
unnamed isomorphic copy unrelated to the cochain decomposition. -/
noncomputable def extSummand : ((Ext ℤ Mod 1).obj (op (Z 6))).obj N ≅ quotient :=
  ((cyclicTorLeftResolution (n := 6) (by decide)).isoLeftDerivedObj homFunctor 1).unop.symm ≪≫
    (pH1 homFunctor 6 (by decide)).unop.symm ≪≫ unopKernel _ ≪≫ dualCokernel6

noncomputable def cohomologyExtProduct :
    cochains.homology 1 ≅ ((Ext ℤ Mod 1).obj (op (Z 6))).obj N ⊞ torsion :=
  cohomologyH1 ≪≫ biprod.mapIso extSummand.symm (Iso.refl _)

/-- The Ext inclusion is the genuine pullback on the Hom complex along
the projection onto P₆, expressed through the opposite-complex homology
comparison. -/
noncomputable def cohomologyExtInclusion :
    ((Ext ℤ Mod 1).obj (op (Z 6))).obj N ⟶ cochains.homology 1 :=
  ((cyclicTorLeftResolution (n := 6) (by decide)).isoLeftDerivedObj homFunctor 1).unop.symm.hom ≫
    (homologyMap ((homFunctor.mapHomologicalComplex (ComplexShape.down ℕ)).map
      (biprod.fst : C ⟶ P 6 (by decide))) 1).unop ≫ (cohomologyCompare 1).inv

theorem cohomologyExtInclusion_coordinate :
    biprod.inl ≫ cohomologyExtProduct.inv = cohomologyExtInclusion := by
  simp only [cohomologyExtProduct,cohomologyH1,cH1,extSummand,Iso.trans_inv,Iso.symm_inv,
    Iso.trans_hom,Iso.symm_hom,biprod.mapIso_inv,assoc]
  simp [unopBiprod,cohomologyExtInclusion,← unop_comp]
  have h : (homologySplit homFunctor 1).hom ≫
      biprod.map (pH1 homFunctor 6 (by decide)).hom (qH1 homFunctor).hom ≫
      biprod.fst ≫ (pH1 homFunctor 6 (by decide)).inv =
      homologyMap ((homFunctor.mapHomologicalComplex (ComplexShape.down ℕ)).map
        (biprod.fst : C ⟶ P 6 (by decide))) 1 := by
    rw [biprod.map_fst_assoc,Iso.hom_inv_id,comp_id,homologySplit_fst]
  have hu := congrArg Quiver.Hom.unop h
  simp only [unop_comp,assoc] at hu
  simp only [unop_comp,assoc]
  erw [reassoc_of% hu]

/-- Literal evaluations of cochains in the named g,a,b,c bases. -/
noncomputable def cochain0Value (u : cochains.X 0) : ZMod 4 :=
  (show C.X 0 ⟶ N from u) (degreeZero.inv 1)

noncomputable def cochain1Values (u : cochains.X 1) : ZMod 4 × ZMod 4 :=
  ((show C.X 1 ⟶ N from u) (degreeOne.inv (1,0)),
   (show C.X 1 ⟶ N from u) (degreeOne.inv (0,1)))

noncomputable def cochain2Value (u : cochains.X 2) : ZMod 4 :=
  (show C.X 2 ⟶ N from u) (degreeTwo.inv 1)

theorem cochainDifferential01 (u : cochains.X 0) :
    cochain1Values (cochains.d 0 1 u) = (2 * cochain0Value u,0) := by
  let f : C.X 0 ⟶ N := u
  have ha : C.d 1 0 (degreeOne.inv (1,0)) = degreeZero.inv 6 := by
    apply (ModuleCat.mono_iff_injective degreeZero.hom).1 inferInstance
    rw [differential_a_g, degreeZero.inv_hom_id_apply,mul_one]
  have hb : C.d 1 0 (degreeOne.inv (0,1)) = 0 := by
    apply (ModuleCat.mono_iff_injective degreeZero.hom).1 inferInstance
    rw [differential_a_g,mul_zero,map_zero]
  change (f (C.d 1 0 (degreeOne.inv (1,0))), f (C.d 1 0 (degreeOne.inv (0,1)))) =
    (2 * f (degreeZero.inv 1),0)
  rw [ha,hb,map_zero]
  apply Prod.ext
  · have h : (6 : ℤ) • (1 : ℤ) = 6 := by simp
    change f.hom (degreeZero.inv.hom 6) = 2 * f.hom (degreeZero.inv.hom 1)
    rw [← h, LinearMap.map_smul,LinearMap.map_smul]
    have ht : ∀ x : ZMod 4, (6 : ℤ) • x = 2 * x := by decide
    exact ht _
  · rfl

theorem cochainDifferential12 (u : cochains.X 1) :
    cochain2Value (cochains.d 1 2 u) = 2 * (cochain1Values u).2 := by
  let f : C.X 1 ⟶ N := u
  have h : C.d 2 1 (degreeTwo.inv 1) = degreeOne.inv (0,2) := by
    apply (ModuleCat.mono_iff_injective degreeOne.hom).1 inferInstance
    rw [differential_c_b,degreeOne.inv_hom_id_apply,mul_one]
  change f (C.d 2 1 (degreeTwo.inv 1)) = 2 * f (degreeOne.inv (0,1))
  rw [h]
  have hh : (2 : ℤ) • ((0,1) : ℤ × ℤ) = (0,2) := by decide
  change f.hom (degreeOne.inv.hom (0,2)) = 2 * f.hom (degreeOne.inv.hom (0,1))
  rw [← hh,LinearMap.map_smul,LinearMap.map_smul]
  have ht : ∀ x : ZMod 4, (2 : ℤ) • x = 2 * x := by decide
  exact ht _

end Dual

end MathLibrary.HomologicalAlgebra.TwoRelationsCoefficients
