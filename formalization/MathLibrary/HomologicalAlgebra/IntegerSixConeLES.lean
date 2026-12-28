import MathLibrary.HomologicalAlgebra.IntegerResolutions
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.SingleHomology

set_option autoImplicit false
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject
open HomologicalComplex

namespace MathLibrary.HomologicalAlgebra.IntegerSixConeLES

abbrev C := ModuleCat ℤ
abbrev Z := ModuleCat.of ℤ ℤ
abbrev Q6 := ModuleCat.of ℤ (ZMod 6)
abbrev seq := cyclicIntegerSequence 6

theorem six_apply (x : ℤ) : seq.f.hom x = 6 * x := rfl
theorem reduction_apply (x : ℤ) : seq.g.hom x = (x : ZMod 6) := rfl

noncomputable def S : CochainComplex C ℤ := (single C (ComplexShape.up ℤ) 0).obj Z
noncomputable def f : S ⟶ S := (single C (ComplexShape.up ℤ) 0).map seq.f
noncomputable def cone : CochainComplex C ℤ := CochainComplex.mappingCone f

noncomputable def sZero : S.X 0 ≅ Z := singleObjXSelf _ _ _

theorem sOutside (i : ℤ) (h : i ≠ 0) : IsZero (S.X i) :=
  isZero_single_obj_X (ComplexShape.up ℤ) 0 Z i h

theorem fZero : f.f 0 ≫ sZero.hom = sZero.hom ≫ seq.f := by
  simp [f,sZero,S, single_map_f_self]; rfl

def adj₁₀ : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
def adj₀₁ : (ComplexShape.up ℤ).Rel 0 1 := by decide

noncomputable def coneOne : cone.X (-1) ≅ Z :=
  homotopyCofiber.XIsoBiprod f (-1) 0 adj₁₀ ≪≫
    (isoBiprodZero (sOutside (-1) (by decide))).symm ≪≫ sZero

noncomputable def coneZero : cone.X 0 ≅ Z :=
  homotopyCofiber.XIsoBiprod f 0 1 adj₀₁ ≪≫
    (isoZeroBiprod (sOutside 1 (by decide))).symm ≪≫ sZero

theorem coneOne_hom : coneOne.hom = homotopyCofiber.fstX f (-1) 0 adj₁₀ ≫ sZero.hom := rfl

theorem coneZero_hom : coneZero.hom = homotopyCofiber.sndX f 0 ≫ sZero.hom := by
  let p := (homotopyCofiber.XIsoBiprod f 0 1 adj₀₁).hom
  have h : homotopyCofiber.sndX f 0 = p ≫ biprod.snd := by
    have hn : (ComplexShape.up ℤ).next 0 = 1 := (ComplexShape.up ℤ).next_eq' adj₀₁
    have hrel : (ComplexShape.up ℤ).Rel 0 ((ComplexShape.up ℤ).next 0) :=
      hn.symm ▸ adj₀₁
    unfold homotopyCofiber.sndX
    rw [dif_pos hrel]
    have H (j₁ j₂ : ℤ) (h : j₁ = j₂) (h₁ : (ComplexShape.up ℤ).Rel 0 j₁)
        (h₂ : (ComplexShape.up ℤ).Rel 0 j₂) :
        (homotopyCofiber.XIsoBiprod f 0 j₁ h₁).hom ≫ biprod.snd =
        (homotopyCofiber.XIsoBiprod f 0 j₂ h₂).hom ≫ biprod.snd := by subst j₂; rfl
    exact H _ _ hn hrel adj₀₁
  exact (congrArg (fun v : cone.X 0 ⟶ S.X 0 => v ≫ sZero.hom) h).symm

theorem coneOutside (i : ℤ) (hn : i ≠ -1) (h0 : i ≠ 0) : IsZero (cone.X i) := by
  unfold cone
  rw [CochainComplex.mappingCone.isZero_X_iff]
  exact ⟨sOutside (i + 1) (by omega), sOutside i h0⟩

/-- The actual cone differential, in the source's chain degrees 1 and 0. -/
theorem differential : cone.d (-1) 0 ≫ coneZero.hom = coneOne.hom ≫ seq.f := by
  rw [coneZero_hom,coneOne_hom]
  change homotopyCofiber.d f (-1) 0 ≫ homotopyCofiber.sndX f 0 ≫ sZero.hom = _
  rw [homotopyCofiber.d_sndX_assoc f (-1) 0 adj₁₀]
  have h : S.d (-1) 0 = 0 := (sOutside (-1) (by decide)).eq_of_src _ _
  rw [h, comp_zero, add_zero, assoc, fZero]
  exact (Category.assoc (homotopyCofiber.fstX f (-1) 0 adj₁₀) sZero.hom seq.f).symm

attribute [local instance] HasDerivedCategory.standard

/-- The actual distinguished triangle of the actual mapping cone. -/
noncomputable def T : Triangle (DerivedCategory C) :=
  DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle f)

theorem T_distinguished : T ∈ distTriang _ := DerivedCategory.mappingCone_triangle_distinguished f

noncomputable abbrev H (i : ℤ) := DerivedCategory.homologyFunctor C i

noncomputable def h0 : (H 0).obj T.obj₁ ≅ Z :=
  (DerivedCategory.homologyFunctorFactors C 0).app S ≪≫ singleObjHomologySelfIso _ _ _

theorem firstH0_map : (H 0).map T.mor₁ ≫ h0.hom = h0.hom ≫ seq.f := by
  let a := (DerivedCategory.homologyFunctorFactors C 0).hom.app S
  let b := (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 Z).hom
  let u := (H 0).map (DerivedCategory.Q.map f)
  have h₁ : u ≫ a = a ≫ homologyMap f 0 :=
    DerivedCategory.homologyFunctorFactors_hom_naturality f 0
  have h₂ : homologyMap f 0 ≫ b = b ≫ seq.f :=
    singleObjHomologySelfIso_hom_naturality _ _ seq.f
  have h₃ : u ≫ (a ≫ b) = (u ≫ a) ≫ b := (Category.assoc _ _ _).symm
  have h₄ : (u ≫ a) ≫ b = (a ≫ homologyMap f 0) ≫ b :=
    congrArg (fun v : (H 0).obj T.obj₁ ⟶ S.homology 0 => v ≫ b) h₁
  have h₅ : (a ≫ homologyMap f 0) ≫ b = a ≫ (homologyMap f 0 ≫ b) :=
    Category.assoc _ _ _
  have h₆ : a ≫ (homologyMap f 0 ≫ b) = a ≫ (b ≫ seq.f) :=
    congrArg (fun v : S.homology 0 ⟶ Z => a ≫ v) h₂
  have h₇ : a ≫ (b ≫ seq.f) = (a ≫ b) ≫ seq.f := (Category.assoc _ _ _).symm
  exact h₃.trans (h₄.trans (h₅.trans (h₆.trans h₇)))

theorem sideH1Zero (i : ℤ) (hi : i ≠ 0) : IsZero ((H i).obj T.obj₁) :=
  (isZero_single_obj_homology (ComplexShape.up ℤ) 0 Z i hi).of_iso
    ((DerivedCategory.homologyFunctorFactors C i).app S)

theorem sideH2Zero (i : ℤ) (hi : i ≠ 0) : IsZero ((H i).obj T.obj₂) :=
  sideH1Zero i hi

theorem firstH0_mono : Mono ((H 0).map T.mor₁) := by
  have h : Mono ((H 0).map T.mor₁ ≫ h0.hom) := by
    rw [firstH0_map]
    exact mono_comp' (f := seq.f) (g := h0.hom) inferInstance
      (cyclicIntegerSequence_shortExact (m := 6) (by decide)).mono_f
  letI := h
  exact mono_of_mono ((H 0).map T.mor₁) h0.hom

/-- The real connecting homomorphism into H0 of the source vanishes because multiplication by 6 is mono. -/
theorem connectingNegZero : DerivedCategory.HomologySequence.δ T (-1) 0 (by decide) = 0 :=
  (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T T_distinguished (-1) 0 (by decide)).1
    firstH0_mono

/-- The actual connecting homomorphism gives zero H in every nonzero degree:
at -1 use injectivity of multiplication by six, elsewhere the side terms vanish. -/
theorem thirdHOtherZero (i : ℤ) (hi : i ≠ 0) : IsZero ((H i).obj T.obj₃) := by
  let L := ShortComplex.mk ((H i).map T.mor₂)
    (DerivedCategory.HomologySequence.δ T i (i+1) rfl)
    (DerivedCategory.HomologySequence.comp_δ T T_distinguished i (i+1) rfl)
  have he : L.Exact := DerivedCategory.HomologySequence.exact₃ T T_distinguished i (i+1) rfl
  have hf : L.f = 0 := (sideH2Zero i hi).eq_of_src _ _
  have hg : L.g = 0 := by
    by_cases hn : i = -1
    · subst i
      exact connectingNegZero
    · exact (sideH1Zero (i+1) (by omega)).eq_of_tgt _ _
  exact he.isZero_X₂ hf hg

theorem thirdMapH0_epi : Epi ((H 0).map T.mor₂) :=
  (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T T_distinguished 0 1 (by decide)).2
    ((sideH1Zero 1 (by decide)).eq_of_tgt _ _)

/-- The exact middle row of the long exact sequence for the actual cone triangle. -/
noncomputable def row : ShortComplex C :=
  ShortComplex.mk ((H 0).map T.mor₁) ((H 0).map T.mor₂) (by
    simp only [← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ T_distinguished, Functor.map_zero])

theorem row_shortExact : row.ShortExact where
  exact := DerivedCategory.HomologySequence.exact₂ T T_distinguished 0
  mono_f := firstH0_mono
  epi_g := thirdMapH0_epi

/-- Coordinate row is a true cokernel diagram, by the exactness of the actual LES. -/
noncomputable def thirdH0 : (H 0).obj T.obj₃ ≅ Q6 := by
  let e := row_shortExact.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel row.f)
  let e' := cokernel.mapIso row.f seq.f h0 h0 firstH0_map
  let e'' := (cokernelIsCokernel seq.f).coconePointUniqueUpToIso
    (cyclicIntegerSequence_shortExact (m := 6) (by decide)).gIsCokernel
  exact e ≪≫ e' ≪≫ e''

noncomputable def coneH0 : cone.homology 0 ≅ Q6 :=
  ((DerivedCategory.homologyFunctorFactors C 0).app cone).symm ≪≫ thirdH0

theorem coneHOtherZero (i : ℤ) (hi : i ≠ 0) : IsZero (cone.homology i) :=
  (thirdHOtherZero i hi).of_iso ((DerivedCategory.homologyFunctorFactors C i).app cone).symm

end MathLibrary.HomologicalAlgebra.IntegerSixConeLES
