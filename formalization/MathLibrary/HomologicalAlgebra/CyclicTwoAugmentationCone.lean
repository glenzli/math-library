import MathLibrary.HomologicalAlgebra.IntegerResolutions
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.SingleHomology

set_option autoImplicit false
open CategoryTheory CategoryTheory.Category CategoryTheory.Preadditive CategoryTheory.Limits
open HomologicalComplex ZeroObject

namespace MathLibrary.HomologicalAlgebra.CyclicTwoAugmentationCone

abbrev C := ModuleCat ℤ
abbrev Z := ModuleCat.of ℤ ℤ
abbrev B := ModuleCat.of ℤ (ZMod 2)
abbrev seq := cyclicIntegerSequence 2
abbrev e := ComplexShape.embeddingDownNat

/-- Reuse the genuine two-term free resolution of the cyclic module. -/
noncomputable def resolution : ProjectiveResolution B := by
  letI : Projective seq.X₁ := by change Projective Z; infer_instance
  letI : Projective seq.X₂ := by change Projective Z; infer_instance
  exact twoTermProjectiveResolution seq (cyclicIntegerSequence_shortExact (m := 2) (by decide))

/-- The complexes use cochain degrees -n for the source's chain degrees n. -/
noncomputable def P : CochainComplex C ℤ := resolution.complex.extend e

noncomputable def S : CochainComplex C ℤ :=
  ((single C (ComplexShape.down ℕ) 0).obj B).extend e

noncomputable def singleIso : S ≅ (single C (ComplexShape.up ℤ) 0).obj B :=
  extendSingleIso e B 0 0 rfl

/-- The actual augmenting map of the true projective resolution. -/
noncomputable def aug : P ⟶ S := extendMap resolution.π e

theorem aug_quasiIso : QuasiIso aug :=
  (quasiIso_extendMap_iff _ _ resolution.π e).2 inferInstance

noncomputable def Pneg : P.X (-1) ≅ Z := resolution.complex.extendXIso e (i := 1) rfl
noncomputable def Pzero : P.X 0 ≅ Z := resolution.complex.extendXIso e (i := 0) rfl

noncomputable def Szero : S.X 0 ≅ B :=
  (((single C (ComplexShape.down ℕ) 0).obj B).extendXIso e (i := 0) rfl) ≪≫
    singleObjXSelf _ _ _

theorem P_outside (i : ℤ) (h₁ : i ≠ -1) (h₀ : i ≠ 0) : IsZero (P.X i) := by
  by_cases hi : i ≤ 0
  · let j := (-i).toNat
    have hj : e.f j = i := by
      change -(j:ℤ) = i
      dsimp [j]
      omega
    have hj2 : 2 ≤ j := by dsimp [j]; omega
    have hz : IsZero (resolution.complex.X (j-2+2)) := by
      change IsZero (0 : C)
      exact isZero_zero _
    exact hz.of_iso (resolution.complex.extendXIso e hj ≪≫ eqToIso (by congr 1; omega))
  · apply resolution.complex.isZero_extend_X e i
    intro j hj
    change -(j:ℤ) = i at hj
    omega

theorem S_outside (i : ℤ) (hi : i ≠ 0) : IsZero (S.X i) :=
  (isZero_single_obj_X (ComplexShape.up ℤ) 0 B i hi).of_iso
    (HomologicalComplex.Hom.isoApp singleIso i)

theorem P_d : P.d (-1) 0 ≫ Pzero.hom = Pneg.hom ≫ seq.f := by
  have hd : P.d (-1) 0 = Pneg.hom ≫ seq.f ≫ Pzero.inv :=
    resolution.complex.extend_d_eq e (i := 1) (j := 0) (i' := -1) (j' := 0) rfl rfl
  rw [hd]
  calc
    _ = Pneg.hom ≫ seq.f ≫ (Pzero.inv ≫ Pzero.hom) := by simp only [Category.assoc]
    _ = Pneg.hom ≫ seq.f ≫ 𝟙 Z :=
      congrArg (fun f : Z ⟶ Z => Pneg.hom ≫ seq.f ≫ f) Pzero.inv_hom_id
    _ = _ := congrArg (fun f : Z ⟶ Z => Pneg.hom ≫ f) (Category.comp_id seq.f)

/-- At degree zero the augmentation is exactly reduction mod two in the literal module coordinates. -/
theorem aug_zero : aug.f 0 ≫ Szero.hom = Pzero.hom ≫ seq.g := by
  let Q := (single C (ComplexShape.down ℕ) 0).obj B
  let u : S.X 0 ≅ Q.X 0 := Q.extendXIso e (i := 0) (i' := 0) rfl
  have h : aug.f 0 = Pzero.hom ≫ resolution.π.f 0 ≫ u.inv :=
    HomologicalComplex.extendMap_f resolution.π e (i := 0) (i' := 0) rfl
  have hS : Szero = u ≪≫ singleObjXSelf _ _ _ := rfl
  rw [h, hS]
  simp only [Iso.trans_hom, assoc, Iso.inv_hom_id_assoc]
  have hπ : resolution.π.f 0 ≫ (singleObjXSelf (ComplexShape.down ℕ) 0 B).hom = seq.g := by
    simp [resolution,twoTermProjectiveResolution]
  exact congrArg (fun f => Pzero.hom ≫ f) hπ

theorem aug_neg_zero : aug.f (-1) = 0 := (S_outside (-1) (by decide)).eq_of_tgt _ _

/-- Degree-zero homology of the augmented resolution maps isomorphically to the literal cyclic module. -/
noncomputable def H0coordinate : P.homology 0 ≅ B := by
  letI : QuasiIso aug := aug_quasiIso
  haveI : QuasiIsoAt aug 0 := QuasiIso.quasiIsoAt 0
  let f := homologyMap aug 0
  have hf : IsIso f := (quasiIsoAt_iff_isIso_homologyMap aug 0).mp inferInstance
  letI := hf
  exact asIso f ≪≫ (homologyFunctor C (ComplexShape.up ℤ) 0).mapIso singleIso ≪≫
    singleObjHomologySelfIso _ _ _

theorem P_homology_other (i : ℤ) (hi : i ≠ 0) : IsZero (P.homology i) := by
  letI : QuasiIso aug := aug_quasiIso
  haveI : QuasiIsoAt aug i := QuasiIso.quasiIsoAt i
  let f := homologyMap aug i
  have hf : IsIso f := (quasiIsoAt_iff_isIso_homologyMap aug i).mp inferInstance
  letI := hf
  exact (isZero_single_obj_homology (ComplexShape.up ℤ) 0 B i hi).of_iso
    (asIso f ≪≫ (homologyFunctor C (ComplexShape.up ℤ) i).mapIso singleIso)

/-- The actual Mathlib mapping cone, not a custom three-term complex. -/
noncomputable def cone : CochainComplex C ℤ := CochainComplex.mappingCone aug

def adj₂₁ : (ComplexShape.up ℤ).Rel (-2) (-1) := by decide
def adj₁₀ : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
def adj₀₁ : (ComplexShape.up ℤ).Rel 0 1 := by decide

/-- The surviving terms of the real cone in source chain degrees 2,1,0. -/
noncomputable def coneTwo : cone.X (-2) ≅ Z :=
  homotopyCofiber.XIsoBiprod aug (-2) (-1) adj₂₁ ≪≫
    (isoBiprodZero (S_outside (-2) (by decide))).symm ≪≫ Pneg

noncomputable def coneOne : cone.X (-1) ≅ Z :=
  homotopyCofiber.XIsoBiprod aug (-1) 0 adj₁₀ ≪≫
    (isoBiprodZero (S_outside (-1) (by decide))).symm ≪≫ Pzero

noncomputable def coneZero : cone.X 0 ≅ B :=
  homotopyCofiber.XIsoBiprod aug 0 1 adj₀₁ ≪≫
    (isoZeroBiprod (P_outside 1 (by decide) (by decide))).symm ≪≫ Szero

theorem coneTwo_hom : coneTwo.hom = homotopyCofiber.fstX aug (-2) (-1) adj₂₁ ≫ Pneg.hom := by
  rfl

theorem coneOne_hom : coneOne.hom = homotopyCofiber.fstX aug (-1) 0 adj₁₀ ≫ Pzero.hom := by
  rfl

theorem coneZero_hom : coneZero.hom = homotopyCofiber.sndX aug 0 ≫ Szero.hom := by
  let f := (homotopyCofiber.XIsoBiprod aug 0 1 adj₀₁).hom
  have h : homotopyCofiber.sndX aug 0 = f ≫ biprod.snd := by
    have hn : (ComplexShape.up ℤ).next 0 = 1 := (ComplexShape.up ℤ).next_eq' adj₀₁
    have hrel : (ComplexShape.up ℤ).Rel 0 ((ComplexShape.up ℤ).next 0) :=
      hn.symm ▸ adj₀₁
    unfold homotopyCofiber.sndX
    rw [dif_pos hrel]
    have H (j₁ j₂ : ℤ) (h : j₁ = j₂) (h₁ : (ComplexShape.up ℤ).Rel 0 j₁)
        (h₂ : (ComplexShape.up ℤ).Rel 0 j₂) :
        (homotopyCofiber.XIsoBiprod aug 0 j₁ h₁).hom ≫ biprod.snd =
        (homotopyCofiber.XIsoBiprod aug 0 j₂ h₂).hom ≫ biprod.snd := by subst j₂; rfl
    exact H _ _ hn hrel adj₀₁
  exact (congrArg (fun v : cone.X 0 ⟶ S.X 0 => v ≫ Szero.hom) h).symm

theorem cone_outside (i : ℤ) (h₂ : i ≠ -2) (h₁ : i ≠ -1) (h₀ : i ≠ 0) :
    IsZero (cone.X i) := by
  unfold cone
  rw [CochainComplex.mappingCone.isZero_X_iff]
  exact ⟨P_outside (i+1) (by omega) (by omega), S_outside i h₀⟩

/-- The true cone differential 2→1 is minus multiplication by two. -/
theorem cone_d21 : cone.d (-2) (-1) ≫ coneOne.hom = coneTwo.hom ≫ (-seq.f) := by
  rw [coneOne_hom, coneTwo_hom]
  change homotopyCofiber.d aug (-2) (-1) ≫
    homotopyCofiber.fstX aug (-1) 0 adj₁₀ ≫ Pzero.hom = _
  rw [homotopyCofiber.d_fstX_assoc aug (-2) (-1) 0 adj₂₁ adj₁₀]
  let f := homotopyCofiber.fstX aug (-2) (-1) adj₂₁
  have h₁ : (-(f ≫ P.d (-1) 0)) ≫ Pzero.hom = -((f ≫ P.d (-1) 0) ≫ Pzero.hom) :=
    neg_comp _ _
  have h₂ : (f ≫ P.d (-1) 0) ≫ Pzero.hom = (f ≫ Pneg.hom) ≫ seq.f :=
    (Category.assoc _ _ _).trans ((congrArg (fun v : P.X (-1) ⟶ Z => f ≫ v) P_d).trans
      (Category.assoc _ _ _).symm)
  have h₃ : -((f ≫ P.d (-1) 0) ≫ Pzero.hom) = -((f ≫ Pneg.hom) ≫ seq.f) :=
    congrArg (fun v : cone.X (-2) ⟶ Z => -v) h₂
  have h₄ : -((f ≫ Pneg.hom) ≫ seq.f) = (f ≫ Pneg.hom) ≫ (-seq.f) :=
    (comp_neg _ _).symm
  exact h₁.trans (h₃.trans h₄)

/-- The true cone differential 1→0 is reduction modulo two. -/
theorem cone_d10 : cone.d (-1) 0 ≫ coneZero.hom = coneOne.hom ≫ seq.g := by
  rw [coneZero_hom, coneOne_hom]
  change homotopyCofiber.d aug (-1) 0 ≫ homotopyCofiber.sndX aug 0 ≫ Szero.hom = _
  rw [homotopyCofiber.d_sndX_assoc aug (-1) 0 adj₁₀]
  have h : S.d (-1) 0 = 0 := (S_outside (-1) (by decide)).eq_of_src _ _
  rw [h, comp_zero, add_zero, assoc, aug_zero]
  exact (Category.assoc (homotopyCofiber.fstX aug (-1) 0 adj₁₀) Pzero.hom seq.g).symm

/-- The literal signed augmented sequence used for checking the middle homology. -/
def signedSequence : ShortComplex C :=
  ShortComplex.mk (-seq.f) seq.g (by simp [seq.zero])

theorem signed_exact : signedSequence.Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  change ∀ x : ℤ, (x : ZMod 2) = 0 ↔ ∃ y : ℤ, -(2*y) = x
  intro x
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨-y, by omega⟩
  · rintro ⟨y,hy⟩
    exact ⟨-y, by omega⟩

theorem negative_mono : Mono (-seq.f) := by
  rw [ModuleCat.mono_iff_injective]
  change Function.Injective (fun x : ℤ => -(2*x))
  intro x y h
  change -(2*x) = -(2*y) at h
  omega

theorem cone_d21_mono : Mono (cone.d (-2) (-1)) := by
  haveI : Mono (-seq.f) := negative_mono
  haveI : Mono (cone.d (-2) (-1) ≫ coneOne.hom) := by
    rw [cone_d21]
    exact mono_comp' (f := -seq.f) (g := coneTwo.hom) inferInstance negative_mono
  exact mono_of_mono (cone.d (-2) (-1)) coneOne.hom

theorem cone_d10_epi : Epi (cone.d (-1) 0) := by
  haveI : Epi seq.g := (cyclicIntegerSequence_shortExact (m := 2) (by decide)).epi_g
  haveI : Epi (cone.d (-1) 0 ≫ coneZero.hom) := by
    rw [cone_d10]
    exact epi_comp' (f := coneOne.hom) (g := seq.g) inferInstance
      (cyclicIntegerSequence_shortExact (m := 2) (by decide)).epi_g
  haveI : Epi ((cone.d (-1) 0 ≫ coneZero.hom) ≫ coneZero.inv) := epi_comp _ _
  have h : (cone.d (-1) 0 ≫ coneZero.hom) ≫ coneZero.inv = cone.d (-1) 0 := by simp
  rw [← h]
  infer_instance

/-- Middle exactness uses exactly the signed three-term row under the actual cone coordinates. -/
theorem middleExact : cone.ExactAt (-1) := by
  rw [HomologicalComplex.exactAt_iff' cone (-2) (-1) 0 (by simp) (by simp)]
  exact ShortComplex.exact_of_iso
    (ShortComplex.isoMk coneTwo coneOne coneZero cone_d21.symm cone_d10.symm).symm signed_exact

/-- The cone has zero homology in every integer degree: middle exactness,
endpoint injection and surjection, and zero terms elsewhere. -/
theorem cone_acyclic : cone.Acyclic := by
  intro i
  by_cases h₂ : i = -2
  · subst i
    rw [HomologicalComplex.exactAt_iff' cone (-3) (-2) (-1) (by simp) (by simp)]
    letI : Mono ((cone.sc' (-3) (-2) (-1)).g) := cone_d21_mono
    exact ((cone.sc' (-3) (-2) (-1)).exact_iff_mono
      ((cone_outside (-3) (by decide) (by decide) (by decide)).eq_of_src _ _)).2 inferInstance
  by_cases h₁ : i = -1
  · subst i
    exact middleExact
  by_cases h₀ : i = 0
  · subst i
    rw [HomologicalComplex.exactAt_iff' cone (-1) 0 1 (by simp) (by simp)]
    letI : Epi ((cone.sc' (-1) 0 1).f) := cone_d10_epi
    exact ((cone.sc' (-1) 0 1).exact_iff_epi
      ((cone_outside 1 (by decide) (by decide) (by decide)).eq_of_tgt _ _)).2 inferInstance
  exact (cone.sc i).exact_of_isZero_X₂ (cone_outside i h₂ h₁ h₀)

theorem cone_homology_zero (i : ℤ) : IsZero (cone.homology i) :=
  (cone_acyclic i).isZero_homology

end MathLibrary.HomologicalAlgebra.CyclicTwoAugmentationCone
