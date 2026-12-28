import MathLibrary.HomologicalAlgebra.CyclicModules
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.SpectralSequence.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex ZeroObject

namespace MathLibrary.HomologicalAlgebra.FilteredExtensionSpectrum

abbrev A := ModuleCat.{0} ℤ
local notation "K" => ChainComplex A ℤ

/-- The actual chain complex with zero differential and only degree zero. -/
noncomputable abbrev C (M : A) : K := (HomologicalComplex.single A (ComplexShape.down ℤ) 0).obj M

def layer (M : A) (U : Submodule ℤ M) (p : ℤ) : Submodule ℤ M :=
  if p < 0 then ⊥ else if p = 0 then U else ⊤

theorem layer_mono (M : A) (U : Submodule ℤ M) : Monotone (layer M U) := by
  intro p q hpq
  unfold layer
  split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | omega

noncomputable def F (M : A) (U : Submodule ℤ M) (p n : ℤ) :
    Submodule ℤ ((C M).X n) :=
  if h : n = 0 then
    (layer M U p).comap ((singleObjXIsoOfEq (ComplexShape.down ℤ) 0 M n h).hom.hom)
  else ⊥

theorem F_mono (M : A) (U : Submodule ℤ M) (n : ℤ) :
    Monotone (fun p => F M U p n) := by
  intro p q hpq
  unfold F
  split_ifs
  · exact Submodule.comap_mono (layer_mono M U hpq)
  · exact le_rfl

theorem F_bounded_below (M : A) (U : Submodule ℤ M) (p n : ℤ) (hp : p<0) :
    F M U p n = ⊥ := by
  by_cases hn : n=0
  · subst n
    unfold F
    simp [layer,hp,singleObjXIsoOfEq]
  · simp [F,hn]

theorem F_exhaustive (M : A) (U : Submodule ℤ M) (p n : ℤ) (hp : 1≤p) :
    F M U p n = ⊤ := by
  by_cases hn : n=0
  · subst n
    have h1 : ¬ p<0 := by omega
    have h2 : p≠0 := by omega
    simp [F,layer,h1,h2,singleObjXIsoOfEq]
  · rw [F,dif_neg hn]
    letI : Subsingleton ((C M).X n) := ModuleCat.isZero_iff_subsingleton.mp
      (isZero_single_obj_X (ComplexShape.down ℤ) 0 M n hn)
    ext x
    simp [Subsingleton.elim x 0]

theorem F_closed (M : A) (U : Submodule ℤ M) (p n : ℤ) :
    (F M U p n).map ((C M).d n (n-1)).hom ≤ F M U p (n-1) := by
  change (F M U p n).map (0 : (C M).X n →ₗ[ℤ] (C M).X (n-1)) ≤ _
  simp

/-- Literal cycle and boundary submodules from the source filtration formula. -/
noncomputable def Zr (M : A) (U : Submodule ℤ M) (r p n : ℤ) :
    Submodule ℤ ((C M).X n) :=
  F M U p n ⊓ (F M U (p-r) (n-1)).comap ((C M).d n (n-1)).hom

noncomputable def Br (M : A) (U : Submodule ℤ M) (r p n : ℤ) :
    Submodule ℤ ((C M).X n) :=
  F M U p n ⊓ (F M U (p+r) (n+1)).map ((C M).d (n+1) n).hom

theorem Zr_eq (M : A) (U : Submodule ℤ M) (r p n : ℤ) :
    Zr M U r p n = F M U p n := by
  unfold Zr
  change _ ⊓ (F M U (p-r) (n-1)).comap (0 : (C M).X n →ₗ[ℤ] (C M).X (n-1)) = _
  simp

theorem Br_eq (M : A) (U : Submodule ℤ M) (r p n : ℤ) :
    Br M U r p n = ⊥ := by
  unfold Br
  change _ ⊓ (F M U (p+r) (n+1)).map (0 : (C M).X (n+1) →ₗ[ℤ] (C M).X n) = _
  simp

noncomputable def numerator (M : A) (U : Submodule ℤ M) (r p n : ℤ) :=
  if r=0 then F M U p n else Zr M U r p n

noncomputable def denominator (M : A) (U : Submodule ℤ M) (r p n : ℤ) :=
  if r=0 then F M U (p-1) n else Zr M U (r-1) (p-1) n ⊔ Br M U (r-1) p n

theorem numerator_eq (M : A) (U : Submodule ℤ M) (r p n : ℤ) :
    numerator M U r p n = F M U p n := by
  simp [numerator,Zr_eq]

theorem denominator_eq (M : A) (U : Submodule ℤ M) (r p n : ℤ) :
    denominator M U r p n = F M U (p-1) n := by
  simp [denominator,Zr_eq,Br_eq]

theorem denominator_le (M : A) (U : Submodule ℤ M) (r p n : ℤ) :
    denominator M U r p n ≤ numerator M U r p n := by
  rw [denominator_eq,numerator_eq]
  exact F_mono M U n (by omega)

noncomputable def subQuot (M : A) (P Q : Submodule ℤ M) : A := by
  letI : Module ℤ P := P.module
  exact ModuleCat.of ℤ (↥P ⧸ Q.comap P.subtype)

noncomputable def pageTerm (M : A) (U : Submodule ℤ M) (r p q : ℤ) : A :=
  subQuot ((C M).X (p+q)) (numerator M U r p (p+q)) (denominator M U r p (p+q))

noncomputable def grade (M : A) (U : Submodule ℤ M) (p q : ℤ) : A :=
  subQuot ((C M).X (p+q)) (F M U p (p+q)) (F M U (p-1) (p+q))

theorem pageTerm_eq_grade (M : A) (U : Submodule ℤ M) (r p q : ℤ) :
    pageTerm M U r p q = grade M U p q := by
  unfold pageTerm grade
  rw [numerator_eq,denominator_eq]

/-- In the source formula the differential is induced by [x] ↦ [dx].
For the single complexes the representative's image is literally zero. -/
theorem differential_representative_zero (M : A) (n : ℤ) (x : (C M).X n) :
    ((C M).d n (n-1)).hom x = 0 := rfl

def shape (r : ℤ) : ComplexShape (ℤ × ℤ) := ComplexShape.down' (r,1-r)

noncomputable def page (M : A) (U : Submodule ℤ M) (r : ℤ) :
    HomologicalComplex A (shape r) where
  X i := grade M U i.1 i.2
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- Actual spectral sequence whose page objects are the source's cyclic and
boundary quotients by pageTerm_eq_grade and whose differentials are zero. -/
noncomputable def spectral (M : A) (U : Submodule ℤ M) :
    SpectralSequence A shape 0 where
  page r _ := page M U r
  iso r _ i _ _ :=
    (ShortComplex.HomologyData.ofZeros ((page M U r).sc i) rfl rfl).left.homologyIso

noncomputable def totalHomology (M : A) : (C M).homology 0 ≅ M :=
  singleObjHomologySelfIso (ComplexShape.down ℤ) 0 M

theorem totalOutside (M : A) (n : ℤ) (hn : n ≠ 0) : IsZero ((C M).homology n) :=
  (exactAt_single_obj (ComplexShape.down ℤ) 0 M n hn).isZero_homology


theorem F_zero (M : A) (U : Submodule ℤ M) (p : ℤ) :
    F M U p 0 = layer M U p := by
  unfold F
  simp [singleObjXIsoOfEq]

noncomputable def moduleAddIso {M N : A} (e : M ≃+ N) : M ≅ N :=
  e.toIntLinearEquiv.toModuleIso

noncomputable def subQuotBot (M : A) (P : Submodule ℤ M) :
    subQuot M P ⊥ ≅ ModuleCat.of ℤ P := by
  letI : Module ℤ P := P.module
  apply moduleAddIso
  let Q := (⊥ : Submodule ℤ M).comap P.subtype
  letI : Module ℤ (↥P ⧸ Q) := Submodule.Quotient.module Q
  let e := Q.quotEquivOfEqBot (by ext x; simp [Q])
  exact e.toAddEquiv

noncomputable def subQuotTop (M : A) (P : Submodule ℤ M) :
    subQuot M ⊤ P ≅ ModuleCat.of ℤ (M ⧸ P) := by
  let T : Submodule ℤ M := ⊤
  letI : Module ℤ T := T.module
  apply moduleAddIso
  let Q := P.comap T.subtype
  letI : Module ℤ (↥T ⧸ Q) := Submodule.Quotient.module Q
  letI : Module ℤ (M ⧸ P) := Submodule.Quotient.module P
  let e := Submodule.Quotient.equiv Q P Submodule.topEquiv (by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
      exact hy
    · intro hx
      exact Submodule.mem_map.mpr ⟨⟨x,by simp [T]⟩,hx,rfl⟩)
  exact e.toAddEquiv

theorem gradeAtZero (M : A) (U : Submodule ℤ M) (p q : ℤ) (hn : p+q=0) :
    grade M U p q = subQuot M (layer M U p) (layer M U (p-1)) := by
  unfold grade
  rw [hn]
  exact congrArg₂ (subQuot M) (F_zero M U p) (F_zero M U (p-1))

noncomputable def lowerGrade (M : A) (U : Submodule ℤ M) :
    grade M U 0 0 ≅ ModuleCat.of ℤ U := by
  rw [gradeAtZero M U 0 0 (by decide)]
  simpa [layer] using subQuotBot M U

noncomputable def upperGrade (M : A) (U : Submodule ℤ M) :
    grade M U 1 (-1) ≅ ModuleCat.of ℤ (M ⧸ U) := by
  rw [gradeAtZero M U 1 (-1) (by decide)]
  simpa [layer] using subQuotTop M U

theorem subQuotSelfZero (M : A) (P : Submodule ℤ M) :
    IsZero (subQuot M P P) := by
  letI : Module ℤ P := P.module
  change IsZero (ModuleCat.of ℤ (↥P ⧸ P.comap P.subtype))
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact Submodule.Quotient.subsingleton_iff.mpr (by ext x; simp)

theorem gradeOutside (M : A) (U : Submodule ℤ M) (p q : ℤ)
    (h0 : (p,q) ≠ (0,0)) (h1 : (p,q) ≠ (1,-1)) :
    IsZero (grade M U p q) := by
  by_cases hn : p+q=0
  · have hp0 : p ≠ 0 := by
      intro hp
      apply h0; exact Prod.ext hp (by omega)
    have hp1 : p ≠ 1 := by
      intro hp
      apply h1; exact Prod.ext hp (by omega)
    rw [gradeAtZero M U p q hn]
    have he : layer M U p = layer M U (p-1) := by
      unfold layer
      split_ifs <;> first | rfl | omega
    rw [← he]
    exact subQuotSelfZero _ _
  · unfold grade
    have he : F M U p (p+q) = F M U (p-1) (p+q) := by simp [F,hn]
    rw [← he]
    exact subQuotSelfZero _ _

abbrev M4 : A := ModuleCat.of ℤ (ZMod 4)
abbrev M22 : A := ModuleCat.of ℤ (ZMod 2 × ZMod 2)
abbrev M2 : A := ModuleCat.of ℤ (ZMod 2)

def even : Submodule ℤ M4 := LinearMap.ker ((2:ℤ) • (LinearMap.id : ZMod 4 →ₗ[ℤ] ZMod 4))

def modTwo : ZMod 4 →ₗ[ℤ] ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap

theorem even_eq_ker : even = LinearMap.ker modTwo := by
  ext x
  rw [even,LinearMap.mem_ker,LinearMap.mem_ker]
  simp only [zsmul_eq_mul]
  fin_cases x <;> decide

theorem even_is_even_classes : even = LinearMap.range ((2:ℤ) • (LinearMap.id : ZMod 4 →ₗ[ℤ] ZMod 4)) := by
  ext x
  rw [even,LinearMap.mem_ker,LinearMap.mem_range]
  simp only [zsmul_eq_mul]
  fin_cases x <;> decide

def firstFactor : Submodule ℤ M22 :=
  LinearMap.ker (LinearMap.snd ℤ (ZMod 2) (ZMod 2))

theorem firstFactor_mem (x : ZMod 2 × ZMod 2) : x ∈ firstFactor ↔ x.2 = 0 := Iff.rfl

noncomputable def evenLower : ModuleCat.of ℤ even ≅ M2 :=
  (zmod_multiplication_kernel_gcd 2 4 (by decide)).symm.toIntLinearEquiv.toModuleIso

noncomputable def evenUpper : ModuleCat.of ℤ (M4 ⧸ even) ≅ M2 :=
  ((Submodule.quotEquivOfEq _ _ even_eq_ker).trans
    (modTwo.quotKerEquivOfSurjective (ZMod.castHom_surjective (by decide : 2 ∣ 4)))).toModuleIso

noncomputable def firstLower : ModuleCat.of ℤ firstFactor ≅ M2 := by
  let e : firstFactor ≃ₗ[ℤ] (ZMod 2) :=
    { toFun x := x.val.1
      invFun x := ⟨(x,0),by rfl⟩
      left_inv x := Subtype.ext (Prod.ext rfl x.property.symm)
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact e.toModuleIso

noncomputable def firstUpper : ModuleCat.of ℤ (M22 ⧸ firstFactor) ≅ M2 :=
  ((LinearMap.snd ℤ (ZMod 2) (ZMod 2)).quotKerEquivOfSurjective
    (fun x => ⟨(0,x),rfl⟩)).toModuleIso

noncomputable def stablePageIso (r : ℤ) (hr : 0 ≤ r) (i : ℤ × ℤ) :
    ((spectral M4 even).page r hr).X i ≅ ((spectral M22 firstFactor).page r hr).X i := by
  change grade M4 even i.1 i.2 ≅ grade M22 firstFactor i.1 i.2
  by_cases h0 : i=(0,0)
  · subst i
    exact lowerGrade M4 even ≪≫ evenLower ≪≫ firstLower.symm ≪≫ (lowerGrade M22 firstFactor).symm
  · by_cases h1 : i=(1,-1)
    · subst i
      exact upperGrade M4 even ≪≫ evenUpper ≪≫ firstUpper.symm ≪≫ (upperGrade M22 firstFactor).symm
    · exact (gradeOutside M4 even i.1 i.2 (by exact h0) (by exact h1)).iso
        (gradeOutside M22 firstFactor i.1 i.2 (by exact h0) (by exact h1))

/-- The stable pages are actually isomorphic as homological complexes. -/
noncomputable def stableComplexIso (r : ℤ) (hr : 0 ≤ r) :
    (spectral M4 even).page r hr ≅ (spectral M22 firstFactor).page r hr :=
  HomologicalComplex.Hom.isoOfComponents (stablePageIso r hr) (by
    intro i j hij
    change _ ≫ (0 : grade M22 firstFactor i.1 i.2 ⟶ grade M22 firstFactor j.1 j.2) =
      (0 : grade M4 even i.1 i.2 ⟶ grade M4 even j.1 j.2) ≫ _
    rw [comp_zero,zero_comp])

noncomputable def cyclicLowerPage (r : ℤ) (hr : 0 ≤ r) :
    ((spectral M4 even).page r hr).X (0,0) ≅ M2 :=
  lowerGrade M4 even ≪≫ evenLower

noncomputable def cyclicUpperPage (r : ℤ) (hr : 0 ≤ r) :
    ((spectral M4 even).page r hr).X (1,-1) ≅ M2 :=
  upperGrade M4 even ≪≫ evenUpper

noncomputable def splitLowerPage (r : ℤ) (hr : 0 ≤ r) :
    ((spectral M22 firstFactor).page r hr).X (0,0) ≅ M2 :=
  lowerGrade M22 firstFactor ≪≫ firstLower

noncomputable def splitUpperPage (r : ℤ) (hr : 0 ≤ r) :
    ((spectral M22 firstFactor).page r hr).X (1,-1) ≅ M2 :=
  upperGrade M22 firstFactor ≪≫ firstUpper

theorem cyclic_order_four : addOrderOf (1 : ZMod 4) = 4 := ZMod.addOrderOf_one 4

theorem split_exponent_two (x : ZMod 2 × ZMod 2) : (2:ℤ) • x = 0 := by
  obtain ⟨a,b⟩ := x
  fin_cases a <;> fin_cases b <;> decide

theorem modules_not_iso : ¬ Nonempty (M4 ≅ M22) := by
  rintro ⟨e⟩
  have h : e.hom.hom (2 : ZMod 4) = 0 := by
    change e.hom.hom ((2:ℤ) • (1:ZMod 4)) = 0
    rw [map_smul]
    exact split_exponent_two _
  have hi := (ModuleCat.mono_iff_injective e.hom).mp (inferInstance : Mono e.hom)
  have hz : e.hom (2 : ZMod 4) = e.hom 0 := by rw [show e.hom (2:ZMod 4) = 0 from h,map_zero]
  exact (by decide : (2:ZMod 4) ≠ 0) (hi hz)

theorem total_not_iso :
    ¬ Nonempty ((C M4).homology 0 ≅ (C M22).homology 0) := by
  rintro ⟨e⟩
  exact modules_not_iso ⟨(totalHomology M4).symm ≪≫ e ≪≫ totalHomology M22⟩

end MathLibrary.HomologicalAlgebra.FilteredExtensionSpectrum
