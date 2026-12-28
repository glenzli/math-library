import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

set_option autoImplicit false
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open HomologicalComplex ZeroObject

namespace MathLibrary.HomologicalAlgebra.EpiKernelDerivedRoofs

variable {A : Type*} [Category A] [Abelian A] {B C : A} (q : B ⟶ C)

def adjacent : (ComplexShape.up ℤ).Rel (-1) 0 := by decide

/-- The actual two-term cochain complex of the kernel inclusion. -/
noncomputable def K : CochainComplex A ℤ := double (kernel.ι q) adjacent

noncomputable def negTerm : (K q).X (-1) ≅ kernel q := doubleXIso₀ _ _
noncomputable def zeroTerm : (K q).X 0 ≅ B := doubleXIso₁ _ adjacent (by decide)

theorem differential : (K q).d (-1) 0 ≫ (zeroTerm q).hom =
    (negTerm q).hom ≫ kernel.ι q := by
  unfold K zeroTerm negTerm
  rw [double_d _ _ (by decide)]
  simp

theorem outside (i : ℤ) (hn : i ≠ -1) (h0 : i ≠ 0) : IsZero ((K q).X i) :=
  isZero_double_X (kernel.ι q) adjacent i hn h0

noncomputable def S : CochainComplex A ℤ := (single A (ComplexShape.up ℤ) 0).obj C

noncomputable def Szero : (S (C := C)).X 0 ≅ C := singleObjXSelf _ _ _

/-- The natural map from the actual kernel double to C concentrated in degree zero. -/
noncomputable def aug : K q ⟶ S (C := C) :=
  mkHomFromDouble adjacent (by decide) 0 (q ≫ (Szero (C := C)).inv)
    (by simp)
    (by intro i _; simp [S,single_obj_d]; rfl)

theorem aug_zero : (aug q).f 0 ≫ (Szero (C := C)).hom = (zeroTerm q).hom ≫ q := by
  simp [aug,zeroTerm]
  let x := (zeroTerm q).hom
  let e := Szero (C := C)
  have h₁ : (x ≫ q ≫ e.inv) ≫ e.hom = x ≫ ((q ≫ e.inv) ≫ e.hom) :=
    Category.assoc _ _ _
  have h₂ : x ≫ ((q ≫ e.inv) ≫ e.hom) = x ≫ (q ≫ (e.inv ≫ e.hom)) :=
    congrArg (fun t : B ⟶ C => x ≫ t) (Category.assoc _ _ _)
  have h₃ : x ≫ (q ≫ (e.inv ≫ e.hom)) = x ≫ (q ≫ 𝟙 C) :=
    congrArg (fun t : C ⟶ C => x ≫ q ≫ t) e.inv_hom_id
  exact h₁.trans (h₂.trans (h₃.trans (congrArg (fun t : B ⟶ C => x ≫ t) (Category.comp_id q))))

theorem aug_neg : (aug q).f (-1) = 0  := by simp [aug]; rfl

/-- The actual kernel inclusion and given epi form a short exact sequence. -/
noncomputable def row : ShortComplex A := ShortComplex.mk (kernel.ι q) q (kernel.condition q)

theorem row_shortExact [Epi q] : (row q).ShortExact where
  exact := (row q).exact_of_f_is_kernel (kernelIsKernel q)
  mono_f := inferInstanceAs (Mono (kernel.ι q))
  epi_g := inferInstanceAs (Epi q)

theorem mono_d : Mono ((K q).d (-1) 0) := by
  have h : Mono ((K q).d (-1) 0 ≫ (zeroTerm q).hom) := by
    rw [differential]
    infer_instance
  letI := h
  exact mono_of_mono ((K q).d (-1) 0) (zeroTerm q).hom

/-- The actual negative-degree homology vanishes by monicity of the kernel inclusion. -/
theorem exactNeg : (K q).ExactAt (-1) := by
  rw [HomologicalComplex.exactAt_iff' (K q) (-2) (-1) 0 (by simp) (by simp)]
  have hzero : ((K q).sc' (-2) (-1) 0).f = 0 :=
    (outside q (-2) (by decide) (by decide)).eq_of_src _ _
  letI : Mono ((K q).sc' (-2) (-1) 0).g := mono_d q
  exact ((K q).sc' (-2) (-1) 0).exact_iff_mono hzero |>.2 inferInstance

theorem exactOther (i : ℤ) (hi : i ≠ 0) : (K q).ExactAt i := by
  by_cases hn : i = -1
  · subst i; exact exactNeg q
  · exact ((K q).sc i).exact_of_isZero_X₂ (outside q i hn hi)

/-- The augmentation is a true quasi-isomorphism, without projectivity assumptions. -/
theorem aug_quasiIso [Epi q] : QuasiIso (aug q) := by
  constructor
  intro i
  by_cases hi : i = 0
  · subst i
    rw [quasiIsoAt_iff' (aug q) (-1) 0 1 (by simp) (by simp)]
    let φ := (shortComplexFunctor' A (ComplexShape.up ℤ) (-1) 0 1).map (aug q)
    have hg : ((K q).sc' (-1) 0 1).g = 0 :=
      (outside q 1 (by decide) (by decide)).eq_of_tgt _ _
    have hf' : ((S (C := C)).sc' (-1) 0 1).f = 0 := single_obj_d (ComplexShape.up ℤ) 0 C (-1) 0
    have hg' : ((S (C := C)).sc' (-1) 0 1).g = 0 := single_obj_d (ComplexShape.up ℤ) 0 C 0 1
    refine (ShortComplex.quasiIso_iff_of_zeros' φ hg hf' hg').2 ?_
    let T := ShortComplex.mk ((K q).d (-1) 0) ((aug q).f 0) (by
      rw [← (aug q).comm, show (S (C := C)).d (-1) 0 = 0 from single_obj_d (ComplexShape.up ℤ) 0 C (-1) 0,comp_zero])
    have e : T ≅ row q := ShortComplex.isoMk (negTerm q) (zeroTerm q) (Szero (C := C))
      (differential q).symm (aug_zero q).symm
    exact (ShortComplex.exact_and_epi_g_iff_of_iso e).2
      ⟨(row_shortExact q).exact,(row_shortExact q).epi_g⟩
  · exact (quasiIsoAt_iff_exactAt' (aug q) i (exactAt_single_obj _ _ _ i hi)).2 (exactOther q i hi)

/-- The actual degree-zero cohomology identifies with the cokernel module C
along the induced homology map of the natural augmentation. -/
noncomputable def H0 [Epi q] : (K q).homology 0 ≅ C := by
  letI : QuasiIso (aug q) := aug_quasiIso q
  letI : QuasiIsoAt (aug q) 0 := QuasiIso.quasiIsoAt 0
  letI : IsIso (homologyMap (aug q) 0) := (quasiIsoAt_iff_isIso_homologyMap (aug q) 0).1 inferInstance
  exact asIso (homologyMap (aug q) 0) ≪≫ singleObjHomologySelfIso _ _ _

theorem HOther (i : ℤ) (hi : i ≠ 0) : IsZero ((K q).homology i) :=
  (exactOther q i hi).isZero_homology

/-- If both terms are projective, the actual kernel double is K-projective. -/
theorem kProjective [Projective (kernel q)] [Projective B] : (K q).IsKProjective := by
  letI : (K q).IsStrictlyLE 0 :=
    (CochainComplex.isStrictlyLE_iff _ 0).2 (fun i hi => outside q i (by omega) (by omega))
  letI : ∀ i : ℤ, Projective ((K q).X i) := fun i => by
    by_cases hn : i = -1
    · subst i
      exact Projective.of_iso (negTerm q).symm inferInstance
    by_cases h0 : i = 0
    · subst i
      exact Projective.of_iso (zeroTerm q).symm inferInstance
    exact (outside q i hn h0).projective
  exact CochainComplex.isKProjective_of_projective _ 0

attribute [local instance] HasDerivedCategory.standard

noncomputable instance augmentation_isIso [Epi q] :
    IsIso (DerivedCategory.Q.map (aug q)) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso A _).2 (aug_quasiIso q)

/-- Genuine derived arrow, represented by the actual projective two-term
complex and a chain map to the desired target complex. -/
noncomputable def roof [Epi q] {L : CochainComplex A ℤ} (f : K q ⟶ L) :
    DerivedCategory.Q.obj (S (C := C)) ⟶ DerivedCategory.Q.obj L :=
  inv (DerivedCategory.Q.map (aug q)) ≫ DerivedCategory.Q.map f

/-- The true bijection between actual chain-homotopy classes out of K
and actual derived arrows out of C[0]. -/
noncomputable def homotopyDerivedEquiv [Epi q] [Projective (kernel q)] [Projective B]
    (L : CochainComplex A ℤ) :
    ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj (K q) ⟶
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L) ≃
    (DerivedCategory.Q.obj (S (C := C)) ⟶ DerivedCategory.Q.obj L) := by
  letI : (K q).IsKProjective := kProjective q
  let e := Equiv.ofBijective DerivedCategory.Qh.map
    (CochainComplex.IsKProjective.Qh_map_bijective (K q)
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj L))
  let e' := Iso.homCongr ((DerivedCategory.quotientCompQhIso A).app (K q))
    ((DerivedCategory.quotientCompQhIso A).app L)
  let e'' := Iso.homCongr (asIso (DerivedCategory.Q.map (aug q))) (Iso.refl (DerivedCategory.Q.obj L))
  exact e.trans (e'.trans e'')

theorem homotopyDerivedEquiv_apply [Epi q] [Projective (kernel q)] [Projective B]
    {L : CochainComplex A ℤ} (f : K q ⟶ L) :
    homotopyDerivedEquiv q L ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map f) =
      roof q f := by
  simp [homotopyDerivedEquiv,roof]
  have h := (DerivedCategory.quotientCompQhIso A).hom.naturality f
  change DerivedCategory.Qh.map ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map f) ≫
    (DerivedCategory.quotientCompQhIso A).hom.app L =
    (DerivedCategory.quotientCompQhIso A).hom.app (K q) ≫ DerivedCategory.Q.map f at h
  rw [h]
  exact Iso.inv_hom_id_assoc ((DerivedCategory.quotientCompQhIso A).app (K q)) _

/-- The literal roof map is onto every actual derived arrow. -/
theorem roof_surjective [Epi q] [Projective (kernel q)] [Projective B]
    (L : CochainComplex A ℤ) : Function.Surjective (roof q (L := L)) := by
  intro u
  obtain ⟨v,hv⟩ := (homotopyDerivedEquiv q L).surjective u
  obtain ⟨f,rfl⟩ := Functor.map_surjective _ v
  exact ⟨f,(homotopyDerivedEquiv_apply q f).symm.trans hv⟩

/-- Equality of genuine derived arrows is exactly actual chain homotopy. -/
theorem roof_eq_iff_homotopy [Epi q] [Projective (kernel q)] [Projective B]
    {L : CochainComplex A ℤ} (f g : K q ⟶ L) :
    roof q f = roof q g ↔ Nonempty (Homotopy f g) := by
  rw [← homotopyDerivedEquiv_apply q f, ← homotopyDerivedEquiv_apply q g,
    (homotopyDerivedEquiv q L).injective.eq_iff]
  exact ⟨fun h => ⟨HomotopyCategory.homotopyOfEq _ _ h⟩,
    fun ⟨h⟩ => HomotopyCategory.eq_of_homotopy _ _ h⟩

end MathLibrary.HomologicalAlgebra.EpiKernelDerivedRoofs
