import MathLibrary.HomologicalAlgebra.PolynomialCyclicTor
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Tactic

/-! Concrete derived extension of scalars from k[t] to k[t]/(t),
computed using the genuine two-term projective resolution. -/

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits ZeroObject
open TensorProduct
open scoped TensorProduct ChangeOfRings
open MathLibrary.HomologicalAlgebra

namespace MathLibrary.HomologicalAlgebra.PolynomialDerivedBaseChange

noncomputable section
variable (k : Type) [Field k]

abbrev R := Polynomial k
abbrev S := R k ⧸ polynomialPowerIdeal k 1
def q : R k →+* S k := algebraMap (R k) (S k)

abbrev RMod := ModuleCat (R k)
abbrev SMod := ModuleCat (S k)
abbrev Rfree : RMod k := ModuleCat.of (R k) (R k)
abbrev Sfree : SMod k := ModuleCat.of (S k) (S k)
abbrev F : RMod k ⥤ SMod k := ModuleCat.extendScalars (q k)

/-- The actual free resolution of R/(t^m), in homological degrees 1,0. -/
def resolution (m : ℕ) : ProjectiveResolution (polynomialCyclicModule k m) := by
  let T := polynomialCyclicSequence k m
  letI : Projective T.X₁ := by change Projective (Rfree k); infer_instance
  letI : Projective T.X₂ := by change Projective (Rfree k); infer_instance
  exact twoTermProjectiveResolution T (polynomialCyclicSequence_shortExact k m)

theorem resolution_d (m : ℕ) :
    (resolution k m).complex.d 1 0 = (polynomialCyclicSequence k m).f :=
  by rfl

/-- The genuine S-linear extension-of-scalars chain complex. -/
def modelNat (m : ℕ) : ChainComplex (SMod k) ℕ :=
  ((F k).mapHomologicalComplex (ComplexShape.down ℕ)).obj (resolution k m).complex

/-- Extension of R as a rank-one free module to the quotient S has rank one. -/
def extendFree : (F k).obj (Rfree k) ≅ Sfree k := by
  exact (AlgebraTensorModule.rid (R k) (S k) (S k)).toModuleIso

theorem q_X : q k (Polynomial.X : R k) = 0 := by
  change Ideal.Quotient.mk (polynomialPowerIdeal k 1) (Polynomial.X : R k) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, polynomialPowerIdeal, pow_one]
  exact Ideal.subset_span (by simp)

theorem q_Xpow (m : ℕ) (hm : 0 < m) : q k ((Polynomial.X : R k)^m) = 0 := by
  rw [map_pow,q_X,zero_pow (Nat.ne_of_gt hm)]

/-- The differential of the base-changed free resolution is zero because
the polynomial variable is zero in the actual quotient algebra. -/
theorem extend_d_zero (m : ℕ) (hm : 0 < m) :
    (F k).map (polynomialCyclicSequence k m).f = 0 := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro a
  change R k at a
  change (F k).map (polynomialCyclicSequence k m).f
    ((1:S k) ⊗ₜ[R k] a) = 0
  have he := ModuleCat.ExtendScalars.map_tmul (q k) (polynomialCyclicSequence k m).f (1:S k) a
  refine he.trans ?_
  change (1:S k) ⊗ₜ[R k] ((Polynomial.X : R k)^m * a) = 0
  rw [← smul_eq_mul, ← TensorProduct.smul_tmul]
  change (q k ((Polynomial.X:R k)^m) * 1) ⊗ₜ[R k] a = 0
  rw [q_Xpow k m hm, zero_mul, TensorProduct.zero_tmul]

theorem modelNat_d_zero (m : ℕ) (hm : 0 < m) (i j : ℕ) :
    (modelNat k m).d i j = 0 := by
  change (F k).map ((resolution k m).complex.d i j) = 0
  by_cases hij : j+1 = i
  · subst i
    cases j with
    | zero =>
      rw [resolution_d]
      exact extend_d_zero k m hm
    | succ j =>
      have hd : (resolution k m).complex.d (j+1+1) (j+1) = 0 := by
        have hz : IsZero ((resolution k m).complex.X (j+1+1)) := by
          change IsZero (0:RMod k)
          exact isZero_zero _
        exact hz.eq_of_src _ _
      rw [hd,Functor.map_zero]
  · rw [(resolution k m).complex.shape _ _ hij,Functor.map_zero]

/-- Under the actual extension functor the two surviving terms are S. -/
def modelNat_X0 (m : ℕ) : (modelNat k m).X 0 ≅ Sfree k := extendFree k

def modelNat_X1 (m : ℕ) : (modelNat k m).X 1 ≅ Sfree k := extendFree k

theorem modelNat_Xhigher (m n : ℕ) : IsZero ((modelNat k m).X (n+2)) := by
  change IsZero ((F k).obj (0:RMod k))
  exact Functor.map_isZero _ (isZero_zero _)

/-- For the actual zero-differential model, homology is the term itself. -/
def modelNat_homology (m : ℕ) (hm : 0 < m) (n : ℕ) :
    (modelNat k m).homology n ≅ (modelNat k m).X n := by
  let T := (modelNat k m).sc n
  have hf : T.f = 0 := modelNat_d_zero k m hm _ _
  have hg : T.g = 0 := modelNat_d_zero k m hm _ _
  exact T.leftHomologyIso.symm ≪≫ (T.cyclesIsoLeftHomology hf).symm ≪≫ T.cyclesIsoX₂ hg

/-- Place the actual resolution in cohomological degrees -1 and 0. -/
def projectiveCochain (m : ℕ) : CochainComplex (RMod k) ℤ :=
  (resolution k m).complex.extend ComplexShape.embeddingDownNat

def cochainAug (m : ℕ) := HomologicalComplex.extendMap (resolution k m).π
  ComplexShape.embeddingDownNat

theorem cochainAug_quasiIso (m : ℕ) : QuasiIso (cochainAug k m) :=
  (HomologicalComplex.quasiIso_extendMap_iff _ _ (resolution k m).π ComplexShape.embeddingDownNat).2 inferInstance

/-- The concrete derived scalar extension model in cohomological grading.
This computes the derived operation by applying the actual functor to the
bounded projective replacement; no abstract global derived tensor API is assumed. -/
def model (m : ℕ) : CochainComplex (SMod k) ℤ :=
  (modelNat k m).extend ComplexShape.embeddingDownNat

def HnegOne (m : ℕ) (hm : 0 < m) : (model k m).homology (-1) ≅ Sfree k :=
  (modelNat k m).extendHomologyIso ComplexShape.embeddingDownNat (j:=1) rfl ≪≫
    modelNat_homology k m hm 1 ≪≫ modelNat_X1 k m

def Hzero (m : ℕ) (hm : 0 < m) : (model k m).homology 0 ≅ Sfree k :=
  (modelNat k m).extendHomologyIso ComplexShape.embeddingDownNat (j:=0) rfl ≪≫
    modelNat_homology k m hm 0 ≪≫ modelNat_X0 k m

theorem Hother (m : ℕ) (hm : 0 < m) (i : ℤ) (hi0 : i ≠ 0) (hi1 : i ≠ -1) :
    IsZero ((model k m).homology i) := by
  by_cases hn : i ≤ 0
  · let j : ℕ := (-i).toNat
    have hj : ComplexShape.embeddingDownNat.f j = i := by
      change -(j:ℤ) = i
      dsimp [j]
      omega
    have hj2 : 2 ≤ j := by
      change 2 ≤ (-i).toNat
      omega
    exact (modelNat_Xhigher k m (j-2)).of_iso
      ((modelNat k m).extendHomologyIso ComplexShape.embeddingDownNat hj ≪≫
        modelNat_homology k m hm j ≪≫ eqToIso (by congr 1; omega))
  · have hnot : ∀ j, ComplexShape.embeddingDownNat.f j ≠ i := by
      intro j hj
      change -(j:ℤ) = i at hj
      omega
    exact ShortComplex.isZero_homology_of_isZero_X₂ _ ((modelNat k m).isZero_extend_X _ i hnot)

/-- The ordinary extension of scalars is the actual cokernel of the
base-changed differential, which is zero. Thus ordinary extension is S. -/
def ordinary (m : ℕ) (hm : 0 < m) :
    (F k).obj (polynomialCyclicModule k m) ≅ Sfree k := by
  let T := polynomialCyclicSequence k m
  let hT := (polynomialCyclicSequence_shortExact k m).gIsCokernel
  let hF := CokernelCofork.mapIsColimit _ hT (F k)
  let E : (F k).obj T.X₃ ≅ cokernel ((F k).map T.f) :=
    IsColimit.coconePointUniqueUpToIso hF (colimit.isColimit _)
  exact E ≪≫ cokernelIsoOfEq (extend_d_zero k m hm) ≪≫
    cokernelZeroIsoTarget ≪≫ extendFree k

/-- In fact the genuine augmentation after scalar extension is an
isomorphism on the zero-degree term, not merely an abstract comparison. -/
theorem ordinary_aug_isIso (m : ℕ) (hm : 0 < m) :
    IsIso ((F k).map (polynomialCyclicSequence k m).g) := by
  let T := polynomialCyclicSequence k m
  let hT := (polynomialCyclicSequence_shortExact k m).gIsCokernel
  let hF := CokernelCofork.mapIsColimit _ hT (F k)
  let E : (F k).obj T.X₃ ≅ cokernel ((F k).map T.f) :=
    IsColimit.coconePointUniqueUpToIso hF (colimit.isColimit _)
  have hpi : IsIso (cokernel.π ((F k).map T.f)) := by
    rw [← π_comp_cokernelIsoOfEq_inv (show (F k).map T.f = 0 from extend_d_zero k m hm)]
    infer_instance
  have he : cokernel.π ((F k).map T.f) ≫ E.inv = (F k).map T.g :=
    IsColimit.comp_coconePointUniqueUpToIso_inv hF (colimit.isColimit _) WalkingParallelPair.one
  rw [← he]
  infer_instance

/-- The cohomologically graded replacement is a bounded complex of
actual projective modules. -/
theorem projectiveCochain_terms (m : ℕ) (i : ℤ) :
    Projective ((projectiveCochain k m).X i) := by
  by_cases hi : ∃ j, ComplexShape.embeddingDownNat.f j = i
  · obtain ⟨j,hj⟩ := hi
    exact Projective.of_iso ((resolution k m).complex.extendXIso ComplexShape.embeddingDownNat hj).symm
      ((resolution k m).projective j)
  · exact ((resolution k m).complex.isZero_extend_X ComplexShape.embeddingDownNat i
      (fun j hj => hi ⟨j,hj⟩)).projective

/-- The projective replacement is supported only in degrees -1,0. -/
theorem projectiveCochain_support (m : ℕ) (i : ℤ) (hi0 : i ≠ 0) (hi1 : i ≠ -1) :
    IsZero ((projectiveCochain k m).X i) := by
  by_cases hi : ∃ a, ComplexShape.embeddingDownNat.f a = i
  · obtain ⟨a,ha⟩ := hi
    have ha' : -(a:ℤ) = i := ha
    have h2 : 2 ≤ a := by omega
    have hz : IsZero ((resolution k m).complex.X a) := by
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h2
      rw [Nat.add_comm]
      change IsZero (0:RMod k)
      exact isZero_zero _
    exact hz.of_iso ((resolution k m).complex.extendXIso ComplexShape.embeddingDownNat ha)
  · exact (resolution k m).complex.isZero_extend_X ComplexShape.embeddingDownNat i
      (fun a ha => hi ⟨a,ha⟩)

abbrev directModel (m : ℕ) : CochainComplex (SMod k) ℤ :=
  ((F k).mapHomologicalComplex (ComplexShape.up ℤ)).obj (projectiveCochain k m)

/-- Both grading conversion and termwise scalar extension commute
in this concrete computation; every actual differential vanishes. -/
theorem directModel_d_zero (m : ℕ) (hm : 0 < m) (i j : ℤ) :
    (directModel k m).d i j = 0 := by
  by_cases hi : ∃ a, ComplexShape.embeddingDownNat.f a = i
  · by_cases hj : ∃ b, ComplexShape.embeddingDownNat.f b = j
    · obtain ⟨a,ha⟩ := hi
      obtain ⟨b,hb⟩ := hj
      change (F k).map ((projectiveCochain k m).d i j) = 0
      rw [show (projectiveCochain k m).d i j = _ from
        (resolution k m).complex.extend_d_eq ComplexShape.embeddingDownNat ha hb]
      let E := (resolution k m).complex.extendXIso ComplexShape.embeddingDownNat ha
      let L := (resolution k m).complex.extendXIso ComplexShape.embeddingDownNat hb
      change (F k).map (E.hom ≫ (resolution k m).complex.d a b ≫ L.inv) = 0
      rw [(F k).map_comp, (F k).map_comp]
      have h0 := modelNat_d_zero k m hm a b
      change (F k).map ((resolution k m).complex.d a b) = 0 at h0
      rw [h0,zero_comp,comp_zero]
    · exact ((F k).map_isZero ((resolution k m).complex.isZero_extend_X ComplexShape.embeddingDownNat j
        (fun b hb => hj ⟨b,hb⟩))).eq_of_tgt _ _
  · exact ((F k).map_isZero ((resolution k m).complex.isZero_extend_X ComplexShape.embeddingDownNat i
      (fun a ha => hi ⟨a,ha⟩))).eq_of_src _ _

theorem model_d_zero (m : ℕ) (hm : 0 < m) (i j : ℤ) : (model k m).d i j = 0 := by
  by_cases hi : ∃ a, ComplexShape.embeddingDownNat.f a = i
  · by_cases hj : ∃ b, ComplexShape.embeddingDownNat.f b = j
    · obtain ⟨a,ha⟩ := hi
      obtain ⟨b,hb⟩ := hj
      change ((modelNat k m).extend ComplexShape.embeddingDownNat).d i j = 0
      rw [(modelNat k m).extend_d_eq ComplexShape.embeddingDownNat ha hb,
        modelNat_d_zero k m hm a b,zero_comp,comp_zero]
    · exact ((modelNat k m).isZero_extend_X ComplexShape.embeddingDownNat j
        (fun b hb => hj ⟨b,hb⟩)).eq_of_tgt _ _
  · exact ((modelNat k m).isZero_extend_X ComplexShape.embeddingDownNat i
      (fun a ha => hi ⟨a,ha⟩)).eq_of_src _ _

/-- Actual termwise base change of the cochain projective replacement agrees
with the explicitly computed model as complexes, not just on homology. -/
def modelComparison (m : ℕ) (hm : 0 < m) : directModel k m ≅ model k m := by
  refine HomologicalComplex.Hom.isoOfComponents (fun i => ?_) ?_
  · by_cases hi : ∃ a, ComplexShape.embeddingDownNat.f a = i
    · let a := Classical.choose hi
      have ha := Classical.choose_spec hi
      exact (F k).mapIso ((resolution k m).complex.extendXIso ComplexShape.embeddingDownNat ha) ≪≫
        ((modelNat k m).extendXIso ComplexShape.embeddingDownNat ha).symm
    · exact ((F k).map_isZero ((resolution k m).complex.isZero_extend_X ComplexShape.embeddingDownNat i
        (fun a ha => hi ⟨a,ha⟩))).iso
        ((modelNat k m).isZero_extend_X ComplexShape.embeddingDownNat i (fun a ha => hi ⟨a,ha⟩))
  · intro i j _
    rw [directModel_d_zero k m hm,model_d_zero k m hm,zero_comp,comp_zero]

variable [HasDerivedCategory (SMod k)]
/-- The actual derived-category object represented by the concrete model. -/

def derivedObject (m : ℕ) : DerivedCategory (SMod k) :=
  DerivedCategory.Q.obj (model k m)

/-- This derived object is isomorphic to applying the genuine
extension-of-scalars functor termwise to the actual cochain replacement. -/
def derivedObjectComparison (m : ℕ) (hm : 0 < m) :
    DerivedCategory.Q.obj (directModel k m) ≅ derivedObject k m :=
  DerivedCategory.Q.mapIso (modelComparison k m hm)

/-- All cohomology objects of this actual derived-category object, via the
standard homology functor, in the two nonzero degrees. -/
def derivedH0 (m : ℕ) (hm : 0 < m) :
    (DerivedCategory.homologyFunctor (SMod k) 0).obj (derivedObject k m) ≅ Sfree k :=
  (DerivedCategory.homologyFunctorFactors (SMod k) 0).app (model k m) ≪≫ Hzero k m hm

def derivedHnegOne (m : ℕ) (hm : 0 < m) :
    (DerivedCategory.homologyFunctor (SMod k) (-1)).obj (derivedObject k m) ≅ Sfree k :=
  (DerivedCategory.homologyFunctorFactors (SMod k) (-1)).app (model k m) ≪≫ HnegOne k m hm

theorem derivedHother (m : ℕ) (hm : 0 < m) (i : ℤ) (hi0 : i ≠ 0) (hi1 : i ≠ -1) :
    IsZero ((DerivedCategory.homologyFunctor (SMod k) i).obj (derivedObject k m)) :=
  (Hother k m hm i hi0 hi1).of_iso ((DerivedCategory.homologyFunctorFactors (SMod k) i).app (model k m))

end
end MathLibrary.HomologicalAlgebra.PolynomialDerivedBaseChange
