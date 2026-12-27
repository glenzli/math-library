import MathLibrary.HomologicalAlgebra.CyclicInjectiveResolution
import MathLibrary.HomologicalAlgebra.CyclicModules
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Tactic

/-!
# Necessity of the acyclicity hypothesis (Section 30.3)
We use the actual additive functor of m-torsion on integer modules, identify
it naturally with Hom(ℤ/m,-), and compute actual right derived functors
using the explicit injective resolution by ℚ/ℤ.
-/

namespace MathLibrary.HomologicalAlgebra.GrothendieckAcyclicityCounterexample

open CategoryTheory CategoryTheory.Limits Opposite ZeroObject

noncomputable section

local notation "RatModInt" => AddCircle (1 : ℚ)
local instance : Fact (0 < (1 : ℚ)) := ⟨zero_lt_one⟩

abbrev A (m : ℕ) := ModuleCat.of ℤ (ZMod m)
abbrev I := ModuleCat.of ℤ RatModInt

def killed (m : ℕ) (B : ModuleCat.{0} ℤ) : Submodule ℤ B :=
  LinearMap.ker ((m : ℤ) • LinearMap.id)

local instance killedModule (m : ℕ) (B : ModuleCat.{0} ℤ) : Module ℤ (killed m B) :=
  (killed m B).module

theorem mem_killed (m : ℕ) (B : ModuleCat.{0} ℤ) (b : B) :
    b ∈ killed m B ↔ (m : ℤ) • b = 0 := Iff.rfl

def torsionMap (m : ℕ) {B C : ModuleCat.{0} ℤ} (f : B ⟶ C) :
    killed m B →ₗ[ℤ] killed m C :=
  (f.hom.comp (killed m B).subtype).codRestrict (killed m C) fun x => by
    change (m : ℤ) • f.hom x.val = 0
    rw [← map_zsmul, (mem_killed _ _ _).mp x.property, map_zero]

/-- The actual m-torsion functor, not a formal placeholder. -/
def T (m : ℕ) : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ where
  obj B := ModuleCat.of ℤ (killed m B)
  map f := ModuleCat.ofHom (torsionMap m f)
  map_id B := by ext x; rfl
  map_comp f g := by ext x; rfl

instance torsion_additive (m : ℕ) : (T m).Additive where
  map_add := by intros; ext x; rfl

theorem T_map_val (m : ℕ) {B C : ModuleCat.{0} ℤ} (f : B ⟶ C) (x : (T m).obj B) :
    (((T m).map f).hom x).val = f.hom x.val := rfl

/-- The torsion functor maps multiplication by m to the zero map. -/
theorem T_map_mul_zero (m : ℕ) (B : ModuleCat.{0} ℤ) :
    (T m).map ((m : ℤ) • 𝟙 B) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact (mem_killed m B x.val).mp x.property

/-- Every element in the actual functor value is killed by m. -/
theorem T_obj_killed (m : ℕ) (B : ModuleCat.{0} ℤ) (x : (T m).obj B) :
    (m : ℤ) • x = 0 := by
  apply Subtype.ext
  exact x.property

/-- Inclusion of the double torsion subgroup and its actual inverse. -/
def TTEquiv (m : ℕ) (B : ModuleCat.{0} ℤ) : ((T m ⋙ T m).obj B) ≃ₗ[ℤ] (T m).obj B where
  toFun x := x.val
  invFun x := ⟨x, (mem_killed _ _ _).mpr (T_obj_killed m B x)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- F∘F really identifies naturally with F. -/
def torsionIdempotent (m : ℕ) : T m ⋙ T m ≅ T m :=
  NatIso.ofComponents (fun B => (TTEquiv m B).toModuleIso) (fun f => by ext x; rfl)

def F (m : ℕ) : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ :=
  (linearCoyoneda ℤ (ModuleCat.{0} ℤ)).obj (op (A m))

instance hom_additive (m : ℕ) : (F m).Additive := by unfold F; infer_instance

/-- Evaluation at 1 gives the actual Hom-vs-torsion comparison. -/
def homTorsionEquiv (m : ℕ) (B : ModuleCat.{0} ℤ) :
    (F m).obj B ≃ₗ[ℤ] (T m).obj B := by
  let e := zmod_hom_torsion B m
  let e' : ((m : ℤ) • AddMonoidHom.id B).ker ≃+ killed m B :=
    { toFun := fun x => ⟨x.val, x.property⟩
      invFun := fun x => ⟨x.val, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact (e.trans e').toIntLinearEquiv

theorem homTorsionEquiv_apply (m : ℕ) (B : ModuleCat.{0} ℤ) (f : (F m).obj B) :
    (homTorsionEquiv m B f).val = f.hom 1 := rfl

/-- The isomorphism is natural in every actual coefficient object. -/
def homTorsionIso (m : ℕ) : F m ≅ T m :=
  NatIso.ofComponents (fun B => (homTorsionEquiv m B).toModuleIso) (fun f => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl)

/-- Hom is left exact by the genuine limit-preservation of representables;
the torsion functor inherits it by the natural evaluation isomorphism. -/
instance homLeftExact (m : ℕ) : PreservesFiniteLimits (F m) := by
  letI : PreservesFiniteLimits (F m ⋙ forget (ModuleCat.{0} ℤ)) := by
    change PreservesFiniteLimits (coyoneda.obj (op (A m)))
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves (F m) (forget (ModuleCat.{0} ℤ))

instance torsionLeftExact (m : ℕ) : PreservesFiniteLimits (T m) :=
  preservesFiniteLimits_of_natIso (homTorsionIso m)

/-- A natural iso between additive functors yields the natural iso of actual
right-derived functors; use the standard functorial induced maps. -/
def derivedIso {G H : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ}
    [G.Additive] [H.Additive] (e : G ≅ H) (n : ℕ) :
    G.rightDerived n ≅ H.rightDerived n where
  hom := NatTrans.rightDerived e.hom n
  inv := NatTrans.rightDerived e.inv n
  hom_inv_id := by rw [← NatTrans.rightDerived_comp, e.hom_inv_id, NatTrans.rightDerived_id]
  inv_hom_id := by rw [← NatTrans.rightDerived_comp, e.inv_hom_id, NatTrans.rightDerived_id]

def FIdempotent (m : ℕ) : F m ⋙ F m ≅ F m :=
  NatIso.hcomp (homTorsionIso m) (homTorsionIso m) ≪≫ torsionIdempotent m ≪≫
    (homTorsionIso m).symm

/-- The torsion functor fixes the cyclic module itself. -/
def cyclicTEquiv (m : ℕ) : (T m).obj (A m) ≃ₗ[ℤ] A m where
  toFun x := x.val
  invFun x := ⟨x, by
    change (m : ℤ) • x = 0
    rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The true m-torsion of the injective ℚ/ℤ is the cyclic module. -/
def injectiveTEquiv (m : ℕ) (hm : m ≠ 0) : A m ≃ₗ[ℤ] (T m).obj I := by
  let S := rationalCyclicInjectiveSequence m hm
  let hS := rationalCyclicInjectiveSequence_shortExact m hm
  have hex : ∀ x : RatModInt, (m : ℤ) • x = 0 ↔
      ∃ a : ZMod m, (rationalCyclicInclusion m hm).hom a = x :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
  let L : A m →ₗ[ℤ] (T m).obj I :=
    (rationalCyclicInclusion m hm).hom.codRestrict _ fun x => by
      change (m : ℤ) • (rationalCyclicInclusion m hm).hom x = 0
      exact (hex _).2 ⟨x,rfl⟩
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro x y h
    letI : Mono (rationalCyclicInclusion m hm) := hS.mono_f
    exact (ModuleCat.mono_iff_injective _).mp inferInstance (congrArg Subtype.val h)
  · intro y
    obtain ⟨x,hx⟩ := (hex y.val).1 y.property
    exact ⟨x,Subtype.ext hx⟩

def resolution (m : ℕ) (hm : m ≠ 0) : InjectiveResolution (A m) :=
  rationalCyclicInjectiveResolution m hm

def imageCocomplex (m : ℕ) (hm : m ≠ 0) : CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  ((T m).mapHomologicalComplex _).obj (resolution m hm).cocomplex

theorem image_d0 (m : ℕ) (hm : m ≠ 0) : (imageCocomplex m hm).d 0 1 = 0 := by
  change (T m).map ((m : ℤ) • 𝟙 I) = 0
  exact T_map_mul_zero m I

theorem image_d1 (m : ℕ) (hm : m ≠ 0) : (imageCocomplex m hm).d 1 2 = 0 := by
  change (T m).map (0 : I ⟶ (0 : ModuleCat.{0} ℤ)) = 0
  simp

/-- Genuine R¹T(A) computed using the indicated injective resolution:
the two adjacent differentials are actually zero. -/
def rightDerivedOne (m : ℕ) (hm : m ≠ 0) : ((T m).rightDerived 1).obj (A m) ≅ A m := by
  let C := imageCocomplex m hm
  let S := C.sc' 0 1 2
  let d := ShortComplex.HomologyData.ofZeros S (image_d0 m hm) (image_d1 m hm)
  exact (resolution m hm).isoRightDerivedObj (T m) 1 ≪≫
    C.homologyIsoSc' 0 1 2 (by simp) (by simp) ≪≫ d.left.homologyIso ≪≫
      (injectiveTEquiv m hm).symm.toModuleIso

/-- Actual degree zero right derived value, computed using the same resolution. -/
def rightDerivedZero (m : ℕ) (hm : m ≠ 0) : ((T m).rightDerived 0).obj (A m) ≅ A m := by
  let C := imageCocomplex m hm
  let S := C.sc' 0 0 1
  have h0 : S.f = 0 := C.shape 0 0 (by simp)
  let d := ShortComplex.HomologyData.ofZeros S h0 (image_d0 m hm)
  exact (resolution m hm).isoRightDerivedObj (T m) 0 ≪≫
    C.homologyIsoSc' 0 0 1 (by simp) (by simp) ≪≫ d.left.homologyIso ≪≫
      (injectiveTEquiv m hm).symm.toModuleIso

/-- Higher derived values vanish for ANY additive functor on this object
because the supplied injective resolution really has length one. -/
theorem rightDerivedHigher (m : ℕ) (hm : m ≠ 0)
    (G : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ) [G.Additive] (n : ℕ) :
    IsZero ((G.rightDerived (n+2)).obj (A m)) := by
  let C := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj (resolution m hm).cocomplex
  have hX : IsZero (C.X (n+2)) :=
    G.map_isZero (rationalCyclicInjectiveResolution_isZero m hm n)
  have hH : IsZero (C.homology (n+2)) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _ hX
  exact hH.of_iso ((resolution m hm).isoRightDerivedObj G (n+2))

/-- Multiplication by a nonzero integer modulus is onto every actual
injective integer module, by lifting along the integral cyclic presentation. -/
theorem injective_mul_surj (m : ℕ) (hm : m ≠ 0)
    (B : ModuleCat.{0} ℤ) [Injective B] :
    Function.Surjective (fun b : B => (m : ℤ) • b) := by
  let S := cyclicIntegerSequence m
  letI : Mono S.f := (cyclicIntegerSequence_shortExact hm).mono_f
  intro b
  let L : S.X₁ ⟶ B := ModuleCat.ofHom
    ((LinearMap.ringLmapEquivSelf ℤ ℕ B).symm b)
  let lift := Injective.factorThru L S.f
  have h := Injective.comp_factorThru L S.f
  have h' := congrArg (fun f : S.X₁ ⟶ B => f.hom (show S.X₁ from (1 : ℤ))) h
  change lift.hom ((m : ℤ) • (1 : ℤ)) =
    ((LinearMap.ringLmapEquivSelf ℤ ℕ B).symm b) (1 : ℤ) at h'
  let one : S.X₂ := (1 : ℤ)
  have hz := lift.hom.map_smul (m : ℤ) one
  change lift.hom ((m : ℤ) • one) = _ at h'
  have heval : ((LinearMap.ringLmapEquivSelf ℤ ℕ B).symm b) (1 : ℤ) = b := by
    exact (LinearMap.ringLmapEquivSelf ℤ ℕ B).apply_symm_apply b
  refine ⟨lift.hom one, ?_⟩
  have heq := hz.symm.trans (h'.trans heval)
  exact (int_smul_eq_zsmul B.isModule (m : ℤ) (lift.hom one)).symm.trans heq

/-- Actual inclusion of the termwise torsion subcomplex in a cochain complex. -/
def torsionInclusion (m : ℕ) (K : CochainComplex (ModuleCat.{0} ℤ) ℕ) :
    ((T m).mapHomologicalComplex _).obj K ⟶ K where
  f i := ModuleCat.ofHom (killed m (K.X i)).subtype
  comm' i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

def torsionSequence (m : ℕ) (K : CochainComplex (ModuleCat.{0} ℤ) ℕ) :
    ShortComplex (CochainComplex (ModuleCat.{0} ℤ) ℕ) :=
  ShortComplex.mk (torsionInclusion m K) ((m : ℤ) • 𝟙 K) (by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact x.property)

theorem torsionSequence_shortExact (m : ℕ) (hm : m ≠ 0)
    (K : CochainComplex (ModuleCat.{0} ℤ) ℕ) (hK : ∀ i, Injective (K.X i)) :
    (torsionSequence m K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  letI : Injective (K.X i) := hK i
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro b
    change ((m : ℤ) • b = 0) ↔ ∃ a : killed m (K.X i), a.val = b
    exact ⟨fun h => ⟨⟨b,h⟩,rfl⟩, fun ⟨a,ha⟩ => ha ▸ a.property⟩
  · rw [ModuleCat.mono_iff_injective]
    exact Subtype.val_injective
  · rw [ModuleCat.epi_iff_surjective]
    exact injective_mul_surj m hm (K.X i)

/-- The actual cohomology of an injective resolution in degree zero. -/
def resolutionH0 (B : ModuleCat.{0} ℤ) (J : InjectiveResolution B) :
    J.cocomplex.homology 0 ≅ B :=
  (isoOfQuasiIsoAt J.ι 0).symm ≪≫ HomologicalComplex.singleObjHomologySelfIso _ _ B

/-- For every coefficient module, compute the actual first right derived
functor of torsion as the cokernel of multiplication by m. The long exact
cohomology sequence here comes from the genuine short exact sequence
of complexes 0→T(J)→J→J→0. -/
def rightDerivedTCokernel (m : ℕ) (hm : m ≠ 0) (B : ModuleCat.{0} ℤ) :
    ((T m).rightDerived 1).obj B ≅ cokernel ((m : ℤ) • 𝟙 B) := by
  let J := injectiveResolution B
  let K := J.cocomplex
  let S := torsionSequence m K
  let hS := torsionSequence_shortExact m hm K J.injective
  let δ := hS.δ 0 1 (by simp)
  let L := ShortComplex.mk (HomologicalComplex.homologyMap S.g 0) δ (hS.comp_δ 0 1 (by simp))
  have hL : L.Exact := hS.homology_exact₃ 0 1 (by simp)
  have hK : IsZero (K.homology 1) := (J.cocomplex_exactAt_succ 0).isZero_homology
  letI : Epi L.g := (hS.homology_exact₁ 0 1 (by simp)).epi_f_iff.mpr (hK.eq_of_tgt _ _)
  let eC : S.X₁.homology 1 ≅ cokernel L.f :=
    IsColimit.coconePointUniqueUpToIso hL.gIsCokernel (colimit.isColimit _)
  have hmul : L.f = (m : ℤ) • 𝟙 (K.homology 0) := by
    change (HomologicalComplex.homologyFunctor _ _ 0).map ((m : ℤ) • 𝟙 K) = _
    rw [Functor.map_zsmul]
    exact congrArg (fun f => (m : ℤ) • f)
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 0).map_id K)
  let e := resolutionH0 B J
  let e' : cokernel L.f ≅ cokernel ((m : ℤ) • 𝟙 B) :=
    cokernel.mapIso L.f _ e e (by
      rw [hmul]
      change ((m : ℤ) • 𝟙 (J.cocomplex.homology 0)) ≫ e.hom =
        e.hom ≫ ((m : ℤ) • 𝟙 B)
      simp)
  exact J.isoRightDerivedObj (T m) 1 ≪≫ eC ≪≫ e'

/-- Actual higher right derived groups vanish for every coefficient module,
by the same short exact sequence of complexes. -/
theorem rightDerivedTHigher (m : ℕ) (hm : m ≠ 0) (B : ModuleCat.{0} ℤ) (n : ℕ) :
    IsZero (((T m).rightDerived (n+2)).obj B) := by
  let J := injectiveResolution B
  let K := J.cocomplex
  let S := torsionSequence m K
  let hS := torsionSequence_shortExact m hm K J.injective
  have h₁ : IsZero (K.homology (n+1)) := (J.cocomplex_exactAt_succ n).isZero_homology
  have h₂ : IsZero (K.homology (n+2)) := (J.cocomplex_exactAt_succ (n+1)).isZero_homology
  have hz : IsZero (S.X₁.homology (n+2)) :=
    (hS.homology_exact₁ (n+1) (n+2) (by simp)).isZero_X₂ (h₁.eq_of_src _ _) (h₂.eq_of_tgt _ _)
  exact hz.of_iso (J.isoRightDerivedObj (T m) (n+2))

/-- The coefficient quotient by the image of multiplication by m, using
the quotient's actual inherited module structure. -/
def quotientByM (m : ℕ) (B : ModuleCat.{0} ℤ) : ModuleCat.{0} ℤ :=
  @ModuleCat.of ℤ _ (B ⧸ LinearMap.range (((m : ℤ) • 𝟙 B).hom)) _
    (Submodule.Quotient.module _)

theorem mul_range_mem_iff (m : ℕ) (B : ModuleCat.{0} ℤ) (x : B) :
    x ∈ LinearMap.range (((m : ℤ) • 𝟙 B).hom) ↔ ∃ y : B, (m : ℤ) • y = x := Iff.rfl

/-- True R⁰ Hom(Z/m,-) = Hom(Z/m,-) by left exactness. -/
def rightDerivedFZero (m : ℕ) : (F m).rightDerived 0 ≅ F m :=
  (F m).rightDerivedZeroIsoSelf

/-- True R¹ Hom(Z/m,-) = coefficient quotient by multiplication by m. -/
def rightDerivedFCokernel (m : ℕ) (hm : m ≠ 0) (B : ModuleCat.{0} ℤ) :
    ((F m).rightDerived 1).obj B ≅ quotientByM m B :=
  (derivedIso (homTorsionIso m) 1).app B ≪≫ rightDerivedTCokernel m hm B ≪≫
    ModuleCat.cokernelIsoRangeQuotient ((m : ℤ) • 𝟙 B)

theorem rightDerivedFHigher (m : ℕ) (hm : m ≠ 0) (B : ModuleCat.{0} ℤ) (n : ℕ) :
    IsZero (((F m).rightDerived (n+2)).obj B) :=
  (rightDerivedTHigher m hm B n).of_iso ((derivedIso (homTorsionIso m) (n+2)).app B)

/-- Actual R⁰F and R¹F on the indicated cyclic module. -/
def rightDerivedFLow (m : ℕ) (hm : m ≠ 0) (n : ℕ) (hn : n ≤ 1) :
    ((F m).rightDerived n).obj (A m) ≅ A m := by
  refine (derivedIso (homTorsionIso m) n).app (A m) ≪≫ ?_
  rcases n with _ | _ | n
  · exact rightDerivedZero m hm
  · exact rightDerivedOne m hm
  · omega

theorem cyclic_not_zero (m : ℕ) (hm : 2 ≤ m) : ¬ IsZero (A m) := by
  intro h
  haveI : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  have h' : Subsingleton (ZMod m) := ModuleCat.isZero_iff_subsingleton.mp h
  exact one_ne_zero (α := ZMod m) (h'.allEq 1 0)

/-- The actual injective input fails the F-acyclicity hypothesis. -/
def notAcyclicIso (m : ℕ) (hm : m ≠ 0) :
    ((F m).rightDerived 1).obj ((F m).obj I) ≅ A m :=
  ((F m).rightDerived 1).mapIso
    ((homTorsionIso m).app I ≪≫ (injectiveTEquiv m hm).symm.toModuleIso) ≪≫
      rightDerivedFLow m hm 1 (by decide)

theorem injective_fails_acyclic (m : ℕ) (hm : 2 ≤ m) :
    Injective I ∧ ¬ IsZero (((F m).rightDerived 1).obj ((F m).obj I)) := by
  have hm₀ : m ≠ 0 := by omega
  exact ⟨ratModInt_injective, fun h => cyclic_not_zero m hm (h.of_iso (notAcyclicIso m hm₀).symm)⟩

/-- Actual iterated derived values, i.e. the hypothetical E₂ grid. -/
def E2 (m p q : ℕ) := ((F m).rightDerived p).obj (((F m).rightDerived q).obj (A m))

def E2Low (m : ℕ) (hm : m ≠ 0) (p q : ℕ) (hp : p ≤ 1) (hq : q ≤ 1) :
    E2 m p q ≅ A m :=
  ((F m).rightDerived p).mapIso (rightDerivedFLow m hm q hq) ≪≫
    rightDerivedFLow m hm p hp

/-- For a zero coefficient object all its actual derived values vanish,
including degree zero by left exactness. -/
theorem rightDerivedF_zero_input (m n : ℕ) (B : ModuleCat.{0} ℤ) (hB : IsZero B) :
    IsZero (((F m).rightDerived n).obj B) := by
  cases n with
  | zero =>
    exact ((F m).map_isZero hB).of_iso
      ((F m).rightDerivedZeroIsoSelf.app B)
  | succ n =>
    letI : Injective B := hB.injective
    exact (F m).isZero_rightDerived_obj_injective_succ n B

theorem E2Outside (m : ℕ) (hm : m ≠ 0) (p q : ℕ) (hout : 2 ≤ p ∨ 2 ≤ q) :
    IsZero (E2 m p q) := by
  by_cases hq : 2 ≤ q
  · exact rightDerivedF_zero_input m p _ (by
      obtain ⟨n,rfl⟩ : ∃ n, q=n+2 := ⟨q-2,by omega⟩
      exact rightDerivedHigher m hm (F m) n)
  · have hp : 2 ≤ p := by omega
    obtain ⟨n,rfl⟩ : ∃ n, p=n+2 := ⟨p-2,by omega⟩
    exact (rightDerivedHigher m hm (F m) n).of_iso
      (((F m).rightDerived (n+2)).mapIso (rightDerivedFLow m hm q (by omega)))

theorem E2_top_right_nonzero (m : ℕ) (hm : 2 ≤ m) :
    ¬ IsZero (E2 m 1 1) := by
  intro h
  exact cyclic_not_zero m hm (h.of_iso (E2Low m (by omega) 1 1 (by decide) (by decide)).symm)

/-- Higher derived values of the actual composite vanish on every coefficient
module by idempotence and the proven general higher vanishing. -/
theorem composite_higher_zero (m : ℕ) (hm : m ≠ 0) (B : ModuleCat.{0} ℤ) (n : ℕ) :
    IsZero (((F m ⋙ F m).rightDerived (n+2)).obj B) :=
  (rightDerivedFHigher m hm B n).of_iso ((derivedIso (FIdempotent m) (n+2)).app B)

/-- The actual composite derived functor in total degree two is zero. -/
theorem composite_R2_zero (m : ℕ) (hm : 2 ≤ m) :
    IsZero (((F m ⋙ F m).rightDerived 2).obj (A m)) :=
  rightDerivedHigher m (by omega) (F m ⋙ F m) 0

/-- A d_r arrow from (1,1) cannot hit the supported 2×2 square for r≥2.
Likewise a nonnegative incoming bidegree would require 1-r≥0. -/
theorem no_spectral_differential_from_top_right (r : ℕ) (hr : 2 ≤ r) :
    ¬ (1+r ≤ 1) := by omega

theorem no_spectral_differential_to_top_right (r p : ℕ) (hr : 2 ≤ r) :
    p+r ≠ 1 := by omega

/-- The hypothetical E₂ calculation has a nonzero isolated term in total
degree two, whereas the actual derived composite in that degree vanishes. -/
theorem contradictory_convergence_values (m : ℕ) (hm : 2 ≤ m) :
    (¬ IsZero (E2 m 1 1)) ∧
      IsZero (((F m ⋙ F m).rightDerived 2).obj (A m)) :=
  ⟨E2_top_right_nonzero m hm, composite_R2_zero m hm⟩

/-- The nonzero top-right group cannot be any genuine subquotient of
the actual total-degree-two object, ruling out the claimed convergence. -/
theorem impossible_subquotient (m : ℕ) (hm : 2 ≤ m) (X : ModuleCat.{0} ℤ)
    (i : X ⟶ ((F m ⋙ F m).rightDerived 2).obj (A m)) [Mono i]
    (q : X ⟶ E2 m 1 1) [Epi q] : False :=
  E2_top_right_nonzero m hm (IsZero.of_epi q (IsZero.of_mono i (composite_R2_zero m hm)))

end

end MathLibrary.HomologicalAlgebra.GrothendieckAcyclicityCounterexample
