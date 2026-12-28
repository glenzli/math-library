import MathLibrary.HomologicalAlgebra.CyclicModules
import MathLibrary.HomologicalAlgebra.CyclicInjectiveResolution
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Algebra.Homology.HomologySequence

set_option autoImplicit false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.MonoidalCategory
open TensorProduct HomologicalComplex

namespace MathLibrary.HomologicalAlgebra.RationalCircleFlatDimension

abbrev D := AddCircle (1 : ℚ)
abbrev Dmod := ModuleCat.of ℤ D

local instance positivePeriod : Fact (0 < (1 : ℚ)) := ⟨zero_lt_one⟩

def inclusion : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℚ :=
  ModuleCat.ofHom (Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap

def quotient : ModuleCat.of ℤ ℚ ⟶ Dmod :=
  ModuleCat.ofHom (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).toIntLinearMap

/-- The actual Z → Q → Q/Z sequence, not merely abstract divisible modules. -/
def resolution : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk inclusion quotient (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro n
    change ((n : ℚ) : D) = 0
    exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).2 ⟨n, by simp⟩)

theorem resolution_exact : resolution.ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change ∀ q : ℚ, (q : D) = 0 ↔ ∃ n : ℤ, (n : ℚ) = q
    intro q
    simpa using (AddCircle.coe_eq_zero_iff (p := (1 : ℚ)) (x := q))
  · rw [ModuleCat.mono_iff_injective]
    change Function.Injective (fun n : ℤ => (n : ℚ))
    intro n m h
    change (n : ℚ) = (m : ℚ) at h
    exact_mod_cast h
  · rw [ModuleCat.epi_iff_surjective]
    change Function.Surjective quotient.hom
    exact QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ))

/-- Both terms of this actual length-one resolution are flat over the integers. -/
theorem integral_flat : Module.Flat ℤ ℤ := inferInstance
theorem rational_flat : Module.Flat ℤ ℚ := inferInstance

/-- A flat resolution of length at most one, expressed by its true augmented short exact sequence. -/
def HasFlatResolutionLengthOne (N : ModuleCat ℤ) : Prop :=
  ∃ S : ShortComplex (ModuleCat ℤ), S.X₃ = N ∧ S.ShortExact ∧
    Module.Flat ℤ S.X₁ ∧ Module.Flat ℤ S.X₂

theorem flat_resolution_length_one : HasFlatResolutionLengthOne Dmod :=
  ⟨resolution, rfl, resolution_exact, integral_flat, rational_flat⟩

/-- Multiplication by any positive modulus is onto Q/Z. -/
theorem mul_surjective {m : ℕ} (hm : m ≠ 0) :
    Function.Surjective (fun x : D => (m : ℤ) • x) := by
  intro x
  exact ⟨DivisibleBy.div x (m : ℤ), DivisibleBy.div_cancel x (by exact_mod_cast hm)⟩

def mulD (m : ℕ) : Dmod ⟶ Dmod := (m : ℤ) • 𝟙 Dmod

/-- The genuine kernel of multiplication by m is the cyclic quotient Z/m. -/
noncomputable def torsionIso {m : ℕ} (hm : m ≠ 0) :
    ModuleCat.of ℤ (ZMod m) ≅ kernel (mulD m) := by
  let S := rationalCyclicInjectiveSequence m hm
  let h := rationalCyclicInjectiveSequence_shortExact m hm
  letI : Mono S.f := h.mono_f
  exact h.exact.fIsKernel.conePointUniqueUpToIso (limit.isLimit _)

/-- The kernel coordinate is the actual inclusion, so residue 1 represents [1/m]. -/
theorem torsionIso_fac {m : ℕ} (hm : m ≠ 0) :
    (torsionIso hm).hom ≫ kernel.ι (mulD m) = rationalCyclicInclusion m hm := by
  let S := rationalCyclicInjectiveSequence m hm
  let h := rationalCyclicInjectiveSequence_shortExact m hm
  letI : Mono S.f := h.mono_f
  exact IsLimit.conePointUniqueUpToIso_hom_comp h.exact.fIsKernel (limit.isLimit (parallelPair (mulD m) 0))
    WalkingParallelPair.zero

theorem torsion_generator {m : ℕ} (hm : m ≠ 0) (a : ℤ) :
    (kernel.ι (mulD m)) ((torsionIso hm).hom (a : ZMod m)) =
      (((a : ℚ) / (m : ℚ) : ℚ) : D) := by
  have h := congrArg (fun f : ModuleCat.of ℤ (ZMod m) ⟶ Dmod => f (a : ZMod m))
    (torsionIso_fac hm)
  exact h.trans (rationalCyclicInclusion_intCast m hm a)

theorem torsion_order {m : ℕ} (hm : m ≠ 0) :
    addOrderOf (((1 / (m : ℚ) : ℚ) : D)) = m :=
  AddCircle.addOrderOf_period_div (Nat.pos_of_ne_zero hm)

theorem cyclic_annihilated (m : ℕ) (x : ZMod m) : (m : ℤ) • x = 0 := by
  rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

/-- Every actual tensor class is zero: divide the second factor by the modulus
and move that integer to the cyclic first factor. -/
theorem cyclic_tensor_zero {m : ℕ} (hm : m ≠ 0) :
    IsZero (ModuleCat.of ℤ (ZMod m ⊗[ℤ] D)) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun x y => ?_⟩
  have hz : ∀ t : ZMod m ⊗[ℤ] D, t = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul x y =>
        obtain ⟨z,rfl⟩ := mul_surjective hm y
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', cyclic_annihilated, zero_tmul]
    | add x y hx hy => rw [hx,hy,add_zero]
  exact (hz x).trans (hz y).symm

theorem reversed_tensor_zero {m : ℕ} (hm : m ≠ 0) :
    IsZero (ModuleCat.of ℤ (D ⊗[ℤ] ZMod m)) :=
  (cyclic_tensor_zero hm).of_iso (TensorProduct.comm ℤ D (ZMod m)).toModuleIso

/-- Actual first-variable derived tensor in degree zero; the source resolves the
first cyclic factor. -/
theorem torFirst_zero {m : ℕ} (hm : m ≠ 0) :
    IsZero (((Tor' (ModuleCat ℤ) 0).obj (ModuleCat.of ℤ (ZMod m))).obj Dmod) := by
  change IsZero (((tensorRight Dmod).leftDerived 0).obj (ModuleCat.of ℤ (ZMod m)))
  letI : PreservesFiniteColimits (tensorRight Dmod) :=
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Dmod)
  exact (cyclic_tensor_zero hm).of_iso
    ((tensorRight Dmod).leftDerivedZeroIsoSelf.app (ModuleCat.of ℤ (ZMod m)))

/-- The identical computation with the cyclic module in the resolved second slot. -/
theorem torSecond_zero {m : ℕ} (hm : m ≠ 0) :
    IsZero (((Tor (ModuleCat ℤ) 0).obj Dmod).obj (ModuleCat.of ℤ (ZMod m))) := by
  change IsZero (((tensorLeft Dmod).leftDerived 0).obj (ModuleCat.of ℤ (ZMod m)))
  exact (reversed_tensor_zero hm).of_iso
    ((tensorLeft Dmod).leftDerivedZeroIsoSelf.app (ModuleCat.of ℤ (ZMod m)))

noncomputable def torFirst_one {m : ℕ} (hm : m ≠ 0) :
    (((Tor' (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ZMod m))).obj Dmod) ≅
      ModuleCat.of ℤ (ZMod m) :=
  tor'_one_zmod_iso_kernel Dmod hm ≪≫ (torsionIso hm).symm

noncomputable def torSecond_one {m : ℕ} (hm : m ≠ 0) :
    (((Tor (ModuleCat ℤ) 1).obj Dmod).obj (ModuleCat.of ℤ (ZMod m))) ≅
      ModuleCat.of ℤ (ZMod m) :=
  tor_one_zmod_iso_kernel Dmod hm ≪≫ (torsionIso hm).symm

theorem torFirst_higher {m i : ℕ} (hm : m ≠ 0) (hi : 2 ≤ i) :
    IsZero (((Tor' (ModuleCat ℤ) i).obj (ModuleCat.of ℤ (ZMod m))).obj Dmod) :=
  isZero_tor'_higher_zmod Dmod hm hi

theorem torSecond_higher {m i : ℕ} (hm : m ≠ 0) (hi : 2 ≤ i) :
    IsZero (((Tor (ModuleCat ℤ) i).obj Dmod).obj (ModuleCat.of ℤ (ZMod m))) :=
  isZero_tor_higher_zmod Dmod hm hi

theorem torFirst_one_nonzero {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsZero (((Tor' (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ZMod m))).obj Dmod) := by
  intro hz
  have hz' := hz.of_iso (torFirst_one (by omega : m ≠ 0)).symm
  have hsub := ModuleCat.isZero_iff_subsingleton.mp hz'
  letI : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  exact one_ne_zero (hsub.elim 1 0)

theorem torSecond_one_nonzero {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsZero (((Tor (ModuleCat ℤ) 1).obj Dmod).obj (ModuleCat.of ℤ (ZMod m))) := by
  intro hz
  have hz' := hz.of_iso (torSecond_one (by omega : m ≠ 0)).symm
  have hsub := ModuleCat.isZero_iff_subsingleton.mp hz'
  letI : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  exact one_ne_zero (hsub.elim 1 0)

section SameOrder

local notation "C" => ModuleCat ℤ
local notation "I" => ModuleCat.of ℤ ℤ

/-- Resolve the second argument D itself to compute Mathlib's same-order Tor. -/
noncomputable def DP : ProjectiveResolution Dmod := ProjectiveResolution.of Dmod

noncomputable def tensorDP : C ⥤ ChainComplex C ℕ where
  obj M := ((tensorLeft M).mapHomologicalComplex _).obj DP.complex
  map f := ((NatTrans.mapHomologicalComplex ((tensoringLeft C).map f) _).app DP.complex)
  map_id M := by ext i; simp
  map_comp f g := by ext i; simp

instance tensorDP_additive : tensorDP.Additive where
  map_add := by
    intro X Y f g
    apply HomologicalComplex.Hom.ext
    funext i
    change (tensorRight (DP.complex.X i)).map (f + g) = _
    exact (tensorRight (DP.complex.X i)).map_add

noncomputable def tensorCyclic (m : ℕ) : ShortComplex (ChainComplex C ℕ) :=
  (cyclicIntegerSequence m).map tensorDP

/-- Every term of the actual projective resolution is flat, so tensoring the cyclic row
with that full resolution gives a truly degreewise short exact sequence. -/
theorem tensorCyclic_shortExact (m : ℕ) (hm : m ≠ 0) : (tensorCyclic m).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro i
  let M := DP.complex.X i
  letI : Projective M := DP.projective i
  letI : Module.Flat ℤ M := inferInstance
  letI : PreservesFiniteLimits (tensorRight M) :=
    preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)
  letI : PreservesFiniteColimits (tensorRight M) :=
    preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)
  change ((cyclicIntegerSequence m).map (tensorRight M)).ShortExact
  exact (cyclicIntegerSequence_shortExact hm).map_of_exact (tensorRight M)

noncomputable def unitH0 : (tensorDP.obj I).homology 0 ≅ Dmod :=
  (DP.isoLeftDerivedObj (tensorLeft I) 0).symm ≪≫
    (tensorLeft I).leftDerivedZeroIsoSelf.app Dmod ≪≫ λ_ Dmod

theorem unitHigher (n : ℕ) : IsZero ((tensorDP.obj I).homology (n + 1)) :=
  (isZero_tor_succ_of_flat_left I Dmod n).of_iso
    (DP.isoLeftDerivedObj (tensorLeft I) (n + 1)).symm

theorem tensorCyclic_f (m : ℕ) : (tensorCyclic m).f = (m : ℤ) • 𝟙 (tensorDP.obj I) := by
  change tensorDP.map (cyclicIntegerSequence m).f = _
  have hf : (cyclicIntegerSequence m).f = (m : ℤ) • 𝟙 I := rfl
  rw [hf]
  exact (tensorDP.map_zsmul (f := 𝟙 I) (r := (m : ℤ))).trans
    (congrArg (fun d => (m : ℤ) • d) (tensorDP.map_id I))

/-- Under degree-zero homology's unit coordinates the first arrow is exactly multiplication m. -/
theorem homology_f (m : ℕ) :
    homologyMap (tensorCyclic m).f 0 ≫ unitH0.hom = unitH0.hom ≫ mulD m := by
  have hf : homologyMap (tensorCyclic m).f 0 =
      (m : ℤ) • 𝟙 ((tensorDP.obj I).homology 0) := by
    change (homologyFunctor C (ComplexShape.down ℕ) 0).map (tensorCyclic m).f = _
    rw [tensorCyclic_f]
    let F := homologyFunctor C (ComplexShape.down ℕ) 0
    exact (F.map_zsmul (f := 𝟙 (tensorDP.obj I)) (r := (m : ℤ))).trans
      (congrArg (fun d => (m : ℤ) • d) (F.map_id (tensorDP.obj I)))
  rw [hf]
  calc
    _ = (m : ℤ) • unitH0.hom := by
      simpa only [id_comp] using
        (Preadditive.zsmul_comp (𝟙 ((tensorDP.obj I).homology 0)) unitH0.hom (m : ℤ))
    _ = _ := by
      simpa only [mulD, comp_id] using
        (Preadditive.comp_zsmul unitH0.hom (𝟙 Dmod) (m : ℤ)).symm

/-- The true connecting map into H0(DP) identifies H1 of the same-order tensor
with the kernel of multiplication by m. This does not assume balance of Tor. -/
noncomputable def sameOrderKernel {m : ℕ} (hm : m ≠ 0) :
    (tensorCyclic m).X₃.homology 1 ≅ kernel (mulD m) := by
  let T := tensorCyclic m
  let hT := tensorCyclic_shortExact m hm
  let r : (ComplexShape.down ℕ).Rel 1 0 := by decide
  let η := hT.δ 1 0 r
  haveI : Mono η := hT.mono_δ 1 0 r (unitHigher 0)
  let exactPair := hT.homology_exact₁ 1 0 r
  let e : (T.X₃.homology 1) ≅ kernel (homologyMap T.f 0) :=
    exactPair.fIsKernel.conePointUniqueUpToIso (limit.isLimit _)
  exact e ≪≫ kernel.mapIso _ _ unitH0 unitH0 (homology_f m)

/-- Same-order actual Tor(X,D), resolving D, in degree one. -/
noncomputable def torSameOrder_one {m : ℕ} (hm : m ≠ 0) :
    (((Tor C 1).obj (ModuleCat.of ℤ (ZMod m))).obj Dmod) ≅
      ModuleCat.of ℤ (ZMod m) :=
  DP.isoLeftDerivedObj (tensorLeft (ModuleCat.of ℤ (ZMod m))) 1 ≪≫
    sameOrderKernel hm ≪≫ (torsionIso hm).symm

theorem torSameOrder_zero {m : ℕ} (hm : m ≠ 0) :
    IsZero (((Tor C 0).obj (ModuleCat.of ℤ (ZMod m))).obj Dmod) := by
  change IsZero (((tensorLeft (ModuleCat.of ℤ (ZMod m))).leftDerived 0).obj Dmod)
  exact (cyclic_tensor_zero hm).of_iso
    ((tensorLeft (ModuleCat.of ℤ (ZMod m))).leftDerivedZeroIsoSelf.app Dmod)

theorem torSameOrder_higher {m i : ℕ} (hm : m ≠ 0) (hi : 2 ≤ i) :
    IsZero (((Tor C i).obj (ModuleCat.of ℤ (ZMod m))).obj Dmod) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  have hr : (ComplexShape.down ℕ).Rel (2+k) (1+k) := by simp [ComplexShape.down_Rel]; omega
  let h := tensorCyclic_shortExact m hm
  let e := h.δIso (2+k) (1+k) hr
    (by
      change IsZero ((tensorDP.obj I).homology (2+k))
      rw [show 2+k = k+1+1 by omega]
      exact unitHigher (k+1))
    (by
      change IsZero ((tensorDP.obj I).homology (1+k))
      rw [show 1+k = k+1 by omega]
      exact unitHigher k)
  refine IsZero.of_iso ?_ (DP.isoLeftDerivedObj (tensorLeft (ModuleCat.of ℤ (ZMod m))) (2+k))
  exact (show IsZero ((tensorCyclic m).X₁.homology (1+k)) from
    by
      change IsZero ((tensorDP.obj I).homology (1+k))
      rw [show 1+k = k+1 by omega]
      exact unitHigher k).of_iso e

theorem torSameOrder_one_nonzero {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsZero (((Tor C 1).obj (ModuleCat.of ℤ (ZMod m))).obj Dmod) := by
  intro hz
  have hz' := hz.of_iso (torSameOrder_one (by omega : m ≠ 0)).symm
  have hsub := ModuleCat.isZero_iff_subsingleton.mp hz'
  letI : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  exact one_ne_zero (hsub.elim 1 0)

end SameOrder

/-- A nonzero first derived tensor rules out flatness, hence a length-zero flat resolution. -/
theorem D_not_flat : ¬ Module.Flat ℤ D := by
  intro hflat
  letI : Module.Flat ℤ D := hflat
  exact torSecond_one_nonzero (m := 2) (by decide)
    (isZero_tor_succ_of_flat_left Dmod (ModuleCat.of ℤ (ZMod 2)) 0)

/-- These two precise conditions assert that the minimum length of a flat resolution of Q/Z
is one: there is an actual length-one flat resolution and no length-zero one. -/
theorem flat_dimension_exactly_one : HasFlatResolutionLengthOne Dmod ∧ ¬ Module.Flat ℤ D :=
  ⟨flat_resolution_length_one, D_not_flat⟩

end MathLibrary.HomologicalAlgebra.RationalCircleFlatDimension
