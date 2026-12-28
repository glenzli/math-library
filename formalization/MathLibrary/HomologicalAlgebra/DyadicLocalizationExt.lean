import MathLibrary.HomologicalAlgebra.PrueferTelescope
import MathLibrary.HomologicalAlgebra.InfiniteFreeNotCompact
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open HomologicalComplex ZeroObject
open scoped DirectSum BigOperators

namespace MathLibrary.HomologicalAlgebra.DyadicLocalizationExt

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- The precise integer multiplication-by-two tower operator. -/
def delta : (ℕ → ℤ) →+ (ℕ → ℤ) where
  toFun a n := a n - 2*a (n+1)
  map_zero' := by ext n; simp
  map_add' a b := by ext n; change (a n+b n)-2*(a (n+1)+b (n+1)) =
    (a n-2*a (n+1))+(b n-2*b (n+1)); ring

def partialSum (b : ℕ → ℤ) (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, (2:ℤ)^k * b k

@[simp] theorem partial_zero (b : ℕ → ℤ) : partialSum b 0 = 0 := by simp [partialSum]

theorem partial_succ (b : ℕ → ℤ) (n : ℕ) :
    partialSum b (n+1) = partialSum b n + (2:ℤ)^n*b n :=
  Finset.sum_range_succ _ _

theorem partial_step (b : ℕ → ℤ) (n : ℕ) :
    (2:ℤ)^n ∣ partialSum b (n+1) - partialSum b n := by
  rw [partial_succ,add_sub_cancel_left]
  exact dvd_mul_right _ _

/-- Actual 2-adic sum, constructed as the limit of integer partialSum sums. -/
noncomputable def padicSum (b : ℕ → ℤ) : ℤ_[2] :=
  PadicInt.ofIntSeq (partialSum b) (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ 2 (partial_step b))

theorem padicSum_mod (b : ℕ → ℤ) (n : ℕ) :
    (padicSum b).toZModPow n = (partialSum b n : ZMod (2^n)) :=
  PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ 2 (partial_step b) n

theorem partial_delta (a : ℕ → ℤ) (n : ℕ) :
    partialSum (delta a) n = a 0 - (2:ℤ)^n*a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [partial_succ,ih,pow_succ]
    change a 0 - 2^n*a n + 2^n*(a n-2*a (n+1)) = _
    ring

theorem padicSum_delta (a : ℕ → ℤ) : padicSum (delta a) = (a 0 : ℤ_[2]) := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [padicSum_mod,partial_delta,map_intCast]
  push_cast
  have hz : (2 : ZMod (2^n))^n = 0 := by
    calc _ = ((2^n:ℕ) : ZMod (2^n)) := (Nat.cast_pow 2 n).symm
         _ = 0 := ZMod.natCast_self _
  rw [hz,zero_mul,sub_zero]

theorem padicSum_zero : padicSum 0 = 0 := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  simp [padicSum_mod,partialSum]

theorem padicSum_add (a b : ℕ → ℤ) : padicSum (a+b) = padicSum a + padicSum b := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [map_add,padicSum_mod,padicSum_mod,padicSum_mod]
  have h : partialSum (a+b) n = partialSum a n + partialSum b n := by
    simp [partialSum,mul_add,Finset.sum_add_distrib]
  rw [h,Int.cast_add]

noncomputable def padicSumHom : (ℕ → ℤ) →+ ℤ_[2] :=
  { toFun := padicSum, map_zero' := padicSum_zero, map_add' := padicSum_add }

/-- The inverse limit of the integer multiplication-by-two tower is zero. -/
theorem delta_injective : Function.Injective delta := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  rw [AddSubgroup.eq_bot_iff_forall]
  intro a ha
  change delta a = 0 at ha
  funext n
  let b (j : ℕ) := a (n+j)
  have hb : delta b = 0 := by
    funext j
    exact congrFun ha (n+j)
  have h := padicSum_delta b
  rw [hb,padicSum_zero] at h
  change (0 : ℤ_[2]) = ((a n : ℤ) : ℤ_[2]) at h
  exact Int.cast_injective (by simpa using h.symm)

noncomputable def residue (x : ℤ_[2]) (n : ℕ) : ℤ := (x.toZModPow n).val

theorem residue_mod (x : ℤ_[2]) (n : ℕ) : (residue x n : ZMod (2^n)) = x.toZModPow n := by
  unfold residue
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]

theorem residue_step (x : ℤ_[2]) (n : ℕ) :
    (2:ℤ)^n ∣ residue x (n+1)-residue x n := by
  have hp : ((2^n:ℕ):ℤ) = (2:ℤ)^n := by norm_num
  rw [← hp,← ZMod.intCast_eq_intCast_iff_dvd_sub]
  rw [residue_mod]
  have h : (2^n : ℕ) ∣ 2^(n+1) := pow_dvd_pow 2 (Nat.le_succ n)
  have h' := congrArg (ZMod.castHom h (ZMod (2^n))) (residue_mod x (n+1))
  rw [map_intCast] at h'
  rw [h']
  exact (congrArg (fun f : ℤ_[2] →+* ZMod (2^n) => f x)
    (PadicInt.zmod_cast_comp_toZModPow n (n+1) (Nat.le_succ n))).symm

theorem residue_zero (x : ℤ_[2]) : residue x 0 = 0 := by
  unfold residue
  have h : (x.toZModPow 0).val < 2^0 := ZMod.val_lt _
  exact_mod_cast (Nat.lt_one_iff.mp (by simpa using h))

theorem padicSum_surjective : Function.Surjective padicSum := by
  intro x
  have h (n : ℕ) := residue_step x n
  choose b hb using h
  have hpartial (n : ℕ) : partialSum b n = residue x n := by
    induction n with
    | zero => rw [partial_zero,residue_zero]
    | succ n ih => rw [partial_succ,ih,← hb n]; ring
  refine ⟨b,PadicInt.ext_of_toZModPow.mp ?_⟩
  intro n
  rw [padicSum_mod,hpartial,residue_mod]

/-- Genuine quotient of p-adic integers by the ordinary integer subgroup. -/
noncomputable abbrev adicQuotient := ℤ_[2] ⧸ (Int.castAddHom ℤ_[2]).range

noncomputable def toAdicQuotient : (ℕ → ℤ) →+ adicQuotient :=
  (QuotientAddGroup.mk' _).comp padicSumHom

theorem toAdicQuotient_surjective : Function.Surjective toAdicQuotient :=
  (QuotientAddGroup.mk'_surjective _).comp (show Function.Surjective padicSumHom from padicSum_surjective)

theorem delta_range_eq_ker : delta.range = toAdicQuotient.ker := by
  ext b
  change (∃ a, delta a = b) ↔ ((padicSum b : ℤ_[2]) : adicQuotient) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a 0,(padicSum_delta a).symm⟩
  · rintro ⟨t,ht⟩
    change (t : ℤ_[2]) = padicSum b at ht
    have hd (n : ℕ) : (2:ℤ)^n ∣ t - partialSum b n := by
      have hp : ((2^n:ℕ):ℤ) = (2:ℤ)^n := by norm_num
      rw [← hp,← ZMod.intCast_eq_intCast_iff_dvd_sub]
      rw [← padicSum_mod,← ht,map_intCast]
    choose a ha using hd
    refine ⟨a,?_⟩
    funext n
    have hn := ha n
    have hs := ha (n+1)
    rw [partial_succ,pow_succ] at hs
    change a n-2*a (n+1) = b n
    have he : (2:ℤ)^n * (a n-2*a (n+1)) = (2:ℤ)^n*b n := by
      calc
        _ = (2:ℤ)^n*a n - ((2:ℤ)^n*2)*a (n+1) := by ring
        _ = _ := by rw [← hn,← hs]; ring
    exact mul_left_cancel₀ (by positivity : (2:ℤ)^n ≠ 0) he

noncomputable def deltaCokernel : ((ℕ → ℤ) ⧸ delta.range) ≃+ adicQuotient :=
  (QuotientAddGroup.quotientAddEquivOfEq delta_range_eq_ker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective toAdicQuotient toAdicQuotient_surjective)





/-- The computed group is genuinely nonzero: the 2-adic integer −1/3
cannot be an ordinary integer. -/
theorem adicQuotient_nontrivial : Nontrivial adicQuotient := by
  have hu : IsUnit (3 : ℤ_[2]) :=
    PadicInt.isUnit_iff.mpr ((PadicInt.norm_natCast_eq_one_iff (p := 2) (n := 3)).2 (by decide))
  obtain ⟨u,hu⟩ := hu
  let z : ℤ_[2] := -((↑(u⁻¹) : ℤ_[2]))
  have hz : (3:ℤ_[2]) * z = -1 := by
    rw [← hu]
    simp [z]
  have hnot : (z : adicQuotient) ≠ 0 := by
    intro h
    rw [QuotientAddGroup.eq_zero_iff] at h
    obtain ⟨t,ht⟩ := h
    change (t : ℤ_[2]) = z at ht
    rw [← ht] at hz
    have hh : ((3*t:ℤ):ℤ_[2]) = ((-1:ℤ):ℤ_[2]) := by
      push_cast
      exact hz
    have hbad := Int.cast_injective hh
    omega
  exact ⟨⟨(z : adicQuotient),0,hnot⟩⟩

section Localization

open PrueferTelescope

local notation "A" => ModuleCat ℤ
local notation "Z" => ModuleCat.of ℤ ℤ
local notation "L" => ModuleCat.of ℤ dyadicRationals
abbrev levels (_ : ℕ) := ℤ

noncomputable abbrev free := ModuleCat.of ℤ (S levels)

def double (_ : ℕ) : ℤ →ₗ[ℤ] ℤ := 2 • LinearMap.id

theorem double_apply (n : ℕ) (a : ℤ) : double n a = 2*a := rfl

noncomputable def rationalLevel (n : ℕ) : ℤ →ₗ[ℤ] ℚ :=
  (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight ((1:ℚ)/2^n)

theorem rationalLevel_apply (n : ℕ) (a : ℤ) : rationalLevel n a = (a:ℚ)/2^n := by
  change a • ((1:ℚ)/2^n) = _
  rw [zsmul_eq_mul]
  ring

noncomputable def localizationInclusion (n : ℕ) : ℤ →ₗ[ℤ] dyadicRationals :=
  (rationalLevel n).codRestrict dyadicRationals (by
    intro a
    rw [dyadicRationals_mem_iff,rationalLevel_apply]
    refine ⟨n,2*a,?_⟩
    simp only [modulus,Int.cast_mul,Int.cast_ofNat,pow_succ]
    push_cast
    field_simp)

theorem localizationInclusion_apply (n : ℕ) (a : ℤ) :
    (localizationInclusion n a).val = (a:ℚ)/2^n := rationalLevel_apply n a

theorem localizationInclusion_injective (n : ℕ) : Function.Injective (localizationInclusion n) := by
  intro a b h
  have h' := congrArg Subtype.val h
  rw [localizationInclusion_apply,localizationInclusion_apply] at h'
  have e : (a:ℚ)=(b:ℚ) := (div_left_inj' (by positivity : (2:ℚ)^n ≠ 0)).mp h'
  exact_mod_cast e

theorem localizationInclusion_compatible (n : ℕ) :
    (localizationInclusion (n+1)).comp (double n) = localizationInclusion n := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  change (localizationInclusion (n+1) (double n a)).val = (localizationInclusion n a).val
  rw [double_apply,localizationInclusion_apply,localizationInclusion_apply,Int.cast_mul,Int.cast_ofNat,pow_succ]
  field_simp

theorem localizationInclusion_exhaustive (q : dyadicRationals) :
    ∃ n a, localizationInclusion n a = q := by
  obtain ⟨n,a,h⟩ := (dyadicRationals_mem_iff q.val).mp q.property
  refine ⟨n+1,a,Subtype.ext ?_⟩
  rw [localizationInclusion_apply,h]
  simp [modulus]

/-- Actual presentation of the dyadic localization by the free sequential sum. -/
noncomputable def moduleSequence : ShortComplex A :=
  ShortComplex.mk (ModuleCat.ofHom (differenceLinear levels double))
    (ModuleCat.ofHom (sumToTarget levels localizationInclusion)) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change sumToTarget levels localizationInclusion (differenceLinear levels double x) = 0
    exact relation_le_kernel levels double localizationInclusion
      localizationInclusion_compatible ⟨x,rfl⟩)

theorem moduleSequence_exact : moduleSequence.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro x
    change sumToTarget levels localizationInclusion x = 0 ↔ x ∈ relations levels double
    exact SetLike.ext_iff.mp (kernel_sumToTarget levels double localizationInclusion
      localizationInclusion_compatible localizationInclusion_injective) x
  · exact (ModuleCat.mono_iff_injective _).2 (differenceLinear_injective levels double)
  · exact (ModuleCat.epi_iff_surjective _).2
      (sumToTarget_surjective levels localizationInclusion localizationInclusion_exhaustive)

theorem free_projective : Projective free := InfiniteFreeNotCompact.freeProjective ℤ

/-- Actual coefficient sequence from a Hom out of the infinite free module,
given by values on the standard inclusions of 1. -/
noncomputable def evaluateHom : (free ⟶ Z) →+ (ℕ → ℤ) where
  toFun f n := f.hom (lof levels n 1)
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def homFromCoefficients (a : ℕ → ℤ) : free ⟶ Z :=
  ModuleCat.ofHom (DirectSum.toModule ℤ ℕ ℤ (fun n => a n • LinearMap.id))

theorem homFromCoefficients_lof (a : ℕ → ℤ) (n : ℕ) (b : ℤ) :
    (homFromCoefficients a).hom (lof levels n b) = a n*b := by
  change DirectSum.toModule ℤ ℕ ℤ (fun n => a n • LinearMap.id) (lof levels n b) = _
  rw [DirectSum.toModule_lof]
  rfl

theorem evaluateHom_surjective : Function.Surjective evaluateHom := by
  intro a
  refine ⟨homFromCoefficients a,?_⟩
  funext n
  change (homFromCoefficients a).hom (lof levels n 1) = a n
  rw [homFromCoefficients_lof,mul_one]

theorem evaluateHom_injective : Function.Injective evaluateHom := by
  intro f g h
  apply ModuleCat.hom_ext
  change f.hom = g.hom
  apply DirectSum.linearMap_ext ℤ
  intro n
  apply LinearMap.ext
  intro b
  have hh := congrFun h n
  change f.hom (lof levels n 1) = g.hom (lof levels n 1) at hh
  change f.hom (lof levels n b) = g.hom (lof levels n b)
  have hb : lof levels n b = b • lof levels n 1 := by
    rw [← map_smul,zsmul_eq_mul,mul_one]
    rfl
  rw [hb,map_zsmul,map_zsmul,hh]

noncomputable def homCoordinate : (free ⟶ Z) ≃+ (ℕ → ℤ) :=
  AddEquiv.ofBijective evaluateHom ⟨evaluateHom_injective,evaluateHom_surjective⟩

/-- Precomposing with the genuine 1−shift has exactly the tower operator
in its coefficient coordinates. -/
theorem homCoordinate_difference (f : free ⟶ Z) :
    homCoordinate (moduleSequence.f ≫ f) = delta (homCoordinate f) := by
  funext n
  change f.hom (differenceLinear levels double (lof levels n 1)) =
    f.hom (lof levels n 1) - 2*f.hom (lof levels (n+1) 1)
  change f.hom (lof levels n 1 - shiftLinear levels double (lof levels n 1)) = _
  rw [shiftLinear_lof,double_apply,map_sub]
  have hh : lof levels (n+1) (2*1) = (2:ℤ) • lof levels (n+1) 1 := by
    rw [← map_smul,zsmul_eq_mul]
    rfl
  rw [hh,map_zsmul,zsmul_eq_mul]
  norm_num

/-- The actual module Hom out of the dyadic localization is zero. -/
theorem moduleHom_zero (f : L ⟶ Z) : f = 0 := by
  letI := moduleSequence_exact.epi_g
  have hf : delta (homCoordinate (moduleSequence.g ≫ f)) = 0 := by
    rw [← homCoordinate_difference,← assoc,moduleSequence.zero,zero_comp,map_zero]
  have hh : homCoordinate (moduleSequence.g ≫ f) = 0 :=
    delta_injective (by rw [hf,map_zero])
  have hz : moduleSequence.g ≫ f = 0 :=
    homCoordinate.injective (by rw [hh,map_zero])
  apply (cancel_epi moduleSequence.g).1
  rw [hz,comp_zero]

/-- The genuine Ext¹ boundary obtained from the actual free presentation. -/
noncomputable def extBoundary : (free ⟶ Z) →+ Abelian.Ext L Z 1 where
  toFun f := moduleSequence_exact.extClass.comp (Abelian.Ext.mk₀ f) (add_zero 1)
  map_zero' := by rw [Abelian.Ext.mk₀_zero,Abelian.Ext.comp_zero]
  map_add' f g := by rw [Abelian.Ext.mk₀_add,Abelian.Ext.comp_add]

theorem extBoundary_surjective : Function.Surjective extBoundary := by
  intro z
  letI : Projective moduleSequence.X₂ := free_projective
  have hz : (Abelian.Ext.mk₀ moduleSequence.g).comp z (zero_add 1) = 0 :=
    Abelian.Ext.eq_zero_of_projective _
  obtain ⟨w,hw⟩ := Abelian.Ext.contravariant_sequence_exact₃ moduleSequence_exact
    Z z hz (show 1+0=1 by decide)
  refine ⟨Abelian.Ext.homEquiv₀ w,?_⟩
  change moduleSequence_exact.extClass.comp (Abelian.Ext.mk₀ (Abelian.Ext.homEquiv₀ w)) (add_zero 1) = z
  rw [Abelian.Ext.mk₀_homEquiv₀_apply]
  exact hw

theorem extBoundary_eq_zero (f : free ⟶ Z) :
    extBoundary f = 0 ↔ ∃ g : free ⟶ Z, moduleSequence.f ≫ g = f := by
  constructor
  · intro hz
    obtain ⟨w,hw⟩ := Abelian.Ext.contravariant_sequence_exact₁
      moduleSequence_exact Z (Abelian.Ext.mk₀ f) rfl hz
    rw [← Abelian.Ext.mk₀_homEquiv₀_apply w,Abelian.Ext.mk₀_comp_mk₀] at hw
    exact ⟨Abelian.Ext.homEquiv₀ w,(Abelian.Ext.mk₀_bijective _ _).1 hw⟩
  · rintro ⟨g,rfl⟩
    change moduleSequence_exact.extClass.comp (Abelian.Ext.mk₀ (moduleSequence.f ≫ g)) (add_zero 1) = 0
    calc
      _ = moduleSequence_exact.extClass.comp
          ((Abelian.Ext.mk₀ moduleSequence.f).comp (Abelian.Ext.mk₀ g) rfl) _ := by
        rw [Abelian.Ext.mk₀_comp_mk₀]
      _ = (moduleSequence_exact.extClass.comp (Abelian.Ext.mk₀ moduleSequence.f)
          (add_zero 1)).comp (Abelian.Ext.mk₀ g) (add_zero 1) :=
        (Abelian.Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm
      _ = 0 := by rw [moduleSequence_exact.extClass_comp,Abelian.Ext.zero_comp]

noncomputable def extFromCoordinates : (ℕ → ℤ) →+ Abelian.Ext L Z 1 :=
  extBoundary.comp homCoordinate.symm.toAddMonoidHom

theorem extFromCoordinates_surjective : Function.Surjective extFromCoordinates :=
  extBoundary_surjective.comp homCoordinate.symm.surjective

theorem extFromCoordinates_ker : delta.range = extFromCoordinates.ker := by
  ext a
  change (∃ b, delta b = a) ↔ extBoundary (homCoordinate.symm a) = 0
  rw [extBoundary_eq_zero]
  constructor
  · rintro ⟨b,rfl⟩
    refine ⟨homCoordinate.symm b,homCoordinate.injective ?_⟩
    rw [homCoordinate_difference,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
  · rintro ⟨g,hg⟩
    exact ⟨homCoordinate g,by rw [← homCoordinate_difference,hg,AddEquiv.apply_symm_apply]⟩

/-- The actual Ext¹ group of the literal dyadic module is Z₂/Z. -/
noncomputable def extCoordinate : Abelian.Ext L Z 1 ≃+ adicQuotient :=
  ((QuotientAddGroup.quotientAddEquivOfEq extFromCoordinates_ker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective extFromCoordinates extFromCoordinates_surjective)).symm.trans deltaCokernel

end Localization



section Telescope

open PrueferTelescope

local notation "A" => ModuleCat ℤ
local notation "Z" => ModuleCat.of ℤ ℤ
local notation "L" => ModuleCat.of ℤ dyadicRationals
local notation "K" => CochainComplex A ℤ

noncomputable abbrev tower := InfiniteFreeNotCompact.layer ℤ
noncomputable abbrev total := InfiniteFreeNotCompact.total ℤ
noncomputable abbrev totalZero := InfiniteFreeNotCompact.totalZero ℤ
noncomputable abbrev layerZero := InfiniteFreeNotCompact.layerZero ℤ

noncomputable def levelMap (n : ℕ) : tower n ⟶ tower (n+1) :=
  (InfiniteFreeNotCompact.singleC ℤ).map (ModuleCat.ofHom (double n))

noncomputable abbrev difference := NilpotentShiftTelescope.difference tower levelMap
noncomputable abbrev tel := NilpotentShiftTelescope.telescope tower levelMap

@[reassoc] theorem totalZero_inclusion (n : ℕ) :
    (NilpotentShiftTelescope.inclusion tower n).f 0 ≫ totalZero.hom =
      (layerZero n).hom ≫ ModuleCat.ofHom (lof levels n) := by
  change colimit.ι ((NilpotentShiftTelescope.family tower).X 0) ⟨n⟩ ≫
    colimMap (Discrete.natIso (fun n => layerZero n.as) :
      (NilpotentShiftTelescope.family tower).X 0 ≅ Discrete.functor (fun _ : ℕ => Z)).hom ≫
      (ModuleCat.coprodIsoDirectSum (fun _ : ℕ => Z)).hom = _
  rw [ι_colimMap_assoc]
  change (layerZero n).hom ≫ Sigma.ι (fun _ : ℕ => Z) n ≫
    (ModuleCat.coprodIsoDirectSum (fun _ : ℕ => Z)).hom = _
  rw [ModuleCat.ι_coprodIsoDirectSum_hom]

theorem levelMap_zero (n : ℕ) :
    (levelMap n).f 0 ≫ (layerZero (n+1)).hom =
      (layerZero n).hom ≫ ModuleCat.ofHom (double n) := by
  simp [levelMap,InfiniteFreeNotCompact.layerZero,single_map_f_self]

theorem totalZero_shift :
    (NilpotentShiftTelescope.shift tower levelMap).f 0 ≫ totalZero.hom =
      totalZero.hom ≫ ModuleCat.ofHom (shiftLinear levels double) := by
  apply colimit.hom_ext
  intro n
  change (NilpotentShiftTelescope.inclusion tower n.as).f 0 ≫ _ = _
  rw [← HomologicalComplex.comp_f_assoc]
  rw [NilpotentShiftTelescope.shift_inclusion,HomologicalComplex.comp_f,assoc,totalZero_inclusion]
  rw [← assoc,levelMap_zero,assoc]
  erw [totalZero_inclusion_assoc]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (shiftLinear_lof levels double n.as x).symm

theorem totalZero_difference :
    difference.f 0 ≫ totalZero.hom = totalZero.hom ≫ moduleSequence.f := by
  have h : (difference : total ⟶ total) = 𝟙 _ - (NilpotentShiftTelescope.shift tower levelMap : total ⟶ total) := rfl
  rw [h]
  change (𝟙 _ - (NilpotentShiftTelescope.shift tower levelMap : total ⟶ total).f 0) ≫ totalZero.hom = _
  rw [Preadditive.sub_comp,id_comp,totalZero_shift]
  change totalZero.hom - totalZero.hom ≫ ModuleCat.ofHom (shiftLinear levels double) =
    totalZero.hom ≫ (𝟙 _ - ModuleCat.ofHom (shiftLinear levels double))
  rw [Preadditive.comp_sub,comp_id]

noncomputable abbrev localizedComplex : K := (InfiniteFreeNotCompact.singleC ℤ).obj L

noncomputable def augmentation : total ⟶ localizedComplex :=
  mkHomToSingle (totalZero.hom ≫ moduleSequence.g) (by
    intro i hi
    rw [InfiniteFreeNotCompact.totalDifferentialZero,zero_comp])

theorem augmentation_zero :
    augmentation.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 L).hom =
      totalZero.hom ≫ moduleSequence.g := by
  rw [augmentation,mkHomToSingle_f,assoc,Iso.inv_hom_id,comp_id]

/-- A genuine degreewise short exact sequence of complexes for this
specific telescope, without assuming an arbitrary colimit comparison theorem. -/
noncomputable def chainSequence : ShortComplex K :=
  ShortComplex.mk difference augmentation (by
    apply HomologicalComplex.Hom.ext
    funext i
    by_cases hi : i = 0
    · subst i
      apply (cancel_mono (singleObjXSelf (ComplexShape.up ℤ) 0 L).hom).1
      rw [HomologicalComplex.comp_f,assoc,augmentation_zero,← assoc,totalZero_difference,
        assoc,moduleSequence.zero,comp_zero,zero_f,zero_comp]
    · exact (InfiniteFreeNotCompact.totalOutside ℤ i hi).eq_of_src _ _)

theorem chainSequence_exact : chainSequence.ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  by_cases hi : i = 0
  · subst i
    let e : chainSequence.map (HomologicalComplex.eval A (ComplexShape.up ℤ) 0) ≅ moduleSequence :=
      ShortComplex.isoMk totalZero totalZero (singleObjXSelf (ComplexShape.up ℤ) 0 L)
        totalZero_difference.symm augmentation_zero.symm
    exact ShortComplex.shortExact_of_iso e.symm moduleSequence_exact
  · have h1 : IsZero ((chainSequence.map (HomologicalComplex.eval A (ComplexShape.up ℤ) i)).X₁) :=
      InfiniteFreeNotCompact.totalOutside ℤ i hi
    have h2 : IsZero ((chainSequence.map (HomologicalComplex.eval A (ComplexShape.up ℤ) i)).X₂) :=
      InfiniteFreeNotCompact.totalOutside ℤ i hi
    have h3 : IsZero ((chainSequence.map (HomologicalComplex.eval A (ComplexShape.up ℤ) i)).X₃) :=
      isZero_single_obj_X (ComplexShape.up ℤ) 0 L i hi
    exact { exact := ShortComplex.exact_of_isZero_X₂ _ h2
            mono_f := h1.mono _
            epi_g := h3.epi _ }

attribute [local instance] HasDerivedCategory.standard
local notation "D" => DerivedCategory A
noncomputable abbrev localizedD : D := (DerivedCategory.singleFunctor A 0).obj L
noncomputable abbrev integerD : D := (DerivedCategory.singleFunctor A 0).obj Z
noncomputable abbrev telescopeD : D := DerivedCategory.Q.obj tel

/-- The actual mapping cone is quasi-isomorphic to the literal dyadic
localization concentrated in degree zero. -/
noncomputable def telescopeIso : telescopeD ≅ localizedD := by
  let φ := CochainComplex.mappingCone.descShortComplex chainSequence
  letI : QuasiIso φ := CochainComplex.mappingCone.quasiIso_descShortComplex chainSequence_exact
  letI : IsIso (DerivedCategory.Q.map φ) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso A _).2 inferInstance
  exact asIso (DerivedCategory.Q.map φ) ≪≫ ((DerivedCategory.singleFunctorIsoCompQ A 0).app L).symm

theorem telescopeHom_zero (f : telescopeD ⟶ integerD) : f = 0 := by
  obtain ⟨g,hg⟩ := (DerivedCategory.singleFunctor A 0).map_surjective (telescopeIso.inv ≫ f)
  apply (cancel_epi telescopeIso.inv).1
  have g0 : g = 0 := moduleHom_zero g
  rw [← hg,g0,Functor.map_zero,comp_zero]

theorem telescopeHom0_subsingleton : Subsingleton (telescopeD ⟶ integerD) :=
  ⟨fun f g => (telescopeHom_zero f).trans (telescopeHom_zero g).symm⟩

/-- Actual additive comparison identifying the derived morphisms into
Z[1] with Ext¹ of the localization. -/
noncomputable def telescopeHom1Ext :
    (telescopeD ⟶ integerD⟦(1:ℤ)⟧) ≃+ Abelian.Ext L Z 1 :=
  ({ toFun := fun f => telescopeIso.inv ≫ f
     invFun := fun f => telescopeIso.hom ≫ f
     left_inv := fun f => by dsimp; rw [← assoc,Iso.hom_inv_id,id_comp]
     right_inv := fun f => by dsimp; rw [← assoc,Iso.inv_hom_id,id_comp]
     map_add' := fun f g => by rw [Preadditive.comp_add] } :
     (telescopeD ⟶ integerD⟦(1:ℤ)⟧) ≃+ (localizedD ⟶ integerD⟦(1:ℤ)⟧)).trans
    Abelian.Ext.homAddEquiv.symm

/-- The actual second derived Hom group from the source exercise. -/
noncomputable def telescopeHom1Coordinate :
    (telescopeD ⟶ integerD⟦(1:ℤ)⟧) ≃+ adicQuotient :=
  telescopeHom1Ext.trans extCoordinate

end Telescope

end MathLibrary.HomologicalAlgebra.DyadicLocalizationExt
