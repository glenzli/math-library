import MathLibrary.HomologicalAlgebra.NilpotentShiftTelescope
import MathLibrary.HomologicalAlgebra.CyclicRightDerivedInjective
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.SingleHomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomologicalComplex ZeroObject
open scoped DirectSum

namespace MathLibrary.HomologicalAlgebra.PrueferTelescope

section Presentation

attribute [local instance 10000] DirectSum.instModule

variable (M : ℕ → Type) [∀ n, AddCommGroup (M n)]
variable (v : ∀ n, M n →ₗ[ℤ] M (n+1))

noncomputable abbrev S := ⨁ n, M n
noncomputable abbrev lof (n : ℕ) := DirectSum.lof ℤ ℕ M n

/-- The actual finite-support shift. -/
noncomputable def shiftLinear : S M →ₗ[ℤ] S M :=
  DirectSum.toModule ℤ ℕ (S M) (fun n => (lof M (n+1)).comp (v n))

@[simp] theorem shiftLinear_lof (n : ℕ) (x : M n) :
    shiftLinear M v (lof M n x) = lof M (n+1) (v n x) :=
  DirectSum.toModule_lof (ι := ℕ) ℤ (M := M) n x

theorem shiftLinear_zero_coordinate (x : S M) : shiftLinear M v x 0 = 0 := by
  have h : (DirectSum.component ℤ ℕ M 0).comp (shiftLinear M v) = 0 := by
    apply DirectSum.linearMap_ext
    intro k
    ext y
    change shiftLinear M v (lof M k y) 0 = 0
    rw [shiftLinear_lof]
    exact DirectSum.of_eq_of_ne _ _ _ (by omega)
  exact congrArg (fun f : S M →ₗ[ℤ] M 0 => f x) h

theorem shiftLinear_succ_coordinate (x : S M) (n : ℕ) :
    shiftLinear M v x (n+1) = v n (x n) := by
  have h : (DirectSum.component ℤ ℕ M (n+1)).comp (shiftLinear M v) =
      (v n).comp (DirectSum.component ℤ ℕ M n) := by
    apply DirectSum.linearMap_ext
    intro k
    ext y
    change shiftLinear M v (lof M k y) (n+1) = v n (lof M k y n)
    rw [shiftLinear_lof]
    by_cases hk : k = n
    · subst k
      simp [lof]
    · rw [show lof M (k+1) (v k y) (n+1) = 0 from DirectSum.of_eq_of_ne _ _ _ (by omega),
        show lof M k y n = 0 from DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk),map_zero]
  exact congrArg (fun f : S M →ₗ[ℤ] M (n+1) => f x) h

noncomputable def differenceLinear : S M →ₗ[ℤ] S M :=
  LinearMap.id - shiftLinear M v

/-- The difference is injective by recursion on the actual coordinates. -/
theorem differenceLinear_injective : Function.Injective (differenceLinear M v) := by
  apply (LinearMap.ker_eq_bot).1
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hz : x = shiftLinear M v x := sub_eq_zero.mp hx
  apply DirectSum.ext_component ℤ
  intro n
  change x n = 0
  induction n with
  | zero => rw [congrArg (fun z : S M => z 0) hz,shiftLinear_zero_coordinate]
  | succ n ih => rw [congrArg (fun z : S M => z (n+1)) hz,shiftLinear_succ_coordinate,ih,map_zero]

noncomputable abbrev relations := LinearMap.range (differenceLinear M v)
noncomputable abbrev classMap : S M →ₗ[ℤ] S M ⧸ relations M v := (relations M v).mkQ

theorem consecutive_relation (n : ℕ) (x : M n) :
    classMap M v (lof M n x) = classMap M v (lof M (n+1) (v n x)) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).2
  refine ⟨lof M n x,?_⟩
  change lof M n x - shiftLinear M v (lof M n x) = _
  rw [shiftLinear_lof]

theorem promote (n j : ℕ) (x : M n) (h : n ≤ j) :
    ∃ y : M j, classMap M v (lof M n x) = classMap M v (lof M j y) := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨x,rfl⟩
  | succ j h ih =>
    obtain ⟨y,hy⟩ := ih
    exact ⟨v j y,hy.trans (consecutive_relation M v j y)⟩

/-- Every class in the presented quotient has a representative in one layer. -/
theorem every_class_representative (x : S M) :
    ∃ (n : ℕ) (y : M n), classMap M v x = classMap M v (lof M n y) := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0,0,by simp [lof]⟩
  | of n y => exact ⟨n,y,rfl⟩
  | add x y hx hy =>
    obtain ⟨n,a,ha⟩ := hx
    obtain ⟨j,b,hb⟩ := hy
    obtain ⟨a',ha'⟩ := promote M v n (max n j) a (le_max_left _ _)
    obtain ⟨b',hb'⟩ := promote M v j (max n j) b (le_max_right _ _)
    refine ⟨max n j,a'+b',?_⟩
    rw [map_add,ha,hb,ha',hb',map_add,map_add]

variable {D : Type} [AddCommGroup D]
variable (f : ∀ n, M n →ₗ[ℤ] D)
variable (hf : ∀ n, (f (n+1)).comp (v n) = f n)

/-- The genuine compatible cocone induces a linear map from the sum. -/
noncomputable def sumToTarget : S M →ₗ[ℤ] D := DirectSum.toModule ℤ ℕ D f

@[simp] theorem sumToTarget_lof (n : ℕ) (x : M n) :
    sumToTarget M f (lof M n x) = f n x :=
  DirectSum.toModule_lof (ι := ℕ) ℤ (M := M) n x

include hf in
theorem sumToTarget_shift :
    (sumToTarget M f).comp (shiftLinear M v) = sumToTarget M f := by
  apply DirectSum.linearMap_ext
  intro n
  ext x
  change sumToTarget M f (shiftLinear M v (lof M n x)) = sumToTarget M f (lof M n x)
  rw [shiftLinear_lof,sumToTarget_lof,sumToTarget_lof]
  exact congrArg (fun t : M n →ₗ[ℤ] D => t x) (hf n)

include hf in
theorem relation_le_kernel : relations M v ≤ LinearMap.ker (sumToTarget M f) := by
  rintro x ⟨y,rfl⟩
  change sumToTarget M f (y - shiftLinear M v y) = 0
  rw [map_sub,show sumToTarget M f (shiftLinear M v y) = sumToTarget M f y from
    congrArg (fun t : S M →ₗ[ℤ] D => t y) (sumToTarget_shift M v f hf),sub_self]

noncomputable def quotientToTarget : S M ⧸ relations M v →ₗ[ℤ] D :=
  (relations M v).liftQ (sumToTarget M f) (relation_le_kernel M v f hf)

@[simp] theorem quotientToTarget_class (x : S M) :
    quotientToTarget M v f hf (classMap M v x) = sumToTarget M f x := rfl

include hf in
/-- If the compatible inclusions are injective, the kernel of the actual
sum-to-target map is precisely the image of 1-shift. -/
theorem kernel_sumToTarget (hi : ∀ n, Function.Injective (f n)) :
    LinearMap.ker (sumToTarget M f) = relations M v := by
  apply le_antisymm _ (relation_le_kernel M v f hf)
  intro x hx
  obtain ⟨n,y,hy⟩ := every_class_representative M v x
  have hh := congrArg (quotientToTarget M v f hf) hy
  rw [quotientToTarget_class,quotientToTarget_class,sumToTarget_lof] at hh
  change sumToTarget M f x = 0 at hx
  have hy0 : y = 0 := (hi n) (by rw [← hh,hx,map_zero])
  rw [hy0,map_zero,map_zero] at hy
  exact (Submodule.Quotient.mk_eq_zero _).1 hy

theorem sumToTarget_surjective (hs : ∀ y : D, ∃ (n : ℕ) (x : M n), f n x = y) :
    Function.Surjective (sumToTarget M f) := by
  intro y
  obtain ⟨n,x,hx⟩ := hs y
  exact ⟨lof M n x, (sumToTarget_lof M f n x).trans hx⟩

end Presentation



section CyclicTower

local notation "Mod" => NilpotentShiftTelescope.ModCat ℤ
local notation "D" => AddCircle (1 : ℚ)

def modulus (n : ℕ) : ℕ := 2^(n+1)

theorem modulus_ne_zero (n : ℕ) : modulus n ≠ 0 := by
  unfold modulus
  positivity

theorem modulus_succ (n : ℕ) : modulus (n+1) = 2 * modulus n := by
  simp [modulus,pow_succ,mul_comm]

abbrev level (n : ℕ) := ZMod (modulus n)

theorem modulus_add (n j : ℕ) :
    (modulus (n+j+1) : ℤ) = (modulus j : ℤ) * (modulus n : ℤ) := by
  norm_cast
  simp only [modulus,← pow_add]
  congr 1
  omega

/-- The literal subgroup of rational classes killed by some positive power
of two. -/
def pruefer : Submodule ℤ D where
  carrier := {x | ∃ n : ℕ, (modulus n : ℤ) • x = 0}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨n,hn⟩ ⟨j,hj⟩
    refine ⟨n+j+1,?_⟩
    have hx : (modulus (n+j+1) : ℤ) • x = 0 := by
      rw [modulus_add,mul_smul,hn,smul_zero]
    have hy : (modulus (n+j+1) : ℤ) • y = 0 := by
      rw [modulus_add,mul_comm,mul_smul,hj,smul_zero]
    rw [smul_add,hx,hy,add_zero]
  smul_mem' := by
    rintro a x ⟨n,hn⟩
    refine ⟨n,?_⟩
    rw [← mul_smul,mul_comm,mul_smul,hn,smul_zero]

/-- A literal homomorphism of cyclic levels, multiplication by two on
integer representatives. -/
noncomputable def transition (n : ℕ) : level n →ₗ[ℤ] level (n+1) :=
  (ZMod.lift (modulus n) ⟨(2 : ℤ) • Int.castAddHom (level (n+1)),by
    change (2 : ℤ) • ((modulus n : ℤ) : level (n+1)) = 0
    have h : (2 : ℤ) * (modulus n : ℤ) = (modulus (n+1) : ℤ) := by
      exact_mod_cast (modulus_succ n).symm
    rw [zsmul_eq_mul,← Int.cast_mul,h,Int.cast_natCast,ZMod.natCast_self]⟩).toIntLinearMap

theorem transition_intCast (n : ℕ) (a : ℤ) :
    transition n (a : level n) = ((2*a : ℤ) : level (n+1)) := by
  simp [transition,ZMod.lift_coe,zsmul_eq_mul,Int.cast_mul]

/-- The actual cyclic inclusions into Q/Z, restricted to the dyadic subgroup. -/
noncomputable def levelInclusion (n : ℕ) : level n →ₗ[ℤ] pruefer :=
  ((rationalCyclicInclusion (modulus n) (modulus_ne_zero n)).hom).codRestrict pruefer (by
    intro x
    exact ⟨n,(CyclicRightDerivedInjective.cyclicTorsion (modulus n) (modulus_ne_zero n) x).property⟩)

theorem levelInclusion_intCast (n : ℕ) (a : ℤ) :
    (levelInclusion n (a : level n)).val = (((a : ℚ)/(modulus n : ℚ) : ℚ) : D) :=
  rationalCyclicInclusion_intCast _ _ _

theorem levelInclusion_injective (n : ℕ) : Function.Injective (levelInclusion n) := by
  let S := rationalCyclicInjectiveSequence (modulus n) (modulus_ne_zero n)
  intro x y hxy
  exact (ModuleCat.mono_iff_injective S.f).1
    (rationalCyclicInjectiveSequence_shortExact _ _).mono_f (congrArg Subtype.val hxy)

theorem inclusion_compatible (n : ℕ) :
    (levelInclusion (n+1)).comp (transition n) = levelInclusion n := by
  ext x
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  rw [LinearMap.comp_apply,transition_intCast,levelInclusion_intCast,levelInclusion_intCast]
  congr 1
  push_cast
  rw [modulus_succ]
  push_cast
  have hm : (modulus n : ℚ) ≠ 0 := by exact_mod_cast modulus_ne_zero n
  field_simp

theorem inclusion_exhaustive (x : pruefer) : ∃ (n : ℕ) (y : level n), levelInclusion n y = x := by
  obtain ⟨n,hn⟩ := x.prop
  let a : CyclicRightDerivedInjective.torsion (modulus n) := ⟨x.val,hn⟩
  let e := CyclicRightDerivedInjective.cyclicTorsion (modulus n) (modulus_ne_zero n)
  refine ⟨n,e.symm a,?_⟩
  apply Subtype.ext
  change (e (e.symm a)).val = a.val
  rw [e.apply_symm_apply]

/-- Rationals whose classes lie in the dyadic subgroup are the literal
dyadic rationals Z[1/2]. -/
noncomputable def circleReduction : ℚ →ₗ[ℤ] D :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).toIntLinearMap

noncomputable def dyadicRationals : Submodule ℤ ℚ :=
  pruefer.comap circleReduction

theorem dyadicRationals_mem_iff (q : ℚ) :
    q ∈ dyadicRationals ↔ ∃ (n : ℕ) (a : ℤ), q = (a : ℚ)/(modulus n : ℚ) := by
  change (∃ n : ℕ, (modulus n : ℤ) • (q : D) = 0) ↔ _
  constructor
  · rintro ⟨n,hn⟩
    rw [← AddCircle.coe_zsmul,AddCircle.coe_eq_zero_iff] at hn
    obtain ⟨a,ha⟩ := hn
    refine ⟨n,a,?_⟩
    have hm : (modulus n : ℚ) ≠ 0 := by exact_mod_cast modulus_ne_zero n
    change (a : ℚ) * 1 = (modulus n : ℚ) * q at ha
    exact (eq_div_iff hm).2 (by linarith)
  · rintro ⟨n,a,rfl⟩
    refine ⟨n,?_⟩
    rw [← AddCircle.coe_zsmul,AddCircle.coe_eq_zero_iff]
    refine ⟨a,?_⟩
    change (a : ℚ) * 1 = (modulus n : ℚ) * ((a : ℚ)/(modulus n : ℚ))
    have hm : (modulus n : ℚ) ≠ 0 := by exact_mod_cast modulus_ne_zero n
    field_simp

/-- Restrict the actual quotient reduction to the dyadic rational subgroup. -/
noncomputable def dyadicReduction : dyadicRationals →ₗ[ℤ] pruefer :=
  (circleReduction.comp dyadicRationals.subtype).codRestrict pruefer (fun x => x.prop)

theorem dyadicReduction_surjective : Function.Surjective dyadicReduction := by
  intro x
  obtain ⟨q,hq⟩ := QuotientAddGroup.mk_surjective x.val
  exact ⟨⟨q,by change (q : D) ∈ pruefer; rw [hq]; exact x.prop⟩,Subtype.ext hq⟩

/-- The integer subgroup inside the literal dyadic rational group. -/
noncomputable def dyadicInteger : ℤ →ₗ[ℤ] dyadicRationals :=
  (Int.castAddHom ℚ).toIntLinearMap.codRestrict dyadicRationals (by
    intro a
    change ((a : ℚ) : D) ∈ pruefer
    have ha : ((a : ℚ) : D) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℚ)).2 ⟨a,by simp⟩
    rw [ha]
    exact pruefer.zero_mem)

theorem dyadicReduction_kernel : LinearMap.ker dyadicReduction = LinearMap.range dyadicInteger := by
  ext x
  change dyadicReduction x = 0 ↔ ∃ a : ℤ, dyadicInteger a = x
  constructor
  · intro hx
    have hz : ((x.val : ℚ) : D) = 0 := congrArg Subtype.val hx
    obtain ⟨a,ha⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).1 hz
    exact ⟨a,Subtype.ext (by change (a : ℚ) = x.val; simpa using ha)⟩
  · rintro ⟨a,rfl⟩
    apply Subtype.ext
    exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).2 ⟨a,by change (a : ℚ) * 1 = (a : ℚ); simp⟩

/-- Actual quotient of dyadic rationals by the integer image. -/
noncomputable abbrev dyadicQuotient := dyadicRationals ⧸ LinearMap.range dyadicInteger

/-- The dyadic subgroup in Q/Z is exactly Z[1/2]/Z via the genuine quotient. -/
noncomputable def dyadicQuotientEquiv : dyadicQuotient ≃ₗ[ℤ] pruefer :=
  (Submodule.quotEquivOfEq _ _ dyadicReduction_kernel.symm).trans
    (dyadicReduction.quotKerEquivOfSurjective dyadicReduction_surjective)

theorem dyadicQuotientEquiv_mk (q : dyadicRationals) :
    (dyadicQuotientEquiv (Submodule.Quotient.mk q)).val = (q.val : D) := by
  unfold dyadicQuotientEquiv
  rw [LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

noncomputable def moduleSequence : ShortComplex Mod :=
  ShortComplex.mk (ModuleCat.ofHom (differenceLinear level transition))
    (ModuleCat.ofHom (sumToTarget level levelInclusion)) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change sumToTarget level levelInclusion (differenceLinear level transition x) = 0
    exact relation_le_kernel level transition levelInclusion inclusion_compatible ⟨x,rfl⟩)

theorem moduleSequence_exact : moduleSequence.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro x
    change sumToTarget level levelInclusion x = 0 ↔ x ∈ relations level transition
    exact SetLike.ext_iff.mp (kernel_sumToTarget level transition levelInclusion
      inclusion_compatible levelInclusion_injective) x
  · exact (ModuleCat.mono_iff_injective _).2 (differenceLinear_injective level transition)
  · exact (ModuleCat.epi_iff_surjective _).2
      (sumToTarget_surjective level levelInclusion inclusion_exhaustive)

end CyclicTower



section Telescope

local notation "Mod" => NilpotentShiftTelescope.ModCat ℤ
local notation "K" => CochainComplex Mod ℤ
local notation "D" => AddCircle (1 : ℚ)

noncomputable abbrev levelModule (n : ℕ) := ModuleCat.of ℤ (level n)

/-- The literal complexes (Z/2^(n+1))[0] and their specified arrows. -/
noncomputable def levelComplex (n : ℕ) : K :=
  (HomologicalComplex.single Mod (ComplexShape.up ℤ) 0).obj (levelModule n)

noncomputable def levelMap (n : ℕ) : levelComplex n ⟶ levelComplex (n+1) :=
  (HomologicalComplex.single Mod (ComplexShape.up ℤ) 0).map (ModuleCat.ofHom (transition n))

noncomputable abbrev total := NilpotentShiftTelescope.sumComplex levelComplex

noncomputable abbrev tel := NilpotentShiftTelescope.telescope levelComplex levelMap

noncomputable def levelZero (n : ℕ) : (levelComplex n).X 0 ≅ levelModule n :=
  singleObjXSelf _ _ _

theorem levelOutside (n : ℕ) (i : ℤ) (h : i ≠ 0) : IsZero ((levelComplex n).X i) :=
  isZero_single_obj_X (ComplexShape.up ℤ) 0 (levelModule n) i h

theorem totalOutside (i : ℤ) (h : i ≠ 0) : IsZero (total.X i) := by
  apply NilpotentShiftTelescope.coproductFunctor.map_isZero
  apply Functor.isZero
  intro n
  exact levelOutside n.as i h

/-- The actual degree-zero sum object is the actual finite-support direct sum. -/
noncomputable def totalZero : total.X 0 ≅ ModuleCat.of ℤ (S level) :=
  NilpotentShiftTelescope.coproductFunctor.mapIso (Discrete.natIso (fun n => levelZero n.as) :
    (NilpotentShiftTelescope.family levelComplex).X 0 ≅ Discrete.functor levelModule) ≪≫
      ModuleCat.coprodIsoDirectSum levelModule

@[reassoc] theorem totalZero_inclusion (n : ℕ) :
    (NilpotentShiftTelescope.inclusion levelComplex n).f 0 ≫ totalZero.hom =
      (levelZero n).hom ≫ ModuleCat.ofHom (lof level n) := by
  change colimit.ι ((NilpotentShiftTelescope.family levelComplex).X 0) ⟨n⟩ ≫
    colimMap (Discrete.natIso (fun n => levelZero n.as) :
      (NilpotentShiftTelescope.family levelComplex).X 0 ≅ Discrete.functor levelModule).hom ≫
      (ModuleCat.coprodIsoDirectSum levelModule).hom = _
  rw [ι_colimMap_assoc]
  change (levelZero n).hom ≫ Sigma.ι levelModule n ≫ (ModuleCat.coprodIsoDirectSum levelModule).hom = _
  rw [ModuleCat.ι_coprodIsoDirectSum_hom]

theorem levelMap_zero (n : ℕ) :
    (levelMap n).f 0 ≫ (levelZero (n+1)).hom =
      (levelZero n).hom ≫ ModuleCat.ofHom (transition n) := by
  simp [levelMap,levelZero,single_map_f_self]

/-- At actual degree zero, the shift is the finite-support linear shift. -/
theorem totalZero_shift :
    (NilpotentShiftTelescope.shift levelComplex levelMap).f 0 ≫ totalZero.hom =
      totalZero.hom ≫ ModuleCat.ofHom (shiftLinear level transition) := by
  apply colimit.hom_ext
  intro n
  change (NilpotentShiftTelescope.inclusion levelComplex n.as).f 0 ≫ _ = _
  rw [← HomologicalComplex.comp_f_assoc]
  rw [NilpotentShiftTelescope.shift_inclusion,HomologicalComplex.comp_f,assoc,totalZero_inclusion]
  rw [← assoc,levelMap_zero,assoc]
  erw [totalZero_inclusion_assoc]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (shiftLinear_lof level transition n.as x).symm

theorem totalZero_difference :
    (NilpotentShiftTelescope.difference levelComplex levelMap).f 0 ≫ totalZero.hom = totalZero.hom ≫ moduleSequence.f := by
  have h : (NilpotentShiftTelescope.difference levelComplex levelMap : total ⟶ total) = 𝟙 _ - (NilpotentShiftTelescope.shift levelComplex levelMap : total ⟶ total) := rfl
  rw [h]
  change (𝟙 _ - (NilpotentShiftTelescope.shift levelComplex levelMap : total ⟶ total).f 0) ≫ totalZero.hom = _
  rw [Preadditive.sub_comp,id_comp,totalZero_shift]
  change totalZero.hom - totalZero.hom ≫ ModuleCat.ofHom (shiftLinear level transition) =
    totalZero.hom ≫ (𝟙 _ - ModuleCat.ofHom (shiftLinear level transition))
  rw [Preadditive.comp_sub,comp_id]

theorem totalDifferentialZero (i j : ℤ) : total.d i j = 0 := by
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · subst i j; exact total.shape 0 0 (by decide)
    · exact (totalOutside j hj).eq_of_tgt _ _
  · exact (totalOutside i hi).eq_of_src _ _

theorem totalHomologyOutside (i : ℤ) (h : i ≠ 0) : IsZero (total.homology i) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (totalOutside i h)

noncomputable def totalH0 : total.homology 0 ≅ ModuleCat.of ℤ (S level) :=
  (total.isoHomologyπ (-1) 0 ((ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)) (totalDifferentialZero _ _)).symm ≪≫
    total.iCyclesIso 0 1 ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel 0 1 by decide)) (totalDifferentialZero _ _) ≪≫ totalZero

theorem totalH0_difference :
    homologyMap (NilpotentShiftTelescope.difference levelComplex levelMap) 0 ≫ totalH0.hom =
      totalH0.hom ≫ moduleSequence.f := by
  apply (cancel_epi (total.homologyπ 0)).1
  simp only [totalH0,Iso.trans_hom,Iso.symm_hom,assoc,homologyπ_naturality_assoc,
    isoHomologyπ_hom_inv_id_assoc,iCyclesIso_hom,cyclesMap_i_assoc]
  rw [totalZero_difference]

attribute [local instance] HasDerivedCategory.standard

noncomputable abbrev T := NilpotentShiftTelescope.triangle levelComplex levelMap
noncomputable abbrev H (i : ℤ) := DerivedCategory.homologyFunctor Mod i

theorem triangle_distinguished : T ∈ distTriang _ := NilpotentShiftTelescope.triangle_distinguished levelComplex levelMap

noncomputable def sumH0Derived : (H 0).obj T.obj₁ ≅ ModuleCat.of ℤ (S level) :=
  (DerivedCategory.homologyFunctorFactors Mod 0).app total ≪≫ totalH0

theorem firstMapH0 :
    (H 0).map T.mor₁ ≫ sumH0Derived.hom = sumH0Derived.hom ≫ moduleSequence.f := by
  simp only [sumH0Derived,Iso.trans_hom,← assoc]
  have h : (H 0).map T.mor₁ ≫ ((DerivedCategory.homologyFunctorFactors Mod 0).app total).hom =
      ((DerivedCategory.homologyFunctorFactors Mod 0).app total).hom ≫
        homologyMap (NilpotentShiftTelescope.difference levelComplex levelMap) 0 :=
    DerivedCategory.homologyFunctorFactors_hom_naturality _ _
  rw [h,assoc,totalH0_difference,← assoc]

theorem firstMapH0_mono : Mono ((H 0).map T.mor₁) := by
  have hm : Mono ((H 0).map T.mor₁ ≫ sumH0Derived.hom) := by
    rw [firstMapH0]
    letI := moduleSequence_exact.mono_f
    infer_instance
  letI := hm
  exact mono_of_mono _ sumH0Derived.hom

theorem sumHOutside (i : ℤ) (hi : i ≠ 0) : IsZero ((H i).obj T.obj₁) :=
  (totalHomologyOutside i hi).of_iso ((DerivedCategory.homologyFunctorFactors Mod i).app total)

/-- The true cone has no nonzero cohomology in any degree except zero. -/
theorem telDerivedHOutside (i : ℤ) (hi : i ≠ 0) : IsZero ((H i).obj T.obj₃) := by
  have hf : (H i).map T.mor₂ = 0 := (sumHOutside i hi).eq_of_src _ _
  have hg : DerivedCategory.HomologySequence.δ T i (i+1) rfl = 0 := by
    by_cases h : i = -1
    · subst i
      exact (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T triangle_distinguished
        (-1) 0 (by decide)).1 firstMapH0_mono
    · exact (sumHOutside (i+1) (by omega)).eq_of_tgt _ _
  exact (DerivedCategory.HomologySequence.exact₃ T triangle_distinguished i (i+1) rfl).isZero_X₂ hf hg

theorem telHOutside (i : ℤ) (hi : i ≠ 0) : IsZero (tel.homology i) :=
  (telDerivedHOutside i hi).of_iso ((DerivedCategory.homologyFunctorFactors Mod i).app tel).symm

noncomputable def row : ShortComplex Mod :=
  ShortComplex.mk ((H 0).map T.mor₁) ((H 0).map T.mor₂)
    (by simp only [← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ triangle_distinguished,Functor.map_zero])

theorem row_shortExact : row.ShortExact where
  exact := DerivedCategory.HomologySequence.exact₂ T triangle_distinguished 0
  mono_f := firstMapH0_mono
  epi_g := (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T triangle_distinguished
    0 1 (by decide)).2 ((sumHOutside 1 (by decide)).eq_of_tgt _ _)

theorem rowTarget_zero :
    row.f ≫ sumH0Derived.hom ≫ moduleSequence.g = 0 := by
  change (H 0).map T.mor₁ ≫ sumH0Derived.hom ≫ moduleSequence.g = _
  rw [← assoc,firstMapH0,assoc,moduleSequence.zero,comp_zero]

/-- The actual degree-zero target is the cokernel, with the quotient map
induced by the literal compatible dyadic inclusions of cyclic levels. -/
noncomputable def targetIsCokernel :
    IsColimit (CokernelCofork.ofπ (sumH0Derived.hom ≫ moduleSequence.g) rowTarget_zero) := by
  letI := moduleSequence_exact.epi_g
  apply CokernelCofork.IsColimit.ofπ'
  intro Y k hk
  have hk' : moduleSequence.f ≫ sumH0Derived.inv ≫ k = 0 := by
    have h : moduleSequence.f ≫ sumH0Derived.inv = sumH0Derived.inv ≫ row.f := by
      apply (cancel_mono sumH0Derived.hom).1
      rw [assoc,Iso.inv_hom_id,comp_id,assoc]
      change moduleSequence.f = sumH0Derived.inv ≫ (H 0).map T.mor₁ ≫ sumH0Derived.hom
      rw [firstMapH0,Iso.inv_hom_id_assoc]
    rw [← assoc,h,assoc,hk,comp_zero]
  let d := moduleSequence_exact.gIsCokernel.desc
    (CokernelCofork.ofπ (sumH0Derived.inv ≫ k) hk')
  refine ⟨d,?_⟩
  rw [assoc]
  have hd : moduleSequence.g ≫ d = sumH0Derived.inv ≫ k :=
    moduleSequence_exact.gIsCokernel.fac _ WalkingParallelPair.one
  rw [hd,Iso.hom_inv_id_assoc]

noncomputable def telDerivedH0 : (H 0).obj T.obj₃ ≅ ModuleCat.of ℤ pruefer :=
  row_shortExact.gIsCokernel.coconePointUniqueUpToIso targetIsCokernel

theorem telDerivedH0_comm : (H 0).map T.mor₂ ≫ telDerivedH0.hom =
    sumH0Derived.hom ≫ moduleSequence.g :=
  IsColimit.comp_coconePointUniqueUpToIso_hom row_shortExact.gIsCokernel targetIsCokernel WalkingParallelPair.one

noncomputable def telH0Pruefer : tel.homology 0 ≅ ModuleCat.of ℤ pruefer :=
  ((DerivedCategory.homologyFunctorFactors Mod 0).app tel).symm ≪≫ telDerivedH0

noncomputable def telH0Dyadic : tel.homology 0 ≅ ModuleCat.of ℤ dyadicQuotient :=
  telH0Pruefer ≪≫ dyadicQuotientEquiv.symm.toModuleIso


noncomputable def layerH0 (n : ℕ) : (levelComplex n).homology 0 ≅ levelModule n :=
  singleObjHomologySelfIso _ _ _

theorem totalH0_inclusion (n : ℕ) :
    homologyMap (NilpotentShiftTelescope.inclusion levelComplex n) 0 ≫ totalH0.hom =
      (layerH0 n).hom ≫ ModuleCat.ofHom (lof level n) := by
  apply (cancel_epi ((levelComplex n).homologyπ 0)).1
  simp only [totalH0,Iso.trans_hom,Iso.symm_hom,homologyπ_naturality_assoc,
    isoHomologyπ_hom_inv_id_assoc,iCyclesIso_hom,cyclesMap_i_assoc]
  rw [totalZero_inclusion]
  change _ = ((HomologicalComplex.single Mod (ComplexShape.up ℤ) 0).obj
    (levelModule n)).homologyπ 0 ≫ (singleObjHomologySelfIso _ _ _).hom ≫ _
  rw [homologyπ_singleObjHomologySelfIso_hom_assoc,singleObjCyclesSelfIso_hom]
  rfl

noncomputable def targetToTel : total ⟶ tel :=
  CochainComplex.mappingCone.inr (NilpotentShiftTelescope.difference levelComplex levelMap)

theorem targetToTel_homology :
    homologyMap targetToTel 0 ≫ telH0Pruefer.hom = totalH0.hom ≫ moduleSequence.g := by
  let eS := (DerivedCategory.homologyFunctorFactors Mod 0).app total
  let eT := (DerivedCategory.homologyFunctorFactors Mod 0).app tel
  have h : (H 0).map T.mor₂ ≫ eT.hom = eS.hom ≫ homologyMap targetToTel 0 :=
    DerivedCategory.homologyFunctorFactors_hom_naturality targetToTel 0
  apply (cancel_epi eS.hom).1
  change eS.hom ≫ (homologyMap targetToTel 0 ≫ eT.inv ≫ telDerivedH0.hom) =
    eS.hom ≫ totalH0.hom ≫ moduleSequence.g
  rw [← assoc,← h,assoc,Iso.hom_inv_id_assoc]
  exact telDerivedH0_comm

noncomputable def layerToTel (n : ℕ) : levelComplex n ⟶ tel :=
  NilpotentShiftTelescope.inclusion levelComplex n ≫ targetToTel

theorem layerToTel_homology (n : ℕ) :
    homologyMap (layerToTel n) 0 ≫ telH0Pruefer.hom =
      (layerH0 n).hom ≫ ModuleCat.ofHom (levelInclusion n) := by
  rw [layerToTel,homologyMap_comp,assoc,targetToTel_homology,← assoc,totalH0_inclusion,assoc]
  congr 1
  ext x
  exact congrArg Subtype.val (sumToTarget_lof level levelInclusion n x)

/-- The literal integer representative in the actual telescope homology. -/
theorem layerToTel_intCast (n : ℕ) (a : ℤ) :
    (telH0Pruefer.hom (homologyMap (layerToTel n) 0 ((layerH0 n).inv (a : level n)))).val =
      (((a : ℚ)/(modulus n : ℚ) : ℚ) : D) := by
  have h := congrArg (fun f : (levelComplex n).homology 0 ⟶ ModuleCat.of ℤ pruefer =>
    f ((layerH0 n).inv (a : level n))) (layerToTel_homology n)
  change telH0Pruefer.hom (homologyMap (layerToTel n) 0 ((layerH0 n).inv (a : level n))) =
    levelInclusion n ((layerH0 n).hom ((layerH0 n).inv (a : level n))) at h
  rw [Iso.inv_hom_id_apply] at h
  rw [h,levelInclusion_intCast]


theorem layerToTel_dyadic (n : ℕ) (a : ℤ) :
    telH0Dyadic.hom (homologyMap (layerToTel n) 0 ((layerH0 n).inv (a : level n))) =
      Submodule.Quotient.mk (⟨(a : ℚ)/(modulus n : ℚ),
        (dyadicRationals_mem_iff _).2 ⟨n,a,rfl⟩⟩ : dyadicRationals) := by
  apply dyadicQuotientEquiv.injective
  apply Subtype.ext
  change (dyadicQuotientEquiv (dyadicQuotientEquiv.symm
    (telH0Pruefer.hom (homologyMap (layerToTel n) 0 ((layerH0 n).inv (a : level n)))))).val = _
  rw [LinearEquiv.apply_symm_apply,dyadicQuotientEquiv_mk]
  exact layerToTel_intCast n a

end Telescope

end MathLibrary.HomologicalAlgebra.PrueferTelescope
