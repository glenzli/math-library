import MathLibrary.HomologicalAlgebra.IntegerResolutions
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.CategoryTheory.Abelian.Injective.Dimension
import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
import Mathlib.Data.Rat.Floor
import Mathlib.Topology.Instances.AddCircle.Defs

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits ZeroObject

namespace MathLibrary.HomologicalAlgebra

local notation "RatModInt" => AddCircle (1 : ℚ)

local instance : Fact (0 < (1 : ℚ)) := ⟨zero_lt_one⟩

/-- The rational circle Q/Z is injective as an integral module by divisibility. -/
theorem ratModInt_injective : Injective (ModuleCat.of ℤ RatModInt) :=
  (AddCommGrpCat.injective_as_module_iff RatModInt).mpr inferInstance

private theorem rationalCyclicGenerator_killed (m : ℕ) (hm : m ≠ 0) :
    zmultiplesHom RatModInt ((1 / (m : ℚ) : ℚ) : RatModInt) (m : ℤ) = 0 := by
  change (m : ℤ) • ((1 / (m : ℚ) : ℚ) : RatModInt) = 0
  rw [natCast_zsmul]
  simpa only [AddCircle.addOrderOf_period_div (Nat.pos_of_ne_zero hm)] using
    (addOrderOf_nsmul_eq_zero ((1 / (m : ℚ) : ℚ) : RatModInt))

/-- The inclusion of the cyclic module sends the residue of 1 to the rational
class of 1/m. -/
noncomputable def rationalCyclicInclusion (m : ℕ) (hm : m ≠ 0) :
    ModuleCat.of ℤ (ZMod m) ⟶ ModuleCat.of ℤ RatModInt :=
  ModuleCat.ofHom (ZMod.lift m ⟨zmultiplesHom RatModInt ((1 / (m : ℚ) : ℚ) : RatModInt),
    rationalCyclicGenerator_killed m hm⟩).toIntLinearMap

private theorem rationalCyclicInclusion_zsmul (m : ℕ) (hm : m ≠ 0) (a : ℤ) :
    (rationalCyclicInclusion m hm).hom (a : ZMod m) =
      a • ((1 / (m : ℚ) : ℚ) : RatModInt) := by
  change ZMod.lift m ⟨zmultiplesHom RatModInt ((1 / (m : ℚ) : ℚ) : RatModInt),
    rationalCyclicGenerator_killed m hm⟩ (a : ZMod m) = _
  rw [ZMod.lift_coe]
  rfl

/-- In rational representatives the inclusion is division by the modulus. -/
theorem rationalCyclicInclusion_intCast (m : ℕ) (hm : m ≠ 0) (a : ℤ) :
    (rationalCyclicInclusion m hm).hom (a : ZMod m) =
      (((a : ℚ) / (m : ℚ) : ℚ) : RatModInt) := by
  rw [rationalCyclicInclusion_zsmul]
  simpa only [mul_one] using
    (AddCircle.intCast_div_mul_eq_zsmul (p := (1 : ℚ)) (q := (m : ℚ)) (1 : ℚ) a).symm

private theorem rationalCyclicInclusion_killed (m : ℕ) (hm : m ≠ 0) (x : ZMod m) :
    (m : ℤ) • (rationalCyclicInclusion m hm).hom x = 0 := by
  calc
    (m : ℤ) • (rationalCyclicInclusion m hm).hom x =
        (rationalCyclicInclusion m hm).hom ((m : ℤ) • x) :=
      (map_zsmul (rationalCyclicInclusion m hm).hom.toAddMonoidHom (m : ℤ) x).symm
    _ = 0 := by
      rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, map_zero]

/-- The rational injective coresolution has the specified cyclic inclusion
followed by multiplication by the modulus on Q/Z. -/
noncomputable def rationalCyclicInjectiveSequence (m : ℕ) (hm : m ≠ 0) :
    ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk (rationalCyclicInclusion m hm) (ModuleCat.ofHom ((m : ℤ) • LinearMap.id)) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact rationalCyclicInclusion_killed m hm)

private theorem rationalCyclicInclusion_mono (m : ℕ) (hm : m ≠ 0) :
    Mono (rationalCyclicInclusion m hm) := by
  rw [ModuleCat.mono_iff_injective]
  intro x y h
  apply sub_eq_zero.mp
  have hz : (rationalCyclicInclusion m hm).hom (x - y) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (x - y)
  rw [← ha, rationalCyclicInclusion_zsmul, ← addOrderOf_dvd_iff_zsmul_eq_zero,
    AddCircle.addOrderOf_period_div (Nat.pos_of_ne_zero hm)] at hz
  rw [← ha, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hz

/-- The m-torsion subgroup in Q/Z is precisely the image of the cyclic
inclusion, and divisibility makes multiplication by m onto. -/
theorem rationalCyclicInjectiveSequence_shortExact (m : ℕ) (hm : m ≠ 0) :
    (rationalCyclicInjectiveSequence m hm).ShortExact := by
  refine { exact := ?_, mono_f := rationalCyclicInclusion_mono m hm, epi_g := ?_ }
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change ∀ x : RatModInt, (m : ℤ) • x = 0 ↔
      ∃ a : ZMod m, (rationalCyclicInclusion m hm).hom a = x
    intro x
    constructor
    · intro hx
      rw [natCast_zsmul] at hx
      obtain ⟨k, _, hk⟩ :=
        (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) (Nat.pos_of_ne_zero hm)).1 hx
      refine ⟨(k : ZMod m), ?_⟩
      have h := rationalCyclicInclusion_intCast m hm (k : ℤ)
      rw [Int.cast_natCast, Int.cast_natCast] at h
      exact h.trans (by simpa only [mul_one] using hk)
    · rintro ⟨a, rfl⟩
      exact rationalCyclicInclusion_killed m hm a
  · rw [ModuleCat.epi_iff_surjective]
    change Function.Surjective (fun x : RatModInt => (m : ℤ) • x)
    intro x
    exact ⟨DivisibleBy.div x (m : ℤ), DivisibleBy.div_cancel x (by exact_mod_cast hm)⟩

private noncomputable def rationalCyclicInjectiveObjects : ℕ → ModuleCat ℤ
  | 0 | 1 => ModuleCat.of ℤ RatModInt
  | _ + 2 => 0

private noncomputable def rationalCyclicInjectiveDifferential (m : ℕ) :
    ∀ i, rationalCyclicInjectiveObjects i ⟶ rationalCyclicInjectiveObjects (i + 1)
  | 0 => ModuleCat.ofHom ((m : ℤ) • LinearMap.id)
  | _ + 1 => 0

private noncomputable def rationalCyclicCocomplex (m : ℕ) : CochainComplex (ModuleCat ℤ) ℕ :=
  CochainComplex.of rationalCyclicInjectiveObjects (rationalCyclicInjectiveDifferential m) (by
    intro i
    cases i <;> simp [rationalCyclicInjectiveDifferential])

/-- The specified rational coresolution as an actual Mathlib injective
resolution, with positive degrees above one equal to zero. -/
noncomputable def rationalCyclicInjectiveResolution (m : ℕ) (hm : m ≠ 0) :
    InjectiveResolution (ModuleCat.of ℤ (ZMod m)) := by
  let S := rationalCyclicInjectiveSequence m hm
  let hS := rationalCyclicInjectiveSequence_shortExact m hm
  let K := rationalCyclicCocomplex m
  have hd : K.d 0 1 = S.g := rfl
  have hinc : S.f ≫ K.d 0 1 = 0 := by
    rw [hd]
    exact S.zero
  let i := (CochainComplex.fromSingle₀Equiv K S.X₁).symm ⟨S.f, hinc⟩
  have hi : i.f 0 = S.f := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _
  refine { cocomplex := K, injective := ?_, ι := i, quasiIso := ⟨?_⟩ }
  · intro k
    obtain (_ | _ | k) := k
    · exact ratModInt_injective
    · exact ratModInt_injective
    · change Injective (0 : ModuleCat ℤ)
      infer_instance
  · intro k
    cases k with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · dsimp
        refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2 ⟨hS.exact, hS.mono_f⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by
            change (𝟙 S.X₁) ≫ S.f = i.f 0 ≫ (𝟙 S.X₂)
            rw [hi, Category.id_comp]
            exact (Category.comp_id S.f).symm)
          (by
            change (𝟙 S.X₂) ≫ S.g = K.d 0 1 ≫ (𝟙 S.X₃)
            rw [hd, Category.id_comp]
            exact (Category.comp_id S.g).symm)
      all_goals rfl
    | succ k =>
      refine (quasiIsoAt_iff_exactAt i (k + 1) (CochainComplex.exactAt_succ_single_obj S.X₁ k)).2 ?_
      rw [HomologicalComplex.exactAt_iff' K k (k + 1) (k + 2) (by simp) (by simp)]
      cases k with
      | zero =>
        have hzero : K.d 1 2 = 0 := rfl
        refine (ShortComplex.exact_iff_epi (S := K.sc' 0 1 2) hzero).2 ?_
        change Epi (K.d 0 1)
        rw [hd]
        exact hS.epi_g
      | succ k =>
        apply ShortComplex.exact_of_isZero_X₂
        change IsZero (0 : ModuleCat ℤ)
        exact isZero_zero _

/-- The actual injective resolution has no terms above degree one. -/
theorem rationalCyclicInjectiveResolution_isZero (m : ℕ) (hm : m ≠ 0) (k : ℕ) :
    IsZero ((rationalCyclicInjectiveResolution m hm).cocomplex.X (k + 2)) :=
  isZero_zero (ModuleCat ℤ)

/-- Both dimensions are one. The same class in self-Ext obstructs dimension
zero on the projective and injective sides. -/
theorem zmod_projective_injective_dimension_one {m : ℕ} (hm : 2 ≤ m) :
    (HasProjectiveDimensionLE (ModuleCat.of ℤ (ZMod m)) 1 ∧
      ¬ HasProjectiveDimensionLE (ModuleCat.of ℤ (ZMod m)) 0) ∧
    (HasInjectiveDimensionLE (ModuleCat.of ℤ (ZMod m)) 1 ∧
      ¬ HasInjectiveDimensionLE (ModuleCat.of ℤ (ZMod m)) 0) := by
  have hm₀ : m ≠ 0 := by omega
  let A := ModuleCat.of ℤ (ZMod m)
  let e := zmod_self_ext_one hm₀
  let η : Abelian.Ext A A 1 := e.symm 1
  letI : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  have hη : η ≠ 0 := by
    intro hz
    apply one_ne_zero (α := ZMod m)
    calc
      (1 : ZMod m) = e η := (e.apply_symm_apply 1).symm
      _ = e 0 := congrArg e hz
      _ = 0 := map_zero e
  have hS := rationalCyclicInjectiveSequence_shortExact m hm₀
  have hinj : HasInjectiveDimensionLE A 1 :=
    (hS.hasInjectiveDimensionLT_X₃_iff 0 ratModInt_injective).mp
      (injective_iff_hasInjectiveDimensionLT_one.mp ratModInt_injective)
  refine ⟨⟨(zmod_projective_dimension_one hm).1, ?_⟩, ⟨hinj, ?_⟩⟩
  · intro hp
    letI : Projective A := projective_iff_hasProjectiveDimensionLT_one.mpr hp
    exact hη (Abelian.Ext.eq_zero_of_projective η)
  · intro hi
    letI : Injective A := injective_iff_hasInjectiveDimensionLT_one.mpr hi
    exact hη (Abelian.Ext.eq_zero_of_injective η)

end MathLibrary.HomologicalAlgebra
