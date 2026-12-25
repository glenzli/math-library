import MathLibrary.HomologicalAlgebra.FlatModules
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ZeroObject

namespace MathLibrary.HomologicalAlgebra

private def integerMul (m : ℕ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCat.ofHom ((m : ℤ) • LinearMap.id)

private def zmodReduction (m : ℕ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod m) :=
  ModuleCat.ofHom (Int.castRingHom (ZMod m)).toAddMonoidHom.toIntLinearMap

/-- The two arrows in the integral cyclic presentation multiply by `m` and reduce modulo `m`. -/
def cyclicIntegerSequence (m : ℕ) : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk (integerMul m) (zmodReduction m) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (((m : ℤ) * x : ℤ) : ZMod m) = 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (dvd_mul_right _ _))

/-- Multiplication by a nonzero integer modulus and reduction form a short exact sequence. -/
theorem cyclicIntegerSequence_shortExact {m : ℕ} (hm : m ≠ 0) :
    (cyclicIntegerSequence m).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change ∀ x : ℤ, (x : ZMod m) = 0 ↔ ∃ y : ℤ, (m : ℤ) * y = x
    intro x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨y, h⟩ => ⟨y, h.symm⟩, fun ⟨y, h⟩ => ⟨y, h.symm⟩⟩
  · rw [ModuleCat.mono_iff_injective]
    change Function.Injective (fun x : ℤ => (m : ℤ) * x)
    intro x y h
    exact mul_left_cancel₀ (by exact_mod_cast hm) h
  · rw [ModuleCat.epi_iff_surjective]
    exact ZMod.intCast_surjective

/-- A lift of the identity through reduction would send `1` to an integer annihilated by `m`. -/
theorem not_projective_zmod {m : ℕ} (hm : 2 ≤ m) :
    ¬ Projective (ModuleCat.of ℤ (ZMod m)) := by
  intro h
  letI : Projective (ModuleCat.of ℤ (ZMod m)) := h
  letI : NeZero m := ⟨by omega⟩
  letI : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  letI : Epi (zmodReduction m) := (cyclicIntegerSequence_shortExact (NeZero.ne m)).epi_g
  let s := Projective.factorThru (𝟙 (ModuleCat.of ℤ (ZMod m))) (zmodReduction m)
  have hs := Projective.factorThru_comp (𝟙 (ModuleCat.of ℤ (ZMod m))) (zmodReduction m)
  have hkill : (m : ℤ) • (1 : ZMod m) = 0 := by
    rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_self]
  have hs0 := congrArg s.hom hkill
  rw [map_smul, map_zero] at hs0
  change (m : ℤ) * s.hom (1 : ZMod m) = 0 at hs0
  have hz : s.hom (1 : ZMod m) = 0 :=
    (mul_eq_zero.mp hs0).resolve_left (by exact_mod_cast NeZero.ne m)
  have hσ := congrArg
    (fun f : ModuleCat.of ℤ (ZMod m) ⟶ ModuleCat.of ℤ (ZMod m) => f.hom (1 : ZMod m)) hs
  change ((s.hom (1 : ZMod m) : ℤ) : ZMod m) = 1 at hσ
  rw [hz, Int.cast_zero] at hσ
  exact zero_ne_one hσ

/-- The cyclic sequence has two projective terms, and its target has no length-zero resolution. -/
theorem zmod_projective_dimension_one {m : ℕ} (hm : 2 ≤ m) :
    HasProjectiveDimensionLE (ModuleCat.of ℤ (ZMod m)) 1 ∧
      ¬ HasProjectiveDimensionLE (ModuleCat.of ℤ (ZMod m)) 0 := by
  refine ⟨?_, fun h => not_projective_zmod hm (projective_iff_hasProjectiveDimensionLT_one.mpr h)⟩
  have hS := cyclicIntegerSequence_shortExact (m := m) (by omega)
  exact (hS.hasProjectiveDimensionLT_X₃_iff 0 (by change Projective (ModuleCat.of ℤ ℤ); infer_instance)).mpr
    (by change HasProjectiveDimensionLT (ModuleCat.of ℤ ℤ) 1; infer_instance)

/-- The integral cyclic extension represents a nonzero class in Ext¹ with integral
coefficients. A zero class would make multiplication by `m` have a retraction. -/
theorem zmod_extClass_ne_zero {m : ℕ} (hm : 2 ≤ m) :
    (cyclicIntegerSequence_shortExact (m := m) (by omega)).extClass ≠ 0 := by
  let S := cyclicIntegerSequence m
  let hS := cyclicIntegerSequence_shortExact (m := m) (by omega)
  let Y := ModuleCat.of ℤ ℤ
  change hS.extClass ≠ 0
  intro hz
  let a : Abelian.Ext S.X₁ Y 0 := Abelian.Ext.mk₀ (𝟙 Y)
  have hzero : hS.extClass.comp a (add_zero 1) = 0 := by
    rw [hz, Abelian.Ext.zero_comp]
  obtain ⟨e, he⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS Y a (add_zero 1) hzero
  rw [← Abelian.Ext.mk₀_homEquiv₀_apply e, Abelian.Ext.mk₀_comp_mk₀] at he
  have hretract : S.f ≫ Abelian.Ext.homEquiv₀ e = 𝟙 Y :=
    (Abelian.Ext.mk₀_bijective _ _).injective he
  have hx := congrArg (fun f : Y ⟶ Y => f.hom (1 : ℤ)) hretract
  let r : ℤ →ₗ[ℤ] ℤ := (Abelian.Ext.homEquiv₀ e).hom
  change r ((m : ℤ) • (1 : ℤ)) = 1 at hx
  rw [r.map_smul] at hx
  change (m : ℤ) * r 1 = 1 at hx
  have hdiv : (m : ℤ) ∣ 1 := ⟨_, hx.symm⟩
  have hle : m ≤ 1 := by
    simpa using Int.natAbs_le_of_dvd_ne_zero hdiv (by decide)
  omega

/-- For a nonzero modulus, Ext¹ from the cyclic integer module to itself is
additively the cyclic module. The connecting map is bijective because
precomposing with multiplication by `m` kills every map into `ZMod m`. -/
noncomputable def zmod_self_ext_one {m : ℕ} (hm : m ≠ 0) :
    Abelian.Ext (ModuleCat.of ℤ (ZMod m)) (ModuleCat.of ℤ (ZMod m)) 1 ≃+ ZMod m := by
  let S := cyclicIntegerSequence m
  let Y := ModuleCat.of ℤ (ZMod m)
  let hS := cyclicIntegerSequence_shortExact hm
  letI : Projective S.X₂ := by change Projective (ModuleCat.of ℤ ℤ); infer_instance
  let δ : Abelian.Ext S.X₁ Y 0 →+ Abelian.Ext S.X₃ Y 1 :=
    hS.extClass.precomp Y (add_zero 1)
  have hsurj : Function.Surjective δ := by
    intro e
    exact Abelian.Ext.contravariant_sequence_exact₃ hS Y e
      (Abelian.Ext.eq_zero_of_projective _) (add_zero 1)
  have hker (x : Abelian.Ext S.X₁ Y 0) (hx : δ x = 0) : x = 0 := by
    obtain ⟨q, hq⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS Y x (add_zero 1) hx
    rw [← Abelian.Ext.mk₀_homEquiv₀_apply q, Abelian.Ext.mk₀_comp_mk₀] at hq
    have hz : S.f ≫ Abelian.Ext.homEquiv₀ q = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      change ∀ x : ℤ, (Abelian.Ext.homEquiv₀ q).hom ((m : ℤ) • x) = 0
      intro x
      let r : ℤ →ₗ[ℤ] ZMod m := (Abelian.Ext.homEquiv₀ q).hom
      change r ((m : ℤ) • x) = 0
      rw [r.map_smul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    rw [hz, Abelian.Ext.mk₀_zero] at hq
    exact hq.symm
  have hinj : Function.Injective δ := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, hxy, sub_self]
  exact (AddEquiv.ofBijective δ ⟨hinj, hsurj⟩).symm.trans
    (Abelian.Ext.addEquiv₀.trans
      (ModuleCat.homAddEquiv.trans (LinearMap.ringLmapEquivSelf ℤ ℤ (ZMod m)).toAddEquiv))

/-- The two modular multiplication kernels in the integral `(6,4)` tensor example. -/
theorem zmod_six_four_cycle_kernels :
    (∀ x : ZMod 6, 4 * x = 0 ↔ x = 0 ∨ x = 3) ∧
    (∀ x : ZMod 4, 6 * x = 0 ↔ x = 0 ∨ x = 2) := by
  decide

section TwoTerm

variable {C : Type*} [Category C] [Abelian C]

private noncomputable def twoTermObjects (S : ShortComplex C) : ℕ → C
  | 0 => S.X₂
  | 1 => S.X₁
  | _ + 2 => 0

private noncomputable def twoTermDifferential (S : ShortComplex C) :
    ∀ i, twoTermObjects S (i + 1) ⟶ twoTermObjects S i
  | 0 => S.f
  | _ + 1 => 0

private noncomputable def twoTermComplex (S : ShortComplex C) : ChainComplex C ℕ :=
  ChainComplex.of (twoTermObjects S) (twoTermDifferential S) (by
    intro i
    cases i <;> simp [twoTermDifferential])

private lemma twoTermComplex_d (S : ShortComplex C) : (twoTermComplex S).d 1 0 = S.f :=
  ChainComplex.of_d _ _ _ 0

private lemma twoTermComplex_exactAt_succ (S : ShortComplex C) (hS : S.ShortExact) (i : ℕ) :
    (twoTermComplex S).ExactAt (i + 1) := by
  let K := twoTermComplex S
  rw [HomologicalComplex.exactAt_iff' K (i + 2) (i + 1) i (by simp) (by simp)]
  cases i with
  | zero =>
    have hzero : K.d 2 1 = 0 := ChainComplex.of_d _ _ _ 1
    refine (ShortComplex.exact_iff_mono (S := K.sc' 2 1 0) hzero).2 ?_
    change Mono (K.d 1 0)
    rw [twoTermComplex_d]
    exact hS.mono_f
  | succ i =>
    apply ShortComplex.exact_of_isZero_X₂
    change IsZero (0 : C)
    exact isZero_zero C

/-- A short exact sequence with projective first and middle terms gives the
projective resolution supported in degrees zero and one. -/
noncomputable def twoTermProjectiveResolution (S : ShortComplex C) (hS : S.ShortExact)
    [Projective S.X₁] [Projective S.X₂] : ProjectiveResolution S.X₃ where
  complex := twoTermComplex S
  projective i := by
    obtain (_ | _ | i) := i
    · change Projective S.X₂; infer_instance
    · change Projective S.X₁; infer_instance
    · change Projective (0 : C); infer_instance
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨S.g, by rw [twoTermComplex_d]; exact S.zero⟩
  quasiIso := ⟨fun i => by
    cases i with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨hS.exact, hS.epi_g⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by
            change (𝟙 S.X₁) ≫ S.f = (twoTermComplex S).d 1 0 ≫ (𝟙 S.X₂)
            rw [twoTermComplex_d, Category.id_comp]
            exact (Category.comp_id S.f).symm)
          (by
            have hπ := ChainComplex.toSingle₀Equiv_symm_apply_f_zero
              (C := twoTermComplex S) (X := S.X₃) S.g
              (by rw [twoTermComplex_d]; exact S.zero)
            simpa [twoTermComplex, twoTermObjects] using hπ.symm)
      all_goals rfl
    | succ i =>
      rw [quasiIsoAt_iff_exactAt']
      · exact twoTermComplex_exactAt_succ S hS i
      · apply ChainComplex.exactAt_succ_single_obj⟩

/-- A first left derived functor on a two-term projective resolution is the
kernel of the image of its sole differential. -/
noncomputable def leftDerived_one_of_twoTerm {D : Type*} [Category D] [Abelian D]
    [HasProjectiveResolutions C] (F : C ⥤ D) [F.Additive] (S : ShortComplex C)
    (hS : S.ShortExact) [Projective S.X₁] [Projective S.X₂] :
    (F.leftDerived 1).obj S.X₃ ≅ kernel (F.map S.f) := by
  let P := twoTermProjectiveResolution S hS
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  have h21 : K.d 2 1 = 0 := by
    change F.map ((twoTermComplex S).d 2 1) = 0
    rw [show (twoTermComplex S).d 2 1 = 0 from ChainComplex.of_d _ _ _ 1, F.map_zero]
  let Q := K.sc' 2 1 0
  have h10 : Q.g = F.map S.f := by
    change F.map ((twoTermComplex S).d 1 0) = _
    rw [twoTermComplex_d]
    rfl
  have e : K.sc 1 ≅ Q := K.isoSc' 2 1 0 (by simp [ComplexShape.prev]) (by simp)
  exact P.isoLeftDerivedObj F 1 ≪≫ (ShortComplex.homologyFunctor D).mapIso e ≪≫
    (Q.asIsoHomologyπ h21).symm ≪≫ Q.cyclesIsoKernel ≪≫ kernelIsoOfEq h10

end TwoTerm

private noncomputable def integerMulKernelIso (F : ModuleCat ℤ ⥤ ModuleCat ℤ) [F.Additive]
    (M : ModuleCat ℤ) (e : F.obj (ModuleCat.of ℤ ℤ) ≅ M) (m : ℕ) :
    kernel (F.map (integerMul m)) ≅ kernel ((m : ℤ) • 𝟙 M) := by
  apply kernel.mapIso (F.map (integerMul m)) ((m : ℤ) • 𝟙 M) e e
  change F.map ((m : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ)) ≫ e.hom = _
  rw [F.map_zsmul, F.map_id, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
    Category.comp_id]

/-- Resolving the second cyclic module identifies Tor in degree one with the
kernel of multiplication by the modulus on the first factor. -/
noncomputable def tor_one_zmod_iso_kernel (M : ModuleCat ℤ) {m : ℕ} (hm : m ≠ 0) :
    (((Tor (ModuleCat ℤ) 1).obj M).obj (ModuleCat.of ℤ (ZMod m))) ≅
      kernel ((m : ℤ) • 𝟙 M) := by
  let S := cyclicIntegerSequence m
  letI : Projective S.X₁ := by change Projective (ModuleCat.of ℤ ℤ); infer_instance
  letI : Projective S.X₂ := by change Projective (ModuleCat.of ℤ ℤ); infer_instance
  exact leftDerived_one_of_twoTerm (tensorLeft M) S (cyclicIntegerSequence_shortExact hm) ≪≫
    integerMulKernelIso (tensorLeft M) M (ρ_ M) m

/-- Resolving the first cyclic module gives the analogous kernel for the
first-variable derived tensor. -/
noncomputable def tor'_one_zmod_iso_kernel (M : ModuleCat ℤ) {m : ℕ} (hm : m ≠ 0) :
    (((Tor' (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ZMod m))).obj M) ≅
      kernel ((m : ℤ) • 𝟙 M) := by
  let S := cyclicIntegerSequence m
  letI : Projective S.X₁ := by change Projective (ModuleCat.of ℤ ℤ); infer_instance
  letI : Projective S.X₂ := by change Projective (ModuleCat.of ℤ ℤ); infer_instance
  exact leftDerived_one_of_twoTerm (tensorRight M) S (cyclicIntegerSequence_shortExact hm) ≪≫
    integerMulKernelIso (tensorRight M) M (λ_ M) m

/-- For an integral torsion-free module, the cyclic resolution has no
nonzero first cycles after tensoring. -/
theorem isZero_tor_one_zmod_of_torsionFree (M : ModuleCat ℤ) [Module.IsTorsionFree ℤ M]
    {m : ℕ} (hm : m ≠ 0) :
    IsZero (((Tor (ModuleCat ℤ) 1).obj M).obj (ModuleCat.of ℤ (ZMod m))) := by
  refine IsZero.of_iso ?_ (tor_one_zmod_iso_kernel M hm)
  letI : Mono ((m : ℤ) • 𝟙 M) := (ModuleCat.mono_iff_injective _).2 (by
    change Function.Injective (fun x : M => (m : ℤ) • x)
    intro x y hxy
    apply (smul_right_injective M (r := (m : ℤ)) (by exact_mod_cast hm))
    change (inferInstance : Module ℤ M).smul (m : ℤ) x =
      (inferInstance : Module ℤ M).smul (m : ℤ) y
    simpa only [int_smul_eq_zsmul] using hxy)
  exact isZero_kernel_of_mono _

/-- In the cyclic self-tensor the differential is zero, so the first Tor is
isomorphic to the whole cyclic module. -/
noncomputable def tor_one_zmod_self {m : ℕ} (hm : m ≠ 0) :
    (((Tor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ZMod m))).obj (ModuleCat.of ℤ (ZMod m))) ≅
      ModuleCat.of ℤ (ZMod m) := by
  let A := ModuleCat.of ℤ (ZMod m)
  have hz : (m : ℤ) • 𝟙 A = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    change ∀ x : ZMod m, (m : ℤ) • x = 0
    intro x
    rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  exact tor_one_zmod_iso_kernel A hm ≪≫ kernelIsoOfEq hz ≪≫ kernelZeroIsoSource

private noncomputable def twoElementAddEquiv {G : Type*} [AddCommGroup G]
    (g : G) (hg : g ≠ 0) (hgg : g + g = 0) (hevery : ∀ x : G, x = 0 ∨ x = g) :
    ZMod 2 ≃+ G := by
  classical
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact
    { toFun := fun x => if x = 0 then 0 else g
      invFun := fun x => if x = 0 then 0 else 1
      left_inv := fun x => by rcases h01 x with rfl | rfl <;> simp [h1, hg]
      right_inv := fun x => by rcases hevery x with rfl | rfl <;> simp [h1, hg]
      map_add' := fun x y => by
        rcases h01 x with rfl | rfl <;> rcases h01 y with rfl | rfl <;> simp [h1, h11, hgg] }

private noncomputable def twoElementKernelAddEquiv (n m : ℕ) (r : ZMod n)
    (hr : r ≠ 0) (hrr : r + r = 0)
    (hker : ∀ x : ZMod n, (m : ZMod n) * x = 0 ↔ x = 0 ∨ x = r) :
    (kernel ((m : ℤ) • 𝟙 (ModuleCat.of ℤ (ZMod n))) : ModuleCat ℤ) ≃+ ZMod 2 := by
  let A := ModuleCat.of ℤ (ZMod n)
  let f : A ⟶ A := (m : ℤ) • 𝟙 A
  let g : LinearMap.ker f.hom := ⟨r, by
    change (m : ℤ) • r = 0
    rw [zsmul_eq_mul, Int.cast_natCast]
    exact (hker r).2 (Or.inr rfl)⟩
  have hg : g ≠ 0 := fun h => hr (congrArg Subtype.val h)
  have hgg : g + g = 0 := Subtype.ext hrr
  have hevery (x : LinearMap.ker f.hom) : x = 0 ∨ x = g := by
    have hx := x.property
    change (m : ℤ) • (x : ZMod n) = 0 at hx
    rw [zsmul_eq_mul, Int.cast_natCast] at hx
    rcases (hker x).1 hx with hx | hx
    · exact Or.inl (Subtype.ext hx)
    · exact Or.inr (Subtype.ext hx)
  exact (ModuleCat.kernelIsoKer f).toLinearEquiv.toAddEquiv.trans
    (twoElementAddEquiv g hg hgg hevery).symm

/-- Resolving the second factor in the integral `(6,4)` example gives Z/2. -/
noncomputable def tor_one_zmod_six_four :
    (((Tor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ZMod 6))).obj (ModuleCat.of ℤ (ZMod 4)))
      ≃+ ZMod 2 :=
  (tor_one_zmod_iso_kernel (ModuleCat.of ℤ (ZMod 6)) (m := 4) (by decide)).toLinearEquiv.toAddEquiv.trans
    (twoElementKernelAddEquiv 6 4 3 (by decide) (by decide) zmod_six_four_cycle_kernels.1)

/-- Resolving the first factor in the integral `(6,4)` example also gives Z/2. -/
noncomputable def tor'_one_zmod_six_four :
    (((Tor' (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ZMod 6))).obj (ModuleCat.of ℤ (ZMod 4)))
      ≃+ ZMod 2 :=
  (tor'_one_zmod_iso_kernel (ModuleCat.of ℤ (ZMod 4)) (m := 6) (by decide)).toLinearEquiv.toAddEquiv.trans
    (twoElementKernelAddEquiv 4 6 2 (by decide) (by decide) zmod_six_four_cycle_kernels.2)

/-- The cyclic self-Tor obstruction rules out flatness of every nontrivial
finite cyclic integer module. -/
theorem not_flat_zmod {m : ℕ} (hm : 2 ≤ m) : ¬ Module.Flat ℤ (ZMod m) := by
  intro h
  let A := ModuleCat.of ℤ (ZMod m)
  letI : Module.Flat ℤ A := h
  letI : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  have hTor := isZero_tor_succ_of_flat_left A A 0
  have hA : IsZero A := IsZero.of_iso hTor (tor_one_zmod_self (m := m) (by omega)).symm
  have h1 := congrArg (fun f : A ⟶ A => f.hom (1 : ZMod m)) (hA.eq_of_src (𝟙 A) 0)
  change (1 : ZMod m) = 0 at h1
  exact one_ne_zero h1

end MathLibrary.HomologicalAlgebra
