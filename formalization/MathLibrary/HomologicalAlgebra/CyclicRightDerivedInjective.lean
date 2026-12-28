import MathLibrary.HomologicalAlgebra.CyclicInjectiveResolution
import MathLibrary.HomologicalAlgebra.CyclicModules
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.CategoryTheory.Linear.Yoneda

set_option autoImplicit false
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex Opposite ZeroObject

namespace MathLibrary.HomologicalAlgebra.CyclicRightDerivedInjective

abbrev C := ModuleCat.{0} ℤ
abbrev A (m : ℕ) := ModuleCat.of ℤ (ZMod m)
abbrev D := AddCircle (1 : ℚ)
abbrev Dmod := ModuleCat.of ℤ D

abbrev torsion (m : ℕ) := ((m : ℤ) • AddMonoidHom.id D).ker

/-- The actual cyclic inclusion sends integer representatives to classes of a/n. -/
theorem inclusion_apply (n : ℕ) (hn : n ≠ 0) (a : ℤ) :
    (rationalCyclicInclusion n hn).hom (a : ZMod n) = (((a : ℚ)/(n : ℚ) : ℚ) : D) :=
  rationalCyclicInclusion_intCast n hn a

theorem torsion_sequence_exact (n : ℕ) (hn : n ≠ 0) :
    (rationalCyclicInjectiveSequence n hn).ShortExact :=
  rationalCyclicInjectiveSequence_shortExact n hn

/-- The integer cyclic module is identified with the actual m-torsion subgroup
of Q/Z by the actual inclusion. -/
noncomputable def cyclicTorsion (m : ℕ) (hm : m ≠ 0) : ZMod m ≃+ torsion m := by
  let S := rationalCyclicInjectiveSequence m hm
  let h := torsion_sequence_exact m hm
  have hker : ∀ x : D, (m : ℤ) • x = 0 ↔ ∃ a : ZMod m, (rationalCyclicInclusion m hm).hom a = x := by
    have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp h.exact
    exact he
  let k : ZMod m →+ torsion m :=
    { toFun := fun a => ⟨(rationalCyclicInclusion m hm).hom a, (hker _).2 ⟨a,rfl⟩⟩
      map_zero' := by apply Subtype.ext; exact map_zero (rationalCyclicInclusion m hm).hom
      map_add' := by intro u v; apply Subtype.ext; exact map_add (rationalCyclicInclusion m hm).hom _ _ }
  have hinj : Function.Injective k := by
    intro x y hxy
    apply (ModuleCat.mono_iff_injective S.f).1 h.mono_f
    exact congrArg Subtype.val hxy
  have hsurj : Function.Surjective k := by
    intro x
    obtain ⟨a,ha⟩ := (hker x.val).1 x.property
    exact ⟨a, Subtype.ext ha⟩
  exact AddEquiv.ofBijective k ⟨hinj,hsurj⟩

theorem cyclicTorsion_apply (m : ℕ) (hm : m ≠ 0) (a : ℤ) :
    (cyclicTorsion m hm (a : ZMod m)).val = (((a : ℚ)/(m : ℚ) : ℚ) : D) :=
  inclusion_apply m hm a

/-- The actual additive Hom functor on integer modules. -/
noncomputable def F (m : ℕ) : C ⥤ C := (linearCoyoneda ℤ C).obj (op (A m))

instance F_additive (m : ℕ) : (F m).Additive := by unfold F; infer_instance

/-- Reuse the actual injective resolution, not the source-variable projective one. -/
noncomputable def I (n : ℕ) (hn : n ≠ 0) : InjectiveResolution (A n) :=
  rationalCyclicInjectiveResolution n hn

theorem I_d (n : ℕ) (hn : n ≠ 0) :
    (I n hn).cocomplex.d 0 1 = ModuleCat.ofHom ((n : ℤ) • (LinearMap.id : D →ₗ[ℤ] D)) := rfl

theorem I_inc (n : ℕ) (hn : n ≠ 0) :
    (I n hn).ι.f 0 = rationalCyclicInclusion n hn := by
  simp [I,rationalCyclicInjectiveResolution]
  rfl

theorem I_outside (n : ℕ) (hn : n ≠ 0) (i : ℕ) :
    IsZero ((I n hn).cocomplex.X (i+2)) :=
  rationalCyclicInjectiveResolution_isZero _ _ _

noncomputable def HomComplex (m n : ℕ) (hn : n ≠ 0) : CochainComplex C ℕ :=
  ((F m).mapHomologicalComplex (ComplexShape.up ℕ)).obj (I n hn).cocomplex

/-- Both degree-zero and degree-one Hom terms are the literal torsion subgroup. -/
noncomputable def eval (m : ℕ) : (F m).obj Dmod ≅ ModuleCat.of ℤ (torsion m) :=
  (zmod_hom_torsion Dmod m).toIntLinearEquiv.toModuleIso

theorem eval_apply (m : ℕ) (u : A m ⟶ Dmod) : ((eval m).hom u).val = u 1 := rfl

noncomputable def coord (m : ℕ) (hm : m ≠ 0) : (F m).obj Dmod ≅ A m :=
  eval m ≪≫ (cyclicTorsion m hm).symm.toIntLinearEquiv.toModuleIso

noncomputable def coord₀ (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    (HomComplex m n hn).X 0 ≅ A m := coord m hm

noncomputable def coord₁ (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    (HomComplex m n hn).X 1 ≅ A m := coord m hm

theorem homD_apply (m n : ℕ) (hn : n ≠ 0) (u : A m ⟶ Dmod) :
    (HomComplex m n hn).d 0 1 u = (n : ℤ) • u := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The true induced differential is multiplication by n in the actual
Z/m coordinates on the two terms. -/
theorem homD_coord (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    (HomComplex m n hn).d 0 1 ≫ (coord₁ m n hm hn).hom =
      (coord₀ m n hm hn).hom ≫ ModuleCat.ofHom ((n : ℤ) • (LinearMap.id : ZMod m →ₗ[ℤ] ZMod m)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (coord m hm).hom ((HomComplex m n hn).d 0 1 x) =
    (n : ℤ) • ((coord m hm).hom x)
  rw [homD_apply]
  exact map_smul (coord m hm).hom.hom _ _

theorem homOutside (m n : ℕ) (hn : n ≠ 0) (i : ℕ) :
    IsZero ((HomComplex m n hn).X (i+2)) :=
  (F m).map_isZero (I_outside n hn i)

/-- Identify the cokernel of the actual differential via the genuine
degree-one opcycles. -/
noncomputable def homH1Cokernel (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    (HomComplex m n hn).homology 1 ≅
      cokernel (ModuleCat.ofHom ((n : ℤ) • (LinearMap.id : ZMod m →ₗ[ℤ] ZMod m))) := by
  let K := HomComplex m n hn
  have hz : K.d 1 2 = 0 := (homOutside m n hn 0).eq_of_tgt _ _
  exact K.isoHomologyι 1 2 (by simp) hz ≪≫
    (K.opcyclesIsCokernel 0 1 (by simp)).coconePointUniqueUpToIso (cokernelIsCokernel _) ≪≫
    cokernel.mapIso _ _ (coord₀ m n hm hn) (coord₁ m n hm hn) (homD_coord m n hm hn)

noncomputable def homH1Gcd (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    (HomComplex m n hn).homology 1 ≅ A (m.gcd n) :=
  by
    let e₁ : ModuleCat.of ℤ (ZMod m ⧸ ((n : ℤ) • AddMonoidHom.id (ZMod m)).range) ≅
        A (n.gcd m) := (zmod_multiplication_cokernel_gcd n m).toIntLinearEquiv.toModuleIso
    let e₂ : A (n.gcd m) ≅ A (m.gcd n) :=
      (ZMod.ringEquivCongr (Nat.gcd_comm n m)).toAddEquiv.toIntLinearEquiv.toModuleIso
    exact homH1Cokernel m n hm hn ≪≫ ModuleCat.cokernelIsoRangeQuotient _ ≪≫ e₁ ≪≫ e₂

/-- The actual R^1 Hom on Z/n, computed by the actual injective resolution
as in the textbook, is the cyclic module of gcd order. -/
noncomputable def rightDerivedOneGcd (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    ((F m).rightDerived 1).obj (A n) ≅ A (m.gcd n) :=
  (I n hn).isoRightDerivedObj (F m) 1 ≪≫ homH1Gcd m n hm hn

end MathLibrary.HomologicalAlgebra.CyclicRightDerivedInjective
