import MathLibrary.HomologicalAlgebra.RationalCircleFlatDimension
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Abelian.RightDerived

set_option autoImplicit false
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open HomologicalComplex Opposite ZeroObject

namespace MathLibrary.HomologicalAlgebra.IntegerRationalInjectiveResolution

abbrev C := ModuleCat.{0} ℤ
abbrev Z := ModuleCat.of ℤ ℤ
abbrev Q := ModuleCat.of ℤ ℚ
abbrev D := AddCircle (1 : ℚ)
abbrev Dmod := ModuleCat.of ℤ D
abbrev S := RationalCircleFlatDimension.resolution

/-- The exact augmented sequence is the literal integer inclusion and quotient. -/
theorem augmentationExact : S.ShortExact := RationalCircleFlatDimension.resolution_exact

theorem inclusion_apply (n : ℤ) : S.f n = (n : ℚ) := rfl

theorem quotient_apply (q : ℚ) : S.g q = (q : D) := rfl

/-- Both rational groups are injective by the standard divisibility criterion. -/
theorem rationalInjective : Injective Q :=
  (AddCommGrpCat.injective_as_module_iff ℚ).mpr inferInstance

theorem rationalCircleInjective : Injective Dmod := ratModInt_injective

private noncomputable def objects : ℕ → C
  | 0 => Q
  | 1 => Dmod
  | _+2 => 0

private noncomputable def differential : ∀ n, objects n ⟶ objects (n+1)
  | 0 => S.g
  | _+1 => 0

/-- The actual, two-term rational cochain complex. -/
noncomputable def K : CochainComplex C ℕ :=
  CochainComplex.of objects differential (by intro n; cases n <;> simp [differential])

theorem K_d : K.d 0 1 = S.g := rfl

theorem K_outside (n : ℕ) : IsZero (K.X (n+2)) := isZero_zero C

noncomputable def inc : (CochainComplex.single₀ C).obj Z ⟶ K :=
  (CochainComplex.fromSingle₀Equiv K Z).symm ⟨S.f, by rw [K_d]; exact S.zero⟩

theorem inc_zero : inc.f 0 = S.f := CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- The specified augmented sequence is a true injective resolution of Z. -/
noncomputable def injectiveResolution : InjectiveResolution Z := by
  refine { cocomplex := K, injective := ?_, ι := inc, quasiIso := ⟨?_⟩ }
  · intro n
    obtain (_ | _ | n) := n
    · exact rationalInjective
    · exact rationalCircleInjective
    · change Injective (0 : C)
      infer_instance
  · intro n
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · dsimp
        refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
          ⟨augmentationExact.exact,augmentationExact.mono_f⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by
            change (𝟙 Z) ≫ S.f = inc.f 0 ≫ (𝟙 Q)
            rw [inc_zero,Category.id_comp]
            exact (Category.comp_id S.f).symm)
          (by
            change (𝟙 Q) ≫ S.g = K.d 0 1 ≫ (𝟙 Dmod)
            rw [K_d,Category.id_comp]
            exact (Category.comp_id S.g).symm)
      all_goals rfl
    | succ n =>
      refine (quasiIsoAt_iff_exactAt inc (n+1) (CochainComplex.exactAt_succ_single_obj Z n)).2 ?_
      rw [HomologicalComplex.exactAt_iff' K n (n+1) (n+2) (by simp) (by simp)]
      cases n with
      | zero =>
        have hz : K.d 1 2 = 0 := rfl
        refine (ShortComplex.exact_iff_epi (S := K.sc' 0 1 2) hz).2 ?_
        change Epi (K.d 0 1)
        rw [K_d]
        exact augmentationExact.epi_g
      | succ n =>
        apply ShortComplex.exact_of_isZero_X₂
        change IsZero (0 : C)
        exact isZero_zero C

/-- Positive integral m; Hom(Z/m,-), with its standard actual linear functor. -/
abbrev A (m : ℕ) := ModuleCat.of ℤ (ZMod m)
noncomputable def F (m : ℕ) : C ⥤ C := (linearCoyoneda ℤ C).obj (op (A m))

instance F_additive (m : ℕ) : (F m).Additive := by
  unfold F
  infer_instance

/-- The actual result of applying Hom(Z/m,-) to the genuine injective resolution. -/
noncomputable def HomComplex (m : ℕ) : CochainComplex C ℕ :=
  ((F m).mapHomologicalComplex (ComplexShape.up ℕ)).obj injectiveResolution.cocomplex

theorem hom_d_apply (m : ℕ) (u : A m ⟶ Q) :
    (HomComplex m).d 0 1 u = u ≫ S.g := rfl

theorem rationalHom_zero (m : ℕ) (hm : m ≠ 0) (u : A m ⟶ Q) : u = 0 := by
  let e := zmod_hom_torsion Q m
  apply e.injective
  apply Subtype.ext
  have hu := (e u).property
  change (m : ℤ) • (e u).val = 0 at hu
  have hq : (e u).val = 0 := by
    change (m : ℚ) * (e u).val = 0 at hu
    exact (mul_eq_zero.mp hu).resolve_left (by exact_mod_cast hm)
  rw [hq,map_zero]
  rfl

/-- Degree zero of the actual Hom complex vanishes: Q has no nonzero m-torsion. -/
theorem homDegreeZero (m : ℕ) (hm : m ≠ 0) : IsZero ((HomComplex m).X 0) := by
  apply ModuleCat.isZero_iff_subsingleton.2
  change Subsingleton (A m ⟶ Q)
  exact ⟨fun u v => (rationalHom_zero m hm u).trans (rationalHom_zero m hm v).symm⟩

/-- The literal torsion subgroup D[m]. -/
abbrev torsion (m : ℕ) := ((m : ℤ) • AddMonoidHom.id D).ker

/-- Degree one of the actual Hom complex is exactly D[m], by evaluation at 1. -/
noncomputable def homDegreeOne (m : ℕ) :
    (HomComplex m).X 1 ≅ ModuleCat.of ℤ (torsion m) :=
  (zmod_hom_torsion Dmod m).toIntLinearEquiv.toModuleIso

theorem homDegreeOne_value (m : ℕ) (u : A m ⟶ Dmod) :
    ((homDegreeOne m).hom u).val = u 1 := rfl

theorem homDegreeOne_mem (m : ℕ) (u : A m ⟶ Dmod) :
    (m : ℤ) • ((homDegreeOne m).hom u).val = 0 :=
  ((homDegreeOne m).hom u).property

theorem homOutside (m n : ℕ) : IsZero ((HomComplex m).X (n+2)) :=
  (F m).map_isZero (K_outside n)

/-- Every differential of the actual Hom complex vanishes. -/
theorem homDifferentialZero (m : ℕ) (hm : m ≠ 0) (i j : ℕ) :
    (HomComplex m).d i j = 0 := by
  obtain (_ | _ | i) := i
  · exact (homDegreeZero m hm).eq_of_src _ _
  · obtain (_ | _ | j) := j
    · exact (homDegreeZero m hm).eq_of_tgt _ _
    · exact (HomComplex m).shape 1 1 (by decide)
    · exact (homOutside m j).eq_of_tgt _ _
  · exact (homOutside m i).eq_of_src _ _

/-- The actual Hom complex has vanishing cohomology at every degree other than one. -/
theorem homCohomologyOther (m : ℕ) (hm : m ≠ 0) (i : ℕ) (hi : i ≠ 1) :
    IsZero ((HomComplex m).homology i) := by
  apply ShortComplex.isZero_homology_of_isZero_X₂
  obtain (_ | _ | i) := i
  · exact homDegreeZero m hm
  · exact (hi rfl).elim
  · exact homOutside m i

noncomputable def homCohomologyOne (m : ℕ) (hm : m ≠ 0) :
    (HomComplex m).homology 1 ≅ ModuleCat.of ℤ (torsion m) :=
  (HomComplex m).isoHomologyι 1 2 (by simp) (homDifferentialZero m hm 1 2) ≪≫
    ((HomComplex m).pOpcyclesIso 0 1 (by simp) (homDifferentialZero m hm 0 1)).symm ≪≫
    homDegreeOne m

end MathLibrary.HomologicalAlgebra.IntegerRationalInjectiveResolution
