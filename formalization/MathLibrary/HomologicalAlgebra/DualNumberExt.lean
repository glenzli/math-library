import MathLibrary.HomologicalAlgebra.IntegerResolutions
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.RingTheory.DualNumber

set_option autoImplicit false

open CategoryTheory
open scoped DualNumber

namespace MathLibrary.HomologicalAlgebra

universe u

variable (k : Type u) [CommRing k]

/-- The residue coefficient module, with dual numbers acting through the
constant coefficient. -/
def dualNumberResidueModule : ModuleCat (DualNumber k) :=
  letI : Module (DualNumber k) k :=
    Module.compHom k (TrivSqZeroExt.fstHom k k k).toRingHom
  ModuleCat.of (DualNumber k) k

/-- Multiplication by the square-zero generator on the regular module. -/
def dualNumberEpsilonMul :
    ModuleCat.of (DualNumber k) (DualNumber k) ⟶ ModuleCat.of (DualNumber k) (DualNumber k) :=
  ModuleCat.ofHom (LinearMap.mulLeft (DualNumber k) (ε : DualNumber k))

private theorem dualNumber_epsilon_mul (x : DualNumber k) :
    (ε : DualNumber k) * x = TrivSqZeroExt.inr x.fst := by
  apply TrivSqZeroExt.ext <;> simp

private theorem dualNumber_epsilon_mul_eq_zero (x : DualNumber k) :
    (ε : DualNumber k) * x = 0 ↔ x.fst = 0 := by
  rw [dualNumber_epsilon_mul]
  constructor
  · intro h
    simpa using congrArg TrivSqZeroExt.snd h
  · intro h
    rw [h, TrivSqZeroExt.inr_zero]

/-- The cycles and the image of multiplication by epsilon coincide. -/
theorem dualNumber_epsilon_kernel_eq_image (x : DualNumber k) :
    (ε : DualNumber k) * x = 0 ↔ ∃ y, (ε : DualNumber k) * y = x := by
  rw [dualNumber_epsilon_mul_eq_zero, DualNumber.fst_eq_zero_iff_eps_dvd]
  exact exists_congr (fun _ => eq_comm)

private def dualNumberResidueReduction :
    ModuleCat.of (DualNumber k) (DualNumber k) ⟶ dualNumberResidueModule k := by
  letI : Module (DualNumber k) (DualNumber k) := Semiring.toModule
  letI : Module (DualNumber k) k := (dualNumberResidueModule k).isModule
  exact ModuleCat.ofHom
    { toFun := TrivSqZeroExt.fst
      map_add' := TrivSqZeroExt.fst_add
      map_smul' _ _ := rfl }

private theorem dualNumber_augmentation_zero :
    dualNumberEpsilonMul k ≫ dualNumberResidueReduction k = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((ε : DualNumber k) * x).fst = 0
  simp

private noncomputable def dualNumberPeriodicComplex : ChainComplex (ModuleCat (DualNumber k)) ℕ :=
  ChainComplex.of (fun _ => ModuleCat.of (DualNumber k) (DualNumber k)) (fun _ => dualNumberEpsilonMul k)
    (by
      intro i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (ε : DualNumber k) * (ε * x) = 0
      rw [← mul_assoc, DualNumber.eps_mul_eps, zero_mul])

private theorem dualNumber_periodicComplex_d (i : ℕ) :
    (dualNumberPeriodicComplex k).d (i + 1) i = dualNumberEpsilonMul k :=
  ChainComplex.of_d _ _ _ i

/-- The actual projective resolution of the residue module has one free
regular module in every degree, with every differential multiplication by
epsilon and augmentation the constant coefficient. -/
noncomputable def dualNumberPeriodicResolution : ProjectiveResolution (dualNumberResidueModule k) := by
  let K := dualNumberPeriodicComplex k
  let f := dualNumberEpsilonMul k
  let g := dualNumberResidueReduction k
  let S := ShortComplex.mk f g (dualNumber_augmentation_zero k)
  have hex : S.Exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change ∀ x : DualNumber k, x.fst = 0 ↔ ∃ y, (ε : DualNumber k) * y = x
    intro x
    exact (dualNumber_epsilon_mul_eq_zero k x).symm.trans (dualNumber_epsilon_kernel_eq_image k x)
  have hep : Epi g := by
    rw [ModuleCat.epi_iff_surjective]
    change Function.Surjective (TrivSqZeroExt.fst : DualNumber k → k)
    intro x
    exact ⟨TrivSqZeroExt.inl x, rfl⟩
  have hw : K.d 1 0 ≫ g = 0 := by
    rw [dualNumber_periodicComplex_d]
    exact dualNumber_augmentation_zero k
  let π := (ChainComplex.toSingle₀Equiv K (dualNumberResidueModule k)).symm ⟨g, hw⟩
  have hπ : π.f 0 = g := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  refine { complex := K, projective := fun _ => ?_, π := π, quasiIso := ⟨?_⟩ }
  · change Projective (ModuleCat.of (DualNumber k) (DualNumber k))
    infer_instance
  · intro i
    cases i with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨hex, hep⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by
            change (𝟙 S.X₁) ≫ S.f = K.d 1 0 ≫ (𝟙 S.X₂)
            rw [dualNumber_periodicComplex_d, Category.id_comp]
            exact (Category.comp_id f).symm)
          (by
            change (𝟙 S.X₂) ≫ S.g = π.f 0 ≫ (𝟙 S.X₃)
            rw [hπ, Category.id_comp]
            exact (Category.comp_id g).symm)
      all_goals rfl
    | succ i =>
      refine (quasiIsoAt_iff_exactAt' π (i + 1) (ChainComplex.exactAt_succ_single_obj _ i)).2 ?_
      rw [HomologicalComplex.exactAt_iff' K (i + 2) (i + 1) i (by simp) (by simp),
        ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
      let T := K.sc' (i + 2) (i + 1) i
      have hTf : T.f = f := dualNumber_periodicComplex_d k (i + 1)
      have hTg : T.g = f := dualNumber_periodicComplex_d k i
      change Function.Exact (ConcreteCategory.hom T.f) (ConcreteCategory.hom T.g)
      rw [hTf, hTg]
      exact dualNumber_epsilon_kernel_eq_image k

/-- The differential in any degree of the chosen resolution is multiplication
by the square-zero generator. -/
theorem dualNumber_periodic_d (i : ℕ) :
    (dualNumberPeriodicResolution k).complex.d (i + 1) i = dualNumberEpsilonMul k :=
  dualNumber_periodicComplex_d k i

/-- The positive Ext groups into the regular module vanish because every
epsilon-annihilated value at 1 is an epsilon-multiple. -/
theorem dualNumber_ext_residue_regular_succ (i : ℕ) :
    Subsingleton (Abelian.Ext (dualNumberResidueModule k)
      (ModuleCat.of (DualNumber k) (DualNumber k)) (i + 1)) := by
  let P := dualNumberPeriodicResolution k
  refine subsingleton_of_forall_eq 0 ?_
  intro α
  obtain ⟨f, hf, rfl⟩ := P.extMk_surjective α (i + 2) rfl
  let F : ModuleCat.of (DualNumber k) (DualNumber k) ⟶ ModuleCat.of (DualNumber k) (DualNumber k) := f
  have hf' : dualNumberEpsilonMul k ≫ F = 0 := by
    change P.complex.d (i + 2) (i + 1) ≫ f = 0 at hf
    rw [dualNumber_periodic_d] at hf
    exact hf
  have hval := congrArg (fun p : ModuleCat.of (DualNumber k) (DualNumber k) ⟶
    ModuleCat.of (DualNumber k) (DualNumber k) => p.hom (1 : DualNumber k)) hf'
  change F.hom ((ε : DualNumber k) * 1) = 0 at hval
  have hz : (ε : DualNumber k) * F.hom 1 = 0 := by
    calc
      (ε : DualNumber k) * F.hom 1 = F.hom ((ε : DualNumber k) * 1) :=
        (F.hom.map_smul (ε : DualNumber k) 1).symm
      _ = 0 := hval
  obtain ⟨b, hb⟩ := (dualNumber_epsilon_kernel_eq_image k (F.hom 1)).1 hz
  refine (P.extMk_eq_zero_iff f (i + 2) rfl hf i rfl).2
    ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton (DualNumber k) (DualNumber k) b), ?_⟩
  rw [dualNumber_periodic_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change ((ε : DualNumber k) * 1) * b = F.hom 1
  rwa [mul_one]

private theorem dualNumber_hom_fst_zero
    (f : dualNumberResidueModule k ⟶ ModuleCat.of (DualNumber k) (DualNumber k)) :
    (f.hom (1 : k)).fst = 0 := by
  let one : dualNumberResidueModule k := (1 : k)
  apply (dualNumber_epsilon_mul_eq_zero k _).1
  calc
    (ε : DualNumber k) * f.hom one = f.hom ((ε : DualNumber k) • one) :=
      (f.hom.map_smul (ε : DualNumber k) one).symm
    _ = 0 := by
      have hz : (ε : DualNumber k) • one = 0 := by
        change (ε : DualNumber k).fst * (1 : k) = 0
        simp
      rw [hz, map_zero]

open scoped ModuleCat.Algebra

/-- Evaluation on the residue of 1 followed by the epsilon coordinate is a
k-linear equivalence from Hom of the residue into the regular module to k. -/
def dualNumber_hom_residue_regular :
    (dualNumberResidueModule k ⟶ ModuleCat.of (DualNumber k) (DualNumber k)) ≃ₗ[k] k where
  toFun f := (f.hom (1 : k)).snd
  invFun b := by
    letI : Module (DualNumber k) (DualNumber k) := Semiring.toModule
    letI : Module (DualNumber k) k := (dualNumberResidueModule k).isModule
    exact ModuleCat.ofHom
      { toFun := fun a => TrivSqZeroExt.inr ((a : k) * b)
        map_add' := by
          intro x y
          apply TrivSqZeroExt.ext <;> simp [add_mul]
        map_smul' := by
          intro r x
          change TrivSqZeroExt.inr ((r.fst * (x : k)) * b) =
            r * (TrivSqZeroExt.inr ((x : k) * b) : DualNumber k)
          apply TrivSqZeroExt.ext
          · simp
          · simp only [TrivSqZeroExt.snd_inr, DualNumber.snd_mul,
              TrivSqZeroExt.fst_inr, mul_zero, add_zero]
            ac_rfl }
  left_inv f := by
    letI : Module (DualNumber k) (DualNumber k) := Semiring.toModule
    letI : Module (DualNumber k) k := (dualNumberResidueModule k).isModule
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    let a' : k := a
    let one : dualNumberResidueModule k := (1 : k)
    have ha : (TrivSqZeroExt.inl a' : DualNumber k) • one = a := by
      change a' * 1 = a'
      rw [mul_one]
    have hf : f.hom (1 : k) = TrivSqZeroExt.inr (f.hom (1 : k)).snd := by
      exact TrivSqZeroExt.ext (dualNumber_hom_fst_zero k f) rfl
    change TrivSqZeroExt.inr (a' * (f.hom (1 : k)).snd) = f.hom a
    calc
      _ = (TrivSqZeroExt.inl a' : DualNumber k) * f.hom (1 : k) := by
        rw [hf]
        apply TrivSqZeroExt.ext <;> simp [mul_comm]
      _ = f.hom a :=
        (f.hom.map_smul (TrivSqZeroExt.inl a' : DualNumber k) one).symm.trans (congrArg f.hom ha)
  right_inv b := by
    change (1 : k) * b = b
    exact one_mul b
  map_add' _ _ := rfl
  map_smul' c f := by
    simp only [ModuleCat.hom_smul, LinearMap.smul_apply, RingHom.id_apply]
    exact TrivSqZeroExt.snd_smul c (f.hom (1 : k))

/-- Under this coordinate, the value on 1 is exactly the corresponding
epsilon-multiple. -/
theorem dualNumber_hom_residue_evaluation
    (f : dualNumberResidueModule k ⟶ ModuleCat.of (DualNumber k) (DualNumber k)) :
    f.hom (1 : k) = TrivSqZeroExt.inr (dualNumber_hom_residue_regular k f) :=
  TrivSqZeroExt.ext (dualNumber_hom_fst_zero k f) rfl

end MathLibrary.HomologicalAlgebra
