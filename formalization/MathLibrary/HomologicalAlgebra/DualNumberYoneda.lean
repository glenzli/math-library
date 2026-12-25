import MathLibrary.HomologicalAlgebra.DualNumberExt

set_option autoImplicit false

open CategoryTheory
open scoped DualNumber ModuleCat.Algebra

namespace MathLibrary.HomologicalAlgebra

universe u

variable (k : Type u) [CommRing k]

/-- The constant-coefficient map at the augmentation of the existing periodic
resolution. -/
noncomputable def dualNumberResidueAugmentation :
    ModuleCat.of (DualNumber k) (DualNumber k) ⟶ dualNumberResidueModule k :=
  (dualNumberPeriodicResolution k).π.f 0

theorem dualNumberResidueAugmentation_apply (x : DualNumber k) :
    (dualNumberResidueAugmentation k).hom x = x.fst := by
  unfold dualNumberResidueAugmentation dualNumberPeriodicResolution
  rw [ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
  rfl

/-- The residue module embeds into the regular module as the epsilon ideal.
This is the map with epsilon coefficient 1 in the Hom coordinate. -/
def dualNumberResidueInclusion :
    dualNumberResidueModule k ⟶ ModuleCat.of (DualNumber k) (DualNumber k) :=
  (dualNumber_hom_residue_regular k).symm 1

theorem dualNumberResidueInclusion_apply (a : k) :
    (dualNumberResidueInclusion k).hom a = TrivSqZeroExt.inr a := by
  change TrivSqZeroExt.inr (a * 1) = TrivSqZeroExt.inr a
  rw [mul_one]

/-- The basic self-extension of the residue module by the residue module. -/
noncomputable def dualNumberResidueExtension : ShortComplex (ModuleCat (DualNumber k)) :=
  ShortComplex.mk (dualNumberResidueInclusion k) (dualNumberResidueAugmentation k) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change (dualNumberResidueAugmentation k).hom ((dualNumberResidueInclusion k).hom a) = 0
    rw [dualNumberResidueAugmentation_apply, dualNumberResidueInclusion_apply]
    rfl)

theorem dualNumberResidueExtension_shortExact :
    (dualNumberResidueExtension k).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change ∀ x : DualNumber k, (dualNumberResidueAugmentation k).hom x = 0 ↔
      ∃ a : k, (dualNumberResidueInclusion k).hom a = x
    intro x
    rw [dualNumberResidueAugmentation_apply]
    constructor
    · intro hx
      refine ⟨x.snd, ?_⟩
      rw [dualNumberResidueInclusion_apply]
      exact TrivSqZeroExt.ext hx.symm rfl
    · rintro ⟨a, ha⟩
      rw [← ha, dualNumberResidueInclusion_apply]
      rfl
  · rw [ModuleCat.mono_iff_injective]
    intro a b h
    change (dualNumberResidueInclusion k).hom a = (dualNumberResidueInclusion k).hom b at h
    rw [dualNumberResidueInclusion_apply, dualNumberResidueInclusion_apply] at h
    exact congrArg TrivSqZeroExt.snd h
  · rw [ModuleCat.epi_iff_surjective]
    intro a
    refine ⟨TrivSqZeroExt.inl (a : k), ?_⟩
    change (dualNumberResidueAugmentation k).hom (TrivSqZeroExt.inl (a : k)) = (a : k)
    rw [dualNumberResidueAugmentation_apply]
    exact TrivSqZeroExt.fst_inl _ _

/-- At each splice the quotient and inclusion compose to the differential of
the existing periodic resolution. -/
theorem dualNumberResidueExtension_splice (i : ℕ) :
    (dualNumberResidueExtension k).g ≫ (dualNumberResidueExtension k).f =
      (dualNumberPeriodicResolution k).complex.d (i + 1) i := by
  rw [dualNumber_periodic_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  change ∀ x : DualNumber k,
    (dualNumberResidueInclusion k).hom ((dualNumberResidueAugmentation k).hom x) =
      (ε : DualNumber k) * x
  intro x
  rw [dualNumberResidueAugmentation_apply, dualNumberResidueInclusion_apply]
  apply TrivSqZeroExt.ext <;> simp

/-- In Hom into the residue module, precomposition by any periodic
differential vanishes since epsilon acts by zero. -/
theorem dualNumber_periodic_precomp_residue_zero (i : ℕ)
    (f : ModuleCat.of (DualNumber k) (DualNumber k) ⟶ dualNumberResidueModule k) :
    (dualNumberPeriodicResolution k).complex.d (i + 1) i ≫ f = 0 := by
  rw [dualNumber_periodic_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change f.hom ((ε : DualNumber k) • (1 : DualNumber k)) = 0
  rw [f.hom.map_smul]
  let a : k := f.hom (1 : DualNumber k)
  change (ε : DualNumber k).fst * a = 0
  simp

private theorem dualNumber_relation_fst_zero (x : LinearMap.ker (dualNumberEpsilonMul k).hom) :
    x.val.fst = 0 := by
  have h : (ε : DualNumber k) * x.val = 0 := x.property
  simpa using congrArg TrivSqZeroExt.snd h

/-- Taking the epsilon coefficient identifies the periodic relation module
with the residue module. -/
def dualNumberRelationCoordinate :
    LinearMap.ker (dualNumberEpsilonMul k).hom ≃ₗ[DualNumber k] dualNumberResidueModule k where
  toFun x := x.val.snd
  invFun a := ⟨TrivSqZeroExt.inr (a : k), by
    change (ε : DualNumber k) * TrivSqZeroExt.inr (a : k) = 0
    exact TrivSqZeroExt.inr_mul_inr _ _ _⟩
  left_inv x := by
    apply Subtype.ext
    exact TrivSqZeroExt.ext (dualNumber_relation_fst_zero k x).symm rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    change (r * x.val).snd = r.fst * x.val.snd
    rw [DualNumber.snd_mul, dualNumber_relation_fst_zero k x, mul_zero, add_zero]

/-- In the highest relation module in each periodic truncation, the
coordinate sends epsilon to 1. -/
theorem dualNumberRelationCoordinate_epsilon :
    dualNumberRelationCoordinate k ⟨ε, by
      change (ε : DualNumber k) * ε = 0
      exact DualNumber.eps_mul_eps⟩ = (1 : k) :=
  rfl

/-- The class of the basic actual short exact self-extension. -/
noncomputable def dualNumberFundamentalExt :
    Abelian.Ext (dualNumberResidueModule k) (dualNumberResidueModule k) 1 :=
  (dualNumberResidueExtension_shortExact k).extClass

/-- The fundamental self-extension class is nonzero, since a lift of the
identity through the regular module would have zero constant coefficient. -/
theorem dualNumberFundamentalExt_ne_zero [Nontrivial k] :
    dualNumberFundamentalExt k ≠ 0 := by
  let A := dualNumberResidueModule k
  let S := dualNumberResidueExtension k
  let hS := dualNumberResidueExtension_shortExact k
  intro h
  have hδ : (Abelian.Ext.mk₀ (𝟙 A)).comp hS.extClass (zero_add 1) = 0 := by
    rw [Abelian.Ext.mk₀_id_comp]
    exact h
  obtain ⟨u, hu⟩ := Abelian.Ext.covariant_sequence_exact₃ A hS
    (Abelian.Ext.mk₀ (𝟙 A)) (zero_add 1) hδ
  rw [← Abelian.Ext.mk₀_homEquiv₀_apply u, Abelian.Ext.mk₀_comp_mk₀] at hu
  let f : A ⟶ ModuleCat.of (DualNumber k) (DualNumber k) := Abelian.Ext.homEquiv₀ u
  have hfg : f ≫ S.g = 𝟙 A := (Abelian.Ext.mk₀_bijective _ _).injective hu
  have h1 := congrArg (fun p : A ⟶ A => p.hom (1 : k)) hfg
  change (dualNumberResidueAugmentation k).hom (f.hom (1 : k)) = (1 : k) at h1
  rw [dualNumberResidueAugmentation_apply, dualNumber_hom_residue_evaluation, TrivSqZeroExt.fst_inr] at h1
  exact zero_ne_one (show (0 : k) = 1 from h1)

/-- The nth Yoneda power in the actual graded Ext groups, obtained by
successive composition with the fundamental short exact sequence class. -/
noncomputable def dualNumberYonedaPower :
    (n : ℕ) → Abelian.Ext (dualNumberResidueModule k) (dualNumberResidueModule k) n
  | 0 => Abelian.Ext.mk₀ (𝟙 _)
  | n + 1 => (dualNumberYonedaPower n).comp (dualNumberFundamentalExt k) rfl

/-- Every positive power of the same fundamental extension is nonzero.
Exactness would lift a preceding nonzero power to a positive Ext group
into the regular module, which vanishes. -/
theorem dualNumberYonedaPower_ne_zero [Nontrivial k] (n : ℕ) :
    dualNumberYonedaPower k (n + 1) ≠ 0 := by
  induction n with
  | zero =>
    simpa only [dualNumberYonedaPower, Abelian.Ext.mk₀_id_comp] using dualNumberFundamentalExt_ne_zero k
  | succ n ih =>
    intro hz
    let A := dualNumberResidueModule k
    let hS := dualNumberResidueExtension_shortExact k
    have hδ : (dualNumberYonedaPower k (n + 1)).comp hS.extClass rfl = 0 := hz
    obtain ⟨u, hu⟩ := Abelian.Ext.covariant_sequence_exact₃ A hS
      (dualNumberYonedaPower k (n + 1)) rfl hδ
    have hz' : u = 0 := (dualNumber_ext_residue_regular_succ k n).elim u 0
    rw [hz', Abelian.Ext.zero_comp] at hu
    exact ih hu.symm

end MathLibrary.HomologicalAlgebra
