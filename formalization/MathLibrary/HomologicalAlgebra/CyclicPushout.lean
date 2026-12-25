import MathLibrary.HomologicalAlgebra.CyclicModules
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathLibrary.HomologicalAlgebra

private theorem cyclicPushoutInclusion_rel (m n : ℕ) :
    zmultiplesHom (ZMod (m * n)) m n = 0 := by
  change (n : ℤ) • (m : ZMod (m * n)) = 0
  rw [zsmul_eq_mul, Int.cast_natCast, mul_comm, ← Nat.cast_mul, ZMod.natCast_self]

/-- The inclusion sending the residue of 1 modulo n to the residue of m modulo m*n. -/
def cyclicPushoutInclusion (m n : ℕ) :
    ModuleCat.of ℤ (ZMod n) ⟶ ModuleCat.of ℤ (ZMod (m * n)) :=
  ModuleCat.ofHom (ZMod.lift n
    ⟨zmultiplesHom (ZMod (m * n)) m, cyclicPushoutInclusion_rel m n⟩).toIntLinearMap

/-- The inclusion acts on integer representatives by multiplication by m. -/
theorem cyclicPushoutInclusion_intCast (m n : ℕ) (a : ℤ) :
    (cyclicPushoutInclusion m n).hom (a : ZMod n) = (((m : ℤ) * a : ℤ) : ZMod (m * n)) := by
  unfold cyclicPushoutInclusion
  change ZMod.lift n ⟨zmultiplesHom (ZMod (m * n)) m, cyclicPushoutInclusion_rel m n⟩
    (a : ZMod n) = _
  rw [ZMod.lift_coe]
  change a • (m : ZMod (m * n)) = _
  rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  exact mul_comm _ _

/-- The two chosen generators satisfy the relation m*p = e in the pushout. -/
theorem cyclicPushout_relation (m n : ℕ) :
    (m : ℤ) • (1 : ZMod (m * n)) =
      (cyclicPushoutInclusion m n).hom (1 : ZMod n) := by
  have h := cyclicPushoutInclusion_intCast m n (1 : ℤ)
  rw [Int.cast_one, mul_one] at h
  rw [zsmul_eq_mul, mul_one, h]

/-- The included coefficient generator is annihilated by its original modulus. -/
theorem cyclicPushout_relation_annihilated (m n : ℕ) :
    (n : ℤ) • (cyclicPushoutInclusion m n).hom (1 : ZMod n) = 0 := by
  calc
    (n : ℤ) • (cyclicPushoutInclusion m n).hom (1 : ZMod n) =
        (cyclicPushoutInclusion m n).hom ((n : ℤ) • (1 : ZMod n)) :=
      (map_zsmul (cyclicPushoutInclusion m n).hom.toAddMonoidHom (n : ℤ) 1).symm
    _ = 0 := by rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_self, map_zero]

private def cyclicPushoutProjection (m n : ℕ) :
    ModuleCat.of ℤ (ZMod (m * n)) ⟶ ModuleCat.of ℤ (ZMod m) :=
  ModuleCat.ofHom (ZMod.castHom (dvd_mul_right m n) (ZMod m)).toAddMonoidHom.toIntLinearMap

/-- The extension presented by the relation m*p = e for generators p and e,
where e also satisfies n*e = 0. -/
def cyclicPushoutSequence (m n : ℕ) : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk (cyclicPushoutInclusion m n) (cyclicPushoutProjection m n) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    change (ZMod.castHom (dvd_mul_right m n) (ZMod m)) ((cyclicPushoutInclusion m n).hom (a : ZMod n)) = 0
    rw [cyclicPushoutInclusion_intCast, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_mul_right _ _)

private theorem cyclicPushout_comm (m n : ℕ) :
    (cyclicIntegerSequence m).f ≫ (cyclicIntegerSequence (m * n)).g =
      (cyclicIntegerSequence n).g ≫ cyclicPushoutInclusion m n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  change ∀ a : ℤ, (((m : ℤ) * a : ℤ) : ZMod (m * n)) =
    (cyclicPushoutInclusion m n).hom (a : ZMod n)
  intro a
  exact (cyclicPushoutInclusion_intCast m n a).symm

private theorem zmod_hom_ext_one {B : ModuleCat ℤ} {k : ℕ}
    {f g : ModuleCat.of ℤ (ZMod k) ⟶ B} (h : f.hom 1 = g.hom 1) : f = g :=
  (zmod_hom_torsion B k).injective (Subtype.ext h)

/-- Pushing multiplication by m along reduction to ZMod n gives ZMod (m*n).
The universal factor descends from the image of 1 in the free module. -/
theorem cyclicPushout_isPushout (m n : ℕ) :
    IsPushout (cyclicIntegerSequence m).f (cyclicIntegerSequence n).g
      (cyclicIntegerSequence (m * n)).g (cyclicPushoutInclusion m n) := by
  let F : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := (cyclicIntegerSequence m).f
  let G : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (ZMod n) := (cyclicIntegerSequence n).g
  have eval (s : PushoutCocone F G) :
      (m : ℤ) • s.inl.hom 1 = s.inr.hom 1 := by
    have h := congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ s.pt => f.hom (1 : ℤ)) s.condition
    change s.inl.hom ((m : ℤ) • (1 : ℤ)) = s.inr.hom (((1 : ℤ) : ZMod n)) at h
    rw [Int.cast_one] at h
    calc
      (m : ℤ) • s.inl.hom 1 = s.inl.hom ((m : ℤ) • (1 : ℤ)) :=
        (map_zsmul s.inl.hom.toAddMonoidHom (m : ℤ) 1).symm
      _ = s.inr.hom 1 := h
  have kill (s : PushoutCocone F G) :
      ((m * n : ℕ) : ℤ) • s.inl.hom 1 = 0 := by
    rw [Nat.cast_mul, mul_comm, mul_smul, eval]
    calc
      (n : ℤ) • s.inr.hom 1 = s.inr.hom ((n : ℤ) • (1 : ZMod n)) :=
        (map_zsmul s.inr.hom.toAddMonoidHom (n : ℤ) 1).symm
      _ = 0 := by rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_self, map_zero]
  let desc (s : PushoutCocone F G) : ModuleCat.of ℤ (ZMod (m * n)) ⟶ s.pt :=
    (zmod_hom_torsion s.pt (m * n)).symm ⟨s.inl.hom 1, kill s⟩
  have desc_one (s : PushoutCocone F G) : (desc s).hom 1 = s.inl.hom 1 :=
    congrArg Subtype.val ((zmod_hom_torsion s.pt (m * n)).apply_symm_apply ⟨s.inl.hom 1, kill s⟩)
  refine { w := cyclicPushout_comm m n, isColimit' := ⟨?_⟩ }
  refine PushoutCocone.IsColimit.mk (f := F) (g := G) (cyclicPushout_comm m n) desc ?_ ?_ ?_
  · intro s
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (desc s).hom (((1 : ℤ) : ZMod (m * n))) = s.inl.hom 1
    rw [Int.cast_one]
    exact desc_one s
  · intro s
    apply zmod_hom_ext_one
    change (desc s).hom ((cyclicPushoutInclusion m n).hom (1 : ZMod n)) = s.inr.hom 1
    rw [← cyclicPushout_relation]
    calc
      (desc s).hom ((m : ℤ) • (1 : ZMod (m * n))) = (m : ℤ) • (desc s).hom 1 :=
        map_zsmul (desc s).hom.toAddMonoidHom (m : ℤ) 1
      _ = s.inr.hom 1 := by rw [desc_one, eval]
  · intro s f h _
    apply zmod_hom_ext_one
    have he := congrArg (fun p : ModuleCat.of ℤ ℤ ⟶ s.pt => p.hom 1) h
    change f.hom (((1 : ℤ) : ZMod (m * n))) = s.inl.hom 1 at he
    rw [Int.cast_one] at he
    exact he.trans (desc_one s).symm

private theorem cyclicPushout_mono (m n : ℕ) (hm : m ≠ 0) :
    Mono (cyclicPushoutInclusion m n) := by
  rw [ModuleCat.mono_iff_injective]
  intro x y h
  apply sub_eq_zero.mp
  have hz : (cyclicPushoutInclusion m n).hom (x - y) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (x - y)
  rw [← ha, cyclicPushoutInclusion_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  rw [← ha, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [Nat.cast_mul] at hz
  exact (mul_dvd_mul_iff_left (by exact_mod_cast hm)).1 hz

/-- The pushout realizes a short exact sequence with kernel ZMod n and quotient ZMod m. -/
theorem cyclicPushoutSequence_shortExact {m : ℕ} (n : ℕ) (hm : m ≠ 0) :
    (cyclicPushoutSequence m n).ShortExact := by
  refine { exact := ?_, mono_f := cyclicPushout_mono m n hm, epi_g := ?_ }
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change ∀ x : ZMod (m * n), (ZMod.castHom (dvd_mul_right m n) (ZMod m)) x = 0 ↔
      ∃ y : ZMod n, (cyclicPushoutInclusion m n).hom y = x
    intro x
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨(b : ZMod n), cyclicPushoutInclusion_intCast m n b⟩
    · rintro ⟨b, hb⟩
      have h := congrArg (ZMod.castHom (dvd_mul_right m n) (ZMod m)) hb
      rw [map_intCast] at h
      have hzero := congrArg (fun f : ModuleCat.of ℤ (ZMod n) ⟶ ModuleCat.of ℤ (ZMod m) => f.hom b)
        (cyclicPushoutSequence m n).zero
      change (ZMod.castHom (dvd_mul_right m n) (ZMod m)) ((cyclicPushoutInclusion m n).hom b) = 0 at hzero
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (h.symm.trans hzero)
  · rw [ModuleCat.epi_iff_surjective]
    exact ZMod.castHom_surjective (dvd_mul_right m n)

private def cyclicPushoutComparison (m n : ℕ) :
    cyclicIntegerSequence m ⟶ cyclicPushoutSequence m n where
  τ₁ := (cyclicIntegerSequence n).g
  τ₂ := (cyclicIntegerSequence (m * n)).g
  τ₃ := 𝟙 _
  comm₁₂ := (cyclicPushout_comm m n).symm
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    change ∀ a : ℤ, (ZMod.castHom (dvd_mul_right m n) (ZMod m)) (a : ZMod (m * n)) =
      (a : ZMod m)
    intro a
    exact map_intCast _ _

/-- In the extension coordinate, the coefficient map represents zero
precisely when its value on 1 is a multiple of the modulus. -/
theorem cyclicExtClass_coefficient_eq_zero_iff (B : ModuleCat ℤ) {m : ℕ} (hm : m ≠ 0)
    (f : ModuleCat.of ℤ ℤ ⟶ B) :
    (cyclicIntegerSequence_shortExact hm).extClass.comp (Abelian.Ext.mk₀ f) (add_zero 1) = 0
      ↔ ∃ b : B, (m : ℤ) • b = f.hom 1 := by
  let S := cyclicIntegerSequence m
  let hS := cyclicIntegerSequence_shortExact hm
  let ev : (ModuleCat.of ℤ ℤ ⟶ B) ≃+ B :=
    ModuleCat.homAddEquiv.trans (LinearMap.ringLmapEquivSelf ℤ ℕ B).toAddEquiv
  constructor
  · intro h
    obtain ⟨u, hu⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS B (Abelian.Ext.mk₀ f) (add_zero 1) h
    rw [← Abelian.Ext.mk₀_homEquiv₀_apply u, Abelian.Ext.mk₀_comp_mk₀] at hu
    let g : ModuleCat.of ℤ ℤ ⟶ B := Abelian.Ext.homEquiv₀ u
    have hfg : S.f ≫ g = f := (Abelian.Ext.mk₀_bijective _ _).injective hu
    have h1 := congrArg (fun r : ModuleCat.of ℤ ℤ ⟶ B => r.hom 1) hfg
    change g.hom ((m : ℤ) • (1 : ℤ)) = f.hom 1 at h1
    exact ⟨g.hom 1, (map_zsmul g.hom.toAddMonoidHom (m : ℤ) 1).symm.trans h1⟩
  · rintro ⟨b, hb⟩
    let g := ev.symm b
    have hg : g.hom 1 = b := ev.apply_symm_apply b
    have hfg : S.f ≫ g = f := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      change g.hom ((m : ℤ) • (1 : ℤ)) = f.hom 1
      exact (map_zsmul g.hom.toAddMonoidHom (m : ℤ) 1).trans
        ((congrArg (fun b : B => (m : ℤ) • b) hg).trans hb)
    rw [← hfg, ← Abelian.Ext.mk₀_comp_mk₀, hS.extClass_comp_assoc]

/-- The Ext class of the pushout is obtained by postcomposing the integral
cyclic extension class with coefficient reduction. In the presentation,
that coefficient map takes the generator of the relation module to 1. -/
theorem cyclicPushout_extClass {m : ℕ} (n : ℕ) (hm : m ≠ 0) :
    (cyclicPushoutSequence_shortExact n hm).extClass =
      (cyclicIntegerSequence_shortExact hm).extClass.comp
        (Abelian.Ext.mk₀ (cyclicIntegerSequence n).g) (add_zero 1) := by
  have h := ShortComplex.ShortExact.extClass_naturality
    (cyclicIntegerSequence_shortExact hm) (cyclicPushoutSequence_shortExact n hm) (cyclicPushoutComparison m n)
  change _ = (Abelian.Ext.mk₀ (𝟙 (ModuleCat.of ℤ (ZMod m)))).comp
    (cyclicPushoutSequence_shortExact n hm).extClass (zero_add 1) at h
  rw [Abelian.Ext.mk₀_id_comp] at h
  exact h.symm

/-- The exercise's explicit modulo 54 extension represents a nonzero class. -/
theorem cyclicPushout_six_nine_extClass_ne_zero :
    (cyclicPushoutSequence_shortExact 9 (m := 6) (by decide)).extClass ≠ 0 := by
  rw [cyclicPushout_extClass (m := 6) 9 (by decide)]
  intro h
  obtain ⟨b, hb⟩ :=
    (cyclicExtClass_coefficient_eq_zero_iff (ModuleCat.of ℤ (ZMod 9)) (m := 6) (by decide)
      (cyclicIntegerSequence 9).g).1 h
  have hcast : ((cyclicIntegerSequence 9).g).hom (1 : ℤ) = (1 : ZMod 9) := by
    change ((1 : ℤ) : ZMod 9) = _
    exact Int.cast_one
  have hb' : (6 : ℤ) • (b : ZMod 9) = 1 := hb.trans hcast
  rw [zsmul_eq_mul] at hb'
  exact (show ∀ y : ZMod 9, 6 * y ≠ 1 by decide) b hb'

end MathLibrary.HomologicalAlgebra
