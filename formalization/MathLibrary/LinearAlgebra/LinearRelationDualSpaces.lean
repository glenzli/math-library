import MathLibrary.LinearAlgebra.LinearRelations
import Mathlib.LinearAlgebra.Goursat

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra.LinearRelations

open Module

variable {K X Y : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- A compatible functional on the first target exists exactly when the second functional vanishes on the image of the first kernel. -/
private theorem exists_matching_functional_iff {V : Type*} [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] X) (g : V →ₗ[K] Y) (η : Dual K Y) :
    (∃ ξ : Dual K X, ∀ v : V, ξ (f v) = η (g v)) ↔
      η ∈ (f.ker.map g).dualAnnihilator := by
  calc
    (∃ ξ : Dual K X, ∀ v : V, ξ (f v) = η (g v)) ↔ η.comp g ∈ f.dualMap.range := by
      rw [LinearMap.mem_range]
      constructor
      · rintro ⟨ξ, hξ⟩
        exact ⟨ξ, LinearMap.ext hξ⟩
      · rintro ⟨ξ, hξ⟩
        exact ⟨ξ, fun v => DFunLike.congr_fun hξ v⟩
    _ ↔ η.comp g ∈ f.ker.dualAnnihilator := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    _ ↔ η ∈ (f.ker.map g).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator, Submodule.mem_dualAnnihilator]
      change (∀ v ∈ f.ker, η (g v) = 0) ↔ ∀ y ∈ g '' (f.ker : Set V), η y = 0
      rw [Set.forall_mem_image]
      constructor
      · intro h v hv
        exact h v hv
      · intro h v hv
        exact h hv

variable (R : Submodule K (X × Y))

/-- The domain of the algebraic dual relation is the annihilator of the original multivalued part.
Math Workspace anchor: h-c127515b94b5490b -/
theorem dual_map_fst :
    (dual R).map (LinearMap.fst K (Dual K Y) (Dual K X)) = R.goursatSnd.dualAnnihilator := by
  ext η
  change (∃ p ∈ dual R, p.1 = η) ↔ η ∈ R.goursatSnd.dualAnnihilator
  rw [Submodule.goursatSnd, ← exists_matching_functional_iff]
  constructor
  · rintro ⟨⟨η', ξ⟩, h, rfl⟩
    exact ⟨ξ, fun r => h r.val r.prop⟩
  · rintro ⟨ξ, hξ⟩
    exact ⟨(η, ξ), fun r hr => hξ ⟨r, hr⟩, rfl⟩

/-- The image of the algebraic dual relation is the annihilator of the original kernel.
Math Workspace anchor: h-c127515b94b5490b -/
theorem dual_map_snd :
    (dual R).map (LinearMap.snd K (Dual K Y) (Dual K X)) = R.goursatFst.dualAnnihilator := by
  ext ξ
  change (∃ p ∈ dual R, p.2 = ξ) ↔ ξ ∈ R.goursatFst.dualAnnihilator
  rw [Submodule.goursatFst, ← exists_matching_functional_iff]
  constructor
  · rintro ⟨⟨η, ξ'⟩, h, rfl⟩
    exact ⟨η, fun r => (h r.val r.prop).symm⟩
  · rintro ⟨η, hη⟩
    exact ⟨(η, ξ), fun r hr => (hη ⟨r, hr⟩).symm, rfl⟩

/-- The kernel of the algebraic dual relation is the annihilator of the original image.
Math Workspace anchor: h-c127515b94b5490b -/
theorem dual_goursatFst :
    (dual R).goursatFst = (R.map (LinearMap.snd K X Y)).dualAnnihilator := by
  ext η
  change η ∈ (dual R).goursatFst.toAddSubgroup ↔ _
  rw [Submodule.goursatFst_toAddSubgroup, AddSubgroup.mem_goursatFst, Submodule.mem_dualAnnihilator]
  change (∀ p ∈ R, (0 : Dual K X) p.1 = η p.2) ↔
    ∀ y ∈ (LinearMap.snd K X Y) '' (R : Set (X × Y)), η y = 0
  simp only [LinearMap.zero_apply, Set.forall_mem_image, LinearMap.snd_apply, eq_comm]
  constructor
  · intro h p hp
    exact h p hp
  · intro h p hp
    exact h hp

/-- The multivalued part of the algebraic dual relation is the annihilator of the original domain.
Math Workspace anchor: h-c127515b94b5490b -/
theorem dual_goursatSnd :
    (dual R).goursatSnd = (R.map (LinearMap.fst K X Y)).dualAnnihilator := by
  ext ξ
  change ξ ∈ (dual R).goursatSnd.toAddSubgroup ↔ _
  rw [Submodule.goursatSnd_toAddSubgroup, AddSubgroup.mem_goursatSnd, Submodule.mem_dualAnnihilator]
  change (∀ p ∈ R, ξ p.1 = (0 : Dual K Y) p.2) ↔
    ∀ x ∈ (LinearMap.fst K X Y) '' (R : Set (X × Y)), ξ x = 0
  simp only [LinearMap.zero_apply, Set.forall_mem_image, LinearMap.fst_apply]
  constructor
  · intro h p hp
    exact h p hp
  · intro h p hp
    exact h hp

end MathLibrary.LinearAlgebra.LinearRelations
