import MathLibrary.LinearAlgebra.CompleteFlagPosition
import MathLibrary.LinearAlgebra.CoordinateFlags
import Mathlib.LinearAlgebra.Matrix.Permutation

namespace MathLibrary.LinearAlgebra

open Module

/-- Math Workspace anchor: h-922d50b28397c6c4
The column permutation sends the column label to its row label. The intersection of
coordinate flag layers therefore has the prefix count of the inverse permutation. -/
theorem finrank_coordinate_prefix_inter_permMatrix {K : Type*} [Field K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (i j : Fin (n + 1)) :
    finrank K ↥(coordinate_prefix K i ⊓
      (coordinate_prefix K j).map (Equiv.Perm.permMatrix K σ.symm).mulVecLin) =
      Bifiltration.permutation_prefix_card σ.symm i j := by
  let P := (Equiv.Perm.permMatrix K σ.symm).mulVecLin
  let rectangle : Set (Fin n) := {a | a.val < i.val ∧ (σ.symm a).val < j.val}
  have image_mem (x : Fin n → K) :
      x ∈ (coordinate_prefix K j).map P ↔
        ∀ a : Fin n, j.val ≤ (σ.symm a).val → x a = 0 := by
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩ a ha
      change ((Equiv.Perm.permMatrix K σ.symm).mulVecLin v) a = 0
      rw [Matrix.mulVecLin_apply, Matrix.permMatrix_mulVec]
      exact (mem_coordinate_prefix_iff j v).mp hv (σ.symm a) ha
    · intro h
      refine ⟨x ∘ σ, (mem_coordinate_prefix_iff j _).mpr ?_, ?_⟩
      · intro b hb
        exact h (σ b) (by simpa only [Equiv.symm_apply_apply] using hb)
      · change (Equiv.Perm.permMatrix K σ.symm).mulVecLin (x ∘ σ) = x
        rw [Matrix.mulVecLin_apply, Matrix.permMatrix_mulVec]
        funext a
        exact congrArg x (σ.apply_symm_apply a)
  have intersection_support : coordinate_prefix K i ⊓ (coordinate_prefix K j).map P =
      Pi.spanSubset K rectangle := by
    ext x
    rw [Submodule.mem_inf, mem_coordinate_prefix_iff, image_mem, Pi.mem_spanSubset_iff]
    constructor
    · rintro ⟨hi, hj⟩ a ha
      change ¬ (a.val < i.val ∧ (σ.symm a).val < j.val) at ha
      by_cases h : a.val < i.val
      · exact hj a (Nat.le_of_not_gt fun ht => ha ⟨h, ht⟩)
      · exact hi a (Nat.le_of_not_gt h)
    · intro h
      exact ⟨fun a ha => h a (fun hrect => Nat.not_lt_of_ge ha hrect.1),
        fun a ha => h a (fun hrect => Nat.not_lt_of_ge ha hrect.2)⟩
  change finrank K ↥(coordinate_prefix K i ⊓ (coordinate_prefix K j).map P) = _
  rw [intersection_support, Pi.dim_spanSubset]
  unfold Bifiltration.permutation_prefix_card
  rw [Set.ncard_eq_toFinset_card' rectangle]
  simp [rectangle, Set.toFinset_setOf]


end MathLibrary.LinearAlgebra
