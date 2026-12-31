import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.LocallyConstant.Algebra

/-! # Failure of the projection comparison for an infinite free coefficient module -/

namespace MathLibrary.SheafTheory

open scoped DirectSum TensorProduct

noncomputable section

/-- The free integer coefficient module with basis indexed by the natural numbers.

Math Workspace anchor: h-b6f9308d2c2d0df5 -/
abbrev infiniteRankProjectionCoefficients := ℕ →₀ ℤ

/-- The finitely supported scalar model is the direct sum of the integer basis lines.

Math Workspace anchor: h-b6f9308d2c2d0df5 -/
def infiniteRankProjectionCoefficientsIso :
    infiniteRankProjectionCoefficients ≃ₗ[ℤ] (⨁ _ : ℕ, ℤ) :=
  finsuppLEquivDirectSum ℤ ℤ ℕ

private def evaluateColumns : (ℕ →₀ (ℕ → ℤ)) →ₗ[ℤ] ℕ → infiniteRankProjectionCoefficients :=
  LinearMap.pi fun n : ℕ =>
    Finsupp.mapRange.linearMap (LinearMap.proj n : (ℕ → ℤ) →ₗ[ℤ] ℤ)

/-- The zero-degree projection comparison in integer sequence coordinates.

Math Workspace anchor: h-b6f9308d2c2d0df5 -/
def infiniteRankProjectionComparison :
    ((ℕ → ℤ) ⊗[ℤ] infiniteRankProjectionCoefficients) →ₗ[ℤ] ℕ → infiniteRankProjectionCoefficients :=
  evaluateColumns.comp (TensorProduct.finsuppScalarRight ℤ ℤ (ℕ → ℤ) ℕ).toLinearMap

/-- On a pure tensor the comparison evaluates the integer sequence and scales the coefficient.

Math Workspace anchor: h-b6f9308d2c2d0df5 -/
theorem infiniteRankProjectionComparison_tmul (a : ℕ → ℤ)
    (b : infiniteRankProjectionCoefficients) (n : ℕ) :
    infiniteRankProjectionComparison (a ⊗ₜ[ℤ] b) n = a n • b := by
  ext j
  change TensorProduct.finsuppScalarRight ℤ ℤ (ℕ → ℤ) ℕ (a ⊗ₜ[ℤ] b) j n = _
  rw [TensorProduct.finsuppScalarRight_apply_tmul_apply]
  change b j * a n = a n * b j
  exact mul_comm _ _

/-- All rows of an image tensor have a common finite support in the coefficient basis.

Math Workspace anchor: h-b6f9308d2c2d0df5 -/
theorem infiniteRankProjectionComparison_uniformSupport
    (t : (ℕ → ℤ) ⊗[ℤ] infiniteRankProjectionCoefficients) :
    ∃ s : Finset ℕ, ∀ n : ℕ, (infiniteRankProjectionComparison t n).support ⊆ s := by
  refine ⟨(TensorProduct.finsuppScalarRight ℤ ℤ (ℕ → ℤ) ℕ t).support, fun n => ?_⟩
  exact Finsupp.support_mapRange (hf := (LinearMap.proj n : (ℕ → ℤ) →ₗ[ℤ] ℤ).map_zero)

/-- The section whose `n`-th value is the `n`-th basis vector misses the comparison image.

Math Workspace anchor: h-b6f9308d2c2d0df5 -/
theorem infiniteRankProjectionComparison_diagonal_not_mem_range :
    (fun n : ℕ => Finsupp.single n (1 : ℤ)) ∉ Set.range infiniteRankProjectionComparison := by
  rintro ⟨t, ht⟩
  obtain ⟨s, hs⟩ := infiniteRankProjectionComparison_uniformSupport t
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset s
  apply hj
  apply hs j
  rw [ht, Finsupp.mem_support_iff, Finsupp.single_eq_same]
  exact one_ne_zero

/-- The comparison of the product tensors is not surjective.

Math Workspace anchor: h-b6f9308d2c2d0df5 -/
theorem infiniteRankProjectionComparison_not_surjective :
    ¬ Function.Surjective infiniteRankProjectionComparison :=
  fun h => infiniteRankProjectionComparison_diagonal_not_mem_range (h _)

private def discreteSectionCoordinates (M : Type*) [AddCommGroup M] :
    LocallyConstant ℕ M ≃ₗ[ℤ] (ℕ → M) :=
  LinearEquiv.ofBijective (LocallyConstant.coeFnₗ ℤ)
    ⟨LocallyConstant.coe_injective, fun s => ⟨⟨s, IsLocallyConstant.of_discrete s⟩, rfl⟩⟩

/-- The same projection comparison on the actual locally constant sections of the discrete space.

Math Workspace anchor: h-b6f9308d2c2d0df5 -/
def infiniteRankDiscreteProjectionComparison :
    (LocallyConstant ℕ ℤ ⊗[ℤ] infiniteRankProjectionCoefficients) →ₗ[ℤ]
      LocallyConstant ℕ infiniteRankProjectionCoefficients :=
  (discreteSectionCoordinates infiniteRankProjectionCoefficients).symm.toLinearMap.comp
    (infiniteRankProjectionComparison.comp
      (TensorProduct.map (discreteSectionCoordinates ℤ).toLinearMap LinearMap.id))

/-- In locally constant section notation the comparison scales point by point.

Math Workspace anchor: h-b6f9308d2c2d0df5 -/
theorem infiniteRankDiscreteProjectionComparison_tmul (a : LocallyConstant ℕ ℤ)
    (b : infiniteRankProjectionCoefficients) (n : ℕ) :
    infiniteRankDiscreteProjectionComparison (a ⊗ₜ[ℤ] b) n = a n • b := by
  change (discreteSectionCoordinates infiniteRankProjectionCoefficients)
    ((discreteSectionCoordinates infiniteRankProjectionCoefficients).symm
      (infiniteRankProjectionComparison (TensorProduct.map (discreteSectionCoordinates ℤ).toLinearMap
        LinearMap.id (a ⊗ₜ[ℤ] b)))) n = _
  rw [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul]
  exact infiniteRankProjectionComparison_tmul _ _ _

/-- The projection comparison in degree zero fails to be onto for these constant sheaves.

Math Workspace anchor: h-b6f9308d2c2d0df5 -/
theorem infiniteRankDiscreteProjectionComparison_not_surjective :
    ¬ Function.Surjective infiniteRankDiscreteProjectionComparison := by
  intro h
  let e := discreteSectionCoordinates infiniteRankProjectionCoefficients
  obtain ⟨t, ht⟩ := h (e.symm (fun n => Finsupp.single n 1))
  have h' := congrArg e ht
  change e (e.symm (infiniteRankProjectionComparison
    (TensorProduct.map (discreteSectionCoordinates ℤ).toLinearMap LinearMap.id t))) =
      e (e.symm (fun n => Finsupp.single n 1)) at h'
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h'
  exact infiniteRankProjectionComparison_diagonal_not_mem_range ⟨_, h'⟩

end

end MathLibrary.SheafTheory
