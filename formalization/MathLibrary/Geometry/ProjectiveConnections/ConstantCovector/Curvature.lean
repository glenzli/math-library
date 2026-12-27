import MathLibrary.Geometry.ProjectiveConnections.SymmetricDifference
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Module

/-!
# Curvature of a constant projective covector

For constant vector fields in a real affine space, the flat derivative and Lie bracket vanish.
The covector is constant, so the added derivative of a constant field is again constant.
The curvature convention therefore evaluates to the indicated commutator of endomorphisms.
-/

namespace MathLibrary.Geometry.ProjectiveConnections.ConstantCovector

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Curvature on constant fields, with convention `R(X,Y) = D̂_X D̂_Y - D̂_Y D̂_X - D̂_[X,Y]`. -/
def curvature (α : V →ₗ[ℝ] ℝ) (X Y : V) : V →ₗ[ℝ] V :=
  (projectiveForm α X).comp (projectiveForm α Y) -
    (projectiveForm α Y).comp (projectiveForm α X)

/-- Math Workspace anchor: #h-b4c7414d76d18f57 The constant-field commutator gives the curvature
formula for the connection with constant projective covector. -/
theorem curvature_apply (α : V →ₗ[ℝ] ℝ) (X Y Z : V) :
    curvature α X Y Z = α Z • (α Y • X - α X • Y) := by
  simp only [curvature, LinearMap.sub_apply, LinearMap.comp_apply, projectiveForm_apply,
    map_add, map_smul]
  module

/-- Normalize a vector with nonzero covector evaluation and project a basis vector outside its
span into the kernel. With the third curvature argument equal to the first, the value is the
negative of that nonzero kernel vector. -/
theorem curvature_nonzero_witness [FiniteDimensional ℝ V] (α : V →ₗ[ℝ] ℝ)
    (hα : α ≠ 0) (hdim : 2 ≤ Module.finrank ℝ V) :
    ∃ X Y : V, α X = 1 ∧ α Y = 0 ∧ Y ≠ 0 ∧
      curvature α X Y X = -Y ∧ curvature α X Y X ≠ 0 := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hα
  have hv₀ : α v ≠ 0 := by simpa only [LinearMap.zero_apply] using hv
  let X : V := (α v)⁻¹ • v
  have hX : α X = 1 := by simp [X, hv₀]
  have hX₀ : X ≠ 0 := by
    intro hx
    rw [hx, map_zero] at hX
    exact zero_ne_one hX
  open Submodule in
  have hspan : (ℝ ∙ X : Submodule ℝ V) ≠ ⊤ := by
    intro htop
    have hrank := finrank_span_singleton (K := ℝ) hX₀
    rw [htop, finrank_top] at hrank
    omega
  let b := Module.finBasis ℝ V
  open Submodule in
  obtain ⟨i, hi⟩ : ∃ i, b i ∉ (ℝ ∙ X : Submodule ℝ V) := by
    by_contra! hall
    apply hspan
    apply top_unique
    rw [← b.span_eq]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hall)
  let Y : V := b i - α (b i) • X
  have hY : α Y = 0 := by simp [Y, hX]
  have hY₀ : Y ≠ 0 := by
    intro hy
    have hw : b i = α (b i) • X := sub_eq_zero.mp hy
    exact hi (Submodule.mem_span_singleton.mpr ⟨α (b i), hw.symm⟩)
  have hR : curvature α X Y X = -Y := by simp [curvature_apply, hX, hY]
  exact ⟨X, Y, hX, hY, hY₀, hR, by simpa only [hR, neg_ne_zero] using hY₀⟩

end MathLibrary.Geometry.ProjectiveConnections.ConstantCovector
