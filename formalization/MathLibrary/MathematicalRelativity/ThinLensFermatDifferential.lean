import MathLibrary.MathematicalRelativity.ThinLensFermatTravelTime
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel

/-! Differentiating the two-dimensional Fermat functional with the source held fixed. -/

open InnerProductSpace
open scoped Gradient Topology

namespace MathLibrary.MathematicalRelativity

/-- The normalized two-dimensional Fermat function with a fixed source and its projected
angular potential.
Math Workspace anchor: h-b85cefc3c2960e7e -/
noncomputable def thinLensAngularFermat (ψ : ThinLensScreen → ℝ)
    (β θ : ThinLensScreen) : ℝ :=
  ‖θ-β‖^2/2 - ψ θ

/-- The angular model applied to the actual projected potential from the static time functional.
Math Workspace anchor: h-b85cefc3c2960e7e -/
theorem thin_lens_angular_fermat_from_relative_potential (c Dd Ds : ℝ)
    (Φ : ThinLensScreen → ℝ → ℝ) (reference β : ThinLensScreen) :
    thinLensAngularFermat (fun θ =>
      2*(Ds-Dd)/(c^2*Dd*Ds)*thinLensRelativePotential Φ reference (Dd • θ)) β =
      fun θ => thinLensFermatPotential c Dd Ds Φ reference θ β := rfl

/-- The lens sends the observed angle to the source angle by subtracting the actual gradient.
Math Workspace anchor: h-b85cefc3c2960e7e -/
noncomputable def thinLensImageToSource (ψ : ThinLensScreen → ℝ)
    (θ : ThinLensScreen) : ThinLensScreen :=
  θ - ∇ ψ θ

private theorem angular_geometric_gradient (θ β : ThinLensScreen) :
    HasGradientAt (fun x : ThinLensScreen => ‖x-β‖^2/2) (θ-β) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasFDerivAt_sub_const (𝕜 := ℝ) (x := θ) β).norm_sq.const_mul (1/2)
  have hf : (fun x : ThinLensScreen => (1/2 : ℝ)*‖x-β‖^2) =
      fun x => ‖x-β‖^2/2 := by
    funext x
    ring
  rw [hf] at h
  convert h using 1
  ext v
  simp [toDual_apply_apply]

/-- The angular derivative of the actual Fermat functional for fixed source location.
Math Workspace anchor: h-b85cefc3c2960e7e -/
theorem thin_lens_angular_fermat_gradient {ψ : ThinLensScreen → ℝ} {θ : ThinLensScreen}
    (hψ : DifferentiableAt ℝ ψ θ) (β : ThinLensScreen) :
    HasGradientAt (thinLensAngularFermat ψ β) (θ - β - ∇ ψ θ) θ := by
  have hg := (angular_geometric_gradient θ β).hasFDerivAt
  have hp := hψ.hasGradientAt.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact hg.sub hp

/-- Stationarity of the fixed-source arrival-time functional is equivalent to the lens equation.
Math Workspace anchor: h-b85cefc3c2960e7e -/
theorem thin_lens_stationary_iff {ψ : ThinLensScreen → ℝ} {θ : ThinLensScreen}
    (hψ : DifferentiableAt ℝ ψ θ) (β : ThinLensScreen) :
    fderiv ℝ (thinLensAngularFermat ψ β) θ = 0 ↔ β = thinLensImageToSource ψ θ := by
  rw [(thin_lens_angular_fermat_gradient hψ β).hasFDerivAt.fderiv,
    (toDual ℝ ThinLensScreen).map_eq_zero_iff, sub_eq_zero]
  unfold thinLensImageToSource
  constructor
  · intro h
    calc
      β = θ - (θ - β) := by abel
      _ = θ - ∇ ψ θ := by rw [h]
  · intro h
    rw [h]
    abel

/-- Both the lens Jacobian and the fixed-source Fermat Hessian are the same linear map,
equal to the identity minus the derivative of the projected-potential gradient.
Math Workspace anchor: h-b85cefc3c2960e7e -/
theorem thin_lens_jacobian_fermat_hessian {ψ : ThinLensScreen → ℝ} {θ : ThinLensScreen}
    (hψ : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ ψ x)
    {H : ThinLensScreen →L[ℝ] ThinLensScreen} (hH : HasFDerivAt (∇ ψ) H θ)
    (β : ThinLensScreen) :
    fderiv ℝ (thinLensImageToSource ψ) θ = ContinuousLinearMap.id ℝ ThinLensScreen - H ∧
      fderiv ℝ (∇ (thinLensAngularFermat ψ β)) θ =
        ContinuousLinearMap.id ℝ ThinLensScreen - H := by
  have hmap : HasFDerivAt (thinLensImageToSource ψ)
      (ContinuousLinearMap.id ℝ ThinLensScreen - H) θ := (hasFDerivAt_id θ).sub hH
  have hF : HasFDerivAt (∇ (thinLensAngularFermat ψ β))
      (ContinuousLinearMap.id ℝ ThinLensScreen - H) θ := by
    apply ((hasFDerivAt_sub_const (𝕜 := ℝ) (x := θ) β).sub hH).congr_of_eventuallyEq
    filter_upwards [hψ] with x hx
    exact (thin_lens_angular_fermat_gradient hx β).gradient
  exact ⟨hmap.fderiv, hF.fderiv⟩

end MathLibrary.MathematicalRelativity
