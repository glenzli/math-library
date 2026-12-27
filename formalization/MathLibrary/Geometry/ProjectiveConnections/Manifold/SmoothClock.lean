import MathLibrary.Geometry.ProjectiveConnections.Manifold.LocalGeodesicExistence
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Recovering a smooth parameter between regular smooth arcs

A linear functional in the actual manifold chart detects a nonzero component of the
velocity. Its real-valued coordinate along the arc has a smooth local inverse.
-/

open Bundle FiberBundle Filter NormedSpace
open scoped ContDiff Manifold Topology

namespace MathLibrary.Geometry.ProjectiveConnections.Manifold.SmoothClock

open MathLibrary.Geometry.ProjectiveConnections.Manifold.CurveDerivative
open MathLibrary.Geometry.ProjectiveConnections.Manifold.LocalGeodesicExistence

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/--
Math Workspace anchor: #h-787510f4a4b9db28

A continuous parameter taking one smooth arc to another is smooth at every point
where the original arc has nonzero velocity.
-/
theorem contDiffAt_parameter_of_smooth_arcs {γ : ℝ → M} {τ : ℝ → ℝ} {s : ℝ}
    (hτ : ContinuousAt τ s) (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ (τ s))
    (hcomposite : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (γ ∘ τ) s)
    (hregular : curveVelocity (I := I) γ (τ s) ≠ 0) :
    ContDiffAt ℝ ∞ τ s := by
  let p := γ (τ s)
  let e := trivializationAt E (TangentSpace I : M → Type _) p
  let g : ℝ → E := extChartAt I p ∘ γ
  have hp : p ∈ (extChartAt I p).source := mem_extChartAt_source p
  have he : p ∈ e.baseSet := mem_baseSet_trivializationAt' p
  have e_velocity : fiberCoordinates e p (curveVelocity γ (τ s)) = deriv g (τ s) :=
    fiberCoordinates_curveVelocity p γ (τ s) hp (hγ.mdifferentiableAt (by simp))
  have hg_nonzero : deriv g (τ s) ≠ 0 := by
    intro hz
    apply hregular
    apply (e.continuousLinearEquivAt ℝ p he).injective
    rw [map_zero]
    have hcoords := congrFun (e.coe_continuousLinearEquivAt_eq (R := ℝ) he)
      (curveVelocity γ (τ s))
    have hlinear : fiberCoordinates e p (curveVelocity γ (τ s)) =
        e.continuousLinearMapAt ℝ p (curveVelocity γ (τ s)) := by
      rw [fiberCoordinates, Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply]
      simp [he]
    exact hcoords.trans (hlinear.symm.trans (e_velocity.trans hz))
  obtain ⟨ℓ, _, hℓ⟩ := exists_dual_vector ℝ (deriv g (τ s)) (norm_ne_zero_iff.mpr hg_nonzero)
  let f : ℝ → ℝ := ℓ ∘ g
  have chart_smooth : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I p) p := contMDiffAt_extChartAt
  have hg : ContDiffAt ℝ ∞ g (τ s) := (chart_smooth.comp (τ s) hγ).contDiffAt
  have hf : ContDiffAt ℝ ∞ f (τ s) := ℓ.contDiff.contDiffAt.comp (τ s) hg
  have hfg : ContDiffAt ℝ ∞ (f ∘ τ) s :=
    ℓ.contDiff.contDiffAt.comp s (chart_smooth.comp s hcomposite).contDiffAt
  have hfderiv : HasDerivAt f (ℓ (deriv g (τ s))) (τ s) :=
    ℓ.hasFDerivAt.comp_hasDerivAt (τ s) (hg.differentiableAt (by simp)).hasDerivAt
  have scalar_ne_zero : ℓ (deriv g (τ s)) ≠ 0 := hℓ.trans_ne (norm_ne_zero_iff.mpr hg_nonzero)
  let A := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ scalar_ne_zero)
  have hA : HasFDerivAt f (A : ℝ →L[ℝ] ℝ) (τ s) := by
    exact hfderiv.hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hInv := hf.to_localInverse hA hn
  have hleft : ∀ᶠ u in 𝓝 (τ s), hf.localInverse hA hn (f u) = u :=
    (hf.hasStrictFDerivAt' hA hn).eventually_left_inverse
  apply (hInv.comp s hfg).congr_of_eventuallyEq
  filter_upwards [hτ.tendsto.eventually hleft] with t ht
  exact ht.symm

end MathLibrary.Geometry.ProjectiveConnections.Manifold.SmoothClock
