import MathLibrary.Geometry.ProjectiveConnections.Manifold.Reparametrization
import MathLibrary.Geometry.GeodesicParameters.ScalarReparametrization
import Mathlib.Analysis.Convex.Topology

/-!
# Rigidity of the affine parameter of a regular geodesic

The intrinsic acceleration chain rule forces the second derivative of a change
between affine parameters to vanish. Its positive slope is its speed at any
marked time in the connected open parameter domain.
-/

open Set NormedSpace
open scoped ContDiff Manifold Topology

namespace MathLibrary.Geometry.ProjectiveConnections.Manifold.AffineParameterRigidity

open MathLibrary.Geometry.ProjectiveConnections.Manifold.CurveDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/--
Math Workspace anchor: #h-b18350c7858e107e

If a regular curve and its reparametrization both have zero intrinsic acceleration for the
same connection, then the second derivative of the parameter change vanishes.
-/
theorem deriv_deriv_eq_zero_of_affine_reparametrization
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (τ : ℝ → ℝ) {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hmaps : MapsTo τ U V)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ V) (hτ : ContDiffOn ℝ 2 τ U)
    (hregular : ∀ t ∈ V, curveVelocity (I := I) γ t ≠ 0)
    (haffine : ∀ t ∈ V, covariantAcceleration cov γ t = 0)
    (hcomposite : ∀ s ∈ U, covariantAcceleration cov (γ ∘ τ) s = 0) :
    EqOn (deriv (deriv τ)) (fun _ => 0) U := by
  intro s hs
  have h := Reparametrization.covariantAcceleration_comp cov γ τ hU hV hs hmaps hγ hτ
  rw [hcomposite s hs, haffine (τ s) (hmaps hs)] at h
  let v : E := curveVelocity (I := I) γ (τ s)
  change (0 : E) = (deriv τ s)^2 • (0 : E) + deriv (deriv τ) s • v at h
  have hv : v ≠ 0 := hregular (τ s) (hmaps hs)
  exact (smul_left_injective ℝ hv) (by simpa only [smul_zero, zero_add, zero_smul] using h.symm)

/--
Math Workspace anchor: #h-b18350c7858e107e

On a connected open parameter interval, a change between affine parameters of the same
regular geodesic is affine. Its slope is the positive speed at the chosen base time.
-/
theorem positive_affine_relation_of_affine_reparametrization
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (τ : ℝ → ℝ) {U V : Set ℝ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hV : IsOpen V) (hmaps : MapsTo τ U V)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ V) (hτ : ContDiffOn ℝ 2 τ U)
    (hregular : ∀ t ∈ V, curveVelocity (I := I) γ t ≠ 0)
    (haffine : ∀ t ∈ V, covariantAcceleration cov γ t = 0)
    (hcomposite : ∀ s ∈ U, covariantAcceleration cov (γ ∘ τ) s = 0)
    {s₀ : ℝ} (hs₀ : s₀ ∈ U) (hpos : 0 < deriv τ s₀) :
    0 < deriv τ s₀ ∧ EqOn τ (fun s => τ s₀ + deriv τ s₀ * (s - s₀)) U := by
  have hzero := deriv_deriv_eq_zero_of_affine_reparametrization cov γ τ hU hV hmaps
    hγ hτ hregular haffine hcomposite
  have hspeed : ContDiffOn ℝ 1 (deriv τ) U := hτ.deriv_of_isOpen hU (by norm_num)
  have hτderiv (s : ℝ) (hs : s ∈ U) : HasDerivAt τ (deriv τ s) s :=
    (((hτ s hs).contDiffAt (hU.mem_nhds hs)).differentiableAt two_ne_zero).hasDerivAt
  have hspeed_deriv (s : ℝ) (hs : s ∈ U) : HasDerivAt (deriv τ) (0 * deriv τ s) s := by
    have h := (((hspeed s hs).contDiffAt (hU.mem_nhds hs)).differentiableAt one_ne_zero).hasDerivAt
    simpa only [hzero hs, zero_mul] using h
  have hcoeff : ContinuousOn (fun _ : ℝ => (0 : ℝ)) U := continuousOn_const
  have h := MathLibrary.Geometry.GeodesicParameters.positive_affine_relation hU hconn.convex hcoeff hs₀
    (s₁ := id) (s₂ := τ) (r₁ := fun _ => 1) (r₂ := deriv τ)
    (fun s _ => hasDerivAt_id s) hτderiv
    (fun s _ => by simpa only [zero_mul] using hasDerivAt_const s (1 : ℝ))
    hspeed_deriv zero_lt_one hpos
  simpa only [div_one, id_eq] using h

end MathLibrary.Geometry.ProjectiveConnections.Manifold.AffineParameterRigidity
