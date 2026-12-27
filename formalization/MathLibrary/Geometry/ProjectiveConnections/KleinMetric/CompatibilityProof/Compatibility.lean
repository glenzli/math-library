import MathLibrary.Geometry.ProjectiveConnections.KleinMetric.PullbackGeometry.Pullback
import MathLibrary.Geometry.ProjectiveConnections.SymmetricDifference
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel

/-!
# Compatibility of the Klein coordinate formulas

This is a calculation inside the real inner product space where the coordinates live.
The metric and the connection correction are given by their coordinate formulas.
-/

namespace MathLibrary.Geometry.ProjectiveConnections.KleinMetric.Compatibility

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V]

/-- The denominator in the Klein coordinate formulas. -/
noncomputable def rho (x : V) : ℝ := 1 - ‖x‖ ^ 2

/-- The natural open domain of the Klein coordinate formulas. -/
def coordinateBall : Set V := {x | 0 < rho x}

theorem isOpen_coordinateBall : IsOpen (coordinateBall (V := V)) := by
  have hc : Continuous (rho : V → ℝ) := by
    unfold rho
    fun_prop
  exact isOpen_lt continuous_const hc

variable [InnerProductSpace ℝ V]

/-- The Klein metric in affine coordinates. -/
noncomputable def metric (x v w : V) : ℝ :=
  ⟪v, w⟫ / rho x + ⟪x, v⟫ * ⟪x, w⟫ / rho x ^ 2

/-- The projective covector in affine coordinates. -/
noncomputable def beta (x : V) : V →ₗ[ℝ] ℝ :=
  (rho x)⁻¹ • (innerSL ℝ x).toLinearMap

theorem beta_apply (x v : V) : beta x v = ⟪x, v⟫ / rho x := by
  change (rho x)⁻¹ * ⟪x, v⟫ = _
  rw [div_eq_inv_mul]

/-- The bilinear correction to the flat connection in the Klein coordinates. -/
noncomputable def christoffel (x : V) : V →ₗ[ℝ] V →ₗ[ℝ] V :=
  ProjectiveConnections.projectiveForm (beta x)

theorem christoffel_apply (x u v : V) :
    christoffel x u v = (⟪x, u⟫ / rho x) • v + (⟪x, v⟫ / rho x) • u := by
  rw [christoffel, ProjectiveConnections.projectiveForm_apply, beta_apply, beta_apply]

theorem christoffel_symmetric (x u v : V) : christoffel x u v = christoffel x v u := by
  rw [christoffel_apply, christoffel_apply, add_comm]

private theorem hasDerivAt_affine_line (x u : V) :
    HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x

theorem hasDerivAt_rho_along_line (x u : V) :
    HasDerivAt (fun t : ℝ => rho (x + t • u)) (-(2 * ⟪x, u⟫)) 0 := by
  have hline := hasDerivAt_affine_line x u
  have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (HasDerivAt.inner ℝ hline hline)
  unfold rho
  simpa only [← real_inner_self_eq_norm_sq, zero_smul, add_zero, zero_sub,
    real_inner_comm x u, two_mul] using h

/-- The directional derivative obtained by the product and quotient rules. -/
theorem hasDerivAt_metric_explicit {x : V} (hx : 0 < rho x) (u v w : V) :
    HasDerivAt (fun t : ℝ => metric (x + t • u) v w)
      ((2 * ⟪x, u⟫ * ⟪v, w⟫ + ⟪u, v⟫ * ⟪x, w⟫ + ⟪x, v⟫ * ⟪u, w⟫) / rho x ^ 2 +
        4 * ⟪x, u⟫ * ⟪x, v⟫ * ⟪x, w⟫ / rho x ^ 3) 0 := by
  have hline := hasDerivAt_affine_line x u
  have hv : HasDerivAt (fun t : ℝ => ⟪x + t • u, v⟫) ⟪u, v⟫ 0 := by
    simpa using HasDerivAt.inner ℝ hline (hasDerivAt_const (0 : ℝ) v)
  have hw : HasDerivAt (fun t : ℝ => ⟪x + t • u, w⟫) ⟪u, w⟫ 0 := by
    simpa using HasDerivAt.inner ℝ hline (hasDerivAt_const (0 : ℝ) w)
  have hrho := hasDerivAt_rho_along_line x u
  have hne : rho (x + (0 : ℝ) • u) ≠ 0 := by simpa using hx.ne'
  have hfirst := (hasDerivAt_const (0 : ℝ) ⟪v, w⟫).div hrho hne
  have hsecond := (hv.mul hw).div (hrho.pow 2) (pow_ne_zero 2 hne)
  unfold metric
  convert hfirst.add hsecond using 1
  simp
  field_simp [hx.ne']
  ring

/-- Math Workspace anchor: #h-f724c08f693b9378 The derivative in a constant direction agrees with the two
contractions of the connection correction against the given coordinate metric. -/
theorem directional_metricity {x : V} (hx : 0 < rho x) (u v w : V) :
    HasDerivAt (fun t : ℝ => metric (x + t • u) v w)
      (metric x (christoffel x u v) w + metric x v (christoffel x u w)) 0 := by
  convert hasDerivAt_metric_explicit hx u v w using 1
  simp only [metric, christoffel_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm u v]
  field_simp [hx.ne']
  ring

/-- The coordinate connection on fields, using derivatives within the open ball. -/
noncomputable def covariantDerivative (x u : V) (Y : V → V) : V :=
  fderivWithin ℝ Y coordinateBall x u + christoffel x u (Y x)

/-- On the ball the ordinary term in the coordinate connection is the field's
actual Fréchet derivative evaluated on the given direction. -/
theorem covariantDerivative_eq_of_hasFDerivWithinAt {x u : V} {Y : V → V}
    {L : V →L[ℝ] V} (hx : 0 < rho x)
    (hY : HasFDerivWithinAt Y L coordinateBall x) :
    covariantDerivative x u Y = L u + christoffel x u (Y x) := by
  rw [covariantDerivative, hY.fderivWithin (isOpen_coordinateBall.uniqueDiffWithinAt hx)]

/-- The coordinate connection has zero torsion against the ordinary Lie bracket on
the coordinate ball. -/
theorem coordinate_torsion_zero (X Y : V → V) (x : V) :
    covariantDerivative x (X x) Y - covariantDerivative x (Y x) X -
      VectorField.lieBracketWithin ℝ X Y coordinateBall x = 0 := by
  simp only [covariantDerivative, VectorField.lieBracketWithin]
  rw [christoffel_symmetric x (X x) (Y x)]
  abel

open Filter
open scoped Topology

/-- The explicit metric used for the connection calculation is the Lorentz pullback. -/
theorem pullback_metric_eq_coordinate {x : V} (hx : 0 < KleinMetric.rho x) (v w : V) :
    KleinMetric.metric x v w = metric x v w :=
  KleinMetric.metric_eq hx v w

/-- The coordinate connection agrees with the projected ambient derivative. -/
theorem projected_derivative_eq_coordinate {x : V} (hx : 0 < KleinMetric.rho x)
    {Y : V → V} {Y' : V →L[ℝ] V} (hY : HasFDerivAt Y Y' x) (u : V) :
    KleinMetric.tangentProjection x (fderiv ℝ (fun y => KleinMetric.tangent y (Y y)) x u) =
      KleinMetric.tangent x (covariantDerivative x u Y) := by
  rw [KleinMetric.tangentProjection_fderiv_field hx hY,
    covariantDerivative_eq_of_hasFDerivWithinAt hx hY.hasFDerivWithinAt, christoffel_apply]
  simp only [KleinMetric.beta_apply, ← add_assoc, rho, KleinMetric.rho]

/-- The actual pullback metric satisfies the compatibility identity along every coordinate line. -/
theorem directional_metricity_pullback {x : V} (hx : 0 < KleinMetric.rho x) (u v w : V) :
    HasDerivAt (fun t : ℝ => KleinMetric.metric (x + t • u) v w)
      (KleinMetric.metric x (christoffel x u v) w + KleinMetric.metric x v (christoffel x u w)) 0 := by
  have hline : Continuous (fun t : ℝ => x + t • u) := by fun_prop
  have hb : ∀ᶠ t : ℝ in 𝓝 0, x + t • u ∈ coordinateBall := by
    exact (isOpen_coordinateBall.preimage hline).mem_nhds (by
      change 0 < rho (x + (0 : ℝ) • u)
      simpa only [zero_smul, add_zero] using hx)
  have heq : (fun t : ℝ => KleinMetric.metric (x + t • u) v w) =ᶠ[𝓝 0]
      (fun t : ℝ => metric (x + t • u) v w) := by
    filter_upwards [hb] with t ht
    exact pullback_metric_eq_coordinate ht v w
  simpa only [pullback_metric_eq_coordinate hx] using
    (directional_metricity hx u v w).congr_of_eventuallyEq heq

end MathLibrary.Geometry.ProjectiveConnections.KleinMetric.Compatibility
