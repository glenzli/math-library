import MathLibrary.Geometry.ProjectiveConnections.SymmetricDifference
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-!
# Reparametrization in real coordinates

For a curve in a real coordinate space, the Christoffel term is bilinear in
its two velocities. Combining that fact with the actual first and second
derivatives of a composition gives the covariant-acceleration formula.
For a positive inverse clock it gives the reciprocal-speed formula and the
pointwise speed equation on the projective side.
-/

open Filter
open scoped Topology

namespace MathLibrary.Geometry.GeodesicParameters.Chart

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A coordinate field of Christoffel bilinear maps. -/
abbrev Christoffel (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → E →ₗ[ℝ] E →ₗ[ℝ] E

/-- The covariant acceleration of a curve in a given system of real coordinates. -/
noncomputable def covariantAcceleration (Γ : Christoffel E) (γ : ℝ → E) (t : ℝ) : E :=
  deriv (deriv γ) t + Γ (γ t) (deriv γ t) (deriv γ t)

/--
Math Workspace anchor: #h-183356a25b4fbfb3

The velocity of the reparametrized curve is the actual scalar chain rule.
-/
theorem reparam_velocity {γ : ℝ → E} {τ : ℝ → ℝ} {s : ℝ}
    (hγ : DifferentiableAt ℝ γ (τ s)) (hτ : DifferentiableAt ℝ τ s) :
    deriv (γ ∘ τ) s = deriv τ s • deriv γ (τ s) :=
  (hγ.hasDerivAt.scomp s hτ.hasDerivAt).deriv

/--
Math Workspace anchor: #h-183356a25b4fbfb3

The second derivative uses the first-derivative identity throughout a
neighborhood, followed by the product rule for scalar multiplication.
-/
theorem reparam_second_deriv {γ : ℝ → E} {τ : ℝ → ℝ} {s : ℝ}
    (hγ : ContDiffAt ℝ 2 γ (τ s)) (hτ : ContDiffAt ℝ 2 τ s) :
    deriv (deriv (γ ∘ τ)) s =
      (deriv τ s) ^ 2 • deriv (deriv γ) (τ s) + deriv (deriv τ) s • deriv γ (τ s) := by
  have hγnear : ∀ᶠ t in 𝓝 (τ s), ContDiffAt ℝ 2 γ t := hγ.eventually (by norm_num)
  have hτnear : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ 2 τ t := hτ.eventually (by norm_num)
  have hvel : deriv (γ ∘ τ) =ᶠ[𝓝 s] fun t => deriv τ t • deriv γ (τ t) := by
    filter_upwards [hτ.continuousAt.tendsto.eventually hγnear, hτnear] with t hg ht
    exact reparam_velocity (hg.differentiableAt (by norm_num))
      (ht.differentiableAt (by norm_num))
  have hγ' : DifferentiableAt ℝ (deriv γ) (τ s) :=
    (hγ.derivWithin (m := 1) (by norm_num)).differentiableAt_one
  have hτ' : DifferentiableAt ℝ (deriv τ) s :=
    (hτ.derivWithin (m := 1) (by norm_num)).differentiableAt_one
  have hcomp := hγ'.hasDerivAt.scomp s (hτ.differentiableAt (by norm_num)).hasDerivAt
  have hprod : HasDerivAt (fun t => deriv τ t • deriv γ (τ t))
      (deriv τ s • (deriv τ s • deriv (deriv γ) (τ s)) +
        deriv (deriv τ) s • deriv γ (τ s)) s := hτ'.hasDerivAt.smul hcomp
  simpa only [smul_smul, pow_two] using hvel.deriv_eq.trans hprod.deriv

/--
Math Workspace anchor: #h-183356a25b4fbfb3

The two velocity slots of the coordinate connection contribute the
same square factor as the ordinary second derivative. The remaining
term is tangent to the original curve.
-/
theorem covariant_acceleration_chain (Γ : Christoffel E)
    {γ : ℝ → E} {τ : ℝ → ℝ} {s : ℝ}
    (hγ : ContDiffAt ℝ 2 γ (τ s)) (hτ : ContDiffAt ℝ 2 τ s) :
    covariantAcceleration Γ (γ ∘ τ) s =
      (deriv τ s) ^ 2 • covariantAcceleration Γ γ (τ s) +
        deriv (deriv τ) s • deriv γ (τ s) := by
  unfold covariantAcceleration
  rw [reparam_second_deriv hγ hτ,
    reparam_velocity (hγ.differentiableAt (by norm_num)) (hτ.differentiableAt (by norm_num))]
  change
    ((deriv τ s) ^ 2 • deriv (deriv γ) (τ s) + deriv (deriv τ) s • deriv γ (τ s)) +
        Γ (γ (τ s)) (deriv τ s • deriv γ (τ s)) (deriv τ s • deriv γ (τ s)) =
      (deriv τ s) ^ 2 • (deriv (deriv γ) (τ s) + Γ (γ (τ s)) (deriv γ (τ s)) (deriv γ (τ s))) +
        deriv (deriv τ) s • deriv γ (τ s)
  rw [map_smul (Γ (γ (τ s))) (deriv τ s) (deriv γ (τ s)), LinearMap.smul_apply,
    map_smul (Γ (γ (τ s)) (deriv γ (τ s))) (deriv τ s) (deriv γ (τ s)),
    smul_smul, ← pow_two, smul_add]
  abel

/--
Math Workspace anchor: #h-183356a25b4fbfb3

If a regular change of parameter makes the acceleration zero, the
original acceleration is a scalar multiple of its original velocity.
-/
theorem affine_reparametrization_forces_tangent (Γ : Christoffel E)
    {γ : ℝ → E} {τ : ℝ → ℝ} {s : ℝ}
    (hγ : ContDiffAt ℝ 2 γ (τ s)) (hτ : ContDiffAt ℝ 2 τ s)
    (hreg : deriv τ s ≠ 0) (hzero : covariantAcceleration Γ (γ ∘ τ) s = 0) :
    covariantAcceleration Γ γ (τ s) =
      (-(deriv (deriv τ) s / (deriv τ s) ^ 2)) • deriv γ (τ s) := by
  rw [covariant_acceleration_chain Γ hγ hτ] at hzero
  let a := covariantAcceleration Γ γ (τ s)
  let v := deriv γ (τ s)
  let c := (deriv τ s) ^ 2
  let d := deriv (deriv τ) s
  have hc : c ≠ 0 := pow_ne_zero 2 hreg
  have hscaled : c • a = -(d • v) := by
    have hsub := congrArg (fun x : E => x - d • v) hzero
    change (c • a + d • v) - d • v = 0 - d • v at hsub
    simpa only [add_sub_cancel_right, zero_sub] using hsub
  have hr : c * -(d / c) = -d := by field_simp [hc]
  change a = -(d / c) • v
  apply smul_right_injective E hc
  change c • a = c • (-(d / c) • v)
  rw [hscaled, smul_smul, hr, neg_smul]

/--
Math Workspace anchor: #h-183356a25b4fbfb3

Differentiating the local inverse identity gives the first two inverse
derivatives in terms of the positive speed of the forward clock.
-/
theorem inverse_clock_derivatives {σ τ : ℝ → ℝ} {s : ℝ}
    (hσ : ContDiffAt ℝ 2 σ (τ s)) (hτ : ContDiffAt ℝ 2 τ s)
    (hinv : σ ∘ τ =ᶠ[𝓝 s] id) (hr : 0 < deriv σ (τ s)) :
    deriv τ s = 1 / deriv σ (τ s) ∧
      deriv (deriv τ) s = -(deriv (deriv σ) (τ s) / (deriv σ (τ s)) ^ 3) := by
  have hfirst := hinv.deriv_eq
  rw [reparam_velocity (hσ.differentiableAt (by norm_num)) (hτ.differentiableAt (by norm_num)),
    deriv_id, smul_eq_mul] at hfirst
  have hreciprocal : deriv τ s = 1 / deriv σ (τ s) := (eq_div_iff hr.ne').mpr hfirst
  have hsecond := hinv.deriv.deriv_eq
  rw [reparam_second_deriv hσ hτ, smul_eq_mul, smul_eq_mul, hreciprocal] at hsecond
  have hid : deriv (deriv (id : ℝ → ℝ)) s = 0 := by simp [deriv_id']
  rw [hid] at hsecond
  have hsolve :
      deriv (deriv τ) s * deriv σ (τ s) =
        -((1 / deriv σ (τ s)) ^ 2 * deriv (deriv σ) (τ s)) := by
    linarith only [hsecond]
  refine ⟨hreciprocal, ?_⟩
  calc
    deriv (deriv τ) s = (deriv (deriv τ) s * deriv σ (τ s)) / deriv σ (τ s) := by
      field_simp [hr.ne']
    _ = _ := by
      rw [hsolve]
      field_simp [hr.ne']

/--
Math Workspace anchor: #h-183356a25b4fbfb3

In terms of the forward speed r, the velocity scales by 1/r and the
covariant acceleration has the exact r⁻² and −r′/r³ coefficients.
-/
theorem reparam_by_forward_speed (Γ : Christoffel E)
    {γ : ℝ → E} {σ τ : ℝ → ℝ} {s : ℝ}
    (hγ : ContDiffAt ℝ 2 γ (τ s)) (hσ : ContDiffAt ℝ 2 σ (τ s)) (hτ : ContDiffAt ℝ 2 τ s)
    (hinv : σ ∘ τ =ᶠ[𝓝 s] id) (hr : 0 < deriv σ (τ s)) :
    deriv (γ ∘ τ) s = (1 / deriv σ (τ s)) • deriv γ (τ s) ∧
      covariantAcceleration Γ (γ ∘ τ) s =
        (1 / (deriv σ (τ s)) ^ 2) • covariantAcceleration Γ γ (τ s) -
          (deriv (deriv σ) (τ s) / (deriv σ (τ s)) ^ 3) • deriv γ (τ s) := by
  obtain ⟨hfirst, hsecond⟩ := inverse_clock_derivatives hσ hτ hinv hr
  constructor
  · rw [reparam_velocity (hγ.differentiableAt (by norm_num))
      (hτ.differentiableAt (by norm_num)), hfirst]
  · rw [covariant_acceleration_chain Γ hγ hτ, hfirst, hsecond, div_pow, one_pow, neg_smul,
      ← sub_eq_add_neg]

/--
Math Workspace anchor: #h-183356a25b4fbfb3

For a regular curve with a tangential original acceleration, the exact
pointwise condition for the new acceleration to vanish is r′/r = f.
-/
theorem tangent_acceleration_iff_speed_equation (Γ : Christoffel E)
    {γ : ℝ → E} {σ τ : ℝ → ℝ} {s f : ℝ}
    (hγ : ContDiffAt ℝ 2 γ (τ s)) (hσ : ContDiffAt ℝ 2 σ (τ s)) (hτ : ContDiffAt ℝ 2 τ s)
    (hinv : σ ∘ τ =ᶠ[𝓝 s] id) (hr : 0 < deriv σ (τ s))
    (hreg : deriv γ (τ s) ≠ 0)
    (htan : covariantAcceleration Γ γ (τ s) = f • deriv γ (τ s)) :
    covariantAcceleration Γ (γ ∘ τ) s = 0 ↔ deriv (deriv σ) (τ s) / deriv σ (τ s) = f := by
  rw [(reparam_by_forward_speed Γ hγ hσ hτ hinv hr).2, htan, smul_smul, ← sub_smul, smul_eq_zero]
  have hscale : (1 / (deriv σ (τ s)) ^ 2) * f - deriv (deriv σ) (τ s) / (deriv σ (τ s)) ^ 3 =
      (f - deriv (deriv σ) (τ s) / deriv σ (τ s)) / (deriv σ (τ s)) ^ 2 := by
    field_simp [hr.ne']
  rw [hscale, div_eq_zero_iff, sub_eq_zero]
  simp only [hreg, pow_ne_zero _ hr.ne', or_false]
  exact eq_comm

/--
Math Workspace anchor: #h-183356a25b4fbfb3

On an original affine geodesic the specified projective tensor contributes
2α(v)v. The reparametrized curve has zero acceleration at the point
exactly when r′/r = 2α(v).
-/
theorem projective_chart_speed_equation (Γ : Christoffel E) (α : E → E →ₗ[ℝ] ℝ)
    {γ : ℝ → E} {σ τ : ℝ → ℝ} {s : ℝ}
    (hγ : ContDiffAt ℝ 2 γ (τ s)) (hσ : ContDiffAt ℝ 2 σ (τ s)) (hτ : ContDiffAt ℝ 2 τ s)
    (hinv : σ ∘ τ =ᶠ[𝓝 s] id) (hr : 0 < deriv σ (τ s))
    (hreg : deriv γ (τ s) ≠ 0) (hgeo : covariantAcceleration Γ γ (τ s) = 0) :
    covariantAcceleration
        (fun x => Γ x + MathLibrary.Geometry.ProjectiveConnections.projectiveForm (α x)) (γ ∘ τ) s = 0 ↔
      deriv (deriv σ) (τ s) / deriv σ (τ s) = 2 * α (γ (τ s)) (deriv γ (τ s)) := by
  apply tangent_acceleration_iff_speed_equation _ hγ hσ hτ hinv hr hreg
  unfold covariantAcceleration at hgeo ⊢
  simp only [LinearMap.add_apply, MathLibrary.Geometry.ProjectiveConnections.projectiveForm_apply,
    ← add_assoc, hgeo, zero_add, two_mul, add_smul]

end MathLibrary.Geometry.GeodesicParameters.Chart
