import MathLibrary.Geometry.ProjectiveConnections.Manifold.CurveDerivative
import MathLibrary.Geometry.GeodesicParameters.Chart.ChainRule

/-!
# Reparametrization of intrinsic covariant acceleration

Both curves and the change of parameter have real domains. The composition naturally
compares tangent vectors at the same manifold point. The product and chain rules in a
compatible tangent-bundle trivialization apply to the intrinsic derivative along curves.
-/

open Bundle FiberBundle NormedSpace
open scoped Manifold ContDiff Topology

namespace MathLibrary.Geometry.ProjectiveConnections.Manifold.Reparametrization

open MathLibrary.Geometry.ProjectiveConnections.Manifold.CurveDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The intrinsic velocity obeys the ordinary chain rule for a change of real parameter. -/
theorem curveVelocity_comp {γ : ℝ → M} {φ : ℝ → ℝ} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ t)) (hφ : DifferentiableAt ℝ φ t) :
    curveVelocity (I := I) (γ ∘ φ) t = deriv φ t • curveVelocity (I := I) γ (φ t) := by
  rw [curveVelocity, mfderiv_comp_apply t hγ hφ.mdifferentiableAt]
  rw [mfderiv_eq_fderiv]
  change mfderiv 𝓘(ℝ, ℝ) I γ (φ t) (deriv φ t) = _
  calc
    mfderiv 𝓘(ℝ, ℝ) I γ (φ t) (deriv φ t) =
        mfderiv 𝓘(ℝ, ℝ) I γ (φ t) (deriv φ t • (1 : ℝ)) := by
      rw [smul_eq_mul, mul_one]
      rfl
    _ = deriv φ t • curveVelocity γ (φ t) := map_smul _ _ _

variable [IsManifold I ∞ M]

section Trivialization

variable (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M))
  [MemTrivializationAtlas e]

private theorem read_fiber_linear {x : M} (hx : x ∈ e.baseSet) (w : TangentSpace I x) :
    fiberCoordinates e x w = e.continuousLinearMapAt ℝ x w := by
  rw [fiberCoordinates, Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply]
  simp [hx]

private theorem mdifferentiableAt_constant_coordinates {x : M} (hx : x ∈ e.baseSet) (w : E) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => (⟨y, constantSection e w y⟩ : TangentBundle I M)) x := by
  apply (e.mdifferentiableAt_section_iff I (constantSection e w) hx).2
  apply (mdifferentiableAt_const (c := w)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  change fiberCoordinates e y (constantSection e w y) = w
  rw [read_fiber_linear e hy, constantSection, e.continuousLinearMapAt_symmL hy]

/-- Product and parameter-chain rules for an arbitrary differentiable field along a curve,
read in any compatible tangent-bundle trivialization. -/
theorem covariantDerivativeIn_smul_comp
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (W : ∀ s, TangentSpace I (γ s)) (φ f : ℝ → ℝ) (t : ℝ)
    (he : γ (φ t) ∈ e.baseSet) (hφ : DifferentiableAt ℝ φ t) (hf : DifferentiableAt ℝ f t)
    (hW : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
      (fun s => (⟨γ s, W s⟩ : TangentBundle I M)) (φ t)) :
    covariantDerivativeIn e cov (γ ∘ φ) (fun s => f s • W (φ s)) t =
      deriv f t • W (φ t) + (f t * deriv φ t) • covariantDerivativeIn e cov γ W (φ t) := by
  let a (s : ℝ) := fiberCoordinates e (γ s) (W s)
  have hRead := (e.mdifferentiableAt_totalSpace_iff I
      (fun s => (⟨γ s, W s⟩ : TangentBundle I M)) (e.mem_source.mpr he)).1 hW
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ t) := hRead.1
  have ha : DifferentiableAt ℝ a (φ t) := hRead.2.differentiableAt
  have hnear : ∀ᶠ s in 𝓝 t, γ (φ s) ∈ e.baseSet :=
    (hγ.continuousAt.comp hφ.continuousAt) (e.open_baseSet.mem_nhds he)
  have hcoord : (fun s => fiberCoordinates e (γ (φ s)) (f s • W (φ s))) =ᶠ[𝓝 t]
      (fun s => f s • a (φ s)) := by
    filter_upwards [hnear] with s hs
    rw [read_fiber_linear e hs, map_smul]
    exact congrArg (f s • ·) (read_fiber_linear e hs (W (φ s))).symm
  have hderiv : deriv (fun s => fiberCoordinates e (γ (φ s)) (f s • W (φ s))) t =
      (f t * deriv φ t) • deriv a (φ t) + deriv f t • a (φ t) := by
    rw [hcoord.deriv_eq]
    change deriv (fun s => f s • (a ∘ φ) s) t = _
    rw [deriv_fun_smul hf (ha.comp t hφ)]
    have hchain := (ha.hasDerivAt.scomp t hφ.hasDerivAt).deriv
    rw [hchain, smul_smul, Function.comp_apply]
  have hconst : constantSection e (f t • a (φ t)) = f t • constantSection e (a (φ t)) := by
    funext y
    exact map_smul (e.symmL ℝ y) (f t) (a (φ t))
  have hΓ : cov (constantSection e (fiberCoordinates e (γ (φ t)) (f t • W (φ t))))
        (γ (φ t)) (curveVelocity (I := I) (γ ∘ φ) t) =
      (f t * deriv φ t) • cov (constantSection e (a (φ t))) (γ (φ t))
        (curveVelocity (I := I) γ (φ t)) := by
    rw [hcoord.eq_of_nhds, hconst, cov.isCovariantDerivativeOnUniv.smul_const (f t)
      (mdifferentiableAt_constant_coordinates e he (a (φ t))),
      ContinuousLinearMap.smul_apply, curveVelocity_comp hγ hφ, map_smul, smul_smul]
  have hinv : e.symmL ℝ (γ (φ t)) (a (φ t)) = W (φ t) := by
    change e.symmL ℝ (γ (φ t)) (fiberCoordinates e (γ (φ t)) (W (φ t))) = _
    rw [read_fiber_linear e he, e.symmL_continuousLinearMapAt he]
  change e.symmL ℝ (γ (φ t))
      (deriv (fun s => fiberCoordinates e (γ (φ s)) (f s • W (φ s))) t) +
      cov (constantSection e (fiberCoordinates e (γ (φ t)) (f t • W (φ t))))
        (γ (φ t)) (curveVelocity (I := I) (γ ∘ φ) t) = _
  rw [hΓ, hderiv, map_add, map_smul, map_smul, hinv]
  change _ = deriv f t • W (φ t) + (f t * deriv φ t) •
    (e.symmL ℝ (γ (φ t)) (deriv a (φ t)) +
      cov (constantSection e (a (φ t))) (γ (φ t)) (curveVelocity γ (φ t)))
  rw [smul_add]
  abel

end Trivialization

/-- The intrinsic derivative of a scaled, reparametrized field along a curve. -/
theorem covariantDerivativeAlong_smul_comp
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (W : ∀ s, TangentSpace I (γ s)) (φ f : ℝ → ℝ) (t : ℝ)
    (hφ : DifferentiableAt ℝ φ t) (hf : DifferentiableAt ℝ f t)
    (hW : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
      (fun s => (⟨γ s, W s⟩ : TangentBundle I M)) (φ t)) :
    covariantDerivativeAlong cov (γ ∘ φ) (fun s => f s • W (φ s)) t =
      deriv f t • W (φ t) + (f t * deriv φ t) • covariantDerivativeAlong cov γ W (φ t) :=
  covariantDerivativeIn_smul_comp _ cov γ W φ f t (mem_baseSet_trivializationAt' (γ (φ t))) hφ hf hW

private theorem covariantDerivativeAlong_congr_field
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {γ : ℝ → M} {W W' : ∀ s, TangentSpace I (γ s)} {t : ℝ}
    (h : ∀ᶠ s in 𝓝 t, W s = W' s) :
    covariantDerivativeAlong cov γ W t = covariantDerivativeAlong cov γ W' t := by
  let e := trivializationAt E (TangentSpace I : M → Type _) (γ t)
  have hcoord : (fun s => fiberCoordinates e (γ s) (W s)) =ᶠ[𝓝 t]
      (fun s => fiberCoordinates e (γ s) (W' s)) := h.mono fun s hs => congrArg _ hs
  unfold covariantDerivativeAlong covariantDerivativeIn
  change e.symmL ℝ (γ t) (deriv (fun s => fiberCoordinates e (γ s) (W s)) t) +
      cov (constantSection e (fiberCoordinates e (γ t) (W t))) (γ t) (curveVelocity γ t) = _
  rw [hcoord.deriv_eq, hcoord.eq_of_nhds]

/-- A genuine `C²` parameter change and a curve `C²` on open neighborhoods give the
intrinsic acceleration of the composite. This uses the actual velocity field of the composite
as a germ, so its first derivative incorporates the second derivative of the parameter. -/
theorem covariantAcceleration_comp
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (φ : ℝ → ℝ) {U V : Set ℝ} {t : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (ht : t ∈ U) (hUV : Set.MapsTo φ U V)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ V) (hφ : ContDiffOn ℝ 2 φ U) :
    covariantAcceleration cov (γ ∘ φ) t =
      (deriv φ t)^2 • covariantAcceleration cov γ (φ t) +
        deriv (deriv φ) t • curveVelocity γ (φ t) := by
  have velocity_germ : ∀ᶠ s in 𝓝 t,
      curveVelocity (I := I) (γ ∘ φ) s = deriv φ s • curveVelocity (I := I) γ (φ s) := by
    filter_upwards [hU.mem_nhds ht] with s hs
    have hγs := ((hγ (φ s) (hUV hs)).contMDiffAt (hV.mem_nhds (hUV hs))).mdifferentiableAt two_ne_zero
    have hφs := ((hφ s hs).contDiffAt (hU.mem_nhds hs)).differentiableAt two_ne_zero
    exact curveVelocity_comp hγs hφs
  have hφt := (hφ t ht).contDiffAt (hU.mem_nhds ht)
  have hφ' : DifferentiableAt ℝ (deriv φ) t :=
    (hφt.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hVelocity := velocityLift_mdifferentiableAt_on_open γ hV (hUV ht) hγ
  unfold covariantAcceleration
  rw [covariantDerivativeAlong_congr_field cov velocity_germ,
    covariantDerivativeAlong_smul_comp cov γ (curveVelocity γ) φ (deriv φ) t
      (hφt.differentiableAt two_ne_zero) hφ' hVelocity, pow_two, add_comm]
  rfl

/--
Math Workspace anchor: #h-3f43c85fe41b4325

For a positive local `C²` change of parameter `φ`, the curve in the new parameter is
`γ ∘ φ.symm`. At `s` both displayed comparisons are in the tangent space at `γ (φ.symm s)`.
The coefficients are the reciprocal speed for velocity and the exact `r⁻²` and `−r′/r³`
for acceleration. -/
theorem covariant_reparametrization_by_forward_speed
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (φ : OpenPartialHomeomorph ℝ ℝ) {s : ℝ} (hs : s ∈ φ.target)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ φ.source)
    (hφ : ContDiffOn ℝ 2 (φ : ℝ → ℝ) φ.source)
    (hφinv : ContDiffOn ℝ 2 (φ.symm : ℝ → ℝ) φ.target) (hr : 0 < deriv φ (φ.symm s)) :
    curveVelocity (I := I) (γ ∘ φ.symm) s =
      (1 / deriv φ (φ.symm s)) • curveVelocity (I := I) γ (φ.symm s) ∧
    covariantAcceleration cov (γ ∘ φ.symm) s =
      (1 / (deriv φ (φ.symm s))^2) • covariantAcceleration cov γ (φ.symm s) -
        (deriv (deriv φ) (φ.symm s) / (deriv φ (φ.symm s))^3) • curveVelocity γ (φ.symm s) := by
  have ht : φ.symm s ∈ φ.source := φ.symm.mapsTo hs
  have hφ_at := (hφ (φ.symm s) ht).contDiffAt (φ.open_source.mem_nhds ht)
  have hinv_at := (hφinv s hs).contDiffAt (φ.open_target.mem_nhds hs)
  have hγ_at := (hγ (φ.symm s) ht).contMDiffAt (φ.open_source.mem_nhds ht)
  have hinverse : ((φ : ℝ → ℝ) ∘ (φ.symm : ℝ → ℝ)) =ᶠ[𝓝 s] id := by
    filter_upwards [φ.open_target.mem_nhds hs] with y hy
    exact φ.right_inv hy
  obtain ⟨h₁, h₂⟩ := MathLibrary.Geometry.GeodesicParameters.Chart.inverse_clock_derivatives
    hφ_at hinv_at hinverse hr
  constructor
  · rw [curveVelocity_comp (hγ_at.mdifferentiableAt two_ne_zero)
      (hinv_at.differentiableAt two_ne_zero), h₁]
  · rw [covariantAcceleration_comp cov γ φ.symm φ.open_target φ.open_source hs
      φ.symm.mapsTo hγ hφinv, h₁, h₂, div_pow, one_pow, neg_smul]
    exact (sub_eq_add_neg _ _).symm

/-- The new acceleration vanishes precisely when the original acceleration is the velocity
times the logarithmic derivative `r′/r` of the forward speed. -/
theorem reparametrized_acceleration_eq_zero_iff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (φ : OpenPartialHomeomorph ℝ ℝ) {s : ℝ} (hs : s ∈ φ.target)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ φ.source)
    (hφ : ContDiffOn ℝ 2 (φ : ℝ → ℝ) φ.source)
    (hφinv : ContDiffOn ℝ 2 (φ.symm : ℝ → ℝ) φ.target) (hr : 0 < deriv φ (φ.symm s)) :
    covariantAcceleration cov (γ ∘ φ.symm) s = 0 ↔
      covariantAcceleration cov γ (φ.symm s) =
        (deriv (deriv φ) (φ.symm s) / deriv φ (φ.symm s)) • curveVelocity γ (φ.symm s) := by
  let r := deriv φ (φ.symm s)
  let r' := deriv (deriv φ) (φ.symm s)
  let a : E := covariantAcceleration cov γ (φ.symm s)
  let v : E := curveVelocity (I := I) γ (φ.symm s)
  have hr0 : r ≠ 0 := hr.ne'
  have hcoeff : (1 / r^2) * (r' / r) = r' / r^3 := by field_simp [hr0]
  have halgebra : ((1 / r^2) • a - (r' / r^3) • v : E) = 0 ↔ a = (r' / r) • v := by
    rw [sub_eq_zero, ← hcoeff, ← smul_smul]
    exact (smul_right_injective E (div_ne_zero one_ne_zero (pow_ne_zero _ hr0))).eq_iff
  rw [(covariant_reparametrization_by_forward_speed cov γ φ hs hγ hφ hφinv hr).2]
  exact halgebra

/-- For a regular original curve and tangential acceleration coefficient `f`, the exact
pointwise condition for affine parametrization is `r′/r = f`. -/
theorem reparametrized_tangent_acceleration_iff
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (φ : OpenPartialHomeomorph ℝ ℝ) {s f : ℝ} (hs : s ∈ φ.target)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ φ.source)
    (hφ : ContDiffOn ℝ 2 (φ : ℝ → ℝ) φ.source)
    (hφinv : ContDiffOn ℝ 2 (φ.symm : ℝ → ℝ) φ.target) (hr : 0 < deriv φ (φ.symm s))
    (hreg : curveVelocity (I := I) γ (φ.symm s) ≠ 0)
    (htan : covariantAcceleration cov γ (φ.symm s) = f • curveVelocity γ (φ.symm s)) :
    covariantAcceleration cov (γ ∘ φ.symm) s = 0 ↔
      deriv (deriv φ) (φ.symm s) / deriv φ (φ.symm s) = f := by
  rw [reparametrized_acceleration_eq_zero_iff cov γ φ hs hγ hφ hφinv hr, htan]
  exact (smul_left_injective ℝ hreg).eq_iff.trans eq_comm

end MathLibrary.Geometry.ProjectiveConnections.Manifold.Reparametrization
