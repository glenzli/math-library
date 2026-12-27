import MathLibrary.Geometry.ProjectiveConnections.Manifold.TraceRecovery
import MathLibrary.Geometry.ProjectiveConnections.Manifold.LocalGeodesicExistence
import MathLibrary.Geometry.ProjectiveConnections.Manifold.Reparametrization
import MathLibrary.Geometry.ProjectiveConnections.SymmetricDifference

/-!
# Necessity of the projective connection condition on the manifold

An arbitrary nonzero tangent vector is tested by an actual affine initial-value
geodesic. The chain rule in a positive local reparametrization yields the
pointwise diagonal condition, which determines the smooth trace covector.
-/

open Bundle FiberBundle Set NormedSpace
open scoped ContDiff Manifold Topology

namespace MathLibrary.Geometry.ProjectiveConnections.Manifold.Necessity

open MathLibrary.Geometry.ProjectiveConnections.Manifold.CurveDerivative
open MathLibrary.Geometry.ProjectiveConnections.Manifold.TraceRecovery

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (base changed : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- Every regular local affine geodesic of `base` admits, near each marked time, a positive
`C²` reparametrization to a local affine geodesic of `changed`. The map `τ` carries the new
parameter to the original one, and positive speed makes it locally invertible. -/
def LocallyReparametrizesAffineGeodesics : Prop :=
  ∀ (γ : ℝ → M) (U : Set ℝ) (t₀ : ℝ),
    IsOpen U → t₀ ∈ U → ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ U →
    (∀ t ∈ U, curveVelocity (I := I) γ t ≠ 0 ∧ covariantAcceleration base γ t = 0) →
    ∃ s₀ : ℝ, ∃ ε > 0, ∃ τ : ℝ → ℝ,
      let J := Ioo (s₀ - ε) (s₀ + ε)
      τ s₀ = t₀ ∧ MapsTo τ J U ∧ ContDiffOn ℝ 2 τ J ∧
        ∀ s ∈ J, 0 < deriv τ s ∧ covariantAcceleration changed (γ ∘ τ) s = 0

variable [FiniteDimensional ℝ E]

private noncomputable def difference_bilinear (x : M) : E →ₗ[ℝ] E →ₗ[ℝ] E :=
  (ContinuousLinearMap.coeLM ℝ).comp
    (show E →L[ℝ] E →L[ℝ] E from directional_difference changed base x).toLinearMap

/--
Math Workspace anchor: #h-8003f527482c3866

Equal torsion and collinearity of the actual diagonal difference force the projective form
of the actual continuous bilinear difference tensor, with the canonical trace covector.
-/
theorem difference_eq_projectiveCorrection_of_diagonal [CompleteSpace E]
    (htorsion : changed.torsion = base.torsion)
    (hdiag : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      ∃ c : ℝ, changed.difference base x v v = c • v) :
    changed.difference base = Difference.projectiveCorrection (connection_trace_covector changed base) := by
  funext x
  let A := difference_bilinear base changed x
  have hsym (v w : E) : A v w = A w v :=
    Difference.difference_symmetric_of_equal_torsion changed base htorsion x v w
  have hline (v : E) (hv : v ≠ 0) : ∃ c : ℝ, A v v = c • v := hdiag x v hv
  obtain ⟨α, hα, _⟩ := (ProjectiveConnections.projective_bilinear_iff A hsym).1 hline
  have htrace (v : E) : α v = connection_trace_covector changed base x v := by
    rw [ProjectiveConnections.projective_covector_eq_trace A α hα v, connection_trace_covector_apply]
    rfl
  apply ContinuousLinearMap.ext
  intro w
  apply ContinuousLinearMap.ext
  intro v
  rw [Difference.projectiveCorrection_apply]
  change A v w = connection_trace_covector changed base x v • w +
    connection_trace_covector changed base x w • v
  rw [hα, htrace v, htrace w]
  rfl

/-- Any covector field producing the actual projective difference must equal its trace covector. -/
theorem covector_eq_connection_trace_of_difference
    (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (hA : changed.difference base = Difference.projectiveCorrection α) :
    α = connection_trace_covector changed base := by
  have heq : (Difference.projectivelyChanged base α).difference base = changed.difference base :=
    (Difference.projectivelyChanged_difference base α).trans hA.symm
  rw [← connection_trace_covector_projectivelyChanged base α]
  funext x
  apply ContinuousLinearMap.ext
  intro v
  rw [connection_trace_covector_apply, connection_trace_covector_apply,
    directional_difference, directional_difference, heq]

/-- The intrinsic tensor equation implies the pointwise connection formula on every section
which is differentiable at the point in question. -/
theorem connection_eq_projective_on_differentiable_section
    (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (hA : changed.difference base = Difference.projectiveCorrection α)
    (Y : ∀ x : M, TangentSpace I x) (x : M) (u : TangentSpace I x)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => (⟨y, Y y⟩ : TangentBundle I M)) x) :
    changed Y x u = base Y x u + (α x u • Y x + α x (Y x) • u) := by
  have hdiff := IsCovariantDerivativeOn.difference_apply changed.isCovariantDerivativeOnUniv
    base.isCovariantDerivativeOnUniv (x := x) (σ := Y) (by simp) hY
  change changed.difference base x (Y x) = changed Y x - base Y x at hdiff
  rw [hA] at hdiff
  have hvalue := congrArg (fun F : TangentSpace I x →L[ℝ] TangentSpace I x => F u) hdiff.symm
  change (changed Y x - base Y x) u = Difference.projectiveCorrection α x (Y x) u at hvalue
  rw [ContinuousLinearMap.sub_apply, Difference.projectiveCorrection_apply] at hvalue
  exact (sub_eq_iff_eq_add.1 hvalue).trans (add_comm _ _)

/-- The trace covector of an actual diagonal-collinear difference of smooth same-torsion
connections is a smooth cotangent section and yields the projective tensor. -/
theorem smooth_projective_difference_of_diagonal [CompleteSpace E] [T2Space M]
    (hbase : CovariantDerivative.ContMDiffCovariantDerivative base ∞)
    (hchanged : CovariantDerivative.ContMDiffCovariantDerivative changed ∞)
    (htorsion : changed.torsion = base.torsion)
    (hdiag : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      ∃ c : ℝ, changed.difference base x v v = c • v) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (Difference.covectorSection (connection_trace_covector changed base)) ∧
    changed.difference base = Difference.projectiveCorrection (connection_trace_covector changed base) :=
  ⟨connection_trace_covector_contMDiff changed base hchanged hbase,
    difference_eq_projectiveCorrection_of_diagonal base changed htorsion hdiag⟩

/-- The difference of the two intrinsic accelerations is exactly the actual difference
tensor evaluated on two copies of the intrinsic velocity. -/
theorem covariantAcceleration_sub_of_connections (γ : ℝ → M) (t : ℝ) :
    covariantAcceleration changed γ t - covariantAcceleration base γ t =
      changed.difference base (γ t) (curveVelocity γ t) (curveVelocity γ t) := by
  unfold covariantAcceleration covariantDerivativeAlong
  exact covariantDerivativeIn_sub _ changed base γ (curveVelocity γ) t
    (mem_baseSet_trivializationAt' (γ t))

omit [FiniteDimensional ℝ E] in
/-- The genuine chain rule forces the second connection's acceleration to be tangential
at each marked point of an affine arc with a local affine reparametrization. -/
theorem affine_acceleration_along_velocity_of_local_reparametrization
    (hpath : LocallyReparametrizesAffineGeodesics base changed) (γ : ℝ → M) {U : Set ℝ} {t₀ : ℝ}
    (hU : IsOpen U) (ht₀ : t₀ ∈ U) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ U)
    (haffine : ∀ t ∈ U, curveVelocity (I := I) γ t ≠ 0 ∧ covariantAcceleration base γ t = 0) :
    ∃ c : ℝ, covariantAcceleration changed γ t₀ = c • curveVelocity γ t₀ := by
  obtain ⟨s₀, ε, hε, τ, hτ₀, hτmap, hτsmooth, hτaffine⟩ := hpath γ U t₀ hU ht₀ hγ haffine
  let J := Ioo (s₀ - ε) (s₀ + ε)
  have hJ : IsOpen J := isOpen_Ioo
  have hs₀ : s₀ ∈ J := ⟨by linarith, by linarith⟩
  have hchain := Reparametrization.covariantAcceleration_comp changed γ τ hJ hU hs₀ hτmap hγ hτsmooth
  rw [(hτaffine s₀ hs₀).2, hτ₀] at hchain
  let d := (deriv τ s₀)^2
  let k := deriv (deriv τ) s₀
  have hd : d ≠ 0 := pow_ne_zero _ (hτaffine s₀ hs₀).1.ne'
  refine ⟨d⁻¹ * (-k), ?_⟩
  have htan : d • covariantAcceleration changed γ t₀ = (-k) • curveVelocity γ t₀ := by
    rw [neg_smul, eq_neg_iff_add_eq_zero]
    exact hchain.symm
  calc
    covariantAcceleration changed γ t₀ = d⁻¹ • (d • covariantAcceleration changed γ t₀) := by
      rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
    _ = d⁻¹ • ((-k) • curveVelocity γ t₀) := by rw [htan]
    _ = (d⁻¹ * (-k)) • curveVelocity γ t₀ := smul_smul _ _ _

/--
Math Workspace anchor: #h-8003f527482c3866

The genuine local affine initial-value curve tests any prescribed nonzero tangent vector.
The along-velocity conclusion therefore forces the diagonal difference to be collinear.
-/
theorem difference_diagonal_of_local_reparametrization [T2Space M] [BoundarylessManifold I M]
    (hbase : CovariantDerivative.ContMDiffCovariantDerivative base ∞)
    (hpath : LocallyReparametrizesAffineGeodesics base changed)
    (p : M) (v : TangentSpace I p) (hv : v ≠ 0) :
    ∃ c : ℝ, changed.difference base p v v = c • v := by
  obtain ⟨ε, hε, γ, _, hjet, _, hγ, hgeo⟩ :=
    LocalGeodesicExistence.exists_local_manifold_geodesic base hbase p v hv 0
  let J := Ioo (0 - ε) (0 + ε)
  have hJ : IsOpen J := isOpen_Ioo
  have h₀ : 0 ∈ J := ⟨by linarith, by linarith⟩
  obtain ⟨c, hc⟩ := affine_acceleration_along_velocity_of_local_reparametrization
    base changed hpath γ hJ h₀ hγ hgeo
  have hdiff := covariantAcceleration_sub_of_connections base changed γ 0
  rw [(hgeo 0 h₀).2, sub_zero, hc] at hdiff
  let P (z : TangentBundle I M) := changed.difference base z.proj z.snd z.snd = c • z.snd
  have hdiag : P ⟨γ 0, curveVelocity γ 0⟩ := hdiff.symm
  have hdiag' : P ⟨p, v⟩ := hjet ▸ hdiag
  exact ⟨c, hdiag'⟩

/--
Math Workspace anchor: #h-8003f527482c3866

For two smooth same-torsion connections, local reparametrization of every regular affine arc
forces a unique smooth projective covector. This determines the actual difference tensor.
-/
theorem existsUnique_smooth_projective_covector_of_local_reparametrization
    [CompleteSpace E] [T2Space M] [BoundarylessManifold I M]
    (hbase : CovariantDerivative.ContMDiffCovariantDerivative base ∞)
    (hchanged : CovariantDerivative.ContMDiffCovariantDerivative changed ∞)
    (htorsion : changed.torsion = base.torsion)
    (hpath : LocallyReparametrizesAffineGeodesics base changed) :
    ∃! α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ,
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (Difference.covectorSection α) ∧
        changed.difference base = Difference.projectiveCorrection α := by
  have h := smooth_projective_difference_of_diagonal base changed hbase hchanged htorsion
    (difference_diagonal_of_local_reparametrization base changed hbase hpath)
  exact ⟨connection_trace_covector changed base, h, fun α hα =>
    covector_eq_connection_trace_of_difference base changed α hα.2⟩

end MathLibrary.Geometry.ProjectiveConnections.Manifold.Necessity
