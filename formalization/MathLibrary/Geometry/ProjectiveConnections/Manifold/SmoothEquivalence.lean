import MathLibrary.Geometry.ProjectiveConnections.Manifold.Equivalence
import MathLibrary.Geometry.ProjectiveConnections.Manifold.SmoothClock
import MathLibrary.Geometry.ProjectiveConnections.Manifold.SmoothGeodesicRegularity

/-! # Smooth local projective equivalence of tangent-bundle connections -/

open Bundle NormedSpace Set Filter
open scoped ContDiff Manifold Topology

namespace MathLibrary.Geometry.ProjectiveConnections.Manifold.SmoothEquivalence

open MathLibrary.Geometry.ProjectiveConnections.Manifold.CurveDerivative
open MathLibrary.Geometry.ProjectiveConnections.Manifold.Difference
open MathLibrary.Geometry.ProjectiveConnections.Manifold.Equivalence
open MathLibrary.Geometry.ProjectiveConnections.Manifold.Necessity
open MathLibrary.Geometry.ProjectiveConnections.Manifold.SmoothClock
open MathLibrary.Geometry.ProjectiveConnections.Manifold.SmoothGeodesicRegularity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem two_le_smooth : (2 : WithTop ℕ∞) ≤ ∞ := by
  change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  exact WithTop.coe_le_coe.2 le_top

/-- The local arc relation with smooth original curves and smooth positive changes
of parameter. A positive derivative ensures a smooth local inverse. -/
def LocallyReparametrizesSmoothAffineGeodesics
    (base changed : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  ∀ (γ : ℝ → M) (U : Set ℝ) (t₀ : ℝ),
    IsOpen U → t₀ ∈ U → ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ U →
    (∀ t ∈ U, curveVelocity (I := I) γ t ≠ 0 ∧ covariantAcceleration base γ t = 0) →
    ∃ s₀ : ℝ, ∃ ε > 0, ∃ τ : ℝ → ℝ,
      let J := Ioo (s₀ - ε) (s₀ + ε)
      τ s₀ = t₀ ∧ MapsTo τ J U ∧ ContDiffOn ℝ ∞ τ J ∧
        ∀ s ∈ J, 0 < deriv τ s ∧ covariantAcceleration changed (γ ∘ τ) s = 0

/-- Every positive smooth parameter between real open time domains is an actual local
orientation-preserving smooth diffeomorphism around each time. -/
theorem positive_smooth_parameter_has_local_diffeomorphism
    {τ : ℝ → ℝ} {J : Set ℝ} {s : ℝ} (hJ : IsOpen J) (hs : s ∈ J)
    (hτ : ContDiffOn ℝ ∞ τ J) (hpos : ∀ t ∈ J, 0 < deriv τ t) :
    ∃ e : OpenPartialHomeomorph ℝ ℝ,
      (e : ℝ → ℝ) = τ ∧ s ∈ e.source ∧ e.source ⊆ J ∧
      ContDiffOn ℝ ∞ (e : ℝ → ℝ) e.source ∧ (∀ t ∈ e.source, 0 < deriv e t) ∧
      ContDiffOn ℝ ∞ (e.symm : ℝ → ℝ) e.target ∧ (∀ t ∈ e.target, 0 < deriv e.symm t) := by
  have hτs := (hτ s hs).contDiffAt (hJ.mem_nhds hs)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hf := (hτs.differentiableAt hn).hasDerivAt.hasFDerivAt_equiv (hpos s hs).ne'
  let e₀ := hτs.toOpenPartialHomeomorph τ hf hn
  let e := e₀.restrOpen J hJ
  have he : (e : ℝ → ℝ) = τ := rfl
  have he₀ : s ∈ e₀.source := hτs.mem_toOpenPartialHomeomorph_source hf hn
  have hsource : e.source = e₀.source ∩ J := e₀.restrOpen_source J hJ
  have hes : s ∈ e.source := by rw [hsource]; exact ⟨he₀, hs⟩
  have hsub : e.source ⊆ J := by rw [hsource]; exact inter_subset_right
  have hinv t (ht : t ∈ e.target) : ContDiffAt ℝ ∞ (e.symm : ℝ → ℝ) t := by
    have hx := hsub (e.map_target ht)
    have hτx := (hτ (e.symm t) hx).contDiffAt (hJ.mem_nhds hx)
    exact e.contDiffAt_symm_deriv (hpos _ hx).ne' ht
      (hτx.differentiableAt hn).hasDerivAt hτx
  refine ⟨e, he, hes, hsub, hτ.mono hsub, fun t ht => hpos t (hsub ht),
    fun t ht => (hinv t ht).contDiffWithinAt, ?_⟩
  intro t ht
  have hx := hsub (e.map_target ht)
  have hτx := (hτ (e.symm t) hx).contDiffAt (hJ.mem_nhds hx)
  have hlocal : τ ∘ e.symm =ᶠ[𝓝 t] id :=
    Filter.eventually_of_mem (e.open_target.mem_nhds ht) fun _ hy => e.right_inv hy
  have hd := MathLibrary.Geometry.GeodesicParameters.Chart.inverse_clock_derivatives
    (hτx.of_le two_le_smooth) ((hinv t ht).of_le two_le_smooth) hlocal (hpos _ hx)
  rw [hd.1]
  exact one_div_pos.mpr (hpos _ hx)

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]

/-- For actual smooth connections, the regular local affine path relation is the same
with `C²` arcs and parameters or with smooth arcs and parameters. -/
theorem locally_reparametrizes_smooth_iff_c2
    (base changed : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hbase : CovariantDerivative.ContMDiffCovariantDerivative base ∞)
    (hchanged : CovariantDerivative.ContMDiffCovariantDerivative changed ∞) :
    LocallyReparametrizesSmoothAffineGeodesics base changed ↔ LocallyReparametrizesAffineGeodesics base changed := by
  constructor
  · intro h γ U t₀ hU ht₀ hγ hgeo
    have hγsmooth := affine_geodesic_contMDiff base hbase γ hU hγ (fun t ht => (hgeo t ht).2)
    obtain ⟨s₀, ε, hε, τ, hτ₀, hmap, hτ, hnew⟩ := h γ U t₀ hU ht₀ hγsmooth hgeo
    exact ⟨s₀, ε, hε, τ, hτ₀, hmap, hτ.of_le two_le_smooth, hnew⟩
  · intro h γ U t₀ hU ht₀ hγ hgeo
    have hγ₂ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ U := hγ.of_le two_le_smooth
    obtain ⟨s₀, ε, hε, τ, hτ₀, hmap, hτ, hnew⟩ := h γ U t₀ hU ht₀ hγ₂ hgeo
    let J := Ioo (s₀ - ε) (s₀ + ε)
    have hJ : IsOpen J := isOpen_Ioo
    have hcomposite₂ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 (γ ∘ τ) J := hγ₂.comp hτ.contMDiffOn hmap
    have hcomposite := affine_geodesic_contMDiff changed hchanged (γ ∘ τ) hJ hcomposite₂
      (fun s hs => (hnew s hs).2)
    have hτsmooth : ContDiffOn ℝ ∞ τ J := by
      intro s hs
      have hτs := (hτ s hs).contDiffAt (hJ.mem_nhds hs)
      have hγs := (hγ (τ s) (hmap hs)).contMDiffAt (hU.mem_nhds (hmap hs))
      have hcs := (hcomposite s hs).contMDiffAt (hJ.mem_nhds hs)
      exact (contDiffAt_parameter_of_smooth_arcs hτs.continuousAt hγs hcs
        (hgeo (τ s) (hmap hs)).1).contDiffWithinAt
    exact ⟨s₀, ε, hε, τ, hτ₀, hmap, hτsmooth, hnew⟩

/--
Math Workspace anchor: #h-787510f4a4b9db28

On a smooth boundaryless real manifold, two smooth tangent-bundle connections with equal torsion
have the same local regular smooth unparametrized geodesics exactly when their actual difference
is the projective correction of a unique smooth covector field. -/
theorem smooth_local_affine_geodesics_iff_smooth_projective_difference [CompleteSpace E]
    (base changed : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hbase : CovariantDerivative.ContMDiffCovariantDerivative base ∞)
    (hchanged : CovariantDerivative.ContMDiffCovariantDerivative changed ∞)
    (htorsion : changed.torsion = base.torsion) :
    (LocallyReparametrizesSmoothAffineGeodesics base changed ∧
      LocallyReparametrizesSmoothAffineGeodesics changed base) ↔
    ∃! α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ,
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (covectorSection α) ∧
      changed.difference base = projectiveCorrection α := by
  rw [locally_reparametrizes_smooth_iff_c2 base changed hbase hchanged,
      locally_reparametrizes_smooth_iff_c2 changed base hchanged hbase]
  exact local_affine_geodesics_iff_smooth_projective_difference base changed hbase hchanged htorsion

end MathLibrary.Geometry.ProjectiveConnections.Manifold.SmoothEquivalence
