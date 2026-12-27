import MathLibrary.Geometry.ProjectiveConnections.Manifold.Necessity
import MathLibrary.Geometry.ProjectiveConnections.Manifold.Sufficiency

/-! # Projective equivalence of tangent-bundle connections -/

open Bundle NormedSpace Set
open scoped ContDiff Manifold Topology

namespace MathLibrary.Geometry.ProjectiveConnections.Manifold.Equivalence

open MathLibrary.Geometry.ProjectiveConnections.Manifold.CurveDerivative
open MathLibrary.Geometry.ProjectiveConnections.Manifold.Difference
open MathLibrary.Geometry.ProjectiveConnections.Manifold.Necessity
open MathLibrary.Geometry.ProjectiveConnections.Manifold.Sufficiency

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The normalized clock produces the same local path relation used in the intrinsic
necessity theorem, on arbitrary open time domains. -/
theorem locally_reparametrizes_of_projective_difference
    (base changed : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (covectorSection α))
    (hΔ : changed.difference base = projectiveCorrection α) :
    LocallyReparametrizesAffineGeodesics base changed := by
  intro γ J t₀ hJ ht₀ hγ hgeo
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds ht₀)
  let J₀ := Metric.ball t₀ δ
  have hJ₀ : IsOpen J₀ := Metric.isOpen_ball
  have hconv : Convex ℝ J₀ := convex_ball _ _
  have htJ₀ : t₀ ∈ J₀ := Metric.mem_ball_self hδ
  obtain ⟨e, _, he₀, hsource, _, _, _, _, _, hinverse, _, hnew⟩ :=
    projective_sufficient_for_curve base changed α hΔ hα (s₀ := 0) (r₀ := 1)
      hJ₀ hconv htJ₀ (hγ.mono hsmall) (fun t ht => (hgeo t (hsmall ht)).1)
      (fun t ht => (hgeo t (hsmall ht)).2) zero_lt_one
  let s₀ := e t₀
  have hs₀ : s₀ ∈ e.target := e.map_source he₀
  obtain ⟨ε, hε, htarget⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds hs₀)
  rw [Real.ball_eq_Ioo] at htarget
  refine ⟨s₀, ε, hε, e.symm, e.left_inv he₀, ?_, hinverse.mono htarget, ?_⟩
  · intro s hs
    exact hsmall (hsource (e.map_target (htarget hs)))
  · intro s hs
    have h := hnew s (htarget hs)
    exact ⟨h.1, h.2.2⟩

private theorem reversed_projective_difference
    (base changed : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (hΔ : changed.difference base = projectiveCorrection α) :
    base.difference changed = projectiveCorrection (fun x => -α x) := by
  ext x w u
  have hswap : base.difference changed x w u = -changed.difference base x w u := by
    rw [difference_apply_extend base changed, difference_apply_extend changed base]
    simp only [ContinuousLinearMap.sub_apply, neg_sub]
  rw [hswap, hΔ, projectiveCorrection_apply, projectiveCorrection_apply]
  simp only [ContinuousLinearMap.neg_apply, neg_smul, neg_add]

/-- Both orientations of the local path relation follow from the smooth projective
difference; the reverse change uses the negative covector. -/
theorem locally_reparametrizes_both_ways_of_projective_difference
    (base changed : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (covectorSection α))
    (hΔ : changed.difference base = projectiveCorrection α) :
    LocallyReparametrizesAffineGeodesics base changed ∧ LocallyReparametrizesAffineGeodesics changed base := by
  refine ⟨locally_reparametrizes_of_projective_difference base changed α hα hΔ, ?_⟩
  exact locally_reparametrizes_of_projective_difference changed base (fun x => -α x)
    hα.neg_section (reversed_projective_difference base changed α hΔ)

/--
Math Workspace anchor: #h-8003f527482c3866

Smooth tangent-bundle connections on a boundaryless manifold with equal torsion share
the same local positively reparametrized regular affine `C²` arcs if and only if their
actual difference is the projective correction of a unique smooth covector field.
In particular this applies to two torsion-free connections. -/
theorem local_affine_geodesics_iff_smooth_projective_difference
    [CompleteSpace E] [T2Space M] [BoundarylessManifold I M]
    (base changed : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hbase : CovariantDerivative.ContMDiffCovariantDerivative base ∞)
    (hchanged : CovariantDerivative.ContMDiffCovariantDerivative changed ∞)
    (htorsion : changed.torsion = base.torsion) :
    (LocallyReparametrizesAffineGeodesics base changed ∧ LocallyReparametrizesAffineGeodesics changed base) ↔
    ∃! α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ,
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (covectorSection α) ∧
      changed.difference base = projectiveCorrection α := by
  constructor
  · intro hpaths
    exact existsUnique_smooth_projective_covector_of_local_reparametrization base changed
      hbase hchanged htorsion hpaths.1
  · rintro ⟨α, ⟨hα, hΔ⟩, _⟩
    exact locally_reparametrizes_both_ways_of_projective_difference base changed α hα hΔ

end MathLibrary.Geometry.ProjectiveConnections.Manifold.Equivalence
