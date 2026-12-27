import MathLibrary.Geometry.GeodesicParameters.Chart.LocalProjectiveEquivalence.Necessity
import MathLibrary.Geometry.GeodesicParameters.Chart.LocalProjectiveEquivalence.SmoothFamily
import MathLibrary.Geometry.GeodesicParameters.Chart.LocalProjectiveEquivalence.PathBridge

/-!
# The projective difference recovered from local affine paths

The initial-value solution and change of parameter give the diagonal
condition at each point of an open coordinate domain. The continuous trace
operator then assembles the pointwise covectors into a smooth family.
-/

namespace MathLibrary.Geometry.GeodesicParameters.Chart

open MathLibrary.Geometry.ProjectiveConnections.TraceCovector
open scoped ContDiff

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth projective difference in the given open coordinate domain. -/
def HasSmoothProjectiveDifference (Γ Γhat : ContinuousChristoffel E) (U : Set E) : Prop :=
  ∃ α : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ α U ∧
    ∀ p ∈ U, ∀ v w : E, Γhat p v w - Γ p v w = α p v • w + α p w • v

/--
Math Workspace anchor: #h-05486124629eace5

A shared family of local affine arcs forces a smooth covector field, whose
pointwise expression and uniqueness follow from the actual normalized trace.
-/
theorem smooth_projective_difference_of_local_affine_paths
    (Γ Γhat : ContinuousChristoffel E) {U : Set E} (hU : IsOpen U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hΓhat : ContDiffOn ℝ ∞ Γhat U)
    (hΓsym : ∀ p ∈ U, ∀ v w : E, Γ p v w = Γ p w v)
    (hΓhatsym : ∀ p ∈ U, ∀ v w : E, Γhat p v w = Γhat p w v)
    (hpath : LocallyReparametrizesAffineGeodesics Γ Γhat U) :
    HasSmoothProjectiveDifference Γ Γhat U := by
  let A : E → DifferenceTensor E := Γhat - Γ
  have hA : ContDiffOn ℝ ∞ A U := hΓhat.sub hΓ
  have hsym (p : E) (hp : p ∈ U) (v w : E) : A p v w = A p w v := by
    change Γhat p v w - Γ p v w = Γhat p w v - Γ p w v
    rw [hΓsym p hp, hΓhatsym p hp]
  have hcol (p : E) (hp : p ∈ U) (v : E) (hv : v ≠ 0) :
      ∃ c : ℝ, A p v v = c • v :=
    difference_diagonal_tangent Γ Γhat hU (hΓ.of_le (by norm_num)) hpath hp hv
  obtain ⟨hsmooth, hform, _⟩ := trace_covector_family_on A hA hsym hcol
  exact ⟨fun p => trace_covector (A p), hsmooth, hform⟩

/--
Math Workspace anchor: #h-9ee9802ef8d48968

For smooth symmetric coordinate connections, sharing local positive affine
reparametrizations in both directions is equivalent to having a smooth
projective difference on the open coordinate domain.
-/
theorem local_affine_paths_iff_smooth_projective_difference
    (Γ Γhat : ContinuousChristoffel E) {U : Set E} (hU : IsOpen U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hΓhat : ContDiffOn ℝ ∞ Γhat U)
    (hΓsym : ∀ p ∈ U, ∀ v w : E, Γ p v w = Γ p w v)
    (hΓhatsym : ∀ p ∈ U, ∀ v w : E, Γhat p v w = Γhat p w v) :
    (LocallyReparametrizesAffineGeodesics Γ Γhat U ∧
      LocallyReparametrizesAffineGeodesics Γhat Γ U) ↔
      HasSmoothProjectiveDifference Γ Γhat U := by
  constructor
  · rintro ⟨hpath, _⟩
    exact smooth_projective_difference_of_local_affine_paths Γ Γhat hU hΓ hΓhat hΓsym hΓhatsym hpath
  · rintro ⟨α, hα, hform⟩
    apply locally_reparametrizes_both_ways_of_projective_change Γ Γhat α hα
    intro p hp
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    simp only [projectivelyChanged, LinearMap.add_apply,
      continuous_christoffel_to_christoffel_apply, ProjectiveConnections.projectiveForm_apply,
      ContinuousLinearMap.coe_coe]
    have he := sub_eq_iff_eq_add.mp (hform p hp v w)
    rw [add_comm] at he
    exact he

end MathLibrary.Geometry.GeodesicParameters.Chart
