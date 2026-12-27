import MathLibrary.Geometry.GeodesicParameters.Chart.LocalProjectiveEquivalence.LocalExistence

/-!
# The coordinate necessity of the projective difference

A local regular affine geodesic with any prescribed nonzero initial velocity
tests the diagonal value of the difference tensor. If the same curve can be
reparametrized as an affine geodesic of the second connection, the
coordinate chain rule makes this diagonal value tangent. The pointwise
symmetric bilinear criterion then supplies the unique covector.
-/

open Set
open MathLibrary.Geometry.ProjectiveConnections

namespace MathLibrary.Geometry.GeodesicParameters.Chart

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every regular affine-geodesic arc of the first coordinate connection has
a positive C² reparametrization near each marked time that is affine for
the second coordinate connection. -/
def LocallyReparametrizesAffineGeodesics (Γ Γhat : ContinuousChristoffel E) (U : Set E) : Prop :=
  ∀ (γ : ℝ → E) (I : Set ℝ) (t₀ : ℝ),
    IsOpen I → t₀ ∈ I → MapsTo γ I U → ContDiffOn ℝ 2 γ I →
    (∀ t ∈ I, deriv γ t ≠ 0 ∧ covariantAcceleration Γ.toChristoffel γ t = 0) →
    ∃ s₀ : ℝ, ∃ ε > 0, ∃ τ : ℝ → ℝ,
      let J := Ioo (s₀ - ε) (s₀ + ε)
      τ s₀ = t₀ ∧ MapsTo τ J I ∧ ContDiffOn ℝ 2 τ J ∧
        ∀ s ∈ J, 0 < deriv τ s ∧ covariantAcceleration Γhat.toChristoffel (γ ∘ τ) s = 0

/-- The bilinear field of Christoffel differences of the two coordinate connections. -/
def christoffelDifference (Γ Γhat : ContinuousChristoffel E) : Christoffel E :=
  fun p => Γhat.toChristoffel p - Γ.toChristoffel p

@[simp]
theorem christoffel_difference_apply (Γ Γhat : ContinuousChristoffel E) (p v w : E) :
    christoffelDifference Γ Γhat p v w = Γhat p v w - Γ p v w :=
  rfl

theorem chart_acceleration_difference (Γ Γhat : ContinuousChristoffel E) (γ : ℝ → E) (t : ℝ) :
    covariantAcceleration Γhat.toChristoffel γ t - covariantAcceleration Γ.toChristoffel γ t =
      christoffelDifference Γ Γhat (γ t) (deriv γ t) (deriv γ t) := by
  simp only [covariantAcceleration, continuous_christoffel_to_christoffel_apply,
    christoffel_difference_apply, add_sub_add_left_eq_sub]

/--
Math Workspace anchor: #h-05486124629eace5

The actual initial-value curve tests any nonzero tangent vector. A local
positive C² reparametrization forces the difference tensor on this vector
to have a tangential diagonal value.
-/
theorem difference_diagonal_tangent [FiniteDimensional ℝ E]
    (Γ Γhat : ContinuousChristoffel E) {U : Set E} (hU : IsOpen U)
    (hΓ : ContDiffOn ℝ 1 Γ U) (hpath : LocallyReparametrizesAffineGeodesics Γ Γhat U)
    {p v : E} (hp : p ∈ U) (hv : v ≠ 0) :
    ∃ c : ℝ, christoffelDifference Γ Γhat p v v = c • v := by
  obtain ⟨ε, hε, γ, hpos, hvel, hmap, hsmooth, hgeo⟩ :=
    exists_local_coordinate_geodesic Γ hU hΓ hp hv 0
  let I := Ioo (0 - ε) (0 + ε)
  have hI : IsOpen I := isOpen_Ioo
  have htI : 0 ∈ I := ⟨by linarith, by linarith⟩
  obtain ⟨s, δ, hδ, τ, hτ0, hτmap, hτsmooth, hτgeo⟩ :=
    hpath γ I 0 hI htI hmap hsmooth hgeo
  let J := Ioo (s - δ) (s + δ)
  have hJ : IsOpen J := isOpen_Ioo
  have hsJ : s ∈ J := ⟨by linarith, by linarith⟩
  have hγat : ContDiffAt ℝ 2 γ (τ s) := hsmooth.contDiffAt (hI.mem_nhds (hτmap hsJ))
  have hτat : ContDiffAt ℝ 2 τ s := hτsmooth.contDiffAt (hJ.mem_nhds hsJ)
  have htan := affine_reparametrization_forces_tangent Γhat.toChristoffel hγat hτat
    (hτgeo s hsJ).1.ne' (hτgeo s hsJ).2
  have hdiff := chart_acceleration_difference Γ Γhat γ 0
  rw [(hgeo 0 htI).2, sub_zero, hpos, hvel] at hdiff
  rw [hτ0, hvel] at htan
  exact ⟨_, hdiff.symm.trans htan⟩

/--
Math Workspace anchor: #h-05486124629eace5

The necessary coordinate conclusion for symmetric Christoffel fields:
at every point in the open chart the difference tensor is of projective
form for a unique covector. This is a pointwise statement.
-/
theorem projective_difference_of_local_reparametrization [FiniteDimensional ℝ E]
    (Γ Γhat : ContinuousChristoffel E) {U : Set E} (hU : IsOpen U)
    (hΓ : ContDiffOn ℝ 1 Γ U)
    (hΓsym : ∀ p ∈ U, ∀ v w, Γ p v w = Γ p w v)
    (hΓhatsym : ∀ p ∈ U, ∀ v w, Γhat p v w = Γhat p w v)
    (hpath : LocallyReparametrizesAffineGeodesics Γ Γhat U) {p : E} (hp : p ∈ U) :
    ∃! α : E →ₗ[ℝ] ℝ, christoffelDifference Γ Γhat p = projectiveForm α := by
  have hsymmetric (v w : E) :
      christoffelDifference Γ Γhat p v w = christoffelDifference Γ Γhat p w v := by
    rw [christoffel_difference_apply, christoffel_difference_apply,
      hΓsym p hp v w, hΓhatsym p hp v w]
  obtain ⟨α, hα, huniq⟩ :=
    (projective_bilinear_iff (christoffelDifference Γ Γhat p) hsymmetric).mp
      (fun _ hv => difference_diagonal_tangent Γ Γhat hU hΓ hpath hp hv)
  refine ⟨α, ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    rw [hα, projectiveForm_apply]
  · intro β hβ
    apply huniq
    intro v w
    rw [hβ, projectiveForm_apply]

end MathLibrary.Geometry.GeodesicParameters.Chart
