import MathLibrary.Geometry.GeodesicParameters.Chart.LocalProjectiveEquivalence.Necessity
import MathLibrary.Geometry.GeodesicParameters.Chart.LocalProjectiveEquivalence.Sufficiency

/-!
# Local reparametrization of the same coordinate arc

The normalized sufficient clock gives an open local inverse. Restricting
the original time to a small convex interval and the inverse clock to a
small open interval produces the same-arc property used by coordinate
necessity.
-/

open Set
open scoped ContDiff Topology

namespace MathLibrary.Geometry.GeodesicParameters.Chart

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/--
Math Workspace anchor: #h-9ee9802ef8d48968

A smooth projective change of Christoffel coefficients on the open
coordinate domain gives the same-arc local reparametrization property
in the forward direction. The input arc may have any open time domain.
-/
theorem locally_reparametrizes_of_projective_change (Γ Γhat : ContinuousChristoffel E)
    (α : E → E →L[ℝ] ℝ) {U : Set E} (hα : ContDiffOn ℝ ∞ α U)
    (hchange : EqOn Γhat.toChristoffel (projectivelyChanged Γ.toChristoffel α) U) :
    LocallyReparametrizesAffineGeodesics Γ Γhat U := by
  intro γ I t₀ hI ht₀ hchart hγ hgeo
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds ht₀)
  let I₀ := Metric.ball t₀ δ
  have hI₀ : IsOpen I₀ := Metric.isOpen_ball
  have hconv : Convex ℝ I₀ := convex_ball _ _
  have htI₀ : t₀ ∈ I₀ := Metric.mem_ball_self hδ
  have hchart₀ : MapsTo γ I₀ U := hchart.mono_left hsmall
  obtain ⟨e, _, he₀, hesource, _, _, _, _, hInvC, _, hpath, hparams⟩ :=
    projective_sufficient_in_chart Γ.toChristoffel α (s₀ := 0) (r₀ := 1)
      hI₀ hconv htI₀ hα (hγ.mono hsmall) hchart₀
      (fun t ht => (hgeo t (hsmall ht)).1) (fun t ht => (hgeo t (hsmall ht)).2) zero_lt_one
  let s₀ := e t₀
  have hs₀ : s₀ ∈ e.target := e.map_source he₀
  obtain ⟨ε, hε, htarget⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds hs₀)
  rw [Real.ball_eq_Ioo] at htarget
  refine ⟨s₀, ε, hε, e.symm, e.left_inv he₀, ?_, hInvC.mono htarget, ?_⟩
  · intro s hs
    exact hsmall (hesource (e.map_target (htarget hs)))
  · intro s hs
    have hs' := htarget hs
    refine ⟨(hparams s hs').1, ?_⟩
    unfold covariantAcceleration
    rw [hchange (hpath hs')]
    exact (hparams s hs').2.2

private theorem projective_form_neg (a : E →L[ℝ] ℝ) :
    ProjectiveConnections.projectiveForm (-a).toLinearMap =
      -ProjectiveConnections.projectiveForm a.toLinearMap := by
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  simp only [ProjectiveConnections.projectiveForm_apply, LinearMap.neg_apply]
  change (-a) v • w + (-a) w • v = -(a v • w + a w • v)
  simp only [ContinuousLinearMap.neg_apply, neg_smul, neg_add]

/-- Reversing a pointwise projective change reverses its covector field. -/
theorem projective_change_reverse (Γ Γhat : Christoffel E) (α : E → E →L[ℝ] ℝ)
    {U : Set E} (hchange : EqOn Γhat (projectivelyChanged Γ α) U) :
    EqOn Γ (projectivelyChanged Γhat (fun x => -α x)) U := by
  intro x hx
  change Γ x = Γhat x + ProjectiveConnections.projectiveForm (-(α x)).toLinearMap
  rw [projective_form_neg, hchange hx]
  change Γ x = Γ x + ProjectiveConnections.projectiveForm (α x).toLinearMap +
    (-ProjectiveConnections.projectiveForm (α x).toLinearMap)
  rw [add_neg_cancel_right]

/--
Math Workspace anchor: #h-9ee9802ef8d48968

The local same-arc reparametrization property holds in both directions
for a smooth projective change, using the negative covector in reverse.
-/
theorem locally_reparametrizes_both_ways_of_projective_change
    (Γ Γhat : ContinuousChristoffel E) (α : E → E →L[ℝ] ℝ) {U : Set E}
    (hα : ContDiffOn ℝ ∞ α U)
    (hchange : EqOn Γhat.toChristoffel (projectivelyChanged Γ.toChristoffel α) U) :
    LocallyReparametrizesAffineGeodesics Γ Γhat U ∧ LocallyReparametrizesAffineGeodesics Γhat Γ U :=
  ⟨locally_reparametrizes_of_projective_change Γ Γhat α hα hchange,
    locally_reparametrizes_of_projective_change Γhat Γ (fun x => -α x) hα.neg
      (projective_change_reverse Γ.toChristoffel Γhat.toChristoffel α hchange)⟩

end MathLibrary.Geometry.GeodesicParameters.Chart
