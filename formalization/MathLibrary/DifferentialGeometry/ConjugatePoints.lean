import MathLibrary.DifferentialGeometry.HyperbolicJacobi

namespace MathLibrary.DifferentialGeometry.ConjugatePoints
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.JacobiFields
open MathLibrary.DifferentialGeometry.FlatJacobi
open MathLibrary.DifferentialGeometry.HyperbolicJacobi
open MathLibrary.DifferentialGeometry.CurvatureExamples

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U] {I : Opens ℝ}

/-- Nonzero means a genuine along-curve field is nonzero at some actual
time, not that an arbitrary extension of its coordinate function is
nonzero outside the parameter interval. -/
def NonzeroAlong {γ : C1Curve U I} (Y : SmoothAlongField γ) : Prop :=
  ∃ t : I, Y.toFun t ≠ 0

theorem nonzeroAlong_iff_not_zero {γ : C1Curve U I} (Y : SmoothAlongField γ) :
    NonzeroAlong Y ↔ ¬ ∀ t : I, Y.toFun t=0 := by
  classical
  simp [NonzeroAlong]

/-- Math Workspace anchor: h-d04413d6a1c9b0c5
Definition 11.5, along an actual affinely parametrized geodesic: two
ordered actual times have a nonzero genuine Jacobi field vanishing at both.
There is no requirement that the points be distinct or that the geodesic
segment minimize distance. -/
def ConjugateAlong (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (t₁ t₂ : I) : Prop :=
  (t₁:ℝ)<t₂ ∧ ∃ Y : JacobiField g γ hg,
    NonzeroAlong Y.val ∧ Y.val.toFun t₁=0 ∧ Y.val.toFun t₂=0

theorem conjugateAlong_iff (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (t₁ t₂ : I) :
    ConjugateAlong g γ hg t₁ t₂ ↔ (t₁:ℝ)<t₂ ∧
      ∃ Y : SmoothAlongField γ.toC1Curve, IsJacobi g γ hg Y ∧ NonzeroAlong Y ∧
        Y.toFun t₁=0 ∧ Y.toFun t₂=0 := by
  constructor
  · rintro ⟨ht,Y,hn,h₁,h₂⟩
    exact ⟨ht,Y.val,Y.property,hn,h₁,h₂⟩
  · rintro ⟨ht,Y,hY,hn,h₁,h₂⟩
    exact ⟨ht,⟨Y,hY⟩,hn,h₁,h₂⟩

theorem conjugateAlong_lt (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (t₁ t₂ : I) (h : ConjugateAlong g γ hg t₁ t₂) : (t₁:ℝ)<t₂ := h.1

theorem conjugateAlong_irrefl (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ) (t : I) :
    ¬ ConjugateAlong g γ hg t t := fun h => (lt_irrefl (t:ℝ)) h.1

theorem not_conjugateAlong_iff (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    {t₁ t₂ : I} (ht : (t₁:ℝ)<t₂) :
    ¬ ConjugateAlong g γ hg t₁ t₂ ↔
      ∀ Y : SmoothAlongField γ.toC1Curve, IsJacobi g γ hg Y →
        Y.toFun t₁=0 → Y.toFun t₂=0 → ∀ t : I, Y.toFun t=0 := by
  classical
  rw [conjugateAlong_iff]
  simp only [ht,true_and,not_exists,not_and,nonzeroAlong_iff_not_zero]
  constructor
  · intro H Y hY h₁ h₂
    by_contra hn
    exact H Y hY hn h₁ h₂
  · intro H Y hY hn h₁ h₂
    exact hn (H Y hY h₁ h₂)

/-- Every actual Jacobi field on a Euclidean affine geodesic with two
distinct zero times is the zero field, by its proved affine components. -/
theorem flat_no_conjugate (γ : C2Curve (flatDomain n) allTime)
    (hg : IsGeodesic (flatMetric n) γ) (t₁ t₂ : ↥allTime) :
    ¬ ConjugateAlong (flatMetric n) γ hg t₁ t₂ := by
  intro H
  have ht := H.1
  apply (not_conjugateAlong_iff (flatMetric n) γ hg ht).mpr _ H
  intro Y hY h₁ h₂ t
  apply (tangentBasis (point γ.toC1Curve t)).repr.injective
  ext k
  rw [← alongCoord_read,map_zero,Finsupp.zero_apply]
  have hzero (t : ↥allTime) (h : Y.toFun t=0) :
      alongCoord γ.toC1Curve Y.toFun k t=0 := by
    rw [alongCoord_read,h,map_zero,Finsupp.zero_apply]
  have hA := flat_jacobi_affine γ hg Y hY t₁ k
  have hB := flat_jacobi_affine γ hg Y hY t₂ k
  rw [hzero t₁ h₁] at hA
  rw [hzero t₂ h₂] at hB
  have hD : alongCoord γ.toC1Curve
      (covSmooth (leviCivita (flatMetric n)) γ.toC1Curve (geodesic_smooth _ γ hg) Y).toFun k 0=0 := by
    have hh : ((t₂:ℝ)-t₁)*alongCoord γ.toC1Curve
      (covSmooth (leviCivita (flatMetric n)) γ.toC1Curve (geodesic_smooth _ γ hg) Y).toFun k 0=0 := by
      linarith
    exact (mul_eq_zero.mp hh).resolve_left (sub_pos.mpr ht).ne'
  rw [hD,mul_zero,add_zero] at hA
  rw [flat_jacobi_affine γ hg Y hY t k,hA.symm,hD,mul_zero,add_zero]

/-- The just proved actual hyperbolic nonconjugacy is precisely
nonconjugacy in the new definition, not a separate weaker property. -/
theorem hyper_no_conjugate (t : ↥allTime) (ht : 0<(t:ℝ)) :
    ¬ ConjugateAlong hyperLogMetric hyperLine hyperLine_geodesic zeroTime t := by
  apply (not_conjugateAlong_iff _ _ _ (show (zeroTime:ℝ)<t from ht)).mpr
  intro Y hY h₀ h₁ r
  exact hyper_no_positive_conjugate Y hY h₀ t ht h₁ r

end
end MathLibrary.DifferentialGeometry.ConjugatePoints
