import MathLibrary.DifferentialGeometry.TangentialJacobi
import MathLibrary.DifferentialGeometry.GeodesicSpeed

namespace MathLibrary.DifferentialGeometry.JacobiPairing
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.ConnectionCurvature
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.GeodesicSpeed
open MathLibrary.DifferentialGeometry.JacobiFields

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U] {I : Opens ℝ}

/-- Actual metric pairing of two genuine along-curve sections. -/
def alongPairing (g : Metric U) (γ : C1Curve U I) (Y Z : SmoothAlongField γ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, alongScalar γ (metricCoeff (metricTensor g) i j) t *
    alongCoord γ Y.toFun i t * alongCoord γ Z.toFun j t

/-- A frozen representative at a single point: derivatives in the time
direction are handled separately, not by differentiating this constant. -/
def frozenField (γ : C1Curve U I) (Y : SmoothAlongField γ) (t : I) : CoordinateConnection.Field U :=
  fun k => realScalar (alongCoord γ Y.toFun k t)

def frozenDerivative (γ : C1Curve U I) (Y : SmoothAlongField γ) (t : I) : CoordinateConnection.Field U :=
  fun k => realScalar (deriv (alongCoord γ Y.toFun k) t)

theorem frozenField_actual (γ : C1Curve U I) (Y : SmoothAlongField γ) (t : I) :
    realize (frozenField γ Y t) (point γ t) = Y.toFun t := by
  apply (tangentBasis (point γ t)).repr.injective
  ext k
  rw [realize_coordinate,frozenField,realScalar_apply,alongCoord_read]

theorem alongPairing_actual (g : Metric U) (γ : C1Curve U I) (Y Z : SmoothAlongField γ) (t : I) :
    alongPairing g γ Y Z t = g.bilinear (point γ t) (Y.toFun t) (Z.toFun t) := by
  rw [← frozenField_actual γ Y t,← frozenField_actual γ Z t]
  change _ = (metricTensor g).bilinear (point γ t)
    (realize (frozenField γ Y t) (point γ t)) (realize (frozenField γ Z t) (point γ t))
  rw [← pairing_actual,pairing_components]
  simp only [alongPairing,alongScalar_value,frozenField,realScalar_apply]

theorem alongPairing_smooth (g : Metric U) (γ : C1Curve U I) (hγ : ContDiffOn ℝ ∞ γ.x I)
    (Y Z : SmoothAlongField γ) : ContDiffOn ℝ ∞ (alongPairing g γ Y Z) I := by
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  exact ((smoothAlongScalar γ hγ (metricCoeff (metricTensor g) i j)).mul (Y.smooth i)).mul (Z.smooth j)

theorem frozenField_direction (γ : C1Curve U I) (Y : SmoothAlongField γ) (t : I)
    (X : CoordinateConnection.Field U) (k : Fin n) :
    direction X (frozenField γ Y t k)=0 := by
  rw [frozenField,direction_const]

theorem covSmooth_frozen (c : Connection U) (γ : C1Curve U I) (hγ : ContDiffOn ℝ ∞ γ.x I)
    (Y : SmoothAlongField γ) (t : I) :
    (covSmooth c γ hγ Y).toFun t =
      realize (frozenDerivative γ Y t + c.nabla (velocityField γ t) (frozenField γ Y t)) (point γ t) := by
  apply (tangentBasis (point γ t)).repr.injective
  ext k
  rw [← alongCoord_read,covSmooth_reading,realize_coordinate]
  unfold smoothCovComponent
  simp only [alongScalar_value]
  change _ = frozenDerivative γ Y t k (point γ t) +
    c.nabla (velocityField γ t) (frozenField γ Y t) k (point γ t)
  rw [frozenDerivative,realScalar_apply,nabla_formula]
  change _ = _ + (ContMDiffMap.evalRingHom (point γ t))
    (direction (velocityField γ t) (frozenField γ Y t k) +
      ∑ i, ∑ j, velocityField γ t i * frozenField γ Y t j * coefficients c k i j)
  rw [frozenField_direction]
  simp only [zero_add,map_sum,map_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change _ = velocityField γ t i (point γ t) * frozenField γ Y t j (point γ t) * coefficients c k i j (point γ t)
  rw [velocityField,frozenField,realScalar_apply,realScalar_apply]
  ring

theorem frozenPairing_spatial (g : Metric U) (γ : C1Curve U I)
    (Y Z : SmoothAlongField γ) (t : I) :
    direction (velocityField γ t)
      (pairing (metricTensor g) (frozenField γ Y t) (frozenField γ Z t)) (point γ t) =
    ∑ i, ∑ j, (∑ l, deriv γ.x t l * partialD l (metricCoeff (metricTensor g) i j) (point γ t)) *
      alongCoord γ Y.toFun i t * alongCoord γ Z.toFun j t := by
  rw [pairing,direction_sum]
  simp only [direction_sum,direction_mul,frozenField_direction,mul_zero,add_zero]
  change (ContMDiffMap.evalRingHom (point γ t)) (∑ i, ∑ j, _) = _
  simp only [map_sum,map_mul,direction]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (∑ l, velocityField γ t l (point γ t) *
    partialD l (metricCoeff (metricTensor g) i j) (point γ t)) *
    frozenField γ Y t i (point γ t) * frozenField γ Z t j (point γ t) = _
  simp only [velocityField,frozenField,realScalar_apply]

theorem alongPairing_frozen_derivative (g : Metric U) (γ : C1Curve U I)
    (Y Z : SmoothAlongField γ) (t : I) :
    HasDerivAt (alongPairing g γ Y Z)
      (direction (velocityField γ t)
        (pairing (metricTensor g) (frozenField γ Y t) (frozenField γ Z t)) (point γ t) +
       pairing (metricTensor g) (frozenDerivative γ Y t) (frozenField γ Z t) (point γ t) +
       pairing (metricTensor g) (frozenField γ Y t) (frozenDerivative γ Z t) (point γ t)) t := by
  have hY (i : Fin n) := (((Y.smooth i).contDiffAt (I.isOpen.mem_nhds t.property)).differentiableAt (by simp)).hasDerivAt
  have hZ (i : Fin n) := (((Z.smooth i).contDiffAt (I.isOpen.mem_nhds t.property)).differentiableAt (by simp)).hasDerivAt
  have H : HasDerivAt (alongPairing g γ Y Z)
    (∑ i, ∑ j, (((∑ l, deriv γ.x t l * partialD l (metricCoeff (metricTensor g) i j) (point γ t)) *
      alongCoord γ Y.toFun i t + alongScalar γ (metricCoeff (metricTensor g) i j) t *
      deriv (alongCoord γ Y.toFun i) t) * alongCoord γ Z.toFun j t +
      alongScalar γ (metricCoeff (metricTensor g) i j) t * alongCoord γ Y.toFun i t *
      deriv (alongCoord γ Z.toFun j) t)) t :=
    HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ =>
      ((alongScalar_deriv γ (metricCoeff (metricTensor g) i j) t).mul (hY i)).mul (hZ j)))
  convert H using 1
  rw [frozenPairing_spatial,pairing_components,pairing_components]
  simp only [alongScalar_value,frozenField,frozenDerivative,realScalar_apply,add_mul,Finset.sum_add_distrib]

/-- Real metric compatibility along the original smooth curve: neither
section must extend to a field on the neighborhood of its image. -/
theorem alongPairing_derivative (g : Metric U) (γ : C1Curve U I) (hγ : ContDiffOn ℝ ∞ γ.x I)
    (Y Z : SmoothAlongField γ) (t : I) :
    HasDerivAt (alongPairing g γ Y Z)
      (g.bilinear (point γ t) ((covSmooth (leviCivita g) γ hγ Y).toFun t) (Z.toFun t) +
       g.bilinear (point γ t) (Y.toFun t) ((covSmooth (leviCivita g) γ hγ Z).toFun t)) t := by
  let c := leviCivita g
  let p := point γ t
  let V := velocityField γ t
  let A := frozenField γ Y t
  let B := frozenField γ Z t
  let dA := frozenDerivative γ Y t
  let dB := frozenDerivative γ Z t
  have H := alongPairing_frozen_derivative g γ Y Z t
  have hc := (leviCivita_properties g).2 V A B
  change direction V (pairing (metricTensor g) A B) =
    pairing (metricTensor g) (c.nabla V A) B+pairing (metricTensor g) A (c.nabla V B) at hc
  change HasDerivAt (alongPairing g γ Y Z)
    (direction V (pairing (metricTensor g) A B) p +
      pairing (metricTensor g) dA B p + pairing (metricTensor g) A dB p) t at H
  rw [hc] at H
  rw [covSmooth_frozen,covSmooth_frozen,← frozenField_actual γ Y t,← frozenField_actual γ Z t]
  change HasDerivAt (alongPairing g γ Y Z)
    ((metricTensor g).bilinear p (realize (dA+c.nabla V A) p) (realize B p) +
      (metricTensor g).bilinear p (realize A p) (realize (dB+c.nabla V B) p)) t
  rw [← pairing_actual,← pairing_actual,pairing_add_left,pairing_add_right]
  convert H using 1
  simp only [ContMDiffMap.coe_add,Pi.add_apply]
  ring


/-- Actual scalar t↦g(Y,γ̇), and not a coefficient in a merely formal basis. -/
def tangentProjection (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (Y : SmoothAlongField γ.toC1Curve) : ℝ → ℝ :=
  alongPairing g γ.toC1Curve Y (smoothVelocity g γ hg)

theorem tangentProjection_actual (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (Y : SmoothAlongField γ.toC1Curve) (t : I) :
    tangentProjection g γ hg Y t =
    g.bilinear (point γ.toC1Curve t) (Y.toFun t) (curveVelocity γ.toC1Curve t) := by
  rw [tangentProjection,alongPairing_actual,smoothVelocity_actual]

theorem tangentProjection_smooth (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (Y : SmoothAlongField γ.toC1Curve) :
    ContDiffOn ℝ ∞ (tangentProjection g γ hg Y) I :=
  alongPairing_smooth g γ.toC1Curve (geodesic_smooth g γ hg) Y _

theorem tangentProjection_hasDeriv (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (Y : SmoothAlongField γ.toC1Curve) (t : I) :
    HasDerivAt (tangentProjection g γ hg Y)
      (g.bilinear (point γ.toC1Curve t)
        ((covSmooth (leviCivita g) γ.toC1Curve (geodesic_smooth g γ hg) Y).toFun t)
        (curveVelocity γ.toC1Curve t)) t := by
  have h := alongPairing_derivative g γ.toC1Curve (geodesic_smooth g γ hg) Y
    (smoothVelocity g γ hg) t
  rw [smoothVelocity_actual,smoothVelocity_parallel,LinearMap.map_zero,add_zero] at h
  exact h

theorem tangentProjection_derivative (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (Y : SmoothAlongField γ.toC1Curve) (t : I) :
    deriv (tangentProjection g γ hg Y) t =
    tangentProjection g γ hg (covSmooth (leviCivita g) γ.toC1Curve (geodesic_smooth g γ hg) Y) t := by
  rw [tangentProjection_actual]
  exact (tangentProjection_hasDeriv g γ hg Y t).deriv

theorem curvature_pair_same_zero (g : Metric U) (p : U) (v w : Tangent (Euclidean n) p) :
    g.bilinear p (curvatureAt (leviCivita g) p v w w) w=0 := by
  have h := curvature4_last_skew g p v w w w
  change g.bilinear p (curvatureAt (leviCivita g) p v w w) w =
    -g.bilinear p (curvatureAt (leviCivita g) p v w w) w at h
  linarith

theorem tangentProjection_second_zero (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (Y : SmoothAlongField γ.toC1Curve) (hY : IsJacobi g γ hg Y) (t : I) :
    deriv (deriv (tangentProjection g γ hg Y)) t=0 := by
  let Z := covSmooth (leviCivita g) γ.toC1Curve (geodesic_smooth g γ hg) Y
  have he : deriv (tangentProjection g γ hg Y) =ᶠ[𝓝 (t:ℝ)] tangentProjection g γ hg Z := by
    filter_upwards [I.isOpen.mem_nhds t.property] with r hr
    exact tangentProjection_derivative g γ hg Y ⟨r,hr⟩
  rw [he.deriv_eq,(tangentProjection_hasDeriv g γ hg Z t).deriv]
  have H := hY t
  change (covSmooth (leviCivita g) γ.toC1Curve (geodesic_smooth g γ hg) Z).toFun t +
    curvatureAt (leviCivita g) (point γ.toC1Curve t) (Y.toFun t)
      (curveVelocity γ.toC1Curve t) (curveVelocity γ.toC1Curve t) = 0 at H
  rw [eq_neg_of_add_eq_zero_left H,map_neg,LinearMap.neg_apply,curvature_pair_same_zero,neg_zero]

/-- Math Workspace anchor: h-53a63967f0bc8c2c
On a genuine connected open time interval, the actual metric component
of any Jacobi field along a geodesic is affine, including the required
unit-speed case. Its affine coefficients are precisely the actual
initial metric pairings. -/
theorem tangentProjection_affine (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (hI : (I:Set ℝ).OrdConnected) (Y : SmoothAlongField γ.toC1Curve) (hY : IsJacobi g γ hg Y)
    (t₀ t : I) :
    tangentProjection g γ hg Y t =
      g.bilinear (point γ.toC1Curve t₀) (Y.toFun t₀) (curveVelocity γ.toC1Curve t₀) +
      ((t:ℝ)-t₀) * g.bilinear (point γ.toC1Curve t₀)
        ((covSmooth (leviCivita g) γ.toC1Curve (geodesic_smooth g γ hg) Y).toFun t₀)
        (curveVelocity γ.toC1Curve t₀) := by
  let f := tangentProjection g γ hg Y
  have hf := tangentProjection_smooth g γ hg Y
  have hD : ∀ r∈I, deriv f r = deriv f t₀ := by
    have hdiff : DifferentiableOn ℝ (deriv f) I :=
      (hf.deriv_of_isOpen I.isOpen (show (∞:WithTop ℕ∞)+1≤∞ by simp)).differentiableOn (by simp)
    obtain ⟨c,hc⟩ := I.isOpen.exists_is_const_of_deriv_eq_zero hI.isPreconnected hdiff
      (fun r hr => tangentProjection_second_zero g γ hg Y hY ⟨r,hr⟩)
    intro r hr
    rw [hc r hr,hc t₀ t₀.property]
  have hL (r : ℝ) : HasDerivAt (fun r => f t₀+(r-t₀)*deriv f t₀) (deriv f t₀) r := by
    convert (hasDerivAt_const r (f t₀)).add (((hasDerivAt_id' r).sub_const (t₀:ℝ)).mul_const (deriv f t₀)) using 1
    ring
  have HH := I.isOpen.eqOn_of_deriv_eq hI.isPreconnected (hf.differentiableOn (by simp))
    (fun r _ => (hL r).differentiableAt.differentiableWithinAt)
    (fun r hr => by rw [hD r hr,(hL r).deriv]) t₀.property (by simp [f]) t.property
  change f t = f t₀+((t:ℝ)-t₀)*deriv f t₀ at HH
  rw [show f t₀ = _ from tangentProjection_actual g γ hg Y t₀,
    show deriv f t₀ = _ from (tangentProjection_hasDeriv g γ hg Y t₀).deriv] at HH
  exact HH

theorem tangentProjection_zero_iff (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (hI : (I:Set ℝ).OrdConnected) (Y : SmoothAlongField γ.toC1Curve) (hY : IsJacobi g γ hg Y)
    (t₀ : I) :
    (∀ t : I, g.bilinear (point γ.toC1Curve t) (Y.toFun t) (curveVelocity γ.toC1Curve t)=0) ↔
    g.bilinear (point γ.toC1Curve t₀) (Y.toFun t₀) (curveVelocity γ.toC1Curve t₀)=0 ∧
    g.bilinear (point γ.toC1Curve t₀)
      ((covSmooth (leviCivita g) γ.toC1Curve (geodesic_smooth g γ hg) Y).toFun t₀)
      (curveVelocity γ.toC1Curve t₀)=0 := by
  constructor
  · intro H
    refine ⟨H t₀,?_⟩
    have he : tangentProjection g γ hg Y =ᶠ[𝓝 (t₀:ℝ)] (fun _ => (0:ℝ)) := by
      filter_upwards [I.isOpen.mem_nhds t₀.property] with t ht
      rw [tangentProjection_actual g γ hg Y ⟨t,ht⟩]
      exact H ⟨t,ht⟩
    rw [← (tangentProjection_hasDeriv g γ hg Y t₀).deriv,he.deriv_eq,deriv_const]
  · rintro ⟨h0,h1⟩ t
    rw [← tangentProjection_actual g γ hg Y t,tangentProjection_affine g γ hg hI Y hY t₀ t,
      h0,h1,mul_zero,add_zero]

end
end MathLibrary.DifferentialGeometry.JacobiPairing
