import MathLibrary.DifferentialGeometry.GeodesicReparam
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace MathLibrary.DifferentialGeometry.GeodesicPlaneExamples
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.ConnectionExamples hiding J
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.GeodesicSpeed
open MathLibrary.DifferentialGeometry.GeodesicReparam

noncomputable section
variable {I J : Opens ℝ}

@[simp] theorem point_x (x y : ℝ) : planePoint x y 0 = x := by simp [planePoint,planeSingle]
@[simp] theorem point_y (x y : ℝ) : planePoint x y 1 = y := by simp [planePoint,planeSingle]

/-- Actual Euclidean plane curve carried by two actual C² scalar functions. -/
def planeCurve (I : Opens ℝ) (x y : ℝ → ℝ)
    (hx : ContDiffOn ℝ 2 x I) (hy : ContDiffOn ℝ 2 y I) : C2Curve wholeDomain I where
  x t := planePoint (x t) (y t)
  maps := by intro t _; simp [wholeDomain]
  c1 := ((hx.smul contDiffOn_const).add (hy.smul contDiffOn_const)).of_le (by norm_num)
  c2 := (hx.smul contDiffOn_const).add (hy.smul contDiffOn_const)

theorem plane_hasDeriv {x y : ℝ → ℝ} {u v t : ℝ}
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun r => planePoint (x r) (y r)) (planePoint u v) t :=
  (hx.smul_const (planeSingle 0 1)).add (hy.smul_const (planeSingle 1 1))

/-- The actual Euclidean Cartesian Levi-Civita connection has all of its
coefficients zero, directly reusing the genuine construction in Chapter 8. -/
theorem whole_christoffel_zero (k i j : Fin 2) : christoffel wholeMetric k i j = 0 := by
  rw [← leviCivita_coefficients,← D_leviCivita,D_coeff]
  rfl

theorem whole_equation (γ : C2Curve wholeDomain I) (t : ↥I) (k : Fin 2) :
    equationValue wholeMetric γ t k = deriv (fun r => deriv γ.x r k) t := by
  simp [equationValue,whole_christoffel_zero]

/-- The actual covariant acceleration's Cartesian coordinate is precisely
the genuine ordinary second Cartesian derivative. -/
theorem whole_covAcceleration (γ : C2Curve wholeDomain I) (t : ↥I) (k : Fin 2) :
    coordinateLinearEquiv coordinates_mem (coordinates_source (point γ.toC1Curve t))
      (covDerivative (leviCivita wholeMetric) γ.toC1Curve (velocityAlong γ) t) k =
      deriv (fun r => deriv γ.x r k) t := by
  rw [← tangent_reading,velocityAlong,covDerivative_formula,leviCivita_coefficients]
  simp [whole_christoffel_zero]

def positiveTime : Opens ℝ := ⟨Ioi 0,isOpen_Ioi⟩

/-- The actual ray of the Euclidean plane (t,0), t>0. -/
def ray : C2Curve wholeDomain positiveTime :=
  planeCurve positiveTime id (fun _ => 0) contDiff_id.contDiffOn contDiffOn_const

theorem ray_velocity (t : ℝ) : deriv ray.x t = planePoint 1 0 :=
  (plane_hasDeriv (hasDerivAt_id t) (hasDerivAt_const t (0:ℝ))).deriv

theorem ray_second (t : ℝ) (k : Fin 2) : deriv (fun r => deriv ray.x r k) t = 0 := by
  simp only [ray_velocity,deriv_const]

theorem ray_geodesic : IsGeodesic wholeMetric ray := by
  rw [geodesic_iff_equationValue]
  intro t k
  rw [whole_equation,ray_second]

/-- Actual square time map of the strictly positive real half-line. -/
def squareTime : TimeMap positiveTime positiveTime where
  f s := s^2
  maps := by
    intro s hs
    change 0<s at hs
    change 0<s^2
    exact sq_pos_of_pos hs
  c2 := (contDiff_id.pow 2).contDiffOn

theorem square_smooth : ContDiffOn ℝ ∞ squareTime.f positiveTime :=
  (contDiff_id.pow 2).contDiffOn

theorem square_increasing : StrictMonoOn squareTime.f (positiveTime:Set ℝ) := by
  intro s hs t ht hst
  change 0<s at hs
  change 0<t at ht
  change s^2<t^2
  nlinarith [mul_pos (sub_pos.mpr hst) (add_pos hs ht)]

theorem square_bijective : BijOn squareTime.f (positiveTime:Set ℝ) positiveTime := by
  refine ⟨squareTime.maps,square_increasing.injOn,?_⟩
  intro t ht
  exact ⟨Real.sqrt t,Real.sqrt_pos.2 ht,Real.sq_sqrt (le_of_lt ht)⟩

theorem square_inverse : InvOn Real.sqrt squareTime.f (positiveTime:Set ℝ) positiveTime := by
  constructor
  · intro s hs
    exact Real.sqrt_sq (le_of_lt hs)
  · intro t ht
    exact Real.sq_sqrt (le_of_lt ht)

theorem square_inverse_smooth : ContDiffOn ℝ ∞ Real.sqrt positiveTime := by
  intro t ht
  exact (Real.contDiffAt_sqrt (ne_of_gt ht)).contDiffWithinAt

theorem square_same_route :
    (reparam ray squareTime).x '' (positiveTime:Set ℝ) = ray.x '' (positiveTime:Set ℝ) := by
  ext p
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨squareTime.f s,squareTime.maps hs,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨s,hs,he⟩ := square_bijective.2.2 ht
    exact ⟨s,hs,congrArg ray.x he⟩

theorem square_ray_value (s : ℝ) : (reparam ray squareTime).x s = planePoint (s^2) 0 := rfl

theorem square_ray_velocity (s : ℝ) :
    deriv (reparam ray squareTime).x s = planePoint (2*s) 0 := by
  have H : HasDerivAt (fun r : ℝ => r^2) (2*s) s := by simpa using hasDerivAt_pow 2 s
  exact (plane_hasDeriv H (hasDerivAt_const s (0:ℝ))).deriv

theorem square_ray_second (s : ℝ) (k : Fin 2) :
    deriv (fun r => deriv (reparam ray squareTime).x r k) s = planePoint 2 0 k := by
  simp only [square_ray_velocity]
  fin_cases k
  · change deriv (fun r => planePoint (2*r) 0 0) s = _
    simp only [point_x]
    simpa using ((hasDerivAt_id' s).const_mul (2:ℝ)).deriv
  · change deriv (fun r => planePoint (2*r) 0 1) s = _
    simp [point_y,deriv_const]

/-- Math Workspace anchor: h-66c4b0d5ba746c69
Same genuine ray and orientation, but the non-affine square time law has
actual constant Cartesian acceleration (2,0), so is not a geodesic. -/
theorem square_ray_not_geodesic : ¬ IsGeodesic wholeMetric (reparam ray squareTime) := by
  intro h
  have H := (geodesic_iff_equationValue wholeMetric (reparam ray squareTime)).mp h
    ⟨1,by change (0:ℝ)<1; norm_num⟩ 0
  rw [whole_equation,square_ray_second,point_x] at H
  norm_num at H

def realTime : Opens ℝ := ⊤

/-- The genuine unit circle path in actual Euclidean Cartesian coordinates. -/
def unitCircle : C2Curve wholeDomain realTime :=
  planeCurve realTime Real.cos Real.sin Real.contDiff_cos.contDiffOn Real.contDiff_sin.contDiffOn

def circleVelocity (t : ℝ) : Plane := planePoint (-Real.sin t) (Real.cos t)

theorem unitCircle_velocity (t : ℝ) : deriv unitCircle.x t = circleVelocity t :=
  (plane_hasDeriv (Real.hasDerivAt_cos t) (Real.hasDerivAt_sin t)).deriv

theorem unitCircle_second (t : ℝ) (k : Fin 2) :
    deriv (fun r => deriv unitCircle.x r k) t = -unitCircle.x t k := by
  simp only [unitCircle_velocity,circleVelocity]
  fin_cases k
  · change deriv (fun r => planePoint (-Real.sin r) (Real.cos r) 0) t =
      -planePoint (Real.cos t) (Real.sin t) 0
    simp only [point_x]
    exact (Real.hasDerivAt_sin t).neg.deriv
  · change deriv (fun r => planePoint (-Real.sin r) (Real.cos r) 1) t =
      -planePoint (Real.cos t) (Real.sin t) 1
    simp only [point_y]
    exact (Real.hasDerivAt_cos t).deriv

theorem unitCircle_squared_speed (t : ↥realTime) :
    speedSquared wholeMetric unitCircle.toC1Curve t = 1 := by
  simp only [speedSquared,alongScalar_value,whole_metric_coeff,unitCircle_velocity,circleVelocity]
  simp [Fin.sum_univ_two]
  nlinarith [Real.sin_sq_add_cos_sq (t:ℝ)]

/-- Math Workspace anchor: h-b863794a93bdd9f0
The true intrinsic speed of the actual unit circle path, not just a
postulated unit-speed parametrization. -/
theorem unitCircle_speed (t : ↥realTime) : speed wholeMetric unitCircle.toC1Curve t = 1 := by
  rw [speed,unitCircle_squared_speed,Real.sqrt_one]

/-- Actual unit circle position and actual ambient velocity are orthogonal,
and position is a unit vector, in the actual Cartesian Euclidean dot product. -/
theorem circle_orthogonal (t : ℝ) :
    (∑ i : Fin 2, unitCircle.x t i * circleVelocity t i) = 0 ∧
    (∑ i : Fin 2, unitCircle.x t i * unitCircle.x t i) = 1 := by
  change (∑ i : Fin 2, planePoint (Real.cos t) (Real.sin t) i * circleVelocity t i) = 0 ∧
    (∑ i : Fin 2, planePoint (Real.cos t) (Real.sin t) i * planePoint (Real.cos t) (Real.sin t) i) = 1
  simp [Fin.sum_univ_two,circleVelocity]
  constructor <;> nlinarith [Real.sin_sq_add_cos_sq t]

/-- Math Workspace anchor: h-b863794a93bdd9f0
The genuine covariant acceleration is the actual tangent vector whose
Cartesian reading is minus the original unit-circle position. -/
theorem unitCircle_covAcceleration (t : ↥realTime) :
    covDerivative (leviCivita wholeMetric) unitCircle.toC1Curve (velocityAlong unitCircle) t =
      (coordinateLinearEquiv coordinates_mem (coordinates_source (point unitCircle.toC1Curve t))).symm
        (-unitCircle.x t) := by
  apply (coordinateLinearEquiv coordinates_mem (coordinates_source (point unitCircle.toC1Curve t))).injective
  rw [LinearEquiv.apply_symm_apply]
  ext k
  rw [whole_covAcceleration,unitCircle_second]
  rfl

theorem unitCircle_not_geodesic : ¬ IsGeodesic wholeMetric unitCircle := by
  intro h
  let t : ↥realTime := ⟨0,by simp [realTime]⟩
  have H := (geodesic_iff_equationValue wholeMetric unitCircle).mp h t 0
  rw [whole_equation,unitCircle_second] at H
  change -planePoint (Real.cos 0) (Real.sin 0) 0 = 0 at H
  simp at H

/-- Exact actual reparameterized unit-circle Cartesian acceleration, read in
the true Levi-Civita covariant acceleration vector. -/
theorem circle_reparam_equation (φ : TimeMap realTime J) (s : ↥J) (k : Fin 2) :
    equationValue wholeMetric (reparam unitCircle φ) s k =
      deriv (deriv φ.f) s * circleVelocity (φ.f s) k -
        (deriv φ.f s)^2 * unitCircle.x (φ.f s) k := by
  rw [equation_reparam,whole_equation,unitCircle_second,unitCircle_velocity]
  change (deriv φ.f s)^2 * (-unitCircle.x (φ.f s) k) + deriv (deriv φ.f) s * circleVelocity (φ.f s) k = _
  ring

theorem circle_reparam_covAcceleration (φ : TimeMap realTime J) (s : ↥J) :
    covDerivative (leviCivita wholeMetric) (reparam unitCircle φ).toC1Curve
        (velocityAlong (reparam unitCircle φ)) s =
    (coordinateLinearEquiv coordinates_mem (coordinates_source (point (reparam unitCircle φ).toC1Curve s))).symm
      (deriv (deriv φ.f) s • circleVelocity (φ.f s) -
        (deriv φ.f s)^2 • unitCircle.x (φ.f s)) := by
  apply (coordinateLinearEquiv coordinates_mem (coordinates_source (point (reparam unitCircle φ).toC1Curve s))).injective
  rw [LinearEquiv.apply_symm_apply]
  ext k
  rw [whole_covAcceleration,← whole_equation,circle_reparam_equation]
  rfl

/-- Math Workspace anchor: h-b863794a93bdd9f0
The only actual C² maps into the unit circle time domain which make the
composite a geodesic are the constant maps on the original interval J. -/
theorem circle_reparam_geodesic_iff_constant (φ : TimeMap realTime J)
    (hJ : (J:Set ℝ).OrdConnected) :
    IsGeodesic wholeMetric (reparam unitCircle φ) ↔ ∃ c : ℝ, ∀ s ∈ J, φ.f s = c := by
  constructor
  · intro h
    have H := (geodesic_iff_equationValue wholeMetric (reparam unitCircle φ)).mp h
    have hzero (s : ℝ) (hs : s∈J) : deriv φ.f s = 0 := by
      let t : ↥J := ⟨s,hs⟩
      have H0 := H t 0
      have H1 := H t 1
      rw [circle_reparam_equation] at H0 H1
      change deriv (deriv φ.f) s * planePoint (-Real.sin (φ.f s)) (Real.cos (φ.f s)) 0 -
        (deriv φ.f s)^2 * planePoint (Real.cos (φ.f s)) (Real.sin (φ.f s)) 0 = 0 at H0
      change deriv (deriv φ.f) s * planePoint (-Real.sin (φ.f s)) (Real.cos (φ.f s)) 1 -
        (deriv φ.f s)^2 * planePoint (Real.cos (φ.f s)) (Real.sin (φ.f s)) 1 = 0 at H1
      rw [point_x,point_x] at H0
      rw [point_y,point_y] at H1
      have E : -(deriv φ.f s)^2 =
          Real.cos (φ.f s)*(deriv (deriv φ.f) s * (-Real.sin (φ.f s)) - (deriv φ.f s)^2 * Real.cos (φ.f s)) +
          Real.sin (φ.f s)*(deriv (deriv φ.f) s * Real.cos (φ.f s) - (deriv φ.f s)^2 * Real.sin (φ.f s)) := by
        calc
          _ = -(deriv φ.f s)^2 * (Real.sin (φ.f s)^2+Real.cos (φ.f s)^2) := by rw [Real.sin_sq_add_cos_sq,mul_one]
          _ = _ := by ring
      rw [H0,H1,mul_zero,mul_zero,add_zero,neg_eq_zero] at E
      exact eq_zero_of_pow_eq_zero E
    exact J.isOpen.exists_is_const_of_deriv_eq_zero hJ.isPreconnected
      (φ.c2.differentiableOn (by norm_num)) hzero
  · rintro ⟨c,hc⟩
    let p : Whole := ⟨unitCircle.x c,by simp [wholeDomain]⟩
    apply constant_path_geodesic wholeMetric (reparam unitCircle φ) p
    intro s hs
    change unitCircle.x (φ.f s) = unitCircle.x c
    rw [hc s hs]

end
end MathLibrary.DifferentialGeometry.GeodesicPlaneExamples
