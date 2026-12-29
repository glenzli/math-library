import MathLibrary.DifferentialGeometry.GeodesicODE
import MathLibrary.DifferentialGeometry.PiecewiseLength
import Mathlib.Analysis.Calculus.MeanValue

namespace MathLibrary.DifferentialGeometry.GeodesicSpeed
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module MeasureTheory
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.GeodesicODE

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U] {I : Opens ℝ}

/-- True metric energy on the actual C¹ curve; chart extensions outside its
open time domain are irrelevant. -/
def speedSquared (g : Metric U) (γ : C1Curve U I) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, alongScalar γ (metricCoeff (metricTensor g) i j) t * deriv γ.x t i * deriv γ.x t j

def speed (g : Metric U) (γ : C1Curve U I) (t : ℝ) : ℝ :=
  Real.sqrt (speedSquared g γ t)

theorem pairing_components (g : SmoothTensor U) (X Y : CoordinateConnection.Field U) (p : U) :
    pairing g X Y p = ∑ i, ∑ j, metricCoeff g i j p * X i p * Y j p := by
  change (ContMDiffMap.evalRingHom p) (∑ i, ∑ j, metricCoeff g i j * X i * Y j) = _
  simp only [map_sum,map_mul]
  rfl

/-- The actual speed square is the actual Riemannian metric evaluated at
the actual curve-quotient tangent velocity. -/
theorem speedSquared_actual (g : Metric U) (γ : C1Curve U I) (t : ↥I) :
    speedSquared g γ t =
      g.bilinear (point γ t) (curveVelocity γ t) (curveVelocity γ t) := by
  have H := pairing_actual (metricTensor g) (velocityField γ t) (velocityField γ t) (point γ t)
  rw [velocityField_realize] at H
  change pairing (metricTensor g) (velocityField γ t) (velocityField γ t) (point γ t) =
    g.bilinear (point γ t) (curveVelocity γ t) (curveVelocity γ t) at H
  rw [← H,pairing_components]
  simp only [speedSquared,alongScalar_value,velocityField,realScalar_apply]

theorem speedSquared_nonneg (g : Metric U) (γ : C1Curve U I) (t : ↥I) :
    0 ≤ speedSquared g γ t := by
  rw [speedSquared_actual]
  by_cases h : curveVelocity γ t = 0
  · simp [h]
  · exact le_of_lt (g.positive (point γ t) _ h)

theorem speed_nonneg (g : Metric U) (γ : C1Curve U I) (t : ℝ) :
    0 ≤ speed g γ t := Real.sqrt_nonneg _

theorem speed_zero_iff (g : Metric U) (γ : C1Curve U I) (t : ↥I) :
    speed g γ t = 0 ↔ curveVelocity γ t = 0 := by
  constructor
  · intro h
    have H := Real.sq_sqrt (speedSquared_nonneg g γ t)
    rw [← speed,h,zero_pow (by decide : (2:ℕ) ≠ 0),speedSquared_actual] at H
    by_contra hn
    exact (g.positive (point γ t) _ hn).ne' H.symm
  · intro h
    simp [speed,speedSquared_actual,h]

theorem speedSquared_continuous (g : Metric U) (γ : C1Curve U I) :
    ContinuousOn (speedSquared g γ) I := by
  have hvel (i : Fin n) : ContDiffOn ℝ 0 (fun t => deriv γ.x t i) I :=
    (contDiffOn_piLp 2).mp (γ.c1.deriv_of_isOpen I.isOpen (by norm_num)) i
  apply continuousOn_finset_sum
  intro i _
  apply continuousOn_finset_sum
  intro j _
  exact ((alongScalar_c1 γ (metricCoeff (metricTensor g) i j)).continuousOn.mul
    (hvel i).continuousOn).mul (hvel j).continuousOn

theorem speed_continuous (g : Metric U) (γ : C1Curve U I) :
    ContinuousOn (speed g γ) I := Real.continuous_sqrt.continuousOn.comp (speedSquared_continuous g γ) (mapsTo_univ _ _)

/-- Intrinsic speed computed in any compatible chart of the common domain. -/
theorem speedSquared_chart (g : Metric U) (γ : C1Curve U I)
    (e : OpenPartialHomeomorph U (Euclidean n))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ U)
    (hs : ∀ p : U, p ∈ e.source) (t : ↥I) :
    speedSquared g γ t = ∑ i, ∑ j, deriv (chartPath γ e) t i *
      g.bilinear (point γ t) (coordBasis he (hs (point γ t)) i) (coordBasis he (hs (point γ t)) j) *
      deriv (chartPath γ e) t j := by
  rw [speedSquared_actual,bilin_reading_sum _ he (hs (point γ t))]
  simp only [column,chartPath_velocity γ e he hs t,matrix_apply]

def derivativeField (γ : C2Curve U I) (t : ↥I) : CoordinateConnection.Field U :=
  fun k => realScalar (deriv (fun r => deriv γ.x r k) t)

theorem direction_const (X : CoordinateConnection.Field U) (a : ℝ) :
    direction X (realScalar a) = 0 := by
  rw [realScalar,direction_smul_right]
  simp [direction]

theorem direction_velocity (γ : C1Curve U I) (t : ↥I)
    (X : CoordinateConnection.Field U) (k : Fin n) :
    direction X (velocityField γ t k) = 0 := by
  rw [velocityField,direction_const]

/-- True covariant acceleration as the realization of a frozen field
representative at this point. No derivative of a frozen velocity field
is substituted for the time derivative. -/
theorem covAcceleration_realize (g : Metric U) (γ : C2Curve U I) (t : ↥I) :
    covDerivative (leviCivita g) γ.toC1Curve (velocityAlong γ) t =
      realize (derivativeField γ t +
        (leviCivita g).nabla (velocityField γ.toC1Curve t) (velocityField γ.toC1Curve t)) (point γ.toC1Curve t) := by
  apply (tangentBasis (point γ.toC1Curve t)).repr.injective
  ext k
  rw [velocityAlong,covDerivative_formula,leviCivita_coefficients,realize_coordinate]
  change _ = derivativeField γ t k (point γ.toC1Curve t) +
    (leviCivita g).nabla (velocityField γ.toC1Curve t) (velocityField γ.toC1Curve t) k (point γ.toC1Curve t)
  rw [derivativeField,realScalar_apply,nabla_formula]
  change _ = _ + (ContMDiffMap.evalRingHom (point γ.toC1Curve t))
    (direction (velocityField γ.toC1Curve t) (velocityField γ.toC1Curve t k) + ∑ i, ∑ j,
      velocityField γ.toC1Curve t i * velocityField γ.toC1Curve t j * coefficients (leviCivita g) k i j)
  rw [direction_velocity,leviCivita_coefficients]
  simp only [map_sum,map_mul,zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change _ = velocityField γ.toC1Curve t i (point γ.toC1Curve t) *
    velocityField γ.toC1Curve t j (point γ.toC1Curve t) * christoffel g k i j (point γ.toC1Curve t)
  rw [velocityField,velocityField,realScalar_apply,realScalar_apply]
  ring

/-- The actual spatial part of the derivative of the energy with the
velocity frozen at the point, read in coordinate components. -/
theorem frozen_energy_spatial (g : Metric U) (γ : C2Curve U I) (t : ↥I) :
    direction (velocityField γ.toC1Curve t)
      (pairing (metricTensor g) (velocityField γ.toC1Curve t) (velocityField γ.toC1Curve t)) (point γ.toC1Curve t) =
    ∑ i, ∑ j, (∑ l, deriv γ.x t l *
      partialD l (metricCoeff (metricTensor g) i j) (point γ.toC1Curve t)) * deriv γ.x t i * deriv γ.x t j := by
  rw [pairing,direction_sum]
  simp only [direction_sum,direction_mul,direction_velocity,mul_zero,add_zero]
  change (ContMDiffMap.evalRingHom (point γ.toC1Curve t)) (∑ i, ∑ j, _) = _
  simp only [map_sum,map_mul,direction]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (∑ l, velocityField γ.toC1Curve t l (point γ.toC1Curve t) *
    partialD l (metricCoeff (metricTensor g) i j) (point γ.toC1Curve t)) *
    velocityField γ.toC1Curve t i (point γ.toC1Curve t) *
    velocityField γ.toC1Curve t j (point γ.toC1Curve t) = _
  simp only [velocityField,realScalar_apply]

theorem speedSquared_frozen_deriv (g : Metric U) (γ : C2Curve U I) (t : ↥I) :
    HasDerivAt (speedSquared g γ.toC1Curve)
      (direction (velocityField γ.toC1Curve t)
        (pairing (metricTensor g) (velocityField γ.toC1Curve t) (velocityField γ.toC1Curve t)) (point γ.toC1Curve t) +
       pairing (metricTensor g) (derivativeField γ t) (velocityField γ.toC1Curve t) (point γ.toC1Curve t) +
       pairing (metricTensor g) (velocityField γ.toC1Curve t) (derivativeField γ t) (point γ.toC1Curve t)) t := by
  have hv (i : Fin n) : HasDerivAt (fun s => deriv γ.x s i) (deriv (fun s => deriv γ.x s i) t) t :=
    ((velocity_c1 γ i).contDiffAt (I.isOpen.mem_nhds t.property)).differentiableAt (by norm_num) |>.hasDerivAt
  have H : HasDerivAt (speedSquared g γ.toC1Curve)
    (∑ i, ∑ j, (((∑ l, deriv γ.x t l * partialD l (metricCoeff (metricTensor g) i j) (point γ.toC1Curve t)) * deriv γ.x t i +
        alongScalar γ.toC1Curve (metricCoeff (metricTensor g) i j) t * deriv (fun s => deriv γ.x s i) t) *
        deriv γ.x t j +
        alongScalar γ.toC1Curve (metricCoeff (metricTensor g) i j) t * deriv γ.x t i * deriv (fun s => deriv γ.x s j) t)) t := by
    exact HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ =>
      ((alongScalar_deriv γ.toC1Curve (metricCoeff (metricTensor g) i j) t).mul (hv i)).mul (hv j)))
  -- Compare the actual product rule with the frozen spatial and velocity terms.
  convert H using 1
  rw [frozen_energy_spatial,pairing_components,pairing_components]
  simp only [alongScalar_value,velocityField,derivativeField,realScalar_apply,add_mul,Finset.sum_add_distrib]

/-- Math Workspace anchor: h-08d74882673766df
The exact true metric-compatibility speed-square derivative (9.4) for
every actual C² path, including zero velocity. -/
theorem speedSquared_derivative (g : Metric U) (γ : C2Curve U I) (t : ↥I) :
    HasDerivAt (speedSquared g γ.toC1Curve)
      (2 * g.bilinear (point γ.toC1Curve t)
        (covDerivative (leviCivita g) γ.toC1Curve (velocityAlong γ) t)
        (curveVelocity γ.toC1Curve t)) t := by
  let V := velocityField γ.toC1Curve t
  let A := derivativeField γ t
  let p := point γ.toC1Curve t
  let N := (leviCivita g).nabla V V
  have hf := speedSquared_frozen_deriv g γ t
  have hd : direction V (pairing (metricTensor g) V V) =
      2 * pairing (metricTensor g) N V :=
    compatible_length_squared _ _ (leviCivita_properties g).2 V V
  change HasDerivAt (speedSquared g γ.toC1Curve)
    (direction V (pairing (metricTensor g) V V) p +
      pairing (metricTensor g) A V p + pairing (metricTensor g) V A p) t at hf
  rw [hd,pairing_symm (metricTensor g) V A] at hf
  have hp : g.bilinear p (realize (A+N) p) (realize V p) =
      pairing (metricTensor g) A V p + pairing (metricTensor g) N V p := by
    change (metricTensor g).bilinear p (realize (A+N) p) (realize V p) = _
    rw [← pairing_actual,pairing_add_left]
    rfl
  rw [covAcceleration_realize,← velocityField_realize γ.toC1Curve t]
  change HasDerivAt (speedSquared g γ.toC1Curve) (2 * g.bilinear p (realize (A+N) p) (realize V p)) (t : ℝ)
  rw [hp]
  convert hf using 1
  change _ = (ContMDiffMap.evalRingHom p) (2 * pairing (metricTensor g) N V) + pairing (metricTensor g) A V p + pairing (metricTensor g) A V p
  rw [map_mul,map_ofNat]
  change _ = 2 * pairing (metricTensor g) N V p + pairing (metricTensor g) A V p + pairing (metricTensor g) A V p
  ring

theorem geodesic_energy_deriv_zero (g : Metric U) (γ : C2Curve U I) (hγ : IsGeodesic g γ) (t : ↥I) :
    deriv (speedSquared g γ.toC1Curve) t = 0 := by
  have H := (speedSquared_derivative g γ t).deriv
  rw [hγ t,map_zero,LinearMap.zero_apply,mul_zero] at H
  exact H

theorem geodesic_constant_speed (g : Metric U) (γ : C2Curve U I) (hγ : IsGeodesic g γ)
    (hI : (I : Set ℝ).OrdConnected) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t ∈ I, speed g γ.toC1Curve t = c := by
  obtain ⟨d,hd⟩ := I.isOpen.exists_is_const_of_deriv_eq_zero hI.isPreconnected
    (fun t ht => (speedSquared_derivative g γ ⟨t,ht⟩).differentiableAt.differentiableWithinAt)
    (fun t ht => geodesic_energy_deriv_zero g γ hγ ⟨t,ht⟩)
  exact ⟨Real.sqrt d,Real.sqrt_nonneg d,fun t ht => by rw [speed,hd t ht]⟩

theorem zero_speed_constant (g : Metric U) (γ : C2Curve U I) (hγ : IsGeodesic g γ)
    (hI : (I : Set ℝ).OrdConnected) (hne : (I : Set ℝ).Nonempty)
    (hz : ∀ t ∈ I, speed g γ.toC1Curve t = 0) :
    ∃ p : U, ∀ t ∈ I, γ.x t = p.val := by
  obtain ⟨t,ht⟩ := hne
  let p := point γ.toC1Curve ⟨t,ht⟩
  refine ⟨p,zero_initial_constant g γ hγ hI t ht p rfl ?_⟩
  exact heq_of_eq ((speed_zero_iff g γ.toC1Curve ⟨t,ht⟩).mp (hz t ht))

theorem positive_speed_regular (g : Metric U) (γ : C1Curve U I) (c : ℝ) (hc : 0<c)
    (h : ∀ t ∈ I, speed g γ t = c) : ∀ t : ↥I, curveVelocity γ t ≠ 0 := by
  intro t hz
  exact hc.ne' ((h t t.property).symm.trans ((speed_zero_iff g γ t).mpr hz))

/-- The source's C¹-curve length uses the integral of the actual intrinsic
speed on the actual compact parameter interval. -/
def pathLength (g : Metric U) (γ : C1Curve U I) (a b : ℝ) : ℝ :=
  ∫ t in a..b, speed g γ t

theorem pathLength_integrable (g : Metric U) (γ : C1Curve U I) {a b : ℝ} (hab : a ≤ b)
    (h : Icc a b ⊆ (I : Set ℝ)) : IntervalIntegrable (speed g γ) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (speed_continuous g γ).mono h

theorem constant_speed_length (g : Metric U) (γ : C1Curve U I) (c : ℝ)
    (hc : ∀ t ∈ I, speed g γ t = c) {a b : ℝ} (hab : a≤b) (h : Icc a b ⊆ (I:Set ℝ)) :
    pathLength g γ a b = c * (b-a) := by
  unfold pathLength
  calc
    _ = ∫ _ in a..b, c := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      exact fun t ht => hc t (h ht)
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]

/-- Math Workspace anchor: h-08d74882673766df
The source proposition with all its conclusions simultaneously, for the
actual nonempty open interval and true positive metric: constant speed,
classification at zero/positive speed and all compact subinterval lengths. -/
theorem geodesic_speed_and_length (g : Metric U) (γ : C2Curve U I) (hγ : IsGeodesic g γ)
    (hI : (I : Set ℝ).OrdConnected) (hne : (I : Set ℝ).Nonempty) :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ t ∈ I, speed g γ.toC1Curve t = c) ∧
      (c=0 → ∃ p : U, ∀ t ∈ I, γ.x t = p.val) ∧
      (0<c → ∀ t : ↥I, curveVelocity γ.toC1Curve t ≠ 0) ∧
      (∀ a b : ℝ, a≤b → Icc a b ⊆ (I : Set ℝ) → pathLength g γ.toC1Curve a b = c*(b-a)) := by
  obtain ⟨c,hc,H⟩ := geodesic_constant_speed g γ hγ hI
  refine ⟨c,hc,H,?_,?_,?_⟩
  · intro h
    exact zero_speed_constant g γ hγ hI hne (fun t ht => (H t ht).trans h)
  · exact fun hp => positive_speed_regular g γ.toC1Curve c hp H
  · exact fun a b hab h => constant_speed_length g γ.toC1Curve c H hab h

open MathLibrary.DifferentialGeometry.PiecewiseLength

/-- A previously constructed actual smooth open arc, represented as the
same actual curve in its genuine open coordinate domain. -/
def arcDomain (A : OpenCurve (ι := Fin n) (M := U)) : Opens ℝ :=
  ⟨A.domain,isOpen_Ioo⟩

def arcCurve (A : OpenCurve (ι := Fin n) (M := U)) : C1Curve U (arcDomain A) where
  x t := (A.toFun t : Euclidean n)
  maps := fun t _ => (A.toFun t).property
  c1 := by
    have H := contMDiffOn_iff_contDiffOn.mp (contMDiff_subtype_val.comp_contMDiffOn A.smooth)
    exact H.of_le (by simp)

/-- The C¹ metric speed on the actual arc is exactly the Chapter 7 speed,
since both use the same actual tangent class. -/
theorem arc_speed (g : Metric U) (A : OpenCurve (ι := Fin n) (M := U))
    (t : ↥(arcDomain A)) :
    speed g (arcCurve A) t = openSpeed g A t := by
  classical
  have ht : (t:ℝ) ∈ A.domain := t.property
  rw [speed,speedSquared_actual,openSpeed,dif_pos ht]
  have hv : curveVelocity (arcCurve A) t = tangentVelocity A t.property := by
    apply (coordinateLinearEquiv coordinates_mem (coordinates_source (A.toFun t))).injective
    calc
      _ = deriv (arcCurve A).x t := LinearEquiv.apply_symm_apply _ _
      _ = _ := by
        rw [tangentVelocity_coordinate A ht coordinates_mem (coordinates_source (A.toFun t))]
        rfl
  rw [hv]
  rfl

def arcPiece (A : OpenCurve (ι := Fin n) (M := U)) {a b : ℝ} (hab : a < b)
    (h : Icc a b ⊆ A.domain) : SmoothPiece (ι := Fin n) A.toFun a b where
  positive := hab
  localExtension _t ht := ⟨A,h ht,fun _ _ => rfl⟩

/-- A smooth arc on its actual open interval has a legal Chapter 7 finite
piece representation for every compact positive-length subinterval. -/
def arcPiecewise (A : OpenCurve (ι := Fin n) (M := U)) {a b : ℝ} (hab : a < b)
    (h : Icc a b ⊆ A.domain) : PiecewiseSmooth (ι := Fin n) A.toFun a b :=
  ⟨.cons (arcPiece A hab h) (.singleton b)⟩

/-- The C¹ integral definition agrees exactly with the actual Chapter 7
partition-independent length on every genuine smooth arc's compact
subinterval, including zero-length intervals. -/
theorem smooth_arc_length_agrees (g : Metric U) (A : OpenCurve (ι := Fin n) (M := U))
    {a b : ℝ} (hab : a≤b) (h : Icc a b ⊆ A.domain)
    (P : PiecewiseSmooth (ι := Fin n) A.toFun a b) :
    pathLength g (arcCurve A) a b = curveLength g A.toFun P := by
  rcases lt_or_eq_of_le hab with hlt|he
  · rw [curveLength_eq_sum _ _ (.cons (arcPiece A hlt h) (.singleton b)),lengthSum,lengthSum,add_zero]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro t ht
    rw [pieceSpeed_eq g (arcPiece A hlt h) ht ((arcPiece A hlt h).localExtension t ht) (h ht)]
    exact arc_speed g A ⟨t,h ht⟩
  · subst b
    rw [curveLength_singleton,pathLength,intervalIntegral.integral_same]

end
end MathLibrary.DifferentialGeometry.GeodesicSpeed
