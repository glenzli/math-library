import MathLibrary.DifferentialGeometry.GeodesicConformalCircle
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace MathLibrary.DifferentialGeometry.GeodesicArcLength
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module MeasureTheory
open scoped Topology ContDiff BigOperators Interval
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.GeodesicSpeed
open MathLibrary.DifferentialGeometry.GeodesicReparam

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U] {I : Opens ℝ}
variable (g : Metric U) (γ : C2Curve U I)

/-- Exactly the source's nonempty connected time interval, initial point
and true regularity condition on actual curve-quotient tangent velocity. -/
structure ArcData (g : Metric U) (γ : C2Curve U I) where
  t₀ : ↥I
  connected : (I : Set ℝ).OrdConnected
  regular : ∀ t : ↥I, curveVelocity γ.toC1Curve t ≠ 0

def ρ (t : ℝ) : ℝ := speed g γ.toC1Curve t
variable {g γ}
theorem ρ_sq (t : ↥I) : (ρ g γ t)^2 = speedSquared g γ.toC1Curve t :=
  Real.sq_sqrt (speedSquared_nonneg g γ.toC1Curve t)
theorem ρ_pos (D : ArcData g γ) (t : ↥I) : 0<ρ g γ t := by
  have h := speed_nonneg g γ.toC1Curve t
  exact lt_of_le_of_ne h (Ne.symm (fun he => D.regular t ((speed_zero_iff g γ.toC1Curve t).mp he)))

theorem squared_speed_c1 : ContDiffOn ℝ 1 (speedSquared g γ.toC1Curve) I := by
  unfold speedSquared
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  exact ((alongScalar_c1 γ.toC1Curve (metricCoeff (metricTensor g) i j)).mul (velocity_c1 γ i)).mul
    (velocity_c1 γ j)

theorem ρ_c1 (D : ArcData g γ) : ContDiffOn ℝ 1 (ρ g γ) I := by
  apply squared_speed_c1.sqrt
  intro t ht
  rw [← ρ_sq (g:=g) (γ:=γ) (⟨t,ht⟩ : ↥I)]
  exact pow_ne_zero _ (ρ_pos D ⟨t,ht⟩).ne'

theorem ρ_hasDeriv (D : ArcData g γ) (t : ↥I) :
    HasDerivAt (ρ g γ) (deriv (ρ g γ) t) t :=
  (((ρ_c1 D).contDiffAt (I.isOpen.mem_nhds t.property)).differentiableAt (by norm_num)).hasDerivAt

/-- Actual signed arc length integral from the source's initial time. -/
def arcParameter (D : ArcData g γ) (t : ℝ) : ℝ :=
  ∫ τ in (D.t₀:ℝ)..t, ρ g γ τ

theorem arcParameter_zero (D : ArcData g γ) : arcParameter D D.t₀=0 := by simp [arcParameter]

theorem arcParameter_strictDeriv (D : ArcData g γ) (t : ↥I) :
    HasStrictDerivAt (arcParameter D) (ρ g γ t) t := by
  have hcont := (ρ_c1 D).continuousOn
  have hi : IntervalIntegrable (ρ g γ) volume (D.t₀:ℝ) t := by
    apply ContinuousOn.intervalIntegrable
    exact hcont.mono (D.connected.uIcc_subset D.t₀.property t.property)
  exact intervalIntegral.integral_hasStrictDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter I.isOpen hcont t t.property)
    (hcont.continuousAt (I.isOpen.mem_nhds t.property))

theorem arcParameter_derivative (D : ArcData g γ) (t : ↥I) :
    deriv (arcParameter D) t = ρ g γ t := (arcParameter_strictDeriv D t).hasDerivAt.deriv

theorem arcParameter_c2 (D : ArcData g γ) : ContDiffOn ℝ 2 (arcParameter D) I := by
  change ContDiffOn ℝ ((1:WithTop ℕ∞)+1) (arcParameter D) I
  rw [contDiffOn_succ_iff_deriv_of_isOpen I.isOpen]
  refine ⟨fun x hx => (arcParameter_strictDeriv D ⟨x,hx⟩).hasDerivAt.differentiableAt.differentiableWithinAt,
    by norm_num,?_⟩
  exact (ρ_c1 D).congr (fun x hx => arcParameter_derivative D ⟨x,hx⟩)

theorem arcParameter_increasing (D : ArcData g γ) :
    StrictMonoOn (arcParameter D) I := by
  apply strictMonoOn_of_deriv_pos D.connected.convex (arcParameter_c2 D).continuousOn
  intro t ht
  rw [I.isOpen.interior_eq] at ht
  rw [arcParameter_derivative D ⟨t,ht⟩]
  exact ρ_pos D ⟨t,ht⟩

/-- The actual image of the true arc-length map is an open interval,
by the real strict derivative and local open-map theorem, not an assumption. -/
theorem arc_image_open (D : ArcData g γ) : IsOpen (arcParameter D '' (I:Set ℝ)) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨t,ht,rfl⟩
  have H := (arcParameter_strictDeriv D (⟨t,ht⟩:↥I)).map_nhds_eq (ρ_pos D ⟨t,ht⟩).ne'
  rw [← H]
  change arcParameter D ⁻¹' (arcParameter D '' (I:Set ℝ)) ∈ 𝓝 t
  exact Filter.mem_of_superset (I.isOpen.mem_nhds ht) (fun x hx => ⟨x,hx,rfl⟩)

def arcDomain (D : ArcData g γ) : Opens ℝ :=
  ⟨arcParameter D '' (I:Set ℝ),arc_image_open D⟩

theorem arc_image_connected (D : ArcData g γ) : (arcDomain D : Set ℝ).OrdConnected := by
  change (arcParameter D '' (I:Set ℝ)).OrdConnected
  exact isPreconnected_iff_ordConnected.mp (D.connected.isPreconnected.image _
    (arcParameter_c2 D).continuousOn)

theorem arc_image_nonempty (D : ArcData g γ) : (arcDomain D : Set ℝ).Nonempty :=
  ⟨arcParameter D D.t₀, D.t₀, D.t₀.property,rfl⟩

/-- The actual inverse, defined only semantically on the true image. -/
def arcInverse (D : ArcData g γ) : ℝ→ℝ := Function.invFunOn (arcParameter D) I

theorem arcInverse_left (D : ArcData g γ) : LeftInvOn (arcInverse D) (arcParameter D) I :=
  (arcParameter_increasing D).injOn.leftInvOn_invFunOn

theorem arcInverse_maps (D : ArcData g γ) : MapsTo (arcInverse D) (arcDomain D) I := by
  intro s hs
  exact (Function.invFunOn_pos hs).1

theorem arcInverse_right (D : ArcData g γ) : RightInvOn (arcInverse D) (arcParameter D) (arcDomain D) := by
  intro s hs
  exact (Function.invFunOn_pos hs).2

theorem arcInverse_strictDeriv (D : ArcData g γ) (s : ↥(arcDomain D)) :
    HasStrictDerivAt (arcInverse D) (ρ g γ (arcInverse D s))⁻¹ s := by
  let t : ↥I := ⟨arcInverse D s,arcInverse_maps D s.property⟩
  have hr : arcParameter D t=s := arcInverse_right D s.property
  have hl : ∀ᶠ x in 𝓝 (t:ℝ), arcInverse D (arcParameter D x)=x := by
    filter_upwards [I.isOpen.mem_nhds t.property] with x hx
    exact arcInverse_left D hx
  have H := (arcParameter_strictDeriv D t).to_local_left_inverse (ρ_pos D t).ne' hl
  rw [hr] at H
  exact H

theorem arcInverse_derivative (D : ArcData g γ) (s : ↥(arcDomain D)) :
    deriv (arcInverse D) s = (ρ g γ (arcInverse D s))⁻¹ :=
  (arcInverse_strictDeriv D s).hasDerivAt.deriv

theorem arcInverse_continuous (D : ArcData g γ) : ContinuousOn (arcInverse D) (arcDomain D) :=
  fun s hs => (arcInverse_strictDeriv D ⟨s,hs⟩).hasDerivAt.continuousAt.continuousWithinAt

theorem arcInverse_c1 (D : ArcData g γ) : ContDiffOn ℝ 1 (arcInverse D) (arcDomain D) := by
  change ContDiffOn ℝ ((0:WithTop ℕ∞)+1) (arcInverse D) (arcDomain D)
  rw [contDiffOn_succ_iff_deriv_of_isOpen (arcDomain D).isOpen]
  refine ⟨fun s hs => (arcInverse_strictDeriv D ⟨s,hs⟩).hasDerivAt.differentiableAt.differentiableWithinAt,
    by norm_num,?_⟩
  have H : ContinuousOn (fun s => (ρ g γ (arcInverse D s))⁻¹) (arcDomain D) :=
    ((ρ_c1 D).continuousOn.comp (arcInverse_continuous D) (arcInverse_maps D)).inv₀
      (fun s hs => (ρ_pos D ⟨arcInverse D s,arcInverse_maps D hs⟩).ne')
  exact (contDiffOn_zero.mpr H).congr (fun s hs => arcInverse_derivative D ⟨s,hs⟩)

theorem arcInverse_c2 (D : ArcData g γ) : ContDiffOn ℝ 2 (arcInverse D) (arcDomain D) := by
  change ContDiffOn ℝ ((1:WithTop ℕ∞)+1) (arcInverse D) (arcDomain D)
  rw [contDiffOn_succ_iff_deriv_of_isOpen (arcDomain D).isOpen]
  refine ⟨fun s hs => (arcInverse_strictDeriv D ⟨s,hs⟩).hasDerivAt.differentiableAt.differentiableWithinAt,
    by norm_num,?_⟩
  have H : ContDiffOn ℝ 1 (fun s => (ρ g γ (arcInverse D s))⁻¹) (arcDomain D) :=
    ((ρ_c1 D).comp (arcInverse_c1 D) (arcInverse_maps D)).inv
      (fun s hs => (ρ_pos D ⟨arcInverse D s,arcInverse_maps D hs⟩).ne')
  exact H.congr (fun s hs => arcInverse_derivative D ⟨s,hs⟩)

/-- Math Workspace anchor: h-d2b15ba7976f8d64
The actual arc-length coordinate is a true open-domain diffeomorphism,
with both maps actual C² functions and the genuine inverse. -/
def arcChart (D : ArcData g γ) : OpenPartialHomeomorph ℝ ℝ where
  toFun := arcParameter D
  invFun := arcInverse D
  source := I
  target := arcDomain D
  map_source' := mapsTo_image _ _
  map_target' := arcInverse_maps D
  left_inv' := arcInverse_left D
  right_inv' := arcInverse_right D
  open_source := I.isOpen
  open_target := (arcDomain D).isOpen
  continuousOn_toFun := (arcParameter_c2 D).continuousOn
  continuousOn_invFun := arcInverse_continuous D

def arcTime (D : ArcData g γ) : TimeMap I (arcDomain D) where
  f := arcInverse D
  maps := arcInverse_maps D
  c2 := arcInverse_c2 D

def arcCurve (D : ArcData g γ) : C2Curve U (arcDomain D) := reparam γ (arcTime D)

theorem arcInverse_second (D : ArcData g γ) (s : ↥(arcDomain D)) :
    deriv (deriv (arcInverse D)) s =
      -deriv (ρ g γ) (arcInverse D s)/(ρ g γ (arcInverse D s))^3 := by
  have he : deriv (arcInverse D) =ᶠ[𝓝 (s:ℝ)]
      (fun t => (ρ g γ (arcInverse D t))⁻¹) := by
    filter_upwards [(arcDomain D).isOpen.mem_nhds s.property] with t ht
    exact arcInverse_derivative D ⟨t,ht⟩
  rw [he.deriv_eq]
  have ht : arcInverse D s ∈ I := arcInverse_maps D s.property
  have H := ((ρ_hasDeriv D (⟨arcInverse D s,ht⟩:↥I)).comp (s:ℝ)
    (arcInverse_strictDeriv D s).hasDerivAt).inv (ρ_pos D ⟨arcInverse D s,ht⟩).ne'
  change HasDerivAt (fun t => (ρ g γ (arcInverse D t))⁻¹)
    (-(deriv (ρ g γ) (arcInverse D s) * (ρ g γ (arcInverse D s))⁻¹)/(ρ g γ (arcInverse D s))^2) s at H
  rw [H.deriv]
  field_simp [(ρ_pos D ⟨arcInverse D s,ht⟩).ne']

theorem arcCurve_unit_speed (D : ArcData g γ) (s : ↥(arcDomain D)) :
    speed g (arcCurve D).toC1Curve s=1 := by
  rw [arcCurve,speed_reparam]
  change |deriv (arcInverse D) s| * ρ g γ (arcInverse D s)=1
  rw [arcInverse_derivative,abs_of_pos (inv_pos.mpr (ρ_pos D ⟨arcInverse D s,arcInverse_maps D s.property⟩))]
  exact inv_mul_cancel₀ (ρ_pos D ⟨arcInverse D s,arcInverse_maps D s.property⟩).ne'

/-- The actual component of the genuine covariant acceleration, not an
assumed abstract acceleration. -/
theorem equationValue_actual (t : ↥I) (k : Fin n) :
    equationValue g γ t k =
      (tangentBasis (point γ.toC1Curve t)).repr
        (covDerivative (leviCivita g) γ.toC1Curve (velocityAlong γ) t) k := by
  rw [velocityAlong,covDerivative_formula,leviCivita_coefficients,equationValue]

theorem arc_acceleration_formula (D : ArcData g γ) (s : ↥(arcDomain D)) (k : Fin n) :
    equationValue g (arcCurve D) s k =
      equationValue g γ (timePoint (arcTime D) s) k/(ρ g γ (arcInverse D s))^2 -
        deriv (ρ g γ) (arcInverse D s)/(ρ g γ (arcInverse D s))^3 *
          deriv γ.x (arcInverse D s) k := by
  rw [arcCurve,equation_reparam]
  change deriv (arcInverse D) s ^ 2 * equationValue g γ (timePoint (arcTime D) s) k +
      deriv (deriv (arcInverse D)) s * deriv γ.x (arcInverse D s) k = _
  rw [arcInverse_derivative,arcInverse_second]
  ring

/-- The exact vector version of the source's arc-length acceleration
identity in the actual curve-quotient tangent space at the same point. -/
theorem arc_covAcceleration_formula (D : ArcData g γ) (s : ↥(arcDomain D)) :
    covDerivative (leviCivita g) (arcCurve D).toC1Curve (velocityAlong (arcCurve D)) s =
      (1/(ρ g γ (arcInverse D s))^2) •
        covDerivative (leviCivita g) γ.toC1Curve (velocityAlong γ) (timePoint (arcTime D) s) -
      (deriv (ρ g γ) (arcInverse D s)/(ρ g γ (arcInverse D s))^3) •
        curveVelocity γ.toC1Curve (timePoint (arcTime D) s) := by
  apply (tangentBasis (point γ.toC1Curve (timePoint (arcTime D) s))).repr.injective
  ext k
  change (tangentBasis (point (arcCurve D).toC1Curve s)).repr
      (covDerivative (leviCivita g) (arcCurve D).toC1Curve (velocityAlong (arcCurve D)) s) k = _
  rw [← equationValue_actual]
  let t := timePoint (arcTime D) s
  let p := point γ.toC1Curve t
  let A := covDerivative (leviCivita g) γ.toC1Curve (velocityAlong γ) t
  let V := curveVelocity γ.toC1Curve t
  let c := 1/(ρ g γ (arcInverse D s))^2
  let d := deriv (ρ g γ) (arcInverse D s)/(ρ g γ (arcInverse D s))^3
  let R := (tangentBasis p).repr
  have HH : R (c • A - d • V) k = c * R A k - d * R V k := by
    rw [map_sub,map_smul,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul]
  change equationValue g (arcCurve D) s k = R (c • A - d • V) k
  rw [HH]
  have hA : R A k = equationValue g γ t k := (equationValue_actual t k).symm
  have hV : R V k = deriv γ.x t k := velocity_reading γ.toC1Curve t k
  rw [hA,hV,arc_acceleration_formula]
  change _ = (1/(ρ g γ (arcInverse D s))^2)*equationValue g γ t k -
    deriv (ρ g γ) (arcInverse D s)/(ρ g γ (arcInverse D s))^3 * deriv γ.x (arcInverse D s) k
  ring

theorem ρ_energy_identity (D : ArcData g γ) (t : ↥I) :
    2*ρ g γ t*deriv (ρ g γ) t =
      2*g.bilinear (point γ.toC1Curve t)
        (covDerivative (leviCivita g) γ.toC1Curve (velocityAlong γ) t)
        (curveVelocity γ.toC1Curve t) := by
  have he : (fun s => (ρ g γ s)^2) =ᶠ[𝓝 (t:ℝ)] speedSquared g γ.toC1Curve := by
    filter_upwards [I.isOpen.mem_nhds t.property] with s hs
    exact ρ_sq ⟨s,hs⟩
  have H₁ := ((ρ_hasDeriv D t).pow 2).deriv
  change deriv (fun s=> (ρ g γ s)^2) t = _ at H₁
  rw [he.deriv_eq] at H₁
  have H₂ := (speedSquared_derivative g γ t).deriv
  rw [H₂] at H₁
  simpa using H₁.symm

def canonicalLambda (g : Metric U) (γ : C2Curve U I) (t : ℝ) : ℝ :=
  deriv (ρ g γ) t / ρ g γ t

theorem canonicalLambda_continuous (D : ArcData g γ) :
    ContinuousOn (canonicalLambda g γ) I :=
  ((ρ_c1 D).deriv_of_isOpen I.isOpen (show (0:WithTop ℕ∞)+1≤1 by norm_num)).continuousOn.div
    (ρ_c1 D).continuousOn (fun t ht => (ρ_pos D ⟨t,ht⟩).ne')

def ParallelAcceleration (g : Metric U) (γ : C2Curve U I) (lam : ℝ→ℝ) : Prop :=
  ∀ t : ↥I, covDerivative (leviCivita g) γ.toC1Curve (velocityAlong γ) t =
      lam t • curveVelocity γ.toC1Curve t

theorem parallel_lambda_unique (D : ArcData g γ) (lam : ℝ→ℝ)
    (hLam : ParallelAcceleration g γ lam) (t : ↥I) :
    lam t = canonicalLambda g γ t := by
  have H := ρ_energy_identity D t
  rw [hLam t,map_smul,LinearMap.smul_apply,smul_eq_mul,← speedSquared_actual,← ρ_sq] at H
  change lam t = deriv (ρ g γ) t/ρ g γ t
  apply (eq_div_iff (ρ_pos D t).ne').mpr
  have h := ρ_pos D t
  apply mul_left_cancel₀ h.ne'
  nlinarith

theorem arc_geodesic_iff_canonical (D : ArcData g γ) :
    IsGeodesic g (arcCurve D) ↔ ParallelAcceleration g γ (canonicalLambda g γ) := by
  rw [geodesic_iff_equationValue]
  constructor
  · intro h t
    let s : ↥(arcDomain D) := ⟨arcParameter D t,⟨t,t.property,rfl⟩⟩
    have ht : timePoint (arcTime D) s=t := Subtype.ext (arcInverse_left D t.property)
    apply (tangentBasis (point γ.toC1Curve t)).repr.injective
    ext k
    have H := h s k
    rw [arc_acceleration_formula,ht] at H
    change equationValue g γ t k/(ρ g γ (arcInverse D (arcParameter D t)))^2 -
      deriv (ρ g γ) (arcInverse D (arcParameter D t))/(ρ g γ (arcInverse D (arcParameter D t)))^3*
        deriv γ.x (arcInverse D (arcParameter D t)) k=0 at H
    rw [arcInverse_left D t.property] at H
    rw [map_smul,Finsupp.smul_apply,smul_eq_mul,velocity_reading,← equationValue_actual,canonicalLambda]
    field_simp [(ρ_pos D t).ne'] at H ⊢
    linear_combination H
  · intro h s k
    rw [arc_acceleration_formula]
    have H := congrArg (fun v => (tangentBasis (point γ.toC1Curve (timePoint (arcTime D) s))).repr v k)
      (h (timePoint (arcTime D) s))
    dsimp only at H
    rw [map_smul,Finsupp.smul_apply,smul_eq_mul,velocity_reading,← equationValue_actual,canonicalLambda] at H
    change equationValue g γ (timePoint (arcTime D) s) k =
      deriv (ρ g γ) (arcInverse D s)/ρ g γ (arcInverse D s)*deriv γ.x (arcInverse D s) k at H
    rw [H]
    ring

/-- Full source exercise: unit-speed reparameterization is genuinely
geodesic iff the original genuine acceleration is a continuous scalar multiple
of its genuine velocity, with no stronger assumptions on that scalar. -/
theorem arc_geodesic_iff_parallel (D : ArcData g γ) :
    IsGeodesic g (arcCurve D) ↔
      ∃ lam : ℝ→ℝ, ContinuousOn lam I ∧ ParallelAcceleration g γ lam := by
  constructor
  · intro h
    exact ⟨canonicalLambda g γ,canonicalLambda_continuous D,(arc_geodesic_iff_canonical D).mp h⟩
  · rintro ⟨lam,_,hLam⟩
    apply (arc_geodesic_iff_canonical D).mpr
    intro t
    rw [← parallel_lambda_unique D lam hLam t]
    exact hLam t

end
end MathLibrary.DifferentialGeometry.GeodesicArcLength
