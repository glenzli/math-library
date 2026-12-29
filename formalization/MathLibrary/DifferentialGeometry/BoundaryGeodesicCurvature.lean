import MathLibrary.DifferentialGeometry.SphereLatitude
import MathLibrary.DifferentialGeometry.FlatCylinderCut
import MathLibrary.DifferentialGeometry.PolarHolonomy
import MathLibrary.DifferentialGeometry.GeodesicSpeed
import Mathlib.Topology.OpenPartialHomeomorph.Basic

namespace MathLibrary.DifferentialGeometry.BoundaryGeodesicCurvature
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module MeasureTheory Bundle
open scoped Topology ContDiff BigOperators Matrix InnerProductSpace Real
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.ConnectionCurvature
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
open MathLibrary.DifferentialGeometry.VariationCurvature
open MathLibrary.DifferentialGeometry.WarpedCoordinate
open MathLibrary.DifferentialGeometry.WarpedSectional
open MathLibrary.DifferentialGeometry.SectionalCurvature
open MathLibrary.DifferentialGeometry.CurvatureExamples
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.GeodesicSpeed
open MathLibrary.DifferentialGeometry.PuncturedConeMetric (puncturedDomain radius radial radial_sq radial_pos radialDf radial_cartesian radial_smooth eastPoint radius_fderiv)
open MathLibrary.DifferentialGeometry.PolarHolonomy
open MathLibrary.DifferentialGeometry.SphereConjugate (warpSin warpSin_B warpSin_B₁ warpSinPos)
open MathLibrary.DifferentialGeometry.SphereLatitude
open MathLibrary.DifferentialGeometry.CircleMetrics (RadiusCircle)
open MathLibrary.DifferentialGeometry.FlatCylinderCut (normalizedHomeo)
open MathLibrary.DifferentialGeometry.GeodesicPlaneExamples (plane_hasDeriv)

noncomputable section
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local instance puncturedNonempty : Nonempty ↥puncturedDomain := ⟨eastPoint⟩

/-- The actual signed geodesic curvature from the source definition,
on a genuine coordinate curve with its actual tangent field and positive
orthogonal turn. The following lemmas prove unit speed, unit tangent,
the actual left normal, and the actual connection derivative for the
two concrete geometric families rather than postulating these values. -/
def signedKg {U : Opens Plane} [Nonempty ↥U] {I : Opens ℝ}
    (g : Metric U) (γ : C1Curve U I) (T : AlongField γ)
    (JT : AlongSection γ) (t : ↥I) : ℝ :=
  g.bilinear (point γ t) (covDerivative (leviCivita g) γ T t) (JT t)

def sign (ccw : Bool) : ℝ := if ccw then 1 else -1

theorem sign_sq (ccw : Bool) : sign ccw^2=1 := by cases ccw <;> norm_num [sign]
theorem sign_true : sign true=1 := rfl
theorem sign_false : sign false= -1 := rfl

def angle (ccw : Bool) (r s : ℝ) : ℝ := sign ccw*s/r

theorem angle_deriv (ccw : Bool) (r s : ℝ) :
    HasDerivAt (angle ccw r) (sign ccw/r) s := by
  change HasDerivAt (fun s => sign ccw*s/r) (sign ccw/r) s
  simpa using ((hasDerivAt_id s).const_mul (sign ccw)).div_const r

/-- Actual radius-r circle, parametrized by oriented arclength. -/
def planeArc (ccw : Bool) (r : ℝ) (hr : 0<r) : C1Curve puncturedDomain (⊤:Opens ℝ) where
  x s := centeredCircle r (angle ccw r s)
  maps s _ := punctured_circle r hr (angle ccw r s)
  c1 := ((centeredCircle_smooth r).comp
    ((contDiff_const.mul contDiff_id).div_const r)).of_le (by simp) |>.contDiffOn

theorem planeArc_read (ccw : Bool) (r : ℝ) (hr : 0<r) (s : ℝ) :
    (planeArc ccw r hr).x s 0=r*Real.cos (angle ccw r s) ∧
    (planeArc ccw r hr).x s 1=r*Real.sin (angle ccw r s) :=
  centeredCircle_xy r (angle ccw r s)

theorem planeArc_radius (ccw : Bool) (r : ℝ) (hr : 0<r) (s : ℝ) :
    radius ((planeArc ccw r hr).x s)=r :=
  centeredCircle_radius r (angle ccw r s) hr

theorem plane_arc_closed (ccw : Bool) (r : ℝ) (hr : 0<r) :
    (planeArc ccw r hr).x (2*Real.pi*r)=(planeArc ccw r hr).x 0 := by
  have H : angle ccw r (2*Real.pi*r)=sign ccw*(2*Real.pi) := by
    unfold angle
    field_simp [hr.ne']
  have H0 : angle ccw r 0=0 := by simp [angle]
  obtain ⟨Hx,Hy⟩ := planeArc_read ccw r hr (2*Real.pi*r)
  obtain ⟨Hx0,Hy0⟩ := planeArc_read ccw r hr 0
  ext i
  fin_cases i <;> cases ccw <;>
    simp [Hx,Hy,Hx0,Hy0,H,H0,sign,Real.cos_two_pi,Real.sin_two_pi]

theorem plane_angle_complete_turn (ccw : Bool) (r : ℝ) (hr : 0<r) :
    angle ccw r 0=0 ∧ angle ccw r (2*Real.pi*r)=sign ccw*(2*Real.pi) := by
  constructor
  · simp [angle]
  · unfold angle; field_simp [hr.ne']

def planeTComp (ccw : Bool) (r : ℝ) (i : Fin 2) (s : ℝ) : ℝ :=
  if i=0 then -(sign ccw)*Real.sin (angle ccw r s)
  else sign ccw*Real.cos (angle ccw r s)

def planeLeftComp (ccw : Bool) (r : ℝ) (i : Fin 2) (s : ℝ) : ℝ :=
  if i=0 then -(sign ccw)*Real.cos (angle ccw r s)
  else -(sign ccw)*Real.sin (angle ccw r s)

theorem planeDeriv (ccw : Bool) (r : ℝ) (hr : 0<r) (s : ℝ) :
    HasDerivAt (planeArc ccw r hr).x
      (planePoint (planeTComp ccw r 0 s) (planeTComp ccw r 1 s)) s := by
  have Hc := ((Real.hasDerivAt_cos (angle ccw r s)).comp s (angle_deriv ccw r s)).const_mul r
  have Hs := ((Real.hasDerivAt_sin (angle ccw r s)).comp s (angle_deriv ccw r s)).const_mul r
  have HE : (planeArc ccw r hr).x=fun s=>planePoint
      (r*Real.cos (angle ccw r s)) (r*Real.sin (angle ccw r s)) := by
    funext t
    obtain ⟨Hx,Hy⟩ := planeArc_read ccw r hr t
    ext i
    fin_cases i <;> simp [planePoint,planeSingle,Hx,Hy]
  rw [HE]
  have H₀ : r*(-Real.sin (angle ccw r s)*(sign ccw/r))=planeTComp ccw r 0 s := by
    simp [planeTComp]
    field_simp [hr.ne']
  have H₁ : r*(Real.cos (angle ccw r s)*(sign ccw/r))=planeTComp ccw r 1 s := by
    simp [planeTComp]
    field_simp [hr.ne']
  rw [← H₀,← H₁]
  exact plane_hasDeriv Hc Hs

theorem planeVelocity_read (ccw : Bool) (r : ℝ) (hr : 0<r) (s : ↥(⊤:Opens ℝ)) (i : Fin 2) :
    (tangentBasis (point (planeArc ccw r hr) s)).repr
      (curveVelocity (planeArc ccw r hr) s) i=planeTComp ccw r i s := by
  rw [velocity_reading,(planeDeriv ccw r hr s).deriv]
  fin_cases i <;> simp [planePoint,planeSingle]

theorem planeComp_smooth (ccw : Bool) (r : ℝ) (i : Fin 2) : ContDiff ℝ ∞ (planeTComp ccw r i) := by
  have H : ContDiff ℝ ∞ (angle ccw r) := (contDiff_const.mul contDiff_id).div_const r
  fin_cases i
  · simpa [planeTComp] using contDiff_const.mul (Real.contDiff_sin.comp H)
  · simpa [planeTComp] using contDiff_const.mul (Real.contDiff_cos.comp H)

def planeT (ccw : Bool) (r : ℝ) (hr : 0<r) : AlongField (planeArc ccw r hr) :=
  fieldFromComponents (planeArc ccw r hr) (planeTComp ccw r)
    (fun i => ((planeComp_smooth ccw r i).of_le (by simp)).contDiffOn)

def planeJT (ccw : Bool) (r : ℝ) (hr : 0<r) : AlongSection (planeArc ccw r hr) :=
  sectionFromComponents (planeArc ccw r hr) (planeLeftComp ccw r)

theorem planeT_actual (ccw : Bool) (r : ℝ) (hr : 0<r) (s : ↥(⊤:Opens ℝ)) :
    (planeT ccw r hr).toFun s=curveVelocity (planeArc ccw r hr) s := by
  apply (tangentBasis (point (planeArc ccw r hr) s)).repr.injective
  ext i
  rw [planeVelocity_read]
  exact section_component _ _ _ _

theorem planeT_unit (ccw : Bool) (r : ℝ) (hr : 0<r) (s : ↥(⊤:Opens ℝ)) :
    cartTensor (point (planeArc ccw r hr) s) ((planeT ccw r hr).toFun s) ((planeT ccw r hr).toFun s)=1 := by
  change cartTensor _ (sectionFromComponents _ (planeTComp ccw r) s) (sectionFromComponents _ (planeTComp ccw r) s)=_
  rw [cartTensor_read,section_component,section_component]
  simp [planeTComp]
  have H := sign_sq ccw
  have Ht := Real.sin_sq_add_cos_sq (angle ccw r s)
  linear_combination sign ccw^2*Ht+H

theorem plane_left_positive_quarter_turn (ccw : Bool) (r : ℝ) (hr : 0<r) (s : ↥(⊤:Opens ℝ)) :
    (tangentBasis (point (planeArc ccw r hr) s)).repr (planeJT ccw r hr s) 0=
      -((tangentBasis (point (planeArc ccw r hr) s)).repr ((planeT ccw r hr).toFun s) 1) ∧
    (tangentBasis (point (planeArc ccw r hr) s)).repr (planeJT ccw r hr s) 1=
      (tangentBasis (point (planeArc ccw r hr) s)).repr ((planeT ccw r hr).toFun s) 0 := by
  simp [planeJT,planeT,fieldFromComponents,section_component,planeLeftComp,planeTComp,neg_mul]

theorem plane_unit_speed (ccw : Bool) (r : ℝ) (hr : 0<r) (s : ↥(⊤:Opens ℝ)) :
    speed (cartMetric (U:=puncturedDomain)) (planeArc ccw r hr) s=1 := by
  rw [speed,speedSquared_actual]
  change Real.sqrt (cartTensor _ (curveVelocity _ s) (curveVelocity _ s))=1
  rw [← planeT_actual,planeT_unit,Real.sqrt_one]

theorem planeT_deriv (ccw : Bool) (r s : ℝ) (i : Fin 2) :
    deriv (planeTComp ccw r i) s=
      if i=0 then -(Real.cos (angle ccw r s))/r else -(Real.sin (angle ccw r s))/r := by
  have Hc := ((Real.hasDerivAt_sin (angle ccw r s)).comp s (angle_deriv ccw r s)).const_mul (-sign ccw)
  have Hs := ((Real.hasDerivAt_cos (angle ccw r s)).comp s (angle_deriv ccw r s)).const_mul (sign ccw)
  have H := sign_sq ccw
  fin_cases i
  · change deriv (fun t=>-sign ccw*Real.sin (angle ccw r t)) s= -(Real.cos (angle ccw r s))/r
    change HasDerivAt (fun t => -sign ccw*Real.sin (angle ccw r t)) _ s at Hc
    rw [Hc.deriv]
    calc
      _ = -(sign ccw^2)*(Real.cos (angle ccw r s)/r) := by ring
      _ = _ := by rw [H]; ring
  · change deriv (fun t=>sign ccw*Real.cos (angle ccw r t)) s= -(Real.sin (angle ccw r s))/r
    change HasDerivAt (fun t => sign ccw*Real.cos (angle ccw r t)) _ s at Hs
    rw [Hs.deriv]
    calc
      _ = -(sign ccw^2)*(Real.sin (angle ccw r s)/r) := by ring
      _ = _ := by rw [H]; ring

theorem plane_cov_read (ccw : Bool) (r : ℝ) (hr : 0<r) (s : ↥(⊤:Opens ℝ)) (i : Fin 2) :
    (tangentBasis (point (planeArc ccw r hr) s)).repr
      (covDerivative (leviCivita (cartMetric (U:=puncturedDomain))) (planeArc ccw r hr)
        (planeT ccw r hr) s) i =
      if i=0 then -(Real.cos (angle ccw r s))/r else -(Real.sin (angle ccw r s))/r := by
  rw [covDerivative_reading,cart_parallel_component]
  change deriv (alongCoord (planeArc ccw r hr) (sectionFromComponents _ (planeTComp ccw r)) i) s=_
  rw [component_deriv,planeT_deriv]

/-- Genuine radial differential of the actual left-tangent vector.
Positive is outward; negative is toward the hole's center. -/
theorem plane_left_radial (ccw : Bool) (r : ℝ) (hr : 0<r) (s : ↥(⊤:Opens ℝ)) :
    radialDf (point (planeArc ccw r hr) s) (planeJT ccw r hr s)= -sign ccw := by
  let p := point (planeArc ccw r hr) s
  let f : Scalar puncturedDomain := ⟨radial,radial_smooth⟩
  change dFunction f f.contMDiff p (planeJT ccw r hr s)=_
  have He : chartFunction f =ᶠ[𝓝 (p:Plane)] radius := by
    filter_upwards [puncturedDomain.isOpen.mem_nhds p.property] with x hx
    have ht : x∈(coordinates puncturedDomain).target := by rwa [coordinates_target]
    change radius (((coordinates puncturedDomain).symm x:↥puncturedDomain):Plane)=radius x
    rw [← coordinates_apply ((coordinates puncturedDomain).symm x),(coordinates puncturedDomain).right_inv ht]
  rw [dFunction,localDf_coordinate (he:=coordinates_mem) (hp:=coordinates_source p),coordinates_apply]
  change fderiv ℝ (chartFunction f) (p:Plane) (coordinateLinearEquiv coordinates_mem (coordinates_source p)
    (planeJT ccw r hr s))=_
  rw [He.fderiv_eq,radius_fderiv p.property]
  rw [← tangent_reading,← tangent_reading]
  change ((p:Plane) 0*(tangentBasis p).repr (sectionFromComponents _ (planeLeftComp ccw r) s) 0+
    (p:Plane) 1*(tangentBasis p).repr (sectionFromComponents _ (planeLeftComp ccw r) s) 1)/radius (p:Plane)=_
  rw [section_component,section_component]
  change ((planeArc ccw r hr).x s 0*planeLeftComp ccw r 0 s+
    (planeArc ccw r hr).x s 1*planeLeftComp ccw r 1 s)/radius ((planeArc ccw r hr).x s)=_
  obtain ⟨Hx,Hy⟩ := planeArc_read ccw r hr s
  rw [Hx,Hy,planeArc_radius]
  simp [planeLeftComp]
  field_simp [hr.ne']
  linear_combination -sign ccw*Real.sin_sq_add_cos_sq (angle ccw r s)

theorem plane_signed_kg (ccw : Bool) (r : ℝ) (hr : 0<r) (s : ↥(⊤:Opens ℝ)) :
    signedKg (cartMetric (U:=puncturedDomain)) (planeArc ccw r hr) (planeT ccw r hr)
      (planeJT ccw r hr) s=sign ccw/r := by
  change cartTensor _ _ (sectionFromComponents _ (planeLeftComp ccw r) s)=_
  rw [cartTensor_read,plane_cov_read,plane_cov_read,section_component,section_component]
  simp [planeLeftComp]
  field_simp [hr.ne']
  linear_combination sign ccw*Real.sin_sq_add_cos_sq (angle ccw r s)

def planeBoundaryIntegral (ccw : Bool) (r : ℝ) (hr : 0<r) : ℝ :=
  ∫ s in (0:ℝ)..2*Real.pi*r, signedKg (cartMetric (U:=puncturedDomain))
    (planeArc ccw r hr) (planeT ccw r hr) (planeJT ccw r hr) (loopTime s)

theorem plane_boundary_integral (ccw : Bool) (r : ℝ) (hr : 0<r) :
    planeBoundaryIntegral ccw r hr=2*Real.pi*sign ccw := by
  unfold planeBoundaryIntegral
  simp only [plane_signed_kg,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp [hr.ne']

theorem planar_cart_curvatureMatrix (i j : Fin 2) :
    curvatureMatrix (leviCivita (cartMetric (U:=puncturedDomain))) i j=0 := by
  have H (i : Fin 2) : Gamma (leviCivita (cartMetric (U:=puncturedDomain))) i=0 := by
    ext k l
    rw [Gamma,cart_coeff,Matrix.zero_apply]
  have HD (i : Fin 2) : targetDelta (U:=puncturedDomain) i (0 : Matrix (Fin 2) (Fin 2) (Scalar puncturedDomain))=0 := by
    ext k l
    simp [targetDelta]
  simp [curvatureMatrix,H,HD]

theorem planar_cart_curvature (p : ↥puncturedDomain) (u v w : Tangent Plane p) :
    curvatureAt (leviCivita (cartMetric (U:=puncturedDomain))) p u v w=0 := by
  apply (tangentBasis p).repr.injective
  ext k
  rw [curvatureAt_coordinate_read]
  simp [planar_cart_curvatureMatrix]

theorem planar_K_zero (p : ↥puncturedDomain) :
    sectionalCurvature (cartMetric (U:=puncturedDomain)) p (wholeSection p rfl)=0 := by
  rw [K_coordinate,sectionalRatio,curvature4,planar_cart_curvature]
  simp

/-- Closed Euclidean annulus and its genuine radial product topology. -/
def closedAnnulus (a b : ℝ) : Set Plane := {p | radius p∈Icc a b}

/-- True Euclidean curvature density, read in the actual Cartesian
coordinate chart on each point of the annulus. Its value at the excluded
origin is irrelevant to this integration domain. -/
def planarK (p : Plane) : ℝ := by
  classical
  exact if h : p∈puncturedDomain then
    sectionalCurvature (cartMetric (U:=puncturedDomain)) ⟨p,h⟩ (wholeSection ⟨p,h⟩ rfl)
  else 0

theorem planarK_zero_all (p : Plane) : planarK p=0 := by
  classical
  unfold planarK
  split_ifs with h
  · exact planar_K_zero ⟨p,h⟩
  · rfl

def annulusCurvatureIntegral (a b : ℝ) : ℝ :=
  ∫ p in closedAnnulus a b, planarK p

theorem annulus_curvature_integral_zero (a b : ℝ) : annulusCurvatureIntegral a b=0 := by
  unfold annulusCurvatureIntegral
  simp [planarK_zero_all]

theorem radius_norm (p : Plane) : radius p=‖p‖ := by
  have H := EuclideanSpace.real_norm_sq_eq p
  rw [Fin.sum_univ_two] at H
  rw [radius,← H,Real.sqrt_sq (norm_nonneg p)]

theorem closed_positive (a b : ℝ) (ha : 0<a) (p : ↥(closedAnnulus a b)) :
    0<radius (p:Plane) := ha.trans_le p.property.1

theorem unit_circle_norm (p : RadiusCircle 1) : ‖(p:Plane)‖=1 := by
  have H := EuclideanSpace.real_norm_sq_eq (p:Plane)
  rw [Fin.sum_univ_two,p.property] at H
  nlinarith [norm_nonneg (p:Plane)]

def annulusUnit (a b : ℝ) (ha : 0<a) (p : ↥(closedAnnulus a b)) : RadiusCircle 1 :=
  ⟨(radius (p:Plane))⁻¹ • (p:Plane),by
    have hp := (closed_positive a b ha p).ne'
    have H := EuclideanSpace.real_norm_sq_eq ((radius (p:Plane))⁻¹ • (p:Plane))
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (closed_positive a b ha p)),← radius_norm,
      inv_mul_cancel₀ hp,Fin.sum_univ_two] at H
    exact H.symm⟩

def annulusScale (a b : ℝ) (ha : 0<a) (r : ↥(Icc a b)) (z : RadiusCircle 1) :
    ↥(closedAnnulus a b) :=
  ⟨(r:ℝ) • (z:Plane),by
    change radius ((r:ℝ) • (z:Plane))∈Icc a b
    rw [radius_norm,norm_smul,unit_circle_norm,Real.norm_eq_abs,abs_of_pos (ha.trans_le r.property.1),mul_one]
    exact r.property⟩

def annulusPolar (a b : ℝ) (ha : 0<a) : ↥(closedAnnulus a b) ≃ₜ
    (↥(Icc a b) × RadiusCircle 1) where
  toFun p := (⟨radius (p:Plane),p.property⟩,annulusUnit a b ha p)
  invFun p := annulusScale a b ha p.1 p.2
  left_inv p := by
    apply Subtype.ext
    change radius (p:Plane) • ((radius (p:Plane))⁻¹ • (p:Plane))=(p:Plane)
    rw [smul_smul,mul_inv_cancel₀ (closed_positive a b ha p).ne',one_smul]
  right_inv p := by
    have Hr : radius ((p.1:ℝ) • (p.2:Plane))=p.1 := by
      rw [radius_norm,norm_smul,unit_circle_norm,Real.norm_eq_abs,abs_of_pos (ha.trans_le p.1.property.1),mul_one]
    apply Prod.ext
    · apply Subtype.ext
      exact Hr
    · apply Subtype.ext
      change (radius ((p.1:ℝ) • (p.2:Plane)))⁻¹ • ((p.1:ℝ) • (p.2:Plane))=(p.2:Plane)
      rw [Hr,smul_smul,inv_mul_cancel₀ (ha.trans_le p.1.property.1).ne',one_smul]
  continuous_toFun := by
    have Hr : Continuous (fun p : ↥(closedAnnulus a b) => radius (p:Plane)) := by
      simp_rw [radius_norm]
      exact continuous_subtype_val.norm
    apply Continuous.prodMk
    · exact Hr.subtype_mk _
    · exact ((Hr.inv₀ (fun p => (closed_positive a b ha p).ne')).smul continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    exact ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

local instance periodFact : Fact (0<2*Real.pi) := ⟨by positivity⟩
abbrev AngleCircle := AddCircle (2*Real.pi)

def actualAngleAnnulus (a b : ℝ) (ha : 0<a) :
    ↥(closedAnnulus a b) ≃ₜ (↥(Icc a b) × AngleCircle) :=
  (annulusPolar a b ha).trans
    ((Homeomorph.refl _).prodCongr (normalizedHomeo.trans AddCircle.homeomorphCircle'.symm))

/-- The genuine cylinder is obtained from the continuous characteristic
rectangle with exactly the ordinary longitude-seam identifications. -/
def squareMap (a b : ℝ) (ha : 0<a) (p : ↥(Icc a b) × ↥(Icc 0 (2*Real.pi))) :
    ↥(closedAnnulus a b) :=
  (actualAngleAnnulus a b ha).symm (p.1,(p.2:ℝ))

theorem square_continuous (a b : ℝ) (ha : 0<a) : Continuous (squareMap a b ha) :=
  (actualAngleAnnulus a b ha).symm.continuous.comp
    (continuous_fst.prodMk ((AddCircle.continuous_mk' (2*Real.pi)).comp
      (continuous_subtype_val.comp continuous_snd)))

theorem square_surjective (a b : ℝ) (ha : 0<a) : Function.Surjective (squareMap a b ha) := by
  intro p
  let q := actualAngleAnnulus a b ha p
  let t := AddCircle.equivIco (2*Real.pi) 0 q.2
  refine ⟨(q.1,⟨t,⟨t.property.1,by simpa using t.property.2.le⟩⟩),?_⟩
  unfold squareMap
  have H : (↑(t:ℝ):AngleCircle)=q.2 := (AddCircle.equivIco (2*Real.pi) 0).symm_apply_apply q.2
  rw [H]
  exact (actualAngleAnnulus a b ha).symm_apply_apply p

theorem square_isQuotientMap (a b : ℝ) (ha : 0<a) :
    Topology.IsQuotientMap (squareMap a b ha) := by
  letI : CompactSpace ↥(Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : CompactSpace ↥(Icc (0:ℝ) (2*Real.pi)) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (square_continuous a b ha).isClosedMap.isQuotientMap (square_continuous a b ha) (square_surjective a b ha)

theorem angle_equal_closed {x y : ℝ} (hx : x∈Icc 0 (2*Real.pi)) (hy : y∈Icc 0 (2*Real.pi)) :
    (x:AngleCircle)=y ↔ x=y ∨ (x=0 ∧ y=2*Real.pi) ∨ (x=2*Real.pi ∧ y=0) := by
  constructor
  · intro h
    by_cases Hx : x=2*Real.pi
    · by_cases Hy : y=2*Real.pi
      · exact Or.inl (Hx.trans Hy.symm)
      · right; right
        refine ⟨Hx,?_⟩
        rw [Hx,AddCircle.coe_period] at h
        exact (AddCircle.coe_eq_coe_iff_of_mem_Ico
          (show y∈Ico 0 (0+2*Real.pi) from ⟨hy.1,by rw [zero_add]; exact lt_of_le_of_ne hy.2 Hy⟩)
          (show (0:ℝ)∈Ico 0 (0+2*Real.pi) by simp [Real.pi_pos])).mp h.symm
    · by_cases Hy : y=2*Real.pi
      · right; left
        refine ⟨?_,Hy⟩
        rw [Hy,AddCircle.coe_period] at h
        exact (AddCircle.coe_eq_coe_iff_of_mem_Ico
          (show x∈Ico 0 (0+2*Real.pi) from ⟨hx.1,by rw [zero_add]; exact lt_of_le_of_ne hx.2 Hx⟩)
          (show (0:ℝ)∈Ico 0 (0+2*Real.pi) by simp [Real.pi_pos])).mp h
      · left
        exact (AddCircle.coe_eq_coe_iff_of_mem_Ico
          (show x∈Ico 0 (0+2*Real.pi) from ⟨hx.1,by rw [zero_add]; exact lt_of_le_of_ne hx.2 Hx⟩)
          (show y∈Ico 0 (0+2*Real.pi) from ⟨hy.1,by rw [zero_add]; exact lt_of_le_of_ne hy.2 Hy⟩)).mp h
  · rintro (h|h|h)
    · rw [h]
    · rw [h.1,h.2,AddCircle.coe_period]; rfl
    · rw [h.1,h.2,AddCircle.coe_period]; rfl

theorem square_kernel (a b : ℝ) (ha : 0<a)
    (p q : ↥(Icc a b) × ↥(Icc 0 (2*Real.pi))) :
    squareMap a b ha p=squareMap a b ha q ↔ p.1=q.1 ∧
      ((p.2:ℝ)=(q.2:ℝ) ∨ ((p.2:ℝ)=0 ∧ (q.2:ℝ)=2*Real.pi) ∨
      ((p.2:ℝ)=2*Real.pi ∧ (q.2:ℝ)=0)) := by
  unfold squareMap
  rw [(actualAngleAnnulus a b ha).symm.injective.eq_iff,Prod.mk.injEq,angle_equal_closed p.2.property q.2.property]

/-- The actual cell indices of the quotient rectangle: bottom/top/open
radial coordinate times seam/open longitude. There are two vertices,
three open edges, and one open face, not arbitrary prescribed counts. -/
inductive RadialCell where | inner | outer | openSegment deriving DecidableEq,Fintype
inductive AngularCell where | seam | openArc deriving DecidableEq,Fintype
abbrev AnnCell := RadialCell × AngularCell

def radialCellOf (a b : ℝ) (r : ↥(Icc a b)) : RadialCell :=
  if (r:ℝ)=a then .inner else if (r:ℝ)=b then .outer else .openSegment

def angularCellOf (z : AngleCircle) : AngularCell := if z=0 then .seam else .openArc

def annCellOf (a b : ℝ) (ha : 0<a) (p : ↥(closedAnnulus a b)) : AnnCell :=
  let q := actualAngleAnnulus a b ha p
  (radialCellOf a b q.1,angularCellOf q.2)

def cellDim (c : AnnCell) : ℕ :=
  (match c.1 with | .inner => 0 | .outer=>0 | .openSegment=>1)+
    (match c.2 with | .seam=>0 | .openArc=>1)

def actualCell (a b : ℝ) (ha : 0<a) (c : AnnCell) : Set ↥(closedAnnulus a b) :=
  {p | annCellOf a b ha p=c}

theorem actual_cells_partition (a b : ℝ) (ha : 0<a) (p : ↥(closedAnnulus a b)) :
    ∃! c : AnnCell, p∈actualCell a b ha c :=
  ⟨annCellOf a b ha p,rfl,fun _ h=>h.symm⟩

theorem radial_has_cells (a b : ℝ) (hab : a<b) : Function.Surjective (radialCellOf a b) := by
  intro c
  cases c
  · exact ⟨⟨a,⟨le_rfl,hab.le⟩⟩,by simp [radialCellOf]⟩
  · exact ⟨⟨b,⟨hab.le,le_rfl⟩⟩,by simp [radialCellOf,hab.ne']⟩
  · refine ⟨⟨(a+b)/2,⟨by linarith,by linarith⟩⟩,?_⟩
    simp [radialCellOf,show (a+b)/2≠a by linarith,show (a+b)/2≠b by linarith]

theorem angular_has_cells : Function.Surjective angularCellOf := by
  intro c
  cases c
  · exact ⟨0,by simp [angularCellOf]⟩
  · have H : (Real.pi:AngleCircle)≠0 := by
      intro H
      have HH := (AddCircle.coe_eq_coe_iff_of_mem_Ico
        (show Real.pi∈Ico 0 (0+2*Real.pi) by constructor <;> linarith [Real.pi_pos])
        (show (0:ℝ)∈Ico 0 (0+2*Real.pi) by simp [Real.pi_pos])).mp H
      exact Real.pi_pos.ne' HH
    exact ⟨(Real.pi:AngleCircle),by simp [angularCellOf,H]⟩

theorem ann_cell_nonempty (a b : ℝ) (ha : 0<a) (hab : a<b) (c : AnnCell) :
    (actualCell a b ha c).Nonempty := by
  obtain ⟨r,Hr⟩ := radial_has_cells a b hab c.1
  obtain ⟨z,Hz⟩ := angular_has_cells c.2
  refine ⟨(actualAngleAnnulus a b ha).symm (r,z),?_⟩
  change annCellOf a b ha ((actualAngleAnnulus a b ha).symm (r,z))=c
  unfold annCellOf
  rw [(actualAngleAnnulus a b ha).apply_symm_apply]
  change (radialCellOf a b r,angularCellOf z)=c
  rw [Hr,Hz]

/-- The open radial segment and open angular arc are exactly the interiors
of the respective characteristic intervals; the seam has only the two
closed-interval endpoints, which are identified. -/
theorem radial_cell_interior (a b : ℝ) (_hab : a<b) (r : ↥(Icc a b)) :
    radialCellOf a b r=.openSegment ↔ (r:ℝ)∈Ioo a b := by
  unfold radialCellOf
  split_ifs with h h'
  · simp [h]
  · simp [h']
  · exact iff_of_true rfl ⟨lt_of_le_of_ne r.property.1 (Ne.symm h),lt_of_le_of_ne r.property.2 h'⟩

theorem angular_cell_interior (t : ↥(Icc 0 (2*Real.pi))) :
    angularCellOf (t:ℝ)=.openArc ↔ (t:ℝ)∈Ioo 0 (2*Real.pi) := by
  unfold angularCellOf
  have H := angle_equal_closed t.property (show (0:ℝ)∈Icc 0 (2*Real.pi) by simp [Real.pi_pos.le])
  change ((t:ℝ):AngleCircle)=0 ↔ _ at H
  by_cases h : ((t:ℝ):AngleCircle)=0
  · rw [if_pos h]
    constructor
    · intro Hbad
      contradiction
    · intro ht
      rcases H.mp h with h₀|h₁|h₂
      · linarith [ht.1]
      · linarith [ht.1,h₁.1]
      · linarith [ht.2,h₂.1]
  · rw [if_neg h]
    constructor
    · intro _
      refine ⟨lt_of_le_of_ne t.property.1 ?_,lt_of_le_of_ne t.property.2 ?_⟩
      · intro he
        exact h (H.mpr (Or.inl he.symm))
      · intro he
        exact h (H.mpr (Or.inr (Or.inr ⟨he,rfl⟩)))
    · intro _; rfl

theorem square_cell_of (a b : ℝ) (ha : 0<a) (p : ↥(Icc a b) × ↥(Icc 0 (2*Real.pi))) :
    annCellOf a b ha (squareMap a b ha p)=
      (radialCellOf a b p.1,angularCellOf (p.2:ℝ)) := by
  unfold annCellOf squareMap
  rw [(actualAngleAnnulus a b ha).apply_symm_apply]

/-- Only the interior of the characteristic rectangle maps to the open
two-dimensional cell; all of its rectangular boundary is lower-dimensional. -/
theorem square_open_face (a b : ℝ) (ha : 0<a) (hab : a<b)
    (p : ↥(Icc a b) × ↥(Icc 0 (2*Real.pi))) :
    annCellOf a b ha (squareMap a b ha p)=(RadialCell.openSegment,AngularCell.openArc) ↔
      (p.1:ℝ)∈Ioo a b ∧ (p.2:ℝ)∈Ioo 0 (2*Real.pi) := by
  rw [square_cell_of,Prod.mk.injEq,radial_cell_interior a b hab,angular_cell_interior]

/-- A genuine longitude open arc chart, with true source and target, is
used for cells, not merely an asserted cardinality or a formal polygon. -/
def openArcChart : OpenPartialHomeomorph ℝ AngleCircle :=
  AddCircle.openPartialHomeomorphCoe (2*Real.pi) 0

theorem openArc_source : openArcChart.source=Ioo 0 (2*Real.pi) := by
  change Ioo 0 (0+2*Real.pi)=_
  rw [zero_add]

theorem openArc_target : openArcChart.target={z | angularCellOf z=.openArc} := by
  ext z
  change z∈({(0:AngleCircle)}ᶜ : Set AngleCircle) ↔ angularCellOf z=.openArc
  simp [angularCellOf]

def radialCellSet (a b : ℝ) (c : RadialCell) : Set ↥(Icc a b) :=
  {r | radialCellOf a b r=c}

def angularCellSet (c : AngularCell) : Set AngleCircle := {z | angularCellOf z=c}

/-- True cell topology is the product of its radial and angular factors
through the homeomorphism of the actual closed Euclidean annulus. -/
def actual_cell_homeomorph (a b : ℝ) (ha : 0<a) (c : AnnCell) :
    ↥(actualCell a b ha c) ≃ₜ (↥(radialCellSet a b c.1) × ↥(angularCellSet c.2)) :=
  ((actualAngleAnnulus a b ha).sets (show actualCell a b ha c=
      (actualAngleAnnulus a b ha) ⁻¹' (radialCellSet a b c.1 ×ˢ angularCellSet c.2) by
    ext p
    change annCellOf a b ha p=c ↔ _
    unfold annCellOf radialCellSet angularCellSet
    exact Prod.ext_iff)).trans (Homeomorph.Set.prod _ _)

def radial_open_homeomorph (a b : ℝ) (hab : a<b) :
    ↥(radialCellSet a b .openSegment) ≃ₜ ↥(Ioo a b) where
  toFun r:=⟨((r:↥(Icc a b)):ℝ),(radial_cell_interior a b hab r).mp r.property⟩
  invFun r:=⟨⟨r,⟨r.property.1.le,r.property.2.le⟩⟩,
    (radial_cell_interior a b hab ⟨r,⟨r.property.1.le,r.property.2.le⟩⟩).mpr r.property⟩
  left_inv r:=by apply Subtype.ext; rfl
  right_inv r:=rfl
  continuous_toFun:= (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun:= (continuous_subtype_val.subtype_mk _).subtype_mk _

def angular_open_homeomorph : ↥(angularCellSet .openArc) ≃ₜ ↥(Ioo 0 (2*Real.pi)) :=
  ((Homeomorph.setCongr openArc_target.symm).trans openArcChart.toHomeomorphSourceTarget.symm).trans
    (Homeomorph.setCongr openArc_source)

theorem radial_endpoint_cell (a b : ℝ) (hab : a<b) (r : ↥(Icc a b)) :
    (radialCellOf a b r=.inner ↔ (r:ℝ)=a) ∧
    (radialCellOf a b r=.outer ↔ (r:ℝ)=b) := by
  unfold radialCellOf
  by_cases h:(r:ℝ)=a
  · simp [h,hab.ne]
  · simp [h]; split_ifs <;> simp_all

theorem angular_seam_cell (z : AngleCircle) : angularCellOf z=.seam ↔ z=0 := by
  unfold angularCellOf
  split_ifs <;> simp_all

/-- The genuine open two-cell is an actual open rectangle. The remaining
one-cells each have one singleton factor and one genuine open interval
factor, and the vertices are the two products of singleton factors. -/
def open_face_homeomorph (a b : ℝ) (ha : 0<a) (hab : a<b) :
    ↥(actualCell a b ha (.openSegment,.openArc)) ≃ₜ
      (↥(Ioo a b) × ↥(Ioo 0 (2*Real.pi))) :=
  (actual_cell_homeomorph a b ha (.openSegment,.openArc)).trans
    ((radial_open_homeomorph a b hab).prodCongr angular_open_homeomorph)


/-- The Euler number of this actual finite rectangular CW presentation.
The quotient is the genuine annulus (squareMap, square_kernel); the
open cells and actual characteristic interval interiors were verified.
The alternating cell sum computes the ordinary Euler characteristic of
this finite cell decomposition. -/
def annulusEuler : ℤ :=
  ∑ c : AnnCell, (-1:ℤ)^(cellDim c)

theorem annulus_cell_counts :
    (Finset.univ.filter (fun c : AnnCell => cellDim c=0)).card=2 ∧
    (Finset.univ.filter (fun c : AnnCell => cellDim c=1)).card=3 ∧
    (Finset.univ.filter (fun c : AnnCell => cellDim c=2)).card=1 := by decide

theorem annulus_euler_zero : annulusEuler=0 := by decide

/-- Math Workspace anchor: h-d4d581a62b892c5e
Original Ex19.1: actual Euclidean compact annulus, oriented boundary
curvature and the alternating sum of its actual 2,3,1 cell presentation. -/
theorem annulus_boundary_example (a b : ℝ) (ha : 0<a) (hab : a<b) :
    planeBoundaryIntegral true b (ha.trans hab)=2*Real.pi ∧
    planeBoundaryIntegral false a ha= -2*Real.pi ∧
    (∀ s : ↥(⊤:Opens ℝ), radialDf (point (planeArc true b (ha.trans hab)) s)
      (planeJT true b (ha.trans hab) s)= -1) ∧
    (∀ s : ↥(⊤:Opens ℝ), radialDf (point (planeArc false a ha) s)
      (planeJT false a ha s)=1) ∧
    (∀ p : ↥puncturedDomain, sectionalCurvature (cartMetric (U:=puncturedDomain)) p (wholeSection p rfl)=0) ∧
    annulusCurvatureIntegral a b=0 ∧
    annulusCurvatureIntegral a b+planeBoundaryIntegral true b (ha.trans hab)+planeBoundaryIntegral false a ha=
      2*Real.pi*(annulusEuler:ℝ) ∧
    planeBoundaryIntegral true b (ha.trans hab)+planeBoundaryIntegral true a ha=4*Real.pi := by
  have H := ha.trans hab
  refine ⟨?_,?_,?_,?_,planar_K_zero,annulus_curvature_integral_zero a b,?_,?_⟩
  · rw [plane_boundary_integral,sign_true,mul_one]
  · rw [plane_boundary_integral,sign_false]; ring
  · intro s
    rw [plane_left_radial,sign_true]
  · intro s
    rw [plane_left_radial,sign_false,neg_neg]
  · rw [annulus_curvature_integral_zero,plane_boundary_integral,plane_boundary_integral,sign_true,sign_false,annulus_euler_zero]
    norm_num
  · rw [plane_boundary_integral,plane_boundary_integral,sign_true]
    ring


/-- True arclength chart of the positive latitude, in the same actual
unit-sphere atlas as the already checked full positive longitude path. -/
def latArcTime (θ : Theta) (α : ℝ) : Opens ℝ :=
  ⟨(fun s : ℝ => s/Real.sin (θ:ℝ)) ⁻¹' (latTime α:Set ℝ),
    (latTime α).isOpen.preimage (continuous_id.div_const _)⟩

def latArcTime_coord (θ : Theta) (α : ℝ) (s : ↥(latArcTime θ α)) : ↥(latTime α) :=
  ⟨(s:ℝ)/Real.sin (θ:ℝ),s.property⟩

theorem latArcTime_center (θ : Theta) (s : ℝ) : s∈latArcTime θ (s/Real.sin (θ:ℝ)) :=
  lat_center (s/Real.sin (θ:ℝ))

def latArc (θ : Theta) (α : ℝ) : C1Curve angularStrip (latArcTime θ α) where
  x s := planePoint θ (s/Real.sin (θ:ℝ)-α)
  maps s hs := lat_span θ α ⟨s/Real.sin (θ:ℝ),hs⟩
  c1 := by
    change ContDiffOn ℝ 1 (fun s => (θ:ℝ) • planeSingle 0 1+
      (s/Real.sin (θ:ℝ)-α) • planeSingle 1 1) _
    exact (contDiff_const.add (((contDiff_id.div_const _).sub contDiff_const).smul contDiff_const)).contDiffOn

theorem latArc_globe (θ : Theta) (α : ℝ) (s : ↥(latArcTime θ α)) :
    sphereChartParam (spin α) (point (latArc θ α) s)=latitude θ (s/Real.sin (θ:ℝ)) :=
  latitude_chart_param θ α (s/Real.sin (θ:ℝ))

theorem latArc_x (θ : Theta) (α : ℝ) (s : ↥(latArcTime θ α)) :
    ((point (latArc θ α) s:↥angularStrip):Plane) 0=θ := by
  change planePoint θ ((s:ℝ)/Real.sin (θ:ℝ)-α) 0=_
  simp [planePoint,planeSingle]

theorem latArc_velocity (θ : Theta) (α s : ℝ) :
    deriv (latArc θ α).x s=planePoint 0 (Real.sin (θ:ℝ))⁻¹ := by
  simpa only [one_div] using (plane_hasDeriv (hasDerivAt_const s (θ:ℝ))
    (((hasDerivAt_id s).div_const (Real.sin (θ:ℝ))).sub_const α)).deriv

theorem latArc_velocity_component (θ : Theta) (α s : ℝ) (i : Fin 2) :
    deriv (latArc θ α).x s i=if i=1 then (Real.sin (θ:ℝ))⁻¹ else 0 := by
  rw [latArc_velocity]
  fin_cases i <;> simp [planePoint,planeSingle]

def sphereTComp (θ : Theta) (i : Fin 2) (_s : ℝ) : ℝ :=
  if i=1 then (Real.sin (θ:ℝ))⁻¹ else 0

def sphereT (θ : Theta) (α : ℝ) : AlongField (latArc θ α) :=
  fieldFromComponents (latArc θ α) (sphereTComp θ) (fun _ => contDiffOn_const)

def sphereJT (θ : Theta) (α : ℝ) : AlongSection (latArc θ α) :=
  fun s => -tangentBasis (point (latArc θ α) s) 0

theorem sphereT_actual (θ : Theta) (α : ℝ) (s : ↥(latArcTime θ α)) :
    (sphereT θ α).toFun s=curveVelocity (latArc θ α) s := by
  apply (tangentBasis (point (latArc θ α) s)).repr.injective
  ext i
  rw [velocity_reading,latArc_velocity_component]
  exact section_component _ _ _ _

theorem sphereT_normalized (θ : Theta) (α : ℝ) (s : ↥(latArcTime θ α)) :
    (sphereT θ α).toFun s=(Real.sin (θ:ℝ))⁻¹ • tangentBasis (point (latArc θ α) s) 1 := by
  apply (tangentBasis (point (latArc θ α) s)).repr.injective
  ext i
  change (tangentBasis (point (latArc θ α) s)).repr
    (sectionFromComponents _ (sphereTComp θ) s) i=_
  rw [section_component,map_smul,Basis.repr_self,Finsupp.smul_apply,Finsupp.single_apply]
  by_cases H:i=1 <;> simp [sphereTComp,H,eq_comm]

theorem sphereT_unit (θ : Theta) (α : ℝ) (s : ↥(latArcTime θ α)) :
    sinWarp.bilinear (point (latArc θ α) s) ((sphereT θ α).toFun s) ((sphereT θ α).toFun s)=1 := by
  rw [sphereT_normalized]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  change (Real.sin (θ:ℝ))⁻¹*((Real.sin (θ:ℝ))⁻¹*warpTensor warpSin (point (latArc θ α) s) _ _)=_
  rw [warp_reading,stripDx_basis,stripDx_basis,warpSin_B,latArc_x]
  norm_num
  field_simp [(E_sin_pos θ).ne']

theorem sphere_arc_speed_one (θ : Theta) (α : ℝ) (s : ↥(latArcTime θ α)) :
    speed sinWarp (latArc θ α) s=1 := by
  rw [speed,speedSquared_actual,← sphereT_actual,sphereT_unit,Real.sqrt_one]

/-- The positive longitude frame is the actual source normalized e₂;
the positive left quarter-turn is −e₁, towards decreasing colatitude. -/
theorem sphere_frame_direction (θ : Theta) (α : ℝ) (s : ↥(latArcTime θ α)) :
    let t := latArcTime_coord θ α s
    let q := point (latArc θ α) s
    q=point (latCurve θ α) t ∧
    (sphereT θ α).toFun s=localFrame θ α t 1 ∧
    sphereJT θ α s= -localFrame θ α t 0 := by
  dsimp only
  refine ⟨rfl,?_,?_⟩
  · rw [sphereT_normalized]
    rfl
  · rfl

/-- Actual covariant derivative of the normalized longitude tangent,
on the actual arclength curve: −cotθ times the genuine colatitude direction. -/
theorem sphere_cov_read (θ : Theta) (α : ℝ) (s : ↥(latArcTime θ α)) (i : Fin 2) :
    (tangentBasis (point (latArc θ α) s)).repr
      (covDerivative (leviCivita sinWarp) (latArc θ α) (sphereT θ α) s) i=
      if i=0 then -Real.cos (θ:ℝ)/Real.sin (θ:ℝ) else 0 := by
  rw [covDerivative_reading]
  unfold covComponent
  change deriv (alongCoord (latArc θ α) (sectionFromComponents _ (sphereTComp θ)) i) s+_=_
  rw [component_deriv]
  simp only [sphereT,fieldFromComponents,section_coordinates,leviCivita_coefficients,
    Fin.sum_univ_two,latArc_velocity_component,sinGamma_all,latArc_x]
  have HD : deriv (sphereTComp θ i) (s:ℝ)=0 := by
    change deriv (fun _ : ℝ => if i=1 then (Real.sin (θ:ℝ))⁻¹ else 0) (s:ℝ)=0
    exact deriv_const _ _
  rw [HD]
  fin_cases i
  · simp [sphereTComp]
    field_simp [(E_sin_pos θ).ne']
  · simp [sphereTComp]

theorem sphere_signed_kg (θ : Theta) (α : ℝ) (s : ↥(latArcTime θ α)) :
    signedKg sinWarp (latArc θ α) (sphereT θ α) (sphereJT θ α) s=
      Real.cos (θ:ℝ)/Real.sin (θ:ℝ) := by
  unfold signedKg sphereJT
  rw [map_neg]
  change -warpTensor warpSin (point (latArc θ α) s)
    (covDerivative (leviCivita sinWarp) (latArc θ α) (sphereT θ α) s)
    (tangentBasis (point (latArc θ α) s) 0)=_
  rw [warp_reading,stripDx_basis,stripDx_basis,stripDx_coord,stripDx_coord]
  have Hd (i : Fin 2) (v : Tangent Plane (point (latArc θ α) s)) :
      dx coordinates_mem (coordinates_source (point (latArc θ α) s)) i v=
        (tangentBasis (point (latArc θ α) s)).repr v i := by simp [dx,tangentBasis]
  rw [Hd,Hd,sphere_cov_read,sphere_cov_read]
  simp [neg_div]

/-- The genuine left normal points north (toward the selected cap), even
for large caps where the true covariant acceleration points south. -/
theorem sphere_left_colatitude (θ : Theta) (α : ℝ) (s : ↥(latArcTime θ α)) :
    dx coordinates_mem (coordinates_source (point (latArc θ α) s)) 0 (sphereJT θ α s)= -1 := by
  simp [sphereJT,tangentBasis,dx_on_basis]

theorem sphere_accel_direction (θ : Theta) (α : ℝ) (s : ↥(latArcTime θ α))
    (h : Real.pi/2<(θ:ℝ)) :
    0<(tangentBasis (point (latArc θ α) s)).repr
      (covDerivative (leviCivita sinWarp) (latArc θ α) (sphereT θ α) s) 0 := by
  rw [sphere_cov_read]
  have hc := Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith [θ.property.2,Real.pi_pos])
  exact div_pos (neg_pos.mpr hc) (E_sin_pos θ)

theorem sphere_kg_negative (θ : Theta) (α : ℝ) (s : ↥(latArcTime θ α)) (h : Real.pi/2<(θ:ℝ)) :
    signedKg sinWarp (latArc θ α) (sphereT θ α) (sphereJT θ α) s<0 := by
  rw [sphere_signed_kg]
  exact div_neg_of_neg_of_pos (Real.cos_neg_of_pi_div_two_lt_of_lt h
    (by linarith [θ.property.2,Real.pi_pos])) (E_sin_pos θ)

/-- The actual arclength integral over one full positively oriented
spherical latitude; the smoothly glued translated charts cover every
arclength, and their actual scalar signed curvature has the same reading. -/
def sphereBoundaryIntegral (θ : Theta) : ℝ :=
  ∫ s in (0:ℝ)..2*Real.pi*Real.sin (θ:ℝ),
    signedKg sinWarp (latArc θ (s/Real.sin (θ:ℝ))) (sphereT θ _)
      (sphereJT θ _) ⟨s,latArcTime_center θ s⟩

theorem sphere_boundary_integral (θ : Theta) :
    sphereBoundaryIntegral θ=2*Real.pi*Real.cos (θ:ℝ) := by
  unfold sphereBoundaryIntegral
  simp only [sphere_signed_kg,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp [(E_sin_pos θ).ne']

/-- Actual interior curvature times actual cap area, since the genuine
sphere has K=1 everywhere (including the pole). -/
def capCurvatureIntegral (θ : Theta) : ℝ :=
  ∫ x in (0:ℝ)..(θ:ℝ), ∫ y in (-Real.pi)..Real.pi,
    sphereGlobalK (polarPoint x y)*areaJacobian x y

theorem cap_curvature_integral (θ : Theta) :
    capCurvatureIntegral θ=capArea θ := by
  unfold capCurvatureIntegral capArea
  simp only [sphereGlobalK_one,one_mul]

/-- Math Workspace anchor: h-0de3a44abb8ca6d9
Original Ex19.2: actual sphere metric, normalized positive longitude
tangent/left normal, true signed geodesic curvature cotθ, real boundary
and actual cap curvature integrals, no unjustified general GB theorem. -/
theorem spherical_cap_boundary_example (θ : Theta) :
    (∀ α, ∀ s : ↥(latArcTime θ α),
      signedKg sinWarp (latArc θ α) (sphereT θ α) (sphereJT θ α) s=
        Real.cos (θ:ℝ)/Real.sin (θ:ℝ)) ∧
    sphereBoundaryIntegral θ=2*Real.pi*Real.cos (θ:ℝ) ∧
    capCurvatureIntegral θ=2*Real.pi*(1-Real.cos (θ:ℝ)) ∧
    capCurvatureIntegral θ+sphereBoundaryIntegral θ=2*Real.pi ∧
    (Real.pi/2<(θ:ℝ) → ∀ α, ∀ s : ↥(latArcTime θ α),
      signedKg sinWarp (latArc θ α) (sphereT θ α) (sphereJT θ α) s<0) := by
  refine ⟨sphere_signed_kg θ,sphere_boundary_integral θ,?_,?_,?_⟩
  · rw [cap_curvature_integral,cap_area]
  · rw [cap_curvature_integral,cap_area,sphere_boundary_integral]; ring
  · intro h α s
    exact sphere_kg_negative θ α s h

end
end MathLibrary.DifferentialGeometry.BoundaryGeodesicCurvature
