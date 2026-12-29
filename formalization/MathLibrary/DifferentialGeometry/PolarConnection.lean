import MathLibrary.DifferentialGeometry.ConnectionCurvature
import MathLibrary.DifferentialGeometry.LeviCivita
import MathLibrary.DifferentialGeometry.PolarMetrics
import Mathlib.LinearAlgebra.Basis.SMul

namespace MathLibrary.DifferentialGeometry.PolarConnection
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module Matrix
open scoped Topology ContDiff BigOperators Matrix Real
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.PolarMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.ConnectionCurvature

noncomputable section

private theorem point_x (x y : ℝ) : planePoint x y 0 = x := by simp [planePoint,planeSingle]
private theorem point_y (x y : ℝ) : planePoint x y 1 = y := by simp [planePoint,planeSingle]

/-- The actual parameter domain V=(0,∞)×(-π/2,π/2). -/
def paramDomain : Opens Plane := ⟨polarTarget,polarChart.open_target⟩

abbrev Param := ↥paramDomain

def basePoint : Param := ⟨planePoint 1 0, by simp [paramDomain,polarTarget,point_x,point_y,Real.pi_pos]⟩

instance paramNonempty : Nonempty Param := ⟨basePoint⟩

def rightDomain : Opens Plane := ⟨polarSource,polarChart.open_source⟩

abbrev RightHalf := ↥rightDomain

/-- The actual forward/inverse coordinate bijection established in Chapter 7. -/
def paramEquiv : Param ≃ RightHalf where
  toFun q := ⟨polarInverse q,polar_maps_target q.property⟩
  invFun p := ⟨polarForward p,polar_maps_source p.property⟩
  left_inv q := Subtype.ext (polar_right_inverse q.property)
  right_inv p := Subtype.ext (polar_left_inverse p.property)

/-- Genuine Euclidean parametrization F and corresponding inverse coordinate
function on the open right half-plane. -/
def F (q : Param) : Plane := polarInverse q

def recover (p : RightHalf) : Plane := polarForward p

theorem F_smooth : ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,Plane)) ∞ F :=
  polar_inverse_smooth.contMDiff.comp contMDiff_subtype_val

theorem recover_smooth : ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,Plane)) ∞ recover := by
  rw [← contMDiffOn_univ]
  exact polar_forward_smooth.contMDiffOn.comp contMDiff_subtype_val.contMDiffOn (fun p _ => p.property)

def coord (i : Fin 2) : Scalar paramDomain :=
  ⟨fun q => (q : Plane) i,
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.contMDiff.comp contMDiff_subtype_val⟩

abbrev r := coord 0
abbrev θ := coord 1

theorem radius_pos (q : Param) : 0 < r q := q.property.1

/-- Genuine coordinate partial derivatives, with their exact Kronecker
values on the actual open Euclidean domain. -/
theorem partial_coord (i j : Fin 2) :
    partialD i (coord j) = if i = j then 1 else 0 := by
  apply ContMDiffMap.ext
  intro p
  have h : chartFunction (coord j) =ᶠ[𝓝 (p : Plane)] (fun x : Plane => x j) := by
    filter_upwards [paramDomain.isOpen.mem_nhds p.property] with x hx
    have hx' : x ∈ (coordinates paramDomain).target := by rwa [coordinates_target]
    change ((coordinates paramDomain).symm x : Plane) j = x j
    rw [← coordinates_apply ((coordinates paramDomain).symm x),
      (coordinates paramDomain).right_inv hx']
  change fderiv ℝ (chartFunction (coord j)) (p : Plane) _ = _
  rw [h.fderiv_eq]
  change fderiv ℝ (EuclideanSpace.proj j : Plane →L[ℝ] ℝ) (p : Plane)
    (EuclideanSpace.basisFun (Fin 2) ℝ i) = _
  rw [ContinuousLinearMap.fderiv]
  by_cases hij : i = j <;> simp [hij,eq_comm]

/-- The actual coordinate covectors are actual function differentials. -/
def dCoord (i : Fin 2) (q : Param) : Tangent Plane q →ₗ[ℝ] ℝ :=
  dFunction (coord i) (coord i).contMDiff q

theorem dCoord_basis (i j : Fin 2) (q : Param) :
    dCoord i q (tangentBasis q j) = if i = j then 1 else 0 := by
  rw [dCoord,← partial_actual,partial_coord]
  by_cases hij : i = j <;> simp [hij,eq_comm]

theorem dCoord_dx (i : Fin 2) (q : Param) :
    dCoord i q = dx coordinates_mem (coordinates_source q) i := by
  apply (tangentBasis q).ext
  intro j
  rw [dCoord_basis]
  exact (dx_on_basis coordinates_mem (coordinates_source q) i j).symm

/-- The actual tangent differential of the true polar parametrization. -/
theorem F_differential (q : Param) (v : Tangent Plane q) :
    coordinateLinearEquiv xy_mem (xy_source (F q)) (differential F F_smooth v) =
      fderiv ℝ polarInverse (q : Plane) (coordinateLinearEquiv coordinates_mem (coordinates_source q) v) := by
  rw [differential_linear_coordinate_formula F_smooth coordinates_mem (coordinates_source q)
    xy_mem (xy_source (F q)),coordinates_apply]
  have h : (xyChart ∘ F ∘ (coordinates paramDomain).symm) =ᶠ[𝓝 (q : Plane)] polarInverse := by
    filter_upwards [paramDomain.isOpen.mem_nhds q.property] with x hx
    have hx' : x ∈ (coordinates paramDomain).target := by rwa [coordinates_target]
    change polarInverse (↑((coordinates paramDomain).symm x) : Plane) = _
    rw [← coordinates_apply ((coordinates paramDomain).symm x),
      (coordinates paramDomain).right_inv hx']
  rw [h.fderiv_eq]

/-- Math Workspace anchor: h-2fb535a0e18e866c
The source's actual derivatives F_r and F_θ in Cartesian coordinates. -/
theorem F_basis_derivatives (q : Param) :
    coordinateLinearEquiv xy_mem (xy_source (F q)) (differential F F_smooth (tangentBasis q 0)) =
      planePoint (Real.cos (θ q)) (Real.sin (θ q)) ∧
    coordinateLinearEquiv xy_mem (xy_source (F q)) (differential F F_smooth (tangentBasis q 1)) =
      planePoint (-r q * Real.sin (θ q)) (r q * Real.cos (θ q)) := by
  constructor
  · rw [F_differential,tangentBasis,coordBasis_component,polar_inverse_derivative]
    simp [coord,EuclideanSpace.basisFun_apply]
  · rw [F_differential,tangentBasis,coordBasis_component,polar_inverse_derivative]
    simp [coord,EuclideanSpace.basisFun_apply,neg_mul]

/-- Actual bilinear tensor dr²+r²dθ² on the real curve-quotient tangent fibers. -/
def polarTensor (q : Param) : TangentBilin (ι := Fin 2) q :=
  (dCoord 0 q).smulRight (dCoord 0 q) + (r q)^2 • (dCoord 1 q).smulRight (dCoord 1 q)

theorem polarTensor_reading (q : Param) (v w : Tangent Plane q) :
    polarTensor q v w = dCoord 0 q v * dCoord 0 q w +
      r q^2 * (dCoord 1 q v * dCoord 1 q w) := by
  simp [polarTensor,LinearMap.smulRight_apply,smul_eq_mul]

/-- Math Workspace anchor: h-2fb535a0e18e866c
The tensor is genuinely the Euclidean metric pulled back by the real
polar parametrization's actual curve-class differential. -/
theorem polarTensor_pullback (q : Param) (v w : Tangent Plane q) :
    polarTensor q v w = euclideanField (F q) (differential F F_smooth v) (differential F F_smooth w) := by
  rw [polarTensor_reading,euclidean_reading]
  simp only [dx0,dy1,dx_component,F_differential,polar_inverse_derivative,point_x,point_y]
  simp only [dCoord_dx,dx_component,coord]
  let a := coordinateLinearEquiv coordinates_mem (coordinates_source q) v 0
  let b := coordinateLinearEquiv coordinates_mem (coordinates_source q) v 1
  let c := coordinateLinearEquiv coordinates_mem (coordinates_source q) w 0
  let d := coordinateLinearEquiv coordinates_mem (coordinates_source q) w 1
  change a*c+(q:Plane) 0 ^ 2 * (b*d) =
    (Real.cos ((q:Plane) 1)*a-(q:Plane) 0*Real.sin ((q:Plane) 1)*b)*
      (Real.cos ((q:Plane) 1)*c-(q:Plane) 0*Real.sin ((q:Plane) 1)*d) +
    (Real.sin ((q:Plane) 1)*a+(q:Plane) 0*Real.cos ((q:Plane) 1)*b)*
      (Real.sin ((q:Plane) 1)*c+(q:Plane) 0*Real.cos ((q:Plane) 1)*d)
  calc
    _ = (a*c+(q:Plane) 0 ^ 2 * (b*d)) * (Real.cos ((q:Plane) 1)^2 + Real.sin ((q:Plane) 1)^2) := by
      rw [Real.cos_sq_add_sin_sq,mul_one]
    _ = _ := by ring

theorem polarTensor_smooth : SmoothBilinField polarTensor := by
  rw [smooth_field_iff]
  intro e he i j
  have hr : ContDiffOn ℝ ∞ (r ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp (r.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  have hri := dFunction_smooth (coord 0).contMDiff e he i
  have hrj := dFunction_smooth (coord 0).contMDiff e he j
  have hti := dFunction_smooth (coord 1).contMDiff e he i
  have htj := dFunction_smooth (coord 1).contMDiff e he j
  have H := (hri.mul hrj).add ((hr.pow 2).mul (hti.mul htj))
  apply H.congr
  intro x hx
  rw [chartCoeff,dif_pos hx,matrix_apply,polarTensor_reading]
  simp only [dCoord,coordinateCoeff,dif_pos hx,Function.comp_apply]

theorem polarTensor_positive (q : Param) (v : Tangent Plane q) (hv : v ≠ 0) :
    0 < polarTensor q v v := by
  rw [polarTensor_reading]
  have h0 : dCoord 0 q v ≠ 0 ∨ dCoord 1 q v ≠ 0 := by
    by_contra! h
    apply hv
    apply (coordinateLinearEquiv coordinates_mem (coordinates_source q)).injective
    ext i
    simp only [map_zero,PiLp.zero_apply]
    fin_cases i
    · simpa only [dCoord_dx,dx_component] using h.1
    · simpa only [dCoord_dx,dx_component] using h.2
  rcases h0 with h | h
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_nonneg (sq_nonneg _) (mul_self_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_pos (sq_pos_of_pos (radius_pos q)) (mul_self_pos.mpr h))

/-- The actual pullback as a genuine Riemannian metric on the coordinate domain. -/
def polarMetric : Metric paramDomain where
  bilinear := polarTensor
  symmetric q v w := by simp only [polarTensor_reading]; ring
  positive := polarTensor_positive
  smooth := polarTensor_smooth

/-- Math Workspace anchor: h-2fb535a0e18e866c
The genuine smooth coefficient matrix of the Euclidean polar pullback. -/
theorem polar_matrix : metricMatrix polarMetric = !![1,0;0,r*r] := by
  ext i j q
  change polarTensor q (tangentBasis q i) (tangentBasis q j) = _
  simp only [polarTensor_reading,dCoord_basis]
  fin_cases i <;> fin_cases j <;> simp [Matrix.cons_val_zero,Matrix.cons_val_one,
    ContMDiffMap.coe_mul,pow_two]

/-- The actual smooth reciprocal of the positive radial coordinate. -/
def ri : Scalar paramDomain :=
  ⟨fun p => (r p)⁻¹,r.contMDiff.inv₀ (fun p => (radius_pos p).ne')⟩

@[simp] theorem ri_mul_r : ri*r = 1 := by
  apply ContMDiffMap.ext
  intro p
  change (r p)⁻¹ * r p = 1
  exact inv_mul_cancel₀ (radius_pos p).ne'

@[simp] theorem r_mul_ri : r*ri = 1 := by rw [mul_comm,ri_mul_r]

theorem ri_ne_zero (q : Param) : ri q ≠ 0 := inv_ne_zero (radius_pos q).ne'

theorem ri_partial (i : Fin 2) : partialD i ri = - (partialD i r * ri * ri) := by
  have h := congrArg (partialD i) r_mul_ri
  rw [partial_mul,partial_one] at h
  calc
    partialD i ri = ri * (r * partialD i ri) := by rw [← mul_assoc,ri_mul_r,one_mul]
    _ = ri * (-(partialD i r * ri)) := by rw [eq_neg_of_add_eq_zero_right h]
    _ = _ := by ring

@[simp] theorem ri_partial_r : partialD 0 ri = -(ri*ri) := by
  rw [ri_partial]
  have h : partialD 0 r = 1 := by simp [partial_coord]
  rw [h,one_mul]

@[simp] theorem ri_partial_theta : partialD 1 ri = 0 := by
  rw [ri_partial]
  have h : partialD 1 r = 0 := by simp [partial_coord]
  simp [h]

theorem radius_partial (i : Fin 2) : partialD i r = if i = 0 then 1 else 0 := partial_coord i 0

theorem polar_inverse_matrix : inverseMetric polarMetric = !![1,0;0,ri*ri] := by
  apply Matrix.left_inv_eq_left_inv (inverseMetric_mul polarMetric)
  rw [polar_matrix]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two, mul_assoc]
  calc
    ri * (ri * (r * r)) = (ri * r) * (ri * r) := by ring
    _ = 1 := by simp

private theorem half_two : halfScalar paramDomain * 2 = 1 := by
  rw [mul_two,halfScalar_twice]

private theorem ri_times_r_squared : ri*ri*r = ri := by
  rw [mul_assoc,ri_mul_r,mul_one]

/-- Math Workspace anchor: h-2fb535a0e18e866c
All eight true Christoffel coefficients of the genuine polar-coordinate
Levi-Civita connection: precisely the three source nonzero entries. -/
theorem polar_christoffel (k i j : Fin 2) :
    christoffel polarMetric k i j =
      if k = 0 ∧ i = 1 ∧ j = 1 then -r
      else if k = 1 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) then ri else 0 := by
  rw [christoffel_formula,polar_inverse_matrix,polar_matrix]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two,partial_mul,radius_partial]
  · calc
      _ = -(halfScalar paramDomain * 2) * r := by ring
      _ = _ := by rw [half_two]; ring
  · calc
      _ = (halfScalar paramDomain * 2) * (ri*ri*r) := by ring
      _ = _ := by rw [half_two,one_mul,ri_times_r_squared]
  · calc
      _ = (halfScalar paramDomain * 2) * (ri*ri*r) := by ring
      _ = _ := by rw [half_two,one_mul,ri_times_r_squared]

def polarNabla : Connection paramDomain := leviCivita polarMetric

theorem polar_coefficients (k i j : Fin 2) :
    coefficients polarNabla k i j = if k = 0 ∧ i = 1 ∧ j = 1 then -r
      else if k = 1 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) then ri else 0 := by
  rw [polarNabla,leviCivita_coefficients,polar_christoffel]

abbrev P : VField paramDomain := unit 0
abbrev Q : VField paramDomain := unit 1

@[simp] theorem nabla_PP : polarNabla.nabla P P = 0 := by
  funext k
  change coefficients polarNabla k 0 0 = _
  fin_cases k <;> simp [polar_coefficients]

@[simp] theorem nabla_PQ : polarNabla.nabla P Q = scale ri Q := by
  funext k
  change coefficients polarNabla k 0 1 = _
  fin_cases k <;> simp [polar_coefficients]

@[simp] theorem nabla_QP : polarNabla.nabla Q P = scale ri Q := by
  funext k
  change coefficients polarNabla k 1 0 = _
  fin_cases k <;> simp [polar_coefficients]

@[simp] theorem nabla_QQ : polarNabla.nabla Q Q = scale (-r) P := by
  funext k
  change coefficients polarNabla k 1 1 = _
  fin_cases k <;> simp [polar_coefficients]

theorem polar_metric_rr : pairing (metricTensor polarMetric) P P = 1 := by
  rw [pairing_units,← metricMatrix_apply,polar_matrix]
  rfl

theorem polar_metric_rtheta : pairing (metricTensor polarMetric) P Q = 0 := by
  rw [pairing_units,← metricMatrix_apply,polar_matrix]
  rfl

theorem polar_metric_thetatheta : pairing (metricTensor polarMetric) Q Q = r*r := by
  rw [pairing_units,← metricMatrix_apply,polar_matrix]
  rfl

/-- The introductory length-square calculation 2g(∇_P Q,Q)=P(g(Q,Q)). -/
theorem polar_length_change :
    2 * pairing (metricTensor polarMetric) (polarNabla.nabla P Q) Q =
      direction P (pairing (metricTensor polarMetric) Q Q) := by
  rw [nabla_PQ,pairing_scale_left,polar_metric_thetatheta,direction_unit,partial_mul,radius_partial]
  simp [← mul_assoc,ri_mul_r,two_mul]

/-- Math Workspace anchor: h-2fb535a0e18e866c -/
theorem curvature_PQP : curvature polarNabla P Q P = 0 := by
  simp only [curvature,nabla_QP,nabla_PP,map_zero,bracket_units,LinearMap.zero_apply,
    sub_zero,polarNabla.leibniz,direction_unit,ri_partial_r,nabla_PQ]
  funext k
  simp only [scale_apply,Pi.add_apply,Pi.zero_apply]
  ring

/-- Math Workspace anchor: h-2fb535a0e18e866c -/
theorem curvature_PQQ : curvature polarNabla P Q Q = 0 := by
  simp only [curvature,nabla_QQ,nabla_PQ,bracket_units,map_zero,LinearMap.zero_apply,sub_zero,
    polarNabla.leibniz,direction_unit,ri_partial_theta,nabla_PP]
  funext k
  simp only [scale_apply,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,mul_zero,zero_mul,zero_add,add_zero]
  have h : partialD 0 (-r) = -(1 : Scalar paramDomain) := by
    have H := map_neg (partialLinear (U := paramDomain) 0) r
    change partialD 0 (-r) = -partialD 0 r at H
    rw [H,radius_partial]
    rfl
  rw [h]
  simp only [neg_mul,one_mul]
  have hh : ri * (r * P k) = P k := by rw [← mul_assoc,ri_mul_r,one_mul]
  rw [mul_neg,hh]
  ring

/-- Math Workspace anchor: h-2fb535a0e18e866c
Despite the nonzero Christoffel symbols, the actual Levi-Civita curvature
vanishes on all smooth fields by the true basis criterion. -/
theorem polar_flat : Flat polarNabla := by
  apply (flat_iff _).mpr
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact curvature_same _ _ _
  · exact curvature_same _ _ _
  · exact curvature_PQP
  · exact curvature_PQQ
  · change curvature polarNabla Q P P = 0
    rw [curvature_antisymm polarNabla P Q P,curvature_PQP,neg_zero]
  · change curvature polarNabla Q P Q = 0
    rw [curvature_antisymm polarNabla P Q Q,curvature_PQQ,neg_zero]
  · exact curvature_same _ _ _
  · exact curvature_same _ _ _

theorem polar_coefficients_nonzero : coefficients polarNabla 0 1 1 ≠ 0 := by
  intro h
  have H := congrArg (fun f : Scalar paramDomain => f basePoint) h
  rw [polar_coefficients] at H
  have hr := radius_pos basePoint
  norm_num at H
  linarith

/-- The angular derivative collapses at radius zero, where V is not a chart. -/
theorem angular_at_zero (t : ℝ) :
    fderiv ℝ polarInverse (planePoint 0 t) (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0 := by
  rw [polar_inverse_derivative]
  ext i
  fin_cases i <;> simp [point_x,point_y,EuclideanSpace.basisFun_apply]

theorem zero_radius_not_domain (t : ℝ) : planePoint 0 t ∉ (paramDomain : Set Plane) := by
  simp [paramDomain,polarTarget,point_x]

/-- The orthonormal fields E and H of the exact paired exercise. -/
abbrev E : VField paramDomain := P
def H : VField paramDomain := scale ri Q

/-- Actual orthonormal coordinate-rescaled basis in every curve-class tangent
space, with the two fields precisely as its members. -/
def orthonormalBasis (q : Param) : Basis (Fin 2) ℝ (Tangent Plane q) :=
  (tangentBasis q).unitsSMul (fun i => if i = 0 then 1 else Units.mk0 (ri q) (ri_ne_zero q))

theorem orthonormalBasis_fields (q : Param) :
    orthonormalBasis q 0 = realize E q ∧ orthonormalBasis q 1 = realize H q := by
  constructor
  · simp [orthonormalBasis,Basis.unitsSMul_apply,unit_realization]
  · simp [orthonormalBasis,Basis.unitsSMul_apply,H,scale_realization,unit_realization,Units.smul_def]

/-- Math Workspace anchor: h-055d13f2475a84d7
The genuine two fields form an orthonormal basis at every actual point. -/
theorem orthonormal_pairings :
    pairing (metricTensor polarMetric) E E = 1 ∧
    pairing (metricTensor polarMetric) E H = 0 ∧
    pairing (metricTensor polarMetric) H H = 1 := by
  refine ⟨polar_metric_rr,?_,?_⟩
  · rw [H,pairing_scale_right,polar_metric_rtheta,mul_zero]
  · rw [H,pairing_scale_left,pairing_scale_right,polar_metric_thetatheta]
    calc
      _ = (ri*r)*(ri*r) := by ring
      _ = 1 := by simp

/-- Math Workspace anchor: h-055d13f2475a84d7
The actual bracket is −r⁻²Q = −r⁻¹H. -/
theorem frame_bracket : bracket E H = scale (-ri) H := by
  rw [H]
  funext k
  have hQ : partialD 0 (Q k) = 0 := by
    simpa only [direction_unit] using direction_unit_component (U := paramDomain) P 1 k
  simp only [bracket,scale_apply,direction_unit,partial_mul,ri_partial_r,
    direction_unit_component,hQ,mul_zero,add_zero,sub_zero]
  ring

theorem frame_nabla_EE : polarNabla.nabla E E = 0 := nabla_PP

theorem frame_nabla_EH : polarNabla.nabla E H = 0 := by
  rw [H,polarNabla.leibniz,direction_unit,ri_partial_r,nabla_PQ]
  funext k
  simp only [Pi.add_apply,scale_apply,Pi.zero_apply]
  ring

theorem frame_nabla_HE : polarNabla.nabla H E = scale ri H := by
  simp only [H,polarNabla.first_module,nabla_QP]

theorem frame_nabla_HH : polarNabla.nabla H H = scale (-ri) E := by
  rw [H,polarNabla.first_module,polarNabla.leibniz,direction_unit,ri_partial_theta,nabla_QQ]
  funext k
  simp only [scale_apply,Pi.add_apply,zero_mul,zero_add,mul_neg,← mul_assoc]
  rw [show ri*ri*r = ri from ri_times_r_squared]

/-- Math Workspace anchor: h-055d13f2475a84d7
All four derivatives computed in the source exercise, together with the
actual torsion identity in this noncoordinate frame. -/
theorem frame_derivatives :
    polarNabla.nabla E E = 0 ∧ polarNabla.nabla E H = 0 ∧
    polarNabla.nabla H E = scale ri H ∧ polarNabla.nabla H H = scale (-ri) E ∧
    polarNabla.nabla E H - polarNabla.nabla H E = bracket E H := by
  refine ⟨frame_nabla_EE,frame_nabla_EH,frame_nabla_HE,frame_nabla_HH,?_⟩
  exact (leviCivita_properties polarMetric).1 E H

/-- Math Workspace anchor: h-055d13f2475a84d7
The bracket acts nontrivially on the genuine angle function, which excludes
this orthonormal pair from being commuting coordinate fields. -/
theorem frame_bracket_angle : direction (bracket E H) θ = -(ri*ri) := by
  rw [frame_bracket,H,direction_scale,direction_scale,direction_unit,partial_coord]
  simp

theorem frame_not_commuting : direction (bracket E H) θ ≠ 0 := by
  rw [frame_bracket_angle]
  intro h
  have H := congrArg (fun f : Scalar paramDomain => f basePoint) h
  change -(ri basePoint * ri basePoint) = 0 at H
  exact (mul_ne_zero (ri_ne_zero basePoint) (ri_ne_zero basePoint)) (neg_eq_zero.mp H)

/-- Actual open target of another legitimate smooth chart of the parameter
manifold. -/
def otherTarget (e : OpenPartialHomeomorph Param Plane) : Opens Plane :=
  ⟨e.target,e.open_target⟩

/-- Pull an actual smooth scalar into the actual target of any legitimate
smooth chart. -/
def otherScalar (e : OpenPartialHomeomorph Param Plane)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Param) (f : Scalar paramDomain) :
    Scalar (otherTarget e) :=
  ⟨fun q => f (e.symm q),by
    rw [← contMDiffOn_univ]
    exact (f.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).comp
      contMDiff_subtype_val.contMDiffOn (fun q _ => q.property)⟩

/-- In the genuine chart target, partial derivatives agree with the original
actual differential evaluated on that chart's coordinate basis. -/
theorem otherScalar_partial (e : OpenPartialHomeomorph Param Plane)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Param) [Nonempty ↥(otherTarget e)]
    (f : Scalar paramDomain) (q : otherTarget e) (i : Fin 2) :
    partialD i (otherScalar e he f) q =
      dFunction f f.contMDiff (e.symm q) (coordBasis he (e.map_target q.property) i) := by
  have h : chartFunction (otherScalar e he f) =ᶠ[𝓝 (q : Plane)] f ∘ e.symm := by
    filter_upwards [(otherTarget e).isOpen.mem_nhds q.property] with x hx
    have ht : x ∈ (coordinates (otherTarget e)).target := by rwa [coordinates_target]
    change f (e.symm (↑((coordinates (otherTarget e)).symm x) : Plane)) = _
    rw [← coordinates_apply ((coordinates (otherTarget e)).symm x),
      (coordinates (otherTarget e)).right_inv ht]
    rfl
  change fderiv ℝ (chartFunction (otherScalar e he f)) (q : Plane) _ =
    localDf f (f.contMDiff _) _
  rw [h.fderiv_eq,localDf_coordinate _ he (e.map_target q.property),coordBasis_component,
    e.right_inv q.property]

/-- Math Workspace anchor: h-055d13f2475a84d7
No nonempty legitimate smooth chart of this actual manifold can have the
orthonormal fields E,H as its coordinate fields throughout its source.
The contradiction uses the true commutation of mixed partials of the
actual angle function in that alternate chart's open target. -/
theorem no_chart_frame (e : OpenPartialHomeomorph Param Plane)
    (he : e ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Param)
    (p : Param) (hp : p ∈ e.source)
    (hE : ∀ q (hq : q ∈ e.source), realize E q = coordBasis he hq 0)
    (hH : ∀ q (hq : q ∈ e.source), realize H q = coordBasis he hq 1) : False := by
  let q : otherTarget e := ⟨e p,e.map_source hp⟩
  letI : Nonempty ↥(otherTarget e) := ⟨q⟩
  have first (f : Scalar paramDomain) :
      partialD 0 (otherScalar e he f) = otherScalar e he (direction E f) := by
    apply ContMDiffMap.ext
    intro z
    rw [otherScalar_partial,← hE _ (e.map_target z.property),← direction_actual]
    rfl
  have second (f : Scalar paramDomain) :
      partialD 1 (otherScalar e he f) = otherScalar e he (direction H f) := by
    apply ContMDiffMap.ext
    intro z
    rw [otherScalar_partial,← hH _ (e.map_target z.property),← direction_actual]
    rfl
  have mix := partial_comm 0 1 (otherScalar e he θ)
  rw [second θ,first (direction H θ),first θ,second (direction E θ)] at mix
  have ev := congrArg (fun f : Scalar (otherTarget e) => f q) mix
  change direction E (direction H θ) (e.symm q) =
    direction H (direction E θ) (e.symm q) at ev
  have hb := congrArg (fun f : Scalar paramDomain => f (e.symm q)) (bracket_commutator E H θ)
  rw [frame_bracket_angle] at hb
  change -(ri (e.symm q)*ri (e.symm q)) =
    direction E (direction H θ) (e.symm q) - direction H (direction E θ) (e.symm q) at hb
  rw [ev,sub_self] at hb
  exact mul_ne_zero (ri_ne_zero _) (ri_ne_zero _) (neg_eq_zero.mp hb)

end
end MathLibrary.DifferentialGeometry.PolarConnection
