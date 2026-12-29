import MathLibrary.DifferentialGeometry.GeodesicWarpMinimum

namespace MathLibrary.DifferentialGeometry.GeodesicConformalCircle
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators Real Matrix
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.WarpedCoordinate
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.GeodesicSpeed
open MathLibrary.DifferentialGeometry.GeodesicPlaneExamples
open MathLibrary.DifferentialGeometry.GeodesicPolar
open MathLibrary.DifferentialGeometry.PolarMetrics
open MathLibrary.DifferentialGeometry.ConnectionExamples hiding J

noncomputable section
variable {U : Opens Plane} [Nonempty ↥U]

/-- Actual pointwise positive conformal scaling of an actual smooth metric. -/
def scaledTensor (g : Metric U) (w : Scalar U) : BilinField (ι:=Fin 2) (M:=U) :=
  fun p => w p • g.bilinear p
omit [Nonempty ↥U] in
theorem scaledTensor_reading (g : Metric U) (w : Scalar U) (p : U) (v z : Tangent Plane p) :
    scaledTensor g w p v z = w p * g.bilinear p v z := by
  simp [scaledTensor,LinearMap.smul_apply,smul_eq_mul]

omit [Nonempty ↥U] in
theorem scaledTensor_smooth (g : Metric U) (w : Scalar U) : SmoothBilinField (scaledTensor g w) := by
  rw [smooth_field_iff]
  intro e he i j
  have hw : ContDiffOn ℝ ∞ (w ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp (w.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  have hg := (smooth_field_iff g.bilinear).mp g.smooth e he i j
  apply (hw.mul hg).congr
  intro x hx
  rw [chartCoeff,dif_pos hx,matrix_apply,scaledTensor_reading,Function.comp_apply,chartCoeff,dif_pos hx,matrix_apply]

def scaleMetric (g : Metric U) (w : Scalar U) (hw : ∀ p, 0<w p) : Metric U where
  bilinear := scaledTensor g w
  symmetric := by intro p v z; rw [scaledTensor_reading,scaledTensor_reading,g.symmetric]
  positive := by intro p v hv; rw [scaledTensor_reading]; exact mul_pos (hw p) (g.positive p v hv)
  smooth := scaledTensor_smooth g w

theorem scale_matrix (g : Metric U) (w : Scalar U) (hw : ∀ p, 0<w p) (i j : Fin 2) :
    metricMatrix (scaleMetric g w hw) i j = w * metricMatrix g i j := by
  apply ContMDiffMap.ext
  intro p
  change scaledTensor g w p (tangentBasis p i) (tangentBasis p j) = _
  rw [scaledTensor_reading]
  rfl

/-- The two actual coordinate expressions of the conformal scale: a=1 for
Cartesian coordinates, a=0 for polar coordinates. -/
def weightFun (a : ℝ) (p : Plane) : ℝ := Real.exp (1-(p 0)^2-a*(p 1)^2)
theorem weightFun_smooth (a : ℝ) : ContDiff ℝ ∞ (weightFun a) := by
  have hx (i : Fin 2) : ContDiff ℝ ∞ (fun p : Plane => p i) :=
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff
  exact Real.contDiff_exp.comp ((contDiff_const.sub ((hx 0).pow 2)).sub
    (contDiff_const.mul ((hx 1).pow 2)))

def weightScalar (U : Opens Plane) (a : ℝ) : Scalar U :=
  ⟨fun p => weightFun a p, (weightFun_smooth a).contMDiff.comp contMDiff_subtype_val⟩
omit [Nonempty ↥U] in
theorem weight_pos (a : ℝ) (p : U) : 0<weightScalar U a p := Real.exp_pos _

theorem weight_partial (a : ℝ) (q : U) (i : Fin 2) :
    partialD i (weightScalar U a) q =
      weightScalar U a q * (if i=0 then -2*(q:Plane) 0 else -2*a*(q:Plane) 1) := by
  have he : chartFunction (weightScalar U a) =ᶠ[𝓝 (q:Plane)] weightFun a := by
    filter_upwards [U.isOpen.mem_nhds q.property] with p hp
    have ht : p ∈ (coordinates U).target := by rwa [coordinates_target]
    change weightFun a ((coordinates U).symm p : Plane) = _
    rw [← coordinates_apply ((coordinates U).symm p),(coordinates U).right_inv ht]
  change fderiv ℝ (chartFunction (weightScalar U a)) (q:Plane) _ = _
  rw [he.fderiv_eq]
  have h0 := (EuclideanSpace.proj (0:Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.pow 2 (x:=(q:Plane))
  have h1 := (EuclideanSpace.proj (1:Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.pow 2 (x:=(q:Plane))
  have H := ((hasFDerivAt_const (1:ℝ) (q:Plane)).sub h0).sub (h1.const_mul a)
  have HH := (Real.hasDerivAt_exp (1-((q:Plane) 0)^2-a*((q:Plane) 1)^2)).hasFDerivAt.comp
    (q:Plane) H
  change HasFDerivAt (weightFun a) _ (q:Plane) at HH
  rw [HH.fderiv]
  fin_cases i <;> simp [weightScalar,weightFun,EuclideanSpace.basisFun_apply] <;> ring

def conformalMetric : Metric wholeDomain :=
  scaleMetric wholeMetric (weightScalar wholeDomain 1) (weight_pos 1)
def conformalBranch (α : ℝ) : Metric (branchDomain α) :=
  scaleMetric (U := stripDomain positiveTime (angularDomain α)) (branchMetric α) (weightScalar (stripDomain positiveTime (angularDomain α)) 0) (weight_pos 0)

theorem conformal_matrix (i j : Fin 2) :
    metricMatrix conformalMetric i j = if i=j then weightScalar wholeDomain 1 else 0 := by
  rw [conformalMetric,scale_matrix,metricMatrix_apply,whole_metric_coeff]
  split_ifs <;> simp

theorem branch_weight_identity (α : ℝ) (q : Branch α) :
    weightFun 1 (polarInverse q) = weightFun 0 q := by
  unfold weightFun
  apply congrArg Real.exp
  simp only [polarInverse,point_x,point_y,one_mul,zero_mul,sub_zero]
  have H : ((q:Plane) 0*Real.cos ((q:Plane) 1))^2+
      ((q:Plane) 0*Real.sin ((q:Plane) 1))^2=((q:Plane) 0)^2 := by
    calc
      _ = ((q:Plane) 0)^2*(Real.cos ((q:Plane) 1)^2+Real.sin ((q:Plane) 1)^2) := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq,mul_one]
  linarith

/-- The actual polar metric is literally the pullback via the actual
polar chart differential of the actual globally conformal metric. -/
theorem conformal_branch_pullback (α : ℝ) (q : Branch α) (v z : Tangent Plane q) :
    (conformalBranch α).bilinear q v z =
      weightFun 1 (branchForward α q) * euclideanField (branchForward α q)
        (differential (branchForward α) (branchForward_smooth α) v)
        (differential (branchForward α) (branchForward_smooth α) z) := by
  change scaledTensor (branchMetric α) (weightScalar (stripDomain positiveTime (angularDomain α)) 0) q v z = _
  rw [scaledTensor_reading,branch_metric_pullback]
  change weightFun 0 q * _ = _
  rw [← branch_weight_identity α q]
  rfl

/-- The same true polar map with codomain the actual entire plane model
used for conformalMetric, rather than its ambient representation. -/
def branchWholeForward (α : ℝ) (q : Branch α) : Whole :=
  ⟨branchForward α q,by simp [wholeDomain]⟩

theorem branchWholeForward_smooth (α : ℝ) :
    ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,Plane)) ∞ (branchWholeForward α) := by
  have he : branchWholeForward α = (coordinates wholeDomain).symm ∘ branchForward α := by
    funext q
    apply Subtype.ext
    change branchForward α q = (((coordinates wholeDomain).symm (branchForward α q)):Plane)
    rw [← coordinates_apply ((coordinates wholeDomain).symm (branchForward α q)),
      (coordinates wholeDomain).right_inv (by simp [coordinates_target,wholeDomain])]
  rw [he]
  have hc : ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,Plane)) ∞ ((coordinates wholeDomain).symm : Plane → Whole) := by
    intro x
    apply (contMDiffOn_symm_of_mem_maximalAtlas
      (show coordinates wholeDomain ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Whole from coordinates_mem)).contMDiffAt
    rw [coordinates_target]
    exact wholeDomain.isOpen.mem_nhds (by simp [wholeDomain])
  exact hc.comp (branchForward_smooth α)

theorem conformal_actual_metric_pullback (α : ℝ) (q : Branch α) (v z : Tangent Plane q) :
    (conformalBranch α).bilinear q v z =
      conformalMetric.bilinear (branchWholeForward α q)
        (differential (branchWholeForward α) (branchWholeForward_smooth α) v)
        (differential (branchWholeForward α) (branchWholeForward_smooth α) z) := by
  rw [conformal_branch_pullback]
  change _ = scaledTensor wholeMetric (weightScalar wholeDomain 1) (branchWholeForward α q) _ _
  rw [scaledTensor_reading]
  change _ = weightFun 1 (branchForward α q) * wholeTensor (branchWholeForward α q) _ _
  rw [wholeTensor_euclidean]
  have H : differential (p:=q) (branchForward α) (branchForward_smooth α) =
      (differential embedding embedding_smooth).comp
        (differential (branchWholeForward α) (branchWholeForward_smooth α)) :=
    differential_chain (p:=q) (branchWholeForward_smooth α) embedding_smooth
  rw [H]
  rfl

theorem conformal_branch_reading (α : ℝ) (q : Branch α) (v z : Tangent Plane q) :
    (conformalBranch α).bilinear q v z =
      Real.exp (1-((q:Plane) 0)^2) * (stripDx 0 q v*stripDx 0 q z+
        ((q:Plane) 0)^2*(stripDx 1 q v*stripDx 1 q z)) := by
  change scaledTensor (branchMetric α) (weightScalar (stripDomain positiveTime (angularDomain α)) 0) q v z = _
  rw [scaledTensor_reading]
  change weightFun 0 q * warpTensor (J:=angularDomain α) radiusScalar q v z = _
  rw [warp_reading,branch_radius]
  simp [weightFun]

/-- Generic two-dimensional diagonal inverse evaluation from the previous
true inverse metric theorem; no inverse coefficients are postulated. -/
theorem diagonal_inverse_eval (g : Metric U) (q : U) (A Bv : ℝ)
    (hA : A≠0) (hB : Bv≠0)
    (hm : (metricMatrix g).map (ContMDiffMap.evalRingHom q) = !![A,0;0,Bv]) :
    (inverseMetric g).map (ContMDiffMap.evalRingHom q) = !![A⁻¹,0;0,Bv⁻¹] := by
  rw [inverseMetric_eval,hm]
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,hA,hB]

theorem conformal_inverse (q : Whole) (i j : Fin 2) :
    inverseMetric conformalMetric i j q = if i=j then (weightFun 1 q)⁻¹ else 0 := by
  have h : (metricMatrix conformalMetric).map (ContMDiffMap.evalRingHom q) =
      !![weightFun 1 q,0;0,weightFun 1 q] := by
    ext i j
    rw [Matrix.map_apply]
    change metricMatrix conformalMetric i j q = _
    rw [conformal_matrix]
    fin_cases i <;> fin_cases j <;> rfl
  have H := diagonal_inverse_eval conformalMetric q _ _ (Real.exp_ne_zero _) (Real.exp_ne_zero _) h
  have Hij := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m i j) H
  change inverseMetric conformalMetric i j q = (!![(weightFun 1 q)⁻¹,0;0,(weightFun 1 q)⁻¹] : Matrix (Fin 2) (Fin 2) ℝ) i j at Hij
  rw [Hij]
  fin_cases i <;> fin_cases j <;> rfl

theorem conformal_partial_matrix (q : Whole) (k i j : Fin 2) :
    partialD k (metricMatrix conformalMetric i j) q =
      if i=j then weightFun 1 q*(-2*(q:Plane) k) else 0 := by
  rw [conformal_matrix]
  split_ifs with h
  · rw [weight_partial]
    fin_cases k <;> simp [weightScalar]
  · rw [partial_zero]; rfl

theorem christoffel_eval (g : Metric U) (q : U) (k i j : Fin 2) :
    christoffel g k i j q = (1/2:ℝ) *
      (inverseMetric g k 0 q *
        (partialD i (metricMatrix g j 0) q + partialD j (metricMatrix g i 0) q -
          partialD 0 (metricMatrix g i j) q) +
       inverseMetric g k 1 q *
        (partialD i (metricMatrix g j 1) q + partialD j (metricMatrix g i 1) q -
          partialD 1 (metricMatrix g i j) q)) := by
  rw [christoffel_formula,Fin.sum_univ_two]
  rfl

/-- Formula for the true globally conformal Cartesian connection. -/
theorem conformal_christoffel (q : Whole) (k i j : Fin 2) :
    christoffel conformalMetric k i j q =
      (if j=k then -(q:Plane) i else 0) + (if i=k then -(q:Plane) j else 0) +
        (if i=j then (q:Plane) k else 0) := by
  rw [christoffel_eval]
  simp only [conformal_inverse,conformal_partial_matrix]
  have hw : weightFun 1 q ≠ 0 := Real.exp_ne_zero _
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp <;> field_simp [hw]


theorem branch_matrix (α : ℝ) :
    metricMatrix (conformalBranch α) =
      !![weightScalar (stripDomain positiveTime (angularDomain α)) 0,0;
         0,weightScalar (stripDomain positiveTime (angularDomain α)) 0*
            (B (J:=angularDomain α) radiusScalar*B (J:=angularDomain α) radiusScalar)] := by
  apply Matrix.ext
  intro i j
  change metricMatrix (scaleMetric (U:=stripDomain positiveTime (angularDomain α)) (branchMetric α)
    (weightScalar (stripDomain positiveTime (angularDomain α)) 0) (weight_pos 0)) i j = _
  rw [scale_matrix]
  change weightScalar (stripDomain positiveTime (angularDomain α)) 0*
    metricMatrix (warpMetric (J:=angularDomain α) radiusScalar radius_pos) i j = _
  have H := warp_matrix (J:=angularDomain α) radiusScalar radius_pos
  rw [H]
  fin_cases i <;> fin_cases j <;> simp

theorem branch_cross_zero (α : ℝ) (i j : Fin 2) (h : i≠j) :
    metricMatrix (conformalBranch α) i j = 0 := by
  rw [branch_matrix]
  fin_cases i <;> fin_cases j <;> simp_all <;> rfl

theorem branch_θθ_radial_derivative (α : ℝ) (q : Branch α) :
    partialD 0 (metricMatrix (conformalBranch α) 1 1) q =
      2*(q:Plane) 0*(1-((q:Plane) 0)^2)*weightFun 0 q := by
  rw [branch_matrix]
  change partialD 0 (weightScalar (stripDomain positiveTime (angularDomain α)) 0*
    (B (J:=angularDomain α) radiusScalar*B (J:=angularDomain α) radiusScalar)) q = _
  rw [partial_mul,partial_mul]
  simp only [liftX_partial_x]
  change partialD 0 (weightScalar (stripDomain positiveTime (angularDomain α)) 0) q *
      (B (J:=angularDomain α) radiusScalar q * B (J:=angularDomain α) radiusScalar q) +
      weightScalar (stripDomain positiveTime (angularDomain α)) 0 q *
        (B₁ (J:=angularDomain α) radiusScalar q*B (J:=angularDomain α) radiusScalar q+
         B (J:=angularDomain α) radiusScalar q*B₁ (J:=angularDomain α) radiusScalar q) = _
  rw [weight_partial,branch_radius_deriv_one,branch_radius]
  have h : (1 : Scalar (stripDomain positiveTime (angularDomain α))) q = 1 := rfl
  rw [h]
  simp [weightScalar]
  ring

theorem branch_θθ_angular_derivative (α : ℝ) (q : Branch α) :
    partialD 1 (metricMatrix (conformalBranch α) 1 1) q = 0 := by
  rw [branch_matrix]
  change partialD 1 (weightScalar (stripDomain positiveTime (angularDomain α)) 0*
    (B (J:=angularDomain α) radiusScalar*B (J:=angularDomain α) radiusScalar)) q = _
  rw [partial_mul,partial_mul]
  have h : partialD 1 (B (J:=angularDomain α) radiusScalar) = 0 :=
    liftX_partial_y (J:=angularDomain α) radiusScalar
  rw [h]
  change partialD 1 (weightScalar (stripDomain positiveTime (angularDomain α)) 0) q *
      (B (J:=angularDomain α) radiusScalar q * B (J:=angularDomain α) radiusScalar q) +
      weightScalar (stripDomain positiveTime (angularDomain α)) 0 q *
        (0*B (J:=angularDomain α) radiusScalar q+
         B (J:=angularDomain α) radiusScalar q*0) = _
  rw [weight_partial]
  simp

theorem branch_inverse_entries (α : ℝ) (q : Branch α) (i j : Fin 2) :
    inverseMetric (conformalBranch α) i j q =
      if i=j then if i=0 then (weightFun 0 q)⁻¹ else
        (weightFun 0 q*((q:Plane) 0)^2)⁻¹ else 0 := by
  have h : (metricMatrix (conformalBranch α)).map (ContMDiffMap.evalRingHom q) =
      !![weightFun 0 q,0;0,weightFun 0 q*((q:Plane) 0)^2] := by
    rw [branch_matrix]
    ext i j
    rw [Matrix.map_apply]
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · rfl
    · change weightFun 0 q *(B (J:=angularDomain α) radiusScalar q*B (J:=angularDomain α) radiusScalar q) = _
      rw [branch_radius,pow_two]
      rfl
  have H := diagonal_inverse_eval (conformalBranch α) q _ _ (Real.exp_ne_zero _)
    (mul_ne_zero (Real.exp_ne_zero _) (pow_ne_zero _ q.property.1.ne')) h
  have Hij := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m i j) H
  change inverseMetric (conformalBranch α) i j q =
    (!![(weightFun 0 q)⁻¹,0;0,(weightFun 0 q*((q:Plane) 0)^2)⁻¹] : Matrix (Fin 2) (Fin 2) ℝ) i j at Hij
  rw [Hij]
  fin_cases i <;> fin_cases j <;> rfl

/-- The two true polar connection coefficients used in the original
unit-circle computation. -/
theorem conformal_branch_θθ (α : ℝ) (q : Branch α) :
    christoffel (conformalBranch α) 0 1 1 q = (q:Plane) 0*(((q:Plane) 0)^2-1) ∧
      christoffel (conformalBranch α) 1 1 1 q = 0 := by
  have h10 : metricMatrix (conformalBranch α) 1 0=0 := branch_cross_zero α 1 0 (by decide)
  constructor
  · rw [christoffel_eval,branch_inverse_entries,branch_inverse_entries,h10,partial_zero,
      branch_θθ_radial_derivative,branch_θθ_angular_derivative]
    simp
    field_simp [show weightFun 0 q≠0 from Real.exp_ne_zero _]
    ring
  · rw [christoffel_eval,branch_inverse_entries,branch_inverse_entries,h10,partial_zero,
      branch_θθ_radial_derivative,branch_θθ_angular_derivative]
    simp

theorem circle_local_polar (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀, unitCircle.x t ∈ (slitDomain (t₀-π) : Set Plane) ∧
      branchInverse (t₀-π) (unitCircle.x t)=planePoint 1 t := by
  have ht : t₀ ∈ Ioo (t₀-π) (t₀-π+2*π) := ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht] with t h
  have hq : planePoint 1 t ∈ (branchDomain (t₀-π) : Set Plane) := by
    rw [branch_mem,point_x,point_y]
    exact ⟨by norm_num,h⟩
  have hp : polarInverse (planePoint 1 t)=unitCircle.x t := by
    ext i
    fin_cases i <;> simp [polarInverse,unitCircle,planeCurve]
  rw [← hp]
  exact ⟨polar_maps_slit (t₀-π) hq,branch_left_inverse (t₀-π) hq⟩

/-- Math Workspace anchor: h-ca06b84e73ba7750
The original genuine unit circle is a geodesic for the actual global metric.
The globally valid Cartesian computation also covers all angular cuts. -/
theorem conformal_circle_geodesic : IsGeodesic conformalMetric unitCircle := by
  rw [geodesic_equation]
  intro t k
  rw [unitCircle_second]
  simp only [Fin.sum_univ_two,conformal_christoffel,unitCircle_velocity,circleVelocity,point]
  fin_cases k <;> simp [unitCircle,planeCurve]
  · linear_combination Real.cos (t:ℝ)*(Real.sin_sq_add_cos_sq (t:ℝ))
  · linear_combination Real.sin (t:ℝ)*(Real.sin_sq_add_cos_sq (t:ℝ))

theorem circle_scale_one (t : ℝ) : weightFun 1 (unitCircle.x t)=1 := by
  unfold weightFun
  simp only [unitCircle,planeCurve,point_x,point_y,one_mul]
  have H : 1-Real.cos t^2-Real.sin t^2=0 := by linarith [Real.cos_sq_add_sin_sq t]
  rw [H,Real.exp_zero]

theorem conformal_circle_speed (t : ↥realTime) :
    speed conformalMetric unitCircle.toC1Curve t=1 := by
  have H : speedSquared conformalMetric unitCircle.toC1Curve t =
      speedSquared wholeMetric unitCircle.toC1Curve t := by
    rw [speedSquared_actual,speedSquared_actual]
    change scaledTensor wholeMetric (weightScalar wholeDomain 1) (point unitCircle.toC1Curve t)
        (curveVelocity unitCircle.toC1Curve t) (curveVelocity unitCircle.toC1Curve t) = _
    rw [scaledTensor_reading]
    change weightFun 1 (unitCircle.x t)*_ = _
    rw [circle_scale_one,one_mul]
  rw [speed,H,unitCircle_squared_speed,Real.sqrt_one]

def reverseCircle : C2Curve wholeDomain realTime :=
  planeCurve realTime Real.cos (fun t=>-Real.sin t) Real.contDiff_cos.contDiffOn
    Real.contDiff_sin.neg.contDiffOn

theorem reverseCircle_velocity (t : ℝ) :
    deriv reverseCircle.x t = planePoint (-Real.sin t) (-Real.cos t) :=
  (plane_hasDeriv (Real.hasDerivAt_cos t) ((Real.hasDerivAt_sin t).neg)).deriv

theorem reverse_scale_one (t : ℝ) : weightFun 1 (reverseCircle.x t)=1 := by
  unfold weightFun
  simp only [reverseCircle,planeCurve,point_x,point_y,one_mul,neg_sq]
  have H : 1-Real.cos t^2-Real.sin t^2=0 := by linarith [Real.cos_sq_add_sin_sq t]
  rw [H,Real.exp_zero]

theorem conformal_reverse_speed (t : ↥realTime) :
    speed conformalMetric reverseCircle.toC1Curve t=1 := by
  have H : speedSquared conformalMetric reverseCircle.toC1Curve t =
      speedSquared wholeMetric reverseCircle.toC1Curve t := by
    rw [speedSquared_actual,speedSquared_actual]
    change scaledTensor wholeMetric (weightScalar wholeDomain 1) (point reverseCircle.toC1Curve t)
        (curveVelocity reverseCircle.toC1Curve t) (curveVelocity reverseCircle.toC1Curve t) = _
    rw [scaledTensor_reading]
    change weightFun 1 (reverseCircle.x t)*_ = _
    rw [reverse_scale_one,one_mul]
  have H' : speedSquared wholeMetric reverseCircle.toC1Curve t=1 := by
    simp only [speedSquared,alongScalar_value,whole_metric_coeff,reverseCircle_velocity]
    simp [Fin.sum_univ_two]
    nlinarith [Real.sin_sq_add_cos_sq (t:ℝ)]
  rw [speed,H,H',Real.sqrt_one]

theorem same_arc_endpoints :
    unitCircle.x 0=planePoint 1 0 ∧ reverseCircle.x 0=planePoint 1 0 ∧
      unitCircle.x (3*π/2)=planePoint 0 (-1) ∧ reverseCircle.x (π/2)=planePoint 0 (-1) := by
  have ht : 3*π/2=π/2+π := by ring
  rw [ht]
  constructor
  · ext i; fin_cases i <;> simp [unitCircle,planeCurve]
  constructor
  · ext i; fin_cases i <;> simp [reverseCircle,planeCurve]
  constructor
  · ext i; fin_cases i <;> simp [unitCircle,planeCurve,Real.cos_add_pi,Real.sin_add_pi]
  · ext i; fin_cases i <;> simp [reverseCircle,planeCurve]

theorem circle_long_short_lengths :
    pathLength conformalMetric unitCircle.toC1Curve 0 (3*π/2)=3*π/2 ∧
      pathLength conformalMetric reverseCircle.toC1Curve 0 (π/2)=π/2 ∧
      pathLength conformalMetric reverseCircle.toC1Curve 0 (π/2) <
        pathLength conformalMetric unitCircle.toC1Curve 0 (3*π/2) := by
  have h₁ : pathLength conformalMetric unitCircle.toC1Curve 0 (3*π/2)=3*π/2 := by
    rw [constant_speed_length conformalMetric unitCircle.toC1Curve 1
      (fun t ht => conformal_circle_speed ⟨t,ht⟩) (by positivity) (by simp [realTime])]
    ring
  have h₂ : pathLength conformalMetric reverseCircle.toC1Curve 0 (π/2)=π/2 := by
    rw [constant_speed_length conformalMetric reverseCircle.toC1Curve 1
      (fun t ht => conformal_reverse_speed ⟨t,ht⟩) (by positivity) (by simp [realTime])]
    ring
  exact ⟨h₁,h₂,by rw [h₁,h₂]; linarith [Real.pi_pos]⟩

/-- True globally nonminimizing geodesic segment: an actual competing C¹
arc has identical endpoints and smaller genuine metric length. -/
theorem nonminimizing_circle_arc :
    IsGeodesic conformalMetric unitCircle ∧
      unitCircle.x 0=reverseCircle.x 0 ∧
      unitCircle.x (3*π/2)=reverseCircle.x (π/2) ∧
      pathLength conformalMetric reverseCircle.toC1Curve 0 (π/2) <
        pathLength conformalMetric unitCircle.toC1Curve 0 (3*π/2) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := same_arc_endpoints
  exact ⟨conformal_circle_geodesic,h₀.trans h₁.symm,h₂.trans h₃.symm,circle_long_short_lengths.2.2⟩

end
end MathLibrary.DifferentialGeometry.GeodesicConformalCircle
