import MathLibrary.DifferentialGeometry.PolarMetrics
import MathLibrary.DifferentialGeometry.LengthReparametrization
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

namespace MathLibrary.DifferentialGeometry.CircleMetrics
open Set Filter Manifold ChartedSpace IsManifold MeasureTheory
open scoped Topology ContDiff Matrix Real
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.PolarMetrics
open MathLibrary.DifferentialGeometry.PiecewiseLength
open MathLibrary.DifferentialGeometry.LengthReparametrization

abbrev Axis := EuclideanSpace ℝ (Fin 1)

/-- The genuine radius-R circle as a subtype of the actual Euclidean plane. -/
abbrev RadiusCircle (R : ℝ) := {p : Plane // (p 0)^2+(p 1)^2 = R^2}

private theorem point_x (x y : ℝ) : planePoint x y 0 = x := by simp [planePoint,planeSingle]
private theorem point_y (x y : ℝ) : planePoint x y 1 = y := by simp [planePoint,planeSingle]

noncomputable def axisPoint (t : ℝ) : Axis := t • EuclideanSpace.basisFun (Fin 1) ℝ 0

@[simp] theorem axisPoint_read (t : ℝ) : axisPoint t 0 = t := by simp [axisPoint,EuclideanSpace.basisFun_apply]

@[simp] theorem axisPoint_eta (x : Axis) : axisPoint (x 0) = x := by
  ext i
  fin_cases i
  simp

private theorem axisPoint_smooth : ContDiff ℝ ∞ axisPoint := contDiff_id.smul_const _

variable (R : ℝ) [Fact (0 < R)]

private theorem radius_pos : 0 < R := Fact.out

/-- The local axes obtained by rotation of the given actual circle point to (R,0).
They are normalized by R so that the relative circle is the unit circle. -/
noncomputable def relX (p : RadiusCircle R) (q : Plane) : ℝ :=
  ((p : Plane) 0 * q 0 + (p : Plane) 1 * q 1)/R^2
noncomputable def relY (p : RadiusCircle R) (q : Plane) : ℝ :=
  ((p : Plane) 0 * q 1 - (p : Plane) 1 * q 0)/R^2

private noncomputable def proj0 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
private noncomputable def proj1 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1

private theorem relX_smooth (p : RadiusCircle R) : ContDiff ℝ ∞ (relX R p) :=
  ((contDiff_const.mul proj0.contDiff).add (contDiff_const.mul proj1.contDiff)).div
    contDiff_const (fun _ => pow_ne_zero _ (ne_of_gt (radius_pos R)))

private theorem relY_smooth (p : RadiusCircle R) : ContDiff ℝ ∞ (relY R p) :=
  ((contDiff_const.mul proj1.contDiff).sub (contDiff_const.mul proj0.contDiff)).div
    contDiff_const (fun _ => pow_ne_zero _ (ne_of_gt (radius_pos R)))

/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem relative_unit (p q : RadiusCircle R) :
    relX R p q ^ 2 + relY R p q ^ 2 = 1 := by
  unfold relX relY
  field_simp [ne_of_gt (radius_pos R)]
  calc
    _ = (((p : Plane) 0)^2+((p : Plane) 1)^2)*(((q : Plane) 0)^2+((q : Plane) 1)^2) := by ring
    _ = _ := by rw [p.property,q.property]; ring

/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem relative_center (p : RadiusCircle R) : relX R p p = 1 ∧ relY R p p = 0 := by
  unfold relX relY
  constructor
  · rw [← pow_two,← pow_two,p.property,div_self (pow_ne_zero _ (ne_of_gt (radius_pos R)))]
  · ring_nf

noncomputable def rotatedPoint (p : RadiusCircle R) (θ : ℝ) : Plane :=
  planePoint ((p : Plane) 0 * Real.cos θ - (p : Plane) 1 * Real.sin θ)
    ((p : Plane) 0 * Real.sin θ + (p : Plane) 1 * Real.cos θ)

omit [Fact (0 < R)] in
/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem rotatedPoint_mem (p : RadiusCircle R) (θ : ℝ) :
    (rotatedPoint R p θ 0)^2+(rotatedPoint R p θ 1)^2 = R^2 := by
  simp only [rotatedPoint,point_x,point_y]
  calc
    _ = (((p : Plane) 0)^2+((p : Plane) 1)^2)*(Real.cos θ^2+Real.sin θ^2) := by ring
    _ = _ := by rw [p.property,Real.cos_sq_add_sin_sq,mul_one]

/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem relative_rotated (p : RadiusCircle R) (θ : ℝ) :
    relX R p (rotatedPoint R p θ) = Real.cos θ ∧
    relY R p (rotatedPoint R p θ) = Real.sin θ := by
  unfold relX relY
  simp only [rotatedPoint,point_x,point_y]
  constructor
  · calc
      _ = ((((p : Plane) 0)^2+((p : Plane) 1)^2)*Real.cos θ)/R^2 := by ring
      _ = _ := by rw [p.property]; field_simp [ne_of_gt (radius_pos R)]
  · calc
      _ = ((((p : Plane) 0)^2+((p : Plane) 1)^2)*Real.sin θ)/R^2 := by ring
      _ = _ := by rw [p.property]; field_simp [ne_of_gt (radius_pos R)]

private theorem relative_reconstruct (p q : RadiusCircle R) :
    planePoint ((p : Plane) 0 * relX R p q - (p : Plane) 1 * relY R p q)
      ((p : Plane) 0 * relY R p q + (p : Plane) 1 * relX R p q) = (q : Plane) := by
  ext i
  fin_cases i
  · change (planePoint _ _) (0:Fin 2) = (q : Plane) 0
    rw [point_x]
    unfold relX relY
    calc
      _ = ((((p : Plane) 0)^2+((p : Plane) 1)^2)*(q : Plane) 0)/R^2 := by ring
      _ = _ := by rw [p.property]; field_simp [ne_of_gt (radius_pos R)]
  · change (planePoint _ _) (1:Fin 2) = (q : Plane) 1
    rw [point_y]
    unfold relX relY
    calc
      _ = ((((p : Plane) 0)^2+((p : Plane) 1)^2)*(q : Plane) 1)/R^2 := by ring
      _ = _ := by rw [p.property]; field_simp [ne_of_gt (radius_pos R)]

noncomputable def angleForward (p q : RadiusCircle R) : Axis :=
  axisPoint (Real.arctan (relY R p q / relX R p q))

noncomputable def angleInverse (p : RadiusCircle R) (θ : Axis) : RadiusCircle R :=
  ⟨rotatedPoint R p (θ 0),rotatedPoint_mem R p (θ 0)⟩

def angularSource (p : RadiusCircle R) : Set (RadiusCircle R) := {q | 0 < relX R p q}
def angularTarget : Set Axis := {x | -(Real.pi/2) < x 0 ∧ x 0 < Real.pi/2}

omit [Fact (0 < R)] in
/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem angle_maps_source (p : RadiusCircle R) :
    MapsTo (angleForward R p) (angularSource R p) angularTarget := by
  intro q _
  simp only [angleForward,angularTarget,mem_setOf_eq,axisPoint_read]
  exact Real.arctan_mem_Ioo _

/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem angle_maps_target (p : RadiusCircle R) :
    MapsTo (angleInverse R p) angularTarget (angularSource R p) := by
  intro x hx
  change 0 < relX R p (rotatedPoint R p (x 0))
  rw [(relative_rotated R p (x 0)).1]
  exact Real.cos_pos_of_mem_Ioo hx

private theorem unit_arctan {u v : ℝ} (hu : 0 < u) (h : u^2+v^2=1) :
    Real.cos (Real.arctan (v/u)) = u ∧ Real.sin (Real.arctan (v/u)) = v := by
  have hh : 1+(v/u)^2 = 1/u^2 := by
    field_simp [hu.ne']
    nlinarith
  have hs : Real.sqrt (1+(v/u)^2) = 1/u := by
    rw [hh,Real.sqrt_div (by norm_num),Real.sqrt_one,Real.sqrt_sq hu.le]
  constructor
  · rw [Real.cos_arctan,hs]
    field_simp [hu.ne']
  · rw [Real.sin_arctan,hs]
    field_simp [hu.ne']

/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem angular_left_inv (p : RadiusCircle R) :
    LeftInvOn (angleInverse R p) (angleForward R p) (angularSource R p) := by
  intro q hq
  have H := unit_arctan (show 0 < relX R p q from hq) (relative_unit R p q)
  apply Subtype.ext
  simp only [angleInverse,angleForward,axisPoint_read,rotatedPoint,H.1,H.2]
  exact relative_reconstruct R p q

/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem angular_right_inv (p : RadiusCircle R) :
    RightInvOn (angleInverse R p) (angleForward R p) angularTarget := by
  intro x hx
  have H := relative_rotated R p (x 0)
  change axisPoint (Real.arctan
    (relY R p (rotatedPoint R p (x 0))/relX R p (rotatedPoint R p (x 0)))) = x
  rw [H.1,H.2,← Real.tan_eq_sin_div_cos,Real.arctan_tan hx.1 hx.2,axisPoint_eta]

omit [Fact (0 < R)] in
/-- Math Workspace anchor: h-ac206dabd34facda
The actual coordinate inverse into the Euclidean plane is globally smooth. -/
theorem rotated_smooth (p : RadiusCircle R) : ContDiff ℝ ∞ (rotatedPoint R p) := by
  unfold rotatedPoint planePoint
  exact
    (((contDiff_const.mul Real.contDiff_cos).sub (contDiff_const.mul Real.contDiff_sin)).smul contDiff_const).add
    (((contDiff_const.mul Real.contDiff_sin).add (contDiff_const.mul Real.contDiff_cos)).smul contDiff_const)

private theorem arctanPlane_smooth (p : RadiusCircle R) :
    ContDiffOn ℝ ∞ (fun q : Plane => axisPoint (Real.arctan (relY R p q / relX R p q)))
      {q | 0 < relX R p q} := by
  apply axisPoint_smooth.comp_contDiffOn
  apply Real.contDiff_arctan.comp_contDiffOn
  exact (relY_smooth R p).contDiffOn.div (relX_smooth R p).contDiffOn (fun _ h => ne_of_gt h)

/-- Math Workspace anchor: h-ac206dabd34facda
Actual short-arc chart centred at an arbitrary circle point. -/
noncomputable def angleChart (p : RadiusCircle R) : OpenPartialHomeomorph (RadiusCircle R) Axis where
  toFun := angleForward R p
  invFun := angleInverse R p
  source := angularSource R p
  target := angularTarget
  map_source' := angle_maps_source R p
  map_target' := angle_maps_target R p
  left_inv' := angular_left_inv R p
  right_inv' := angular_right_inv R p
  open_source := isOpen_lt continuous_const ((relX_smooth R p).continuous.comp continuous_subtype_val)
  open_target := (isOpen_lt continuous_const (PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0 : Axis →L[ℝ] ℝ).continuous).inter
    (isOpen_lt (PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0 : Axis →L[ℝ] ℝ).continuous continuous_const)
  continuousOn_toFun := (arctanPlane_smooth R p).continuousOn.comp continuous_subtype_val.continuousOn
    (fun _ h => h)
  continuousOn_invFun := ((rotated_smooth R p).continuous.comp
    (PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0 : Axis →L[ℝ] ℝ).continuous).subtype_mk _ |>.continuousOn

noncomputable instance : ChartedSpace Axis (RadiusCircle R) where
  atlas := range (angleChart R)
  chartAt := angleChart R
  mem_chart_source p := by
    change 0 < relX R p p
    rw [(relative_center R p).1]
    norm_num
  chart_mem_atlas p := mem_range_self _

/-- Math Workspace anchor: h-ac206dabd34facda
Each actual transition is smooth on its genuine overlap. -/
theorem angular_transition_smooth (p q : RadiusCircle R) :
    ContDiffOn ℝ ∞ ((angleChart R p).symm.trans (angleChart R q))
      ((angleChart R p).symm.trans (angleChart R q)).source := by
  have H : ContDiff ℝ ∞ (fun x : Axis => rotatedPoint R p (x 0)) :=
    (rotated_smooth R p).comp (PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0 : Axis →L[ℝ] ℝ).contDiff
  change ContDiffOn ℝ ∞ ((fun u : Plane => axisPoint (Real.arctan (relY R q u / relX R q u))) ∘ fun x : Axis => rotatedPoint R p (x 0)) _
  apply (arctanPlane_smooth R q).comp H.contDiffOn
  intro x hx
  exact hx.2

instance : IsManifold (𝓘(ℝ,Axis)) ∞ (RadiusCircle R) := by
  apply isManifold_of_contDiffOn
  intro e f he hf
  obtain ⟨p,rfl⟩ := he
  obtain ⟨q,rfl⟩ := hf
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.id_comp,Function.comp_id,Set.preimage_id_eq,Set.range_id,inter_univ]
    using angular_transition_smooth R p q

/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem angleChart_mem (p : RadiusCircle R) : angleChart R p ∈ maximalAtlas (𝓘(ℝ,Axis)) ∞ (RadiusCircle R) :=
  chart_mem_maximalAtlas p


/-- Literal inclusion of the actual radius circle into the Euclidean plane. -/
def inclusion (p : RadiusCircle R) : Plane := p.val

/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem inclusion_smooth : ContMDiff (𝓘(ℝ,Axis)) (𝓘(ℝ,Plane)) ∞ (inclusion R) := by
  rw [contMDiff_iff]
  constructor
  · exact continuous_subtype_val
  · intro p q
    change ContDiffOn ℝ ∞ (fun x : Axis => rotatedPoint R p (x 0)) _
    exact ((rotated_smooth R p).comp (PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0 : Axis →L[ℝ] ℝ).contDiff).contDiffOn

/-- Actual derivative of rotating a fixed vector through the angle θ. -/
noncomputable def quarterTurn (q : Plane) : Plane := planePoint (-q 1) (q 0)

omit [Fact (0 < R)] in
/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem rotated_hasDeriv (p : RadiusCircle R) (θ : ℝ) :
    HasDerivAt (rotatedPoint R p) (quarterTurn (rotatedPoint R p θ)) θ := by
  have Hc := Real.hasDerivAt_cos θ
  have Hs := Real.hasDerivAt_sin θ
  have H0 := ((Hc.const_mul ((p : Plane) 0)).sub (Hs.const_mul ((p : Plane) 1))).smul_const (planeSingle 0 1)
  have H1 := ((Hs.const_mul ((p : Plane) 0)).add (Hc.const_mul ((p : Plane) 1))).smul_const (planeSingle 1 1)
  convert H0.add H1 using 1
  simp [rotatedPoint,quarterTurn,planePoint,planeSingle,sub_eq_add_neg]
  ring

omit [Fact (0 < R)] in
/-- Math Workspace anchor: h-ac206dabd34facda
The actual differential of the local chart inverse in the genuine angular
standard direction. -/
theorem rotated_fderiv_basis (p : RadiusCircle R) (x : Axis) :
    fderiv ℝ (fun y : Axis => rotatedPoint R p (y 0)) x (EuclideanSpace.basisFun (Fin 1) ℝ 0) =
      quarterTurn (rotatedPoint R p (x 0)) := by
  let pr : Axis →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  have H := (rotated_hasDeriv R p (pr x)).hasFDerivAt.comp x pr.hasFDerivAt
  change fderiv ℝ (rotatedPoint R p ∘ pr) x (EuclideanSpace.basisFun (Fin 1) ℝ 0) = _
  rw [H.fderiv]
  simp [pr,EuclideanSpace.basisFun_apply,ContinuousLinearMap.comp_apply]

/-- Math Workspace anchor: h-ac206dabd34facda
The true differential of inclusion of the actual angular tangent basis. -/
theorem inclusion_basis (p q : RadiusCircle R) (hq : q ∈ (angleChart R p).source) :
    coordinateLinearEquiv xy_mem (xy_source (q : Plane))
      (differential (inclusion R) (inclusion_smooth R) (coordBasis (angleChart_mem R p) hq 0)) =
          quarterTurn (q : Plane) := by
  have H := differential_linear_coordinate_formula (inclusion_smooth R) (angleChart_mem R p) hq xy_mem
      (xy_source (inclusion R q)) (coordBasis (angleChart_mem R p) hq 0)
  rw [coordBasis_component] at H
  change coordinateLinearEquiv xy_mem (xy_source (q : Plane))
      (differential (inclusion R) (inclusion_smooth R) (coordBasis (angleChart_mem R p) hq 0)) =
    fderiv ℝ (fun x : Axis => rotatedPoint R p (x 0)) (angleChart R p q)
      (EuclideanSpace.basisFun (Fin 1) ℝ 0) at H
  have H' : rotatedPoint R p (angleChart R p q 0) = (q : Plane) :=
    congrArg Subtype.val ((angleChart R p).left_inv hq)
  exact H.trans ((rotated_fderiv_basis R p (angleChart R p q)).trans (congrArg quarterTurn H'))

/-- Actual pullback of the true Euclidean metric by the true quotient-induced
differential of the literal circle inclusion. -/
noncomputable def circleField : BilinField (ι := Fin 1) (M := RadiusCircle R) :=
  fun p => (euclideanField (p : Plane)).comp
    (differential (inclusion R) (inclusion_smooth R))
    (differential (inclusion R) (inclusion_smooth R))

/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem circleField_reading (p : RadiusCircle R) (v w : Tangent Axis p) :
    circleField R p v w =
      euclideanField (p : Plane) (differential (inclusion R) (inclusion_smooth R) v)
        (differential (inclusion R) (inclusion_smooth R) w) := rfl

/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem circle_matrix_coeff {e : OpenPartialHomeomorph (RadiusCircle R) Axis}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Axis)) ∞ (RadiusCircle R)) {p : RadiusCircle R} (hp : p ∈ e.source)
    (i j : Fin 1) :
    let A := fderiv ℝ (inclusion R ∘ e.symm) (e p)
    matrixOf (circleField R p) he hp i j =
      (A (EuclideanSpace.basisFun (Fin 1) ℝ i) 0) * (A (EuclideanSpace.basisFun (Fin 1) ℝ j) 0) +
      (A (EuclideanSpace.basisFun (Fin 1) ℝ i) 1) * (A (EuclideanSpace.basisFun (Fin 1) ℝ j) 1) := by
  intro A
  rw [matrix_apply,circleField_reading,euclidean_reading]
  simp only [dx0,dy1,dx_component]
  have HH (k : Fin 1) :
      coordinateLinearEquiv xy_mem (xy_source (p : Plane))
        (differential (inclusion R) (inclusion_smooth R) (coordBasis he hp k)) =
        A (EuclideanSpace.basisFun (Fin 1) ℝ k) := by
    have Hd := differential_linear_coordinate_formula (inclusion_smooth R) he hp xy_mem
      (xy_source (inclusion R p)) (coordBasis he hp k)
    rw [coordBasis_component] at Hd
    exact Hd
  rw [HH i,HH j]

/-- Math Workspace anchor: h-ac206dabd34facda
The first fundamental form is smooth in every actual chart. -/
theorem circleField_smooth : SmoothBilinField (circleField R) := by
  intro e he
  apply (smooth_chart_iff _ he).mpr
  intro i j
  have HF : ContDiffOn ℝ ∞ (inclusion R ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp
      ((inclusion_smooth R).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  have HD := HF.fderiv_of_isOpen e.open_target (m := ∞) (by simp)
  have HJ (a : Fin 2) (b : Fin 1) :
      ContDiffOn ℝ ∞ (fun x => fderiv ℝ (inclusion R ∘ e.symm) x (EuclideanSpace.basisFun (Fin 1) ℝ b) a)
        e.target := by
    let pr : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) a
    exact pr.contDiff.comp_contDiffOn (HD.clm_apply contDiffOn_const)
  let A : Axis → Fin 2 → Fin 1 → ℝ := fun x a b =>
    fderiv ℝ (inclusion R ∘ e.symm) x (EuclideanSpace.basisFun (Fin 1) ℝ b) a
  have H : ContDiffOn ℝ ∞ (fun x => A x 0 i*A x 0 j + A x 1 i*A x 1 j) e.target :=
    ((HJ 0 i).mul (HJ 0 j)).add ((HJ 1 i).mul (HJ 1 j))
  apply H.congr
  intro x hx
  let p := e.symm x
  have hp : p ∈ e.source := e.map_target hx
  have Hx : e p = x := e.right_inv hx
  have HC := chartCoeff_at (circleField R) he hp i j
  rw [circle_matrix_coeff R he hp,Hx] at HC
  exact HC

/-- Math Workspace anchor: h-ac206dabd34facda
Every actual angular-chart coefficient is the square of the radius. -/
theorem circle_angular_matrix (p q : RadiusCircle R) (hq : q ∈ (angleChart R p).source) :
    matrixOf (circleField R q) (angleChart_mem R p) hq = Matrix.diagonal ![R^2] := by
  ext i j
  fin_cases i
  fin_cases j
  change matrixOf (circleField R q) (angleChart_mem R p) hq 0 0 = R^2
  rw [matrix_apply,circleField_reading,euclidean_reading]
  simp only [dx0,dy1,dx_component,inclusion_basis R p q hq]
  simp only [quarterTurn,point_x,point_y,neg_mul]
  calc
    _ = ((q : Plane) 0)^2 + ((q : Plane) 1)^2 := by ring
    _ = R^2 := q.property

/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem circle_center_source (p : RadiusCircle R) : p ∈ (angleChart R p).source := mem_chart_source Axis p

/-- Math Workspace anchor: h-ac206dabd34facda
The positive-radius actual circle has the smooth positive induced metric. -/
noncomputable def circleMetric : RiemannianMetric (ι := Fin 1) (M := RadiusCircle R) where
  bilinear := circleField R
  symmetric p v w := euclideanMetric.symmetric _ _ _
  positive p := by
    have H : (matrixOf (circleField R p) (angleChart_mem R p) (circle_center_source R p)).PosDef := by
      rw [circle_angular_matrix R p p (circle_center_source R p),Matrix.posDef_diagonal_iff]
      intro i
      fin_cases i
      change 0 < R^2
      exact sq_pos_of_pos (radius_pos R)
    exact ((posDef_iff _ (angleChart_mem R p) (circle_center_source R p)).mpr H).2
  smooth := circleField_smooth R



/-- Normalize the actual radius circle into Mathlib's genuine complex unit circle.
This is used only to reuse the standard exact periodicity and argument results. -/
noncomputable def normalized (p : RadiusCircle R) : Circle :=
  ⟨((p : Plane) 0/R : ℝ) + ((p : Plane) 1/R : ℝ) * Complex.I,by
    apply mem_sphere_zero_iff_norm.mpr
    rw [Complex.norm_def,Complex.normSq_add_mul_I]
    have H : ((p : Plane) 0/R)^2+((p : Plane) 1/R)^2 = 1 := by
      field_simp [ne_of_gt (radius_pos R)]
      exact p.property
    rw [H,Real.sqrt_one]⟩

/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem normalized_injective : Function.Injective (normalized R) := by
  intro p q h
  have H := congrArg Subtype.val h
  have Hx := congrArg Complex.re H
  have Hy := congrArg Complex.im H
  simp [normalized] at Hx Hy
  apply Subtype.ext
  ext i
  fin_cases i
  · change (p : Plane) 0 = (q : Plane) 0
    field_simp [ne_of_gt (radius_pos R)] at Hx
    exact Hx
  · change (p : Plane) 1 = (q : Plane) 1
    field_simp [ne_of_gt (radius_pos R)] at Hy
    exact Hy

/-- Math Workspace anchor: h-ac206dabd34facda
The actual normalized rotated point is ordinary multiplication by the
standard library's unit-circle exponential. -/
theorem normalized_rotate (p : RadiusCircle R) (θ : ℝ) :
    normalized R (angleInverse R p (axisPoint θ)) = normalized R p * Circle.exp θ := by
  apply Subtype.ext
  rw [Circle.coe_mul,Circle.coe_exp]
  change (((rotatedPoint R p (axisPoint θ 0)) 0/R : ℝ) : ℂ) +
      (((rotatedPoint R p (axisPoint θ 0)) 1/R : ℝ) : ℂ) * Complex.I =
      ((normalized R p : Circle) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  rw [axisPoint_read,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  apply Complex.ext
  · simp [normalized,rotatedPoint,point_x,point_y,Complex.mul_re,Complex.mul_im]
    ring
  · simp [normalized,rotatedPoint,point_x,point_y,Complex.mul_re,Complex.mul_im]
    ring

noncomputable def absoluteAngle (p q : RadiusCircle R) : ℝ :=
  Complex.arg (normalized R p : ℂ) + angleForward R p q 0

/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem absoluteAngle_exp {p q : RadiusCircle R} (hq : q ∈ (angleChart R p).source) :
    Circle.exp (absoluteAngle R p q) = normalized R q := by
  rw [absoluteAngle,Circle.exp_add,Circle.exp_arg]
  rw [← normalized_rotate R p (angleForward R p q 0),axisPoint_eta,angular_left_inv R p hq]

/-- Math Workspace anchor: h-ac206dabd34facda
Absolute angle branches of the actual angular atlas differ by an integer multiple
of 2π on genuine overlaps, by the exact standard Circle.exp equality criterion. -/
theorem angular_branch_difference {p p' q : RadiusCircle R}
    (hq : q ∈ (angleChart R p).source) (hq' : q ∈ (angleChart R p').source) :
    ∃ k : ℤ, absoluteAngle R p q = absoluteAngle R p' q + k*(2*Real.pi) :=
  Circle.exp_eq_exp.mp ((absoluteAngle_exp R hq).trans (absoluteAngle_exp R hq').symm)

private theorem absoluteAngle_continuousAt {p q : RadiusCircle R} (hq : q ∈ (angleChart R p).source) :
    ContinuousAt (absoluteAngle R p) q :=
  continuousAt_const.add
    (((PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0 : Axis →L[ℝ] ℝ).continuous.continuousAt).comp
      ((angleChart R p).continuousOn.continuousAt ((angleChart R p).open_source.mem_nhds hq)))

/-- Math Workspace anchor: h-ac206dabd34facda
The integer relating two actual absolute angle branches is locally constant. -/
theorem angular_branch_locally {p p' q : RadiusCircle R}
    (hq : q ∈ (angleChart R p).source) (hq' : q ∈ (angleChart R p').source) :
    ∃ k : ℤ, ∀ᶠ z in 𝓝 q,
      absoluteAngle R p z = absoluteAngle R p' z + k*(2*Real.pi) := by
  obtain ⟨k,hk⟩ := angular_branch_difference R hq hq'
  let D : RadiusCircle R → ℝ := fun z => absoluteAngle R p z - absoluteAngle R p' z
  have HD : ContinuousAt D q := (absoluteAngle_continuousAt R hq).sub (absoluteAngle_continuousAt R hq')
  have hclose : ∀ᶠ z in 𝓝 q, |D z-D q| < Real.pi := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp HD.tendsto Real.pi Real.pi_pos)
  refine ⟨k,?_⟩
  filter_upwards [hclose,(angleChart R p).open_source.mem_nhds hq,
    (angleChart R p').open_source.mem_nhds hq'] with z hz hzp hzp'
  obtain ⟨m,hm⟩ := angular_branch_difference R hzp hzp'
  have He : D z-D q = ((m:ℝ)-(k:ℝ))*(2*Real.pi) := by
    change absoluteAngle R p z - absoluteAngle R p' z -
      (absoluteAngle R p q - absoluteAngle R p' q) = _
    rw [hm,hk]; ring
  have Hmk : m = k := by
    by_contra Hne
    rcases lt_or_gt_of_ne Hne with Hlt | Hgt
    · have Hm : (m:ℝ)+1 ≤ k := by exact_mod_cast (show m+1 ≤ k by omega)
      have Hbound : (D z-D q) ≤ -(2*Real.pi) := by
        rw [He]
        nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)-(m:ℝ)-1 by linarith) Real.pi_pos.le]
      linarith [(abs_lt.mp hz).1,Real.pi_pos]
    · have Hm : (k:ℝ)+1 ≤ m := by exact_mod_cast (show k+1 ≤ m by omega)
      have Hbound : 2*Real.pi ≤ D z-D q := by
        rw [He]
        nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)-(k:ℝ)-1 by linarith) Real.pi_pos.le]
      linarith [(abs_lt.mp hz).2,Real.pi_pos]
  rwa [Hmk] at hm

/-- Distinguished radius circle point with angle zero. -/
noncomputable def basePoint : RadiusCircle R := ⟨planePoint R 0,by simp [point_x,point_y]⟩

/-- Math Workspace anchor: h-ac206dabd34facda
The actual parametrized radius circle, with the original Cartesian coordinates. -/
noncomputable def circleParam (t : ℝ) : RadiusCircle R := angleInverse R (basePoint R) (axisPoint t)

omit [Fact (0 < R)] in
@[simp] theorem circleParam_coe (t : ℝ) :
    (circleParam R t : Plane) = planePoint (R*Real.cos t) (R*Real.sin t) := by
  simp [circleParam,angleInverse,rotatedPoint,basePoint,point_x,point_y]

/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem circleParam_smooth : ContMDiff (𝓘(ℝ,ℝ)) (𝓘(ℝ,Axis)) ∞ (circleParam R) := by
  have HF : ContDiff ℝ ∞ (fun t : ℝ => (circleParam R t : Plane)) := by
    have HE : (fun t : ℝ => (circleParam R t : Plane)) = rotatedPoint R (basePoint R) := by
      funext t
      simp [circleParam,angleInverse]
    rw [HE]
    exact rotated_smooth R (basePoint R)
  rw [contMDiff_iff_target]
  refine ⟨HF.continuous.subtype_mk _,?_⟩
  intro p
  change ContMDiffOn (𝓘(ℝ,ℝ)) (𝓘(ℝ,Axis)) ∞
    (fun t => axisPoint (Real.arctan (relY R p (circleParam R t)/relX R p (circleParam R t)))) _
  apply ContDiffOn.contMDiffOn
  apply (arctanPlane_smooth R p).comp HF.contDiffOn
  intro t ht
  rw [Set.mem_preimage,extChartAt_source] at ht
  exact ht

/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem normalized_param (t : ℝ) : normalized R (circleParam R t) = Circle.exp t := by
  apply Subtype.ext
  change (((circleParam R t : Plane) 0/R : ℝ) : ℂ) +
      (((circleParam R t : Plane) 1/R : ℝ) : ℂ) * Complex.I = Complex.exp ((t : ℂ)*Complex.I)
  rw [circleParam_coe,point_x,point_y,Complex.exp_mul_I]
  have H1 : R*Real.cos t/R = Real.cos t := by field_simp [ne_of_gt (radius_pos R)]
  have H2 : R*Real.sin t/R = Real.sin t := by field_simp [ne_of_gt (radius_pos R)]
  rw [H1,H2,Complex.ofReal_cos,Complex.ofReal_sin]


/-- Math Workspace anchor: h-ac206dabd34facda
In the actual angular chart, the metric tensor is R²(dθ)². -/
theorem circle_angular_reading (p q : RadiusCircle R) (hq : q ∈ (angleChart R p).source)
    (v w : Tangent Axis q) :
    (circleMetric R).bilinear q v w =
      R^2 * (dx (angleChart_mem R p) hq 0 v * dx (angleChart_mem R p) hq 0 w) := by
  change circleField R q v w = _
  rw [tensor_expansion _ (angleChart_mem R p) hq, circle_angular_matrix R p q hq]
  simp

/-- The actual one- or multiple-turn path, rather than a formal winding label. -/
noncomputable def circlePath (k : ℝ) (t : ℝ) : RadiusCircle R := circleParam R (k*t)

omit [Fact (0 < R)] in
@[simp] theorem circlePath_coe (k t : ℝ) :
    (circlePath R k t : Plane) = planePoint (R*Real.cos (k*t)) (R*Real.sin (k*t)) :=
  circleParam_coe R _

/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem circlePath_smooth (k : ℝ) :
    ContMDiff (𝓘(ℝ,ℝ)) (𝓘(ℝ,Axis)) ∞ (circlePath R k) :=
  (circleParam_smooth R).comp ((contDiff_const.mul contDiff_id).contMDiff)

omit [Fact (0 < R)] in
/-- Math Workspace anchor: h-ac206dabd34facda
The actual Cartesian derivative of the inclusion of the parametrized circle. -/
theorem ambientPath_hasDeriv (k t : ℝ) :
    HasDerivAt (inclusion R ∘ circlePath R k)
      (planePoint (-R*k*Real.sin (k*t)) (R*k*Real.cos (k*t))) t := by
  have Hkt : HasDerivAt (fun u : ℝ => k*u) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  have Hc := ((Real.hasDerivAt_cos (k*t)).scomp t Hkt).const_mul R
  have Hs := ((Real.hasDerivAt_sin (k*t)).scomp t Hkt).const_mul R
  have H := (Hc.smul_const (planeSingle 0 1)).add (Hs.smul_const (planeSingle 1 1))
  convert H using 1
  · funext u
    simp [inclusion,planePoint]
  · ext i
    fin_cases i <;> simp [planePoint,planeSingle] <;> ring

/-- An open smooth arc extending the full closed parameter interval. -/
noncomputable def circleArc (k : ℝ) : OpenCurve (ι := Fin 1) (M := RadiusCircle R) where
  left := -1
  right := 2*Real.pi + 1
  toFun := circlePath R k
  smooth := (circlePath_smooth R k).contMDiffOn

private theorem arc_mem (k : ℝ) {t : ℝ} (ht : t ∈ Icc 0 (2*Real.pi)) :
    t ∈ (circleArc R k).domain := by
  change -1 < t ∧ t < 2*Real.pi+1
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The actual finite subdivision and local smooth germ at every endpoint. -/
noncomputable def circlePiece (k : ℝ) : SmoothPiece (ι := Fin 1) (circlePath R k) 0 (2*Real.pi) where
  positive := by positivity
  localExtension t ht := ⟨circleArc R k,arc_mem R k ht,fun _ _ => rfl⟩

noncomputable def circlePieces (k : ℝ) : Pieces (ι := Fin 1) (circlePath R k) 0 (2*Real.pi) :=
  .cons (circlePiece R k) (.singleton _)

noncomputable def circlePiecewise (k : ℝ) :
    PiecewiseSmooth (ι := Fin 1) (circlePath R k) 0 (2*Real.pi) := ⟨circlePieces R k⟩

/-- Math Workspace anchor: h-ac206dabd34facda
The actual curve-class tangent velocity under inclusion is its Cartesian
derivative, not an assigned speed. -/
theorem circle_velocity_ambient (k t : ℝ) (ht : t ∈ (circleArc R k).domain) :
    coordinateLinearEquiv xy_mem (xy_source ((circlePath R k t : RadiusCircle R) : Plane))
      (differential (inclusion R) (inclusion_smooth R) (tangentVelocity (circleArc R k) ht)) =
        planePoint (-R*k*Real.sin (k*t)) (R*k*Real.cos (k*t)) := by
  let B : OpenCurve (ι := Fin 2) (M := Plane) :=
    ⟨-1,2*Real.pi+1,inclusion R ∘ circlePath R k,
      (inclusion_smooth R).comp_contMDiffOn (circlePath_smooth R k).contMDiffOn⟩
  have htB : t ∈ B.domain := ht
  have H : differential (inclusion R) (inclusion_smooth R) (tangentVelocity (circleArc R k) ht) =
      tangentVelocity B htB := by
    rw [velocity_differential (circleArc R k) ht (circlePath_smooth R k),
      velocity_differential B htB ((inclusion_smooth R).comp (circlePath_smooth R k))]
    have HC := congrArg (fun L => L (cls (timeCurve t))) (differential_chain (p := t)
      (circlePath_smooth R k) (inclusion_smooth R))
    exact HC.symm
  exact (congrArg (coordinateLinearEquiv xy_mem (xy_source (B.toFun t))) H).trans
    ((tangentVelocity_coordinate B htB xy_mem (xy_source (B.toFun t))).trans (ambientPath_hasDeriv R k t).deriv)

/-- Math Workspace anchor: h-ac206dabd34facda
Norm of the actual intrinsic tangent velocity for any angular speed, including 0. -/
theorem circle_speed (k t : ℝ) (ht : t ∈ (circleArc R k).domain) :
    openSpeed (circleMetric R) (circleArc R k) t = R*|k| := by
  classical
  rw [openSpeed,dif_pos ht]
  change Real.sqrt (circleField R (circlePath R k t) _ _) = _
  rw [circleField_reading,euclidean_reading]
  simp only [dx0,dy1,dx_component,circle_velocity_ambient R k t ht,point_x,point_y]
  have Hsq : (-R*k*Real.sin (k*t))*(-R*k*Real.sin (k*t)) +
      (R*k*Real.cos (k*t))*(R*k*Real.cos (k*t)) = (R*k)^2 := by
    calc
      _ = (R*k)^2 * (Real.sin (k*t)^2+Real.cos (k*t)^2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]
  rw [Hsq,Real.sqrt_sq_eq_abs,abs_mul,abs_of_pos (radius_pos R)]

/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem circle_piece_speed (k t : ℝ) (ht : t ∈ Icc 0 (2*Real.pi)) :
    pieceSpeed (circleMetric R) (circlePiece R k) t = R*|k| := by
  rw [pieceSpeed_eq (circleMetric R) (circlePiece R k) ht
    ((circlePiece R k).localExtension t ht) (arc_mem R k ht)]
  exact circle_speed R k t (arc_mem R k ht)

/-- Math Workspace anchor: h-ac206dabd34facda
The actual length of the closed interval path, with any legal subdivision. -/
theorem circle_length (k : ℝ) :
    curveLength (circleMetric R) (circlePath R k) (circlePiecewise R k) =
      (2*Real.pi)* (R*|k|) := by
  rw [curveLength_eq_sum _ _ (circlePieces R k),circlePieces,lengthSum,lengthSum]
  rw [add_zero]
  have H : ∫ x in (0:ℝ)..2*Real.pi, pieceSpeed (circleMetric R) (circlePiece R k) x =
      ∫ _x in (0:ℝ)..2*Real.pi, R*|k| := by
    apply intervalIntegral.integral_congr
    intro x hx
    apply circle_piece_speed
    rwa [uIcc_of_le (by positivity)] at hx
  rw [H,intervalIntegral.integral_const]
  simp

/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem circle_once_speed (t : ℝ) (ht : t ∈ Icc 0 (2*Real.pi)) :
    pieceSpeed (circleMetric R) (circlePiece R 1) t = R := by
  simpa using circle_piece_speed R 1 t ht

/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem circle_once_length :
    curveLength (circleMetric R) (circlePath R 1) (circlePiecewise R 1) = 2*Real.pi*R := by
  simpa using circle_length R 1

/-- Math Workspace anchor: h-afcc9bbf1d89b3c1 -/
theorem circle_twice_speed (t : ℝ) (ht : t ∈ Icc 0 (2*Real.pi)) :
    pieceSpeed (circleMetric R) (circlePiece R 2) t = 2*R := by
  rw [circle_piece_speed R 2 t ht]
  norm_num
  ring

/-- Math Workspace anchor: h-afcc9bbf1d89b3c1 -/
theorem circle_twice_length :
    curveLength (circleMetric R) (circlePath R 2) (circlePiecewise R 2) = 4*Real.pi*R := by
  rw [circle_length]
  norm_num
  ring

/-- Math Workspace anchor: h-ac206dabd34facda
A centered local arc coordinate really has unit angular speed, locally in the
parameter; this follows from the exact group periodicity of the normalized circle. -/
theorem circle_local_angle (k t : ℝ) :
    ∀ᶠ u in 𝓝 t, angleForward R (circlePath R k t) (circlePath R k u) 0 = k*(u-t) := by
  have HC : ContinuousAt (fun u : ℝ => k*(u-t)) t := (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt
  have Hn : ∀ᶠ u in 𝓝 t, k*(u-t) ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
    apply HC.preimage_mem_nhds
    apply isOpen_Ioo.mem_nhds
    simp [Real.pi_pos]
  filter_upwards [Hn] with u hu
  have Hinv : angleInverse R (circlePath R k t) (axisPoint (k*(u-t))) = circlePath R k u := by
    apply normalized_injective R
    rw [normalized_rotate,circlePath,normalized_param,circlePath,normalized_param,← Circle.exp_add]
    congr 1
    ring
  have HT : axisPoint (k*(u-t)) ∈ angularTarget := by
    simpa [angularTarget] using hu
  have HR := angular_right_inv R (circlePath R k t) HT
  rw [Hinv] at HR
  exact (congrArg (fun x : Axis => x 0) HR).trans (axisPoint_read _)


/-- Math Workspace anchor: h-ac206dabd34facda
Every actual radius-circle point occurs during the first closed turn. -/
theorem circle_once_surj : SurjOn (circlePath R 1) (Icc 0 (2*Real.pi)) univ := by
  intro p _
  let a := Complex.arg (normalized R p : ℂ)
  let θ := if 0 ≤ a then a else a+2*Real.pi
  have ha₁ : -Real.pi < a := Complex.neg_pi_lt_arg _
  have ha₂ : a ≤ Real.pi := Complex.arg_le_pi _
  have hθ : θ ∈ Icc 0 (2*Real.pi) := by
    dsimp [θ]
    split_ifs with h
    · exact ⟨h,by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith [Real.pi_pos],by linarith⟩
  have Hexp : Circle.exp θ = normalized R p := by
    dsimp [θ]
    split_ifs with h
    · exact Circle.exp_arg _
    · rw [Circle.exp_add_two_pi]
      exact Circle.exp_arg _
  refine ⟨θ,hθ,normalized_injective R ?_⟩
  simpa [circlePath,normalized_param] using Hexp

/-- Math Workspace anchor: h-afcc9bbf1d89b3c1 -/
theorem circle_twice_surj : SurjOn (circlePath R 2) (Icc 0 (2*Real.pi)) univ := by
  intro p _
  obtain ⟨t,ht,H⟩ := circle_once_surj R (mem_univ p)
  refine ⟨t/2,⟨by linarith [ht.1],by linarith [ht.2,Real.pi_pos]⟩,?_⟩
  simpa [circlePath,show (2:ℝ)*(t/2)=t by ring] using H

/-- Math Workspace anchor: h-afcc9bbf1d89b3c1
Equality is of the actual subset images of the two paths. -/
theorem circle_same_image :
    circlePath R 1 '' Icc 0 (2*Real.pi) = circlePath R 2 '' Icc 0 (2*Real.pi) := by
  ext p
  exact ⟨fun _ => circle_twice_surj R (mem_univ p),fun _ => circle_once_surj R (mem_univ p)⟩

/-- Math Workspace anchor: h-ac206dabd34facda -/
theorem circle_once_closed : circlePath R 1 0 = circlePath R 1 (2*Real.pi) := by
  apply normalized_injective R
  simp [circlePath,normalized_param]

/-- Math Workspace anchor: h-afcc9bbf1d89b3c1 -/
theorem circle_same_endpoints :
    circlePath R 1 0 = circlePath R 2 0 ∧
      circlePath R 1 (2*Real.pi) = circlePath R 2 (2*Real.pi) := by
  constructor
  · simp [circlePath]
  · apply normalized_injective R
    simp only [circlePath,normalized_param,one_mul,Circle.exp_two_pi]
    rw [show (2:ℝ)*(2*Real.pi) = (2*Real.pi)+(2*Real.pi) by ring,Circle.exp_add_two_pi,Circle.exp_two_pi]

/-- Math Workspace anchor: h-afcc9bbf1d89b3c1 -/
theorem circle_different_lengths :
    curveLength (circleMetric R) (circlePath R 1) (circlePiecewise R 1) <
      curveLength (circleMetric R) (circlePath R 2) (circlePiecewise R 2) := by
  rw [circle_once_length,circle_twice_length]
  nlinarith [mul_pos Real.pi_pos (radius_pos R)]

private theorem no_interior_period {t : ℝ} (ht : t ∈ Ioo 0 (2*Real.pi)) :
    Circle.exp t ≠ 1 := by
  intro He
  obtain ⟨n,hn⟩ := Circle.exp_eq_one.mp He
  have hb : (0:ℝ) ≤ 2*Real.pi := by positivity
  have Hn : (0:ℤ) < n := by
    by_contra hn'
    have Hn' : (n:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt hn')
    have Hz := mul_nonpos_of_nonpos_of_nonneg Hn' hb
    linarith [ht.1]
  have Hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ n by omega)
  have Hz := mul_le_mul_of_nonneg_right Hn1 hb
  rw [one_mul,← hn] at Hz
  linarith [ht.2]

/-- Math Workspace anchor: h-afcc9bbf1d89b3c1
Even without imposing smoothness, a strictly monotone surjective reparameterization
cannot relate the one-turn and two-turn actual paths. The interior return of the latter
would force an interior return of the former. -/
theorem circle_no_reparam (φ : ℝ → ℝ)
    (hm : StrictMonoOn φ (Icc 0 (2*Real.pi)) ∨ StrictAntiOn φ (Icc 0 (2*Real.pi)))
    (hmap : MapsTo φ (Icc 0 (2*Real.pi)) (Icc 0 (2*Real.pi)))
    (hsurj : SurjOn φ (Icc 0 (2*Real.pi)) (Icc 0 (2*Real.pi))) :
    ¬ EqOn (circlePath R 1 ∘ φ) (circlePath R 2) (Icc 0 (2*Real.pi)) := by
  intro H
  have hb : (0:ℝ) ≤ 2*Real.pi := by positivity
  have hp : Real.pi ∈ Icc 0 (2*Real.pi) := ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩
  have hφ : φ Real.pi ∈ Ioo 0 (2*Real.pi) := by
    rcases hm with hmono | hanti
    · obtain ⟨h0,h2⟩ := increasing_endpoints hb hb hmono.monotoneOn hmap hsurj
      exact ⟨h0 ▸ hmono (left_mem_Icc.mpr hb) hp Real.pi_pos,
        h2 ▸ hmono hp (right_mem_Icc.mpr hb) (by linarith [Real.pi_pos])⟩
    · obtain ⟨h0,h2⟩ := decreasing_endpoints hb hb hanti.antitoneOn hmap hsurj
      exact ⟨h2 ▸ hanti hp (right_mem_Icc.mpr hb) (by linarith [Real.pi_pos]),
        h0 ▸ hanti (left_mem_Icc.mpr hb) hp Real.pi_pos⟩
  have Hexp := congrArg (normalized R) (H hp)
  change normalized R (circlePath R 1 (φ Real.pi)) = normalized R (circlePath R 2 Real.pi) at Hexp
  simp only [circlePath,normalized_param,one_mul,Circle.exp_two_pi] at Hexp
  exact no_interior_period hφ Hexp


/-- Math Workspace anchor: h-afcc9bbf1d89b3c1
The reverse correspondence is impossible as well: surjectivity forces a preimage
of the internal angle π, and strict monotonicity keeps it off the two endpoints. -/
theorem circle_no_reverse_reparam (φ : ℝ → ℝ)
    (hm : StrictMonoOn φ (Icc 0 (2*Real.pi)) ∨ StrictAntiOn φ (Icc 0 (2*Real.pi)))
    (hmap : MapsTo φ (Icc 0 (2*Real.pi)) (Icc 0 (2*Real.pi)))
    (hsurj : SurjOn φ (Icc 0 (2*Real.pi)) (Icc 0 (2*Real.pi))) :
    ¬ EqOn (circlePath R 2 ∘ φ) (circlePath R 1) (Icc 0 (2*Real.pi)) := by
  intro H
  have hb : (0:ℝ) ≤ 2*Real.pi := by positivity
  have hp : Real.pi ∈ Icc 0 (2*Real.pi) := ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩
  obtain ⟨t,ht,htφ⟩ := hsurj hp
  have ht0 : t ≠ 0 := by
    intro hz
    subst t
    rcases hm with hmono | hanti
    · obtain ⟨h0,_⟩ := increasing_endpoints hb hb hmono.monotoneOn hmap hsurj
      linarith [Real.pi_pos]
    · obtain ⟨h0,_⟩ := decreasing_endpoints hb hb hanti.antitoneOn hmap hsurj
      linarith [Real.pi_pos]
  have ht2 : t ≠ 2*Real.pi := by
    intro hz
    subst t
    rcases hm with hmono | hanti
    · obtain ⟨_,h2⟩ := increasing_endpoints hb hb hmono.monotoneOn hmap hsurj
      linarith [Real.pi_pos]
    · obtain ⟨_,h2⟩ := decreasing_endpoints hb hb hanti.antitoneOn hmap hsurj
      linarith [Real.pi_pos]
  have hi : t ∈ Ioo 0 (2*Real.pi) := ⟨lt_of_le_of_ne ht.1 ht0.symm,lt_of_le_of_ne ht.2 ht2⟩
  have Hexp := congrArg (normalized R) (H ht)
  change normalized R (circlePath R 2 (φ t)) = normalized R (circlePath R 1 t) at Hexp
  simp only [circlePath,normalized_param,htφ,one_mul,Circle.exp_two_pi] at Hexp
  exact no_interior_period hi Hexp.symm

end MathLibrary.DifferentialGeometry.CircleMetrics
