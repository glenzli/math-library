import MathLibrary.DifferentialGeometry.CircleMetrics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Algebra.Order.Field

namespace MathLibrary.DifferentialGeometry.UpperCircle
open Set Filter Manifold ChartedSpace IsManifold MeasureTheory
open scoped Topology ContDiff Matrix Real
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.PolarMetrics
open MathLibrary.DifferentialGeometry.PiecewiseLength
open MathLibrary.DifferentialGeometry.CircleMetrics

private theorem point_x (x y : ℝ) : planePoint x y 0 = x := by simp [planePoint,planeSingle]
private theorem point_y (x y : ℝ) : planePoint x y 1 = y := by simp [planePoint,planeSingle]

private noncomputable def pr : Axis →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0

variable (R : ℝ) [Fact (0 < R)]

private theorem Rpos : 0 < R := Fact.out

/-- The actual top point (0,R) of the same radius circle. -/
noncomputable def topPoint : RadiusCircle R := ⟨planePoint 0 R,by simp [point_x,point_y]⟩

def horizontalTarget : Set Axis := {x | -R < x 0 ∧ x 0 < R}

noncomputable def sineForward (x : Axis) : Axis := axisPoint (-R*Real.sin (x 0))

noncomputable def sineInverse (x : Axis) : Axis := axisPoint (Real.arcsin (-(x 0)/R))

omit [Fact (0 < R)] in
private theorem sineForward_smooth : ContDiff ℝ ∞ (sineForward R) :=
  ((contDiff_const.mul (Real.contDiff_sin.comp pr.contDiff)).smul_const _)

private theorem relative_x_bounds {x : Axis} (hx : x ∈ horizontalTarget R) :
    -1 < -(x 0)/R ∧ -(x 0)/R < 1 := by
  have h : -R < x 0 ∧ x 0 < R := hx
  exact ⟨(lt_div_iff₀ (Rpos R)).mpr (by linarith [h.2]),
    (div_lt_iff₀ (Rpos R)).mpr (by linarith [h.1])⟩

private theorem sineForward_maps : MapsTo (sineForward R) angularTarget (horizontalTarget R) := by
  intro x hx
  have H : Real.sin (x 0) ∈ Ioo (-1:ℝ) 1 :=
    Real.sinPartialHomeomorph.map_source hx
  change -R < sineForward R x 0 ∧ sineForward R x 0 < R
  simp only [sineForward,axisPoint_read]
  constructor
  · nlinarith [mul_pos (Rpos R) (sub_pos.mpr H.2)]
  · nlinarith [mul_pos (Rpos R) (show 0 < 1+Real.sin (x 0) by linarith [H.1])]

private theorem sineInverse_maps : MapsTo (sineInverse R) (horizontalTarget R) angularTarget := by
  intro x hx
  have H := relative_x_bounds R hx
  change -(Real.pi/2) < sineInverse R x 0 ∧ sineInverse R x 0 < Real.pi/2
  simp only [sineInverse,axisPoint_read]
  exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr H.1,Real.arcsin_lt_pi_div_two.mpr H.2⟩

private theorem sine_left_inv : LeftInvOn (sineInverse R) (sineForward R) angularTarget := by
  intro x hx
  have h : -(Real.pi/2) < x 0 ∧ x 0 < Real.pi/2 := hx
  simp only [sineInverse,sineForward,axisPoint_read]
  have H : -(-R*Real.sin (x 0))/R = Real.sin (x 0) := by field_simp [ne_of_gt (Rpos R)]
  rw [H,Real.arcsin_sin h.1.le h.2.le,axisPoint_eta]

private theorem sine_right_inv : RightInvOn (sineInverse R) (sineForward R) (horizontalTarget R) := by
  intro x hx
  have H := relative_x_bounds R hx
  simp only [sineForward,sineInverse,axisPoint_read,Real.sin_arcsin H.1.le H.2.le]
  have H' : -R * (-(x 0)/R) = x 0 := by field_simp [ne_of_gt (Rpos R)]
  rw [H',axisPoint_eta]

private theorem sineInverse_smooth : ContDiffOn ℝ ∞ (sineInverse R) (horizontalTarget R) := by
  have H : ContDiffOn ℝ ∞ (fun x : Axis => -(x 0)/R) (horizontalTarget R) :=
    (pr.contDiff.neg.div_const _).contDiffOn
  apply (Real.contDiffOn_arcsin.comp H ?_).smul_const
  intro x hx
  have Hx := relative_x_bounds R hx
  simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or]
  exact ⟨ne_of_gt Hx.1,ne_of_lt Hx.2⟩

/-- Actual change of chart from the angle relative to the top point to the
Cartesian horizontal coordinate, with a genuine smooth inverse. -/
noncomputable def sineChart : OpenPartialHomeomorph Axis Axis where
  toFun := sineForward R
  invFun := sineInverse R
  source := angularTarget
  target := horizontalTarget R
  map_source' := sineForward_maps R
  map_target' := sineInverse_maps R
  left_inv' := sine_left_inv R
  right_inv' := sine_right_inv R
  open_source := (isOpen_lt continuous_const pr.continuous).inter (isOpen_lt pr.continuous continuous_const)
  open_target := (isOpen_lt continuous_const pr.continuous).inter (isOpen_lt pr.continuous continuous_const)
  continuousOn_toFun := (sineForward_smooth R).continuous.continuousOn
  continuousOn_invFun := (sineInverse_smooth R).continuousOn

/-- Math Workspace anchor: h-81057b59eb047d44 -/
theorem sineChart_groupoid : sineChart R ∈ contDiffGroupoid ∞ (𝓘(ℝ,Axis)) := by
  rw [contDiffGroupoid,mem_groupoid_of_pregroupoid]
  simp only [contDiffPregroupoid,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm]
  simpa [sineChart] using And.intro (sineForward_smooth R).contDiffOn (sineInverse_smooth R)

/-- The actual upper semicircle chart on the true circle manifold. -/
noncomputable def upperChart : OpenPartialHomeomorph (RadiusCircle R) Axis :=
  (angleChart R (topPoint R)).trans (sineChart R)

/-- Math Workspace anchor: h-81057b59eb047d44
Compatibility with every original circle chart, by composing actual smooth
chart transitions, not by imposing a new smooth structure. -/
theorem upper_mem : upperChart R ∈ maximalAtlas (𝓘(ℝ,Axis)) ∞ (RadiusCircle R) := by
  let G := contDiffGroupoid ∞ (𝓘(ℝ,Axis))
  change upperChart R ∈ G.maximalAtlas (RadiusCircle R)
  intro e he
  have he' : e ∈ G.maximalAtlas (RadiusCircle R) := G.subset_maximalAtlas he
  have htop : angleChart R (topPoint R) ∈ G.maximalAtlas (RadiusCircle R) := angleChart_mem R _
  have hsin : sineChart R ∈ G := sineChart_groupoid R
  constructor
  · rw [upperChart,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.trans_assoc]
    exact G.trans (G.symm hsin) (G.compatible_of_mem_maximalAtlas htop he')
  · rw [upperChart,← OpenPartialHomeomorph.trans_assoc]
    exact G.trans (G.compatible_of_mem_maximalAtlas he' htop) hsin

/-- Math Workspace anchor: h-81057b59eb047d44
The actual chart domain is exactly the upper semicircle, not its boundary. -/
theorem upper_source_iff (p : RadiusCircle R) :
    p ∈ (upperChart R).source ↔ 0 < (p : Plane) 1 := by
  have H : p ∈ (angleChart R (topPoint R)).source ↔ 0 < (p : Plane) 1 := by
    change 0 < relX R (topPoint R) p ↔ _
    simp only [relX,topPoint,point_x,point_y,zero_mul,zero_add]
    rw [div_pos_iff]
    constructor
    · rintro (h | h)
      · exact pos_of_mul_pos_right h.1 (Rpos R).le
      · exfalso
        linarith [sq_nonneg R]
    · intro hp
      exact Or.inl ⟨mul_pos (Rpos R) hp,sq_pos_of_pos (Rpos R)⟩
  rw [upperChart,OpenPartialHomeomorph.trans_source]
  constructor
  · intro hp
    exact H.mp hp.1
  · intro hp
    exact ⟨H.mpr hp,(angleChart R (topPoint R)).map_source (H.mpr hp)⟩

/-- Math Workspace anchor: h-81057b59eb047d44 -/
theorem upper_target_iff (x : Axis) : x ∈ (upperChart R).target ↔ x ∈ horizontalTarget R := by
  rw [upperChart,OpenPartialHomeomorph.trans_target]
  constructor
  · intro hx
    exact hx.1
  · intro hx
    exact ⟨hx,sineInverse_maps R hx⟩

/-- Math Workspace anchor: h-81057b59eb047d44
The actual coordinate is precisely the original horizontal Cartesian coordinate. -/
theorem upper_forward (p : RadiusCircle R) (hp : p ∈ (upperChart R).source) :
    upperChart R p = axisPoint ((p : Plane) 0) := by
  have htop : p ∈ (angleChart R (topPoint R)).source := hp.1
  have H := congrArg Subtype.val ((angleChart R (topPoint R)).left_inv htop)
  have H' := congrArg (fun q : Plane => q 0) H
  change rotatedPoint R (topPoint R) ((angleChart R (topPoint R)) p 0) 0 = (p : Plane) 0 at H'
  simpa [upperChart,sineChart,sineForward,rotatedPoint,topPoint,point_x,point_y] using congrArg axisPoint H'

omit [Fact (0 < R)] in
private theorem radius_sqrt_pos {x : ℝ} (hx : -R < x ∧ x < R) : 0 < R^2-x^2 := by
  nlinarith [mul_pos (show 0 < R-x by linarith [hx.2]) (show 0 < R+x by linarith [hx.1])]

private theorem sqrt_scale (x : ℝ) :
    R * Real.sqrt (1-(-(x)/R)^2) = Real.sqrt (R^2-x^2) := by
  have HE : R^2*(1-(-x/R)^2) = R^2-x^2 := by field_simp [ne_of_gt (Rpos R)]
  calc
    _ = Real.sqrt (R^2) * Real.sqrt (1-(-x/R)^2) := by rw [Real.sqrt_sq (Rpos R).le]
    _ = Real.sqrt (R^2*(1-(-x/R)^2)) := (Real.sqrt_mul (sq_nonneg R) _).symm
    _ = _ := by rw [HE]


/-- Math Workspace anchor: h-81057b59eb047d44
The exact actual inverse of the horizontal chart, in ambient coordinates. -/
theorem upper_inverse (x : Axis) (hx : x ∈ (upperChart R).target) :
    ((upperChart R).symm x : Plane) = planePoint (x 0) (Real.sqrt (R^2-(x 0)^2)) := by
  have hxt := (upper_target_iff R x).mp hx
  have H := relative_x_bounds R hxt
  change rotatedPoint R (topPoint R) (sineInverse R x 0) = _
  simp only [sineInverse,axisPoint_read,rotatedPoint,topPoint,point_x,point_y,zero_mul,
    zero_sub,zero_add,Real.sin_arcsin H.1.le H.2.le,Real.cos_arcsin]
  rw [sqrt_scale R (x 0)]
  congr 1
  field_simp [ne_of_gt (Rpos R)]

/-- Math Workspace anchor: h-81057b59eb047d44
The original absolute angle of the inverse is arccos(x/R), as in the solution. -/
theorem upper_inverse_angle (x : Axis) (hx : x ∈ (upperChart R).target) :
    (upperChart R).symm x = circleParam R (Real.arccos (x 0/R)) := by
  apply Subtype.ext
  have hxt : -R < x 0 ∧ x 0 < R := (upper_target_iff R x).mp hx
  have H : -1 ≤ x 0/R ∧ x 0/R ≤ 1 :=
    ⟨(le_div_iff₀ (Rpos R)).mpr (by linarith [hxt.1]),(div_le_iff₀ (Rpos R)).mpr (by linarith [hxt.2])⟩
  rw [upper_inverse R x hx,circleParam_coe,Real.cos_arccos H.1 H.2,Real.sin_arccos]
  have Hx : R*(x 0/R) = x 0 := by field_simp [ne_of_gt (Rpos R)]
  have Hy : R * Real.sqrt (1-(x 0/R)^2) = Real.sqrt (R^2-(x 0)^2) := by
    simpa only [neg_div,neg_sq] using sqrt_scale R (x 0)
  rw [Hx,Hy]

noncomputable def horizontalGraph (t : ℝ) : Plane := planePoint t (Real.sqrt (R^2-t^2))

omit [Fact (0 < R)] in
/-- Math Workspace anchor: h-81057b59eb047d44
The genuine derivative of the original upper graph is (1,-x/√(R²-x²)). -/
theorem horizontalGraph_deriv (t : ℝ) (ht : -R < t ∧ t < R) :
    HasDerivAt (horizontalGraph R) (planePoint 1 (-t/Real.sqrt (R^2-t^2))) t := by
  have Hp : 0 < R^2-t^2 := radius_sqrt_pos R ht
  have Hpoly := (hasDerivAt_const t (R^2)).sub ((hasDerivAt_id t).pow 2)
  have Hs := (Real.hasDerivAt_sqrt Hp.ne').scomp t Hpoly
  have Hs' : HasDerivAt (fun u : ℝ => Real.sqrt (R^2-u^2)) (-t/Real.sqrt (R^2-t^2)) t := by
    convert Hs using 1
    simp only [Nat.cast_ofNat,zero_sub,show (2:ℕ)-1=1 by decide,pow_one,smul_eq_mul,id_eq]
    ring
  have HD := ((hasDerivAt_id t).smul_const (planeSingle 0 1)).add (Hs'.smul_const (planeSingle 1 1))
  exact HD

/-- Math Workspace anchor: h-81057b59eb047d44
The actual inclusion composed with the genuine chart inverse has exactly the
stated differential in the one-dimensional coordinate basis. -/
theorem upper_inverse_deriv (x : Axis) (hx : x ∈ (upperChart R).target) :
    fderiv ℝ (inclusion R ∘ (upperChart R).symm) x (EuclideanSpace.basisFun (Fin 1) ℝ 0) =
      planePoint 1 (-(x 0)/Real.sqrt (R^2-(x 0)^2)) := by
  have HE : (inclusion R ∘ (upperChart R).symm) =ᶠ[𝓝 x] (horizontalGraph R ∘ pr) := by
    filter_upwards [(upperChart R).open_target.mem_nhds hx] with y hy
    exact upper_inverse R y hy
  rw [HE.fderiv_eq]
  have H := ((horizontalGraph_deriv R (pr x) ((upper_target_iff R x).mp hx)).hasFDerivAt.comp x pr.hasFDerivAt)
  rw [H.fderiv]
  simp [pr,EuclideanSpace.basisFun_apply,ContinuousLinearMap.comp_apply]

/-- Math Workspace anchor: h-81057b59eb047d44
The actual existing induced circle metric in the new horizontal chart. -/
theorem upper_metric_coeff (p : RadiusCircle R) (hp : p ∈ (upperChart R).source) :
    matrixOf ((circleMetric R).bilinear p) (upper_mem R) hp =
      Matrix.diagonal ![R^2/(R^2-((p : Plane) 0)^2)] := by
  ext i j
  fin_cases i
  fin_cases j
  change matrixOf (circleField R p) (upper_mem R) hp 0 0 = R^2/(R^2-((p : Plane) 0)^2)
  rw [circle_matrix_coeff R (upper_mem R) hp]
  dsimp only
  rw [upper_inverse_deriv R ((upperChart R) p) ((upperChart R).map_source hp)]
  simp only [point_x,point_y,upper_forward R p hp,axisPoint_read]
  have ht : -R < (p : Plane) 0 ∧ (p : Plane) 0 < R := by
    have H := (upper_target_iff R ((upperChart R) p)).mp ((upperChart R).map_source hp)
    simpa [horizontalTarget,upper_forward R p hp] using H
  have Hs := radius_sqrt_pos R ht
  have Hr := Real.sqrt_pos_of_pos Hs
  rw [show 1*1 + (-((p : Plane) 0) / Real.sqrt (R^2-((p : Plane) 0)^2)) *
      (-((p : Plane) 0) / Real.sqrt (R^2-((p : Plane) 0)^2)) =
        1+((p : Plane) 0)^2/(R^2-((p : Plane) 0)^2) by
      rw [one_mul,← sq,div_pow,neg_sq,Real.sq_sqrt Hs.le]]
  field_simp [Hs.ne']
  ring


/-- Math Workspace anchor: h-81057b59eb047d44
The matrix coefficient is exactly the stated function of the actual horizontal coordinate. -/
theorem upper_coordinate_metric_coeff (x : Axis) (hx : x ∈ (upperChart R).target) :
    matrixOf ((circleMetric R).bilinear ((upperChart R).symm x)) (upper_mem R)
      ((upperChart R).map_target hx) 0 0 = R^2/(R^2-(x 0)^2) := by
  rw [upper_metric_coeff R _ ((upperChart R).map_target hx),upper_inverse R x hx,point_x]
  rfl

/-- The actual upper semicircle path parameterized by its x coordinate. -/
noncomputable def upperPath (t : ℝ) : RadiusCircle R := (upperChart R).symm (axisPoint t)

private theorem upperPath_target {t : ℝ} (ht : t ∈ Ioo (-R) R) : axisPoint t ∈ (upperChart R).target := by
  apply (upper_target_iff R _).mpr
  simpa [horizontalTarget] using ht

/-- Math Workspace anchor: h-81057b59eb047d44 -/
theorem upperPath_coe (t : ℝ) (ht : t ∈ Ioo (-R) R) :
    (upperPath R t : Plane) = planePoint t (Real.sqrt (R^2-t^2)) := by
  simpa [upperPath] using upper_inverse R (axisPoint t) (upperPath_target R ht)

/-- Math Workspace anchor: h-81057b59eb047d44
It is an actual smooth arc on the entire open interval (-R,R). -/
theorem upperPath_smooth :
    ContMDiffOn (𝓘(ℝ,ℝ)) (𝓘(ℝ,Axis)) ∞ (upperPath R) (Ioo (-R) R) := by
  have H : ContDiff ℝ ∞ axisPoint := contDiff_id.smul_const _
  exact (contMDiffOn_symm_of_mem_maximalAtlas (upper_mem R)).comp
    H.contMDiff.contMDiffOn (fun _ ht => upperPath_target R ht)

/-- The genuine open curve and closed smooth piece, containing both endpoints. -/
noncomputable def upperArc : OpenCurve (ι := Fin 1) (M := RadiusCircle R) :=
  ⟨-R,R,upperPath R,upperPath_smooth R⟩

private theorem short_arc_mem {t : ℝ} (ht : t ∈ Icc 0 (R/2)) : t ∈ (upperArc R).domain := by
  change -R < t ∧ t < R
  exact ⟨by linarith [ht.1,Rpos R],by linarith [ht.2,Rpos R]⟩

noncomputable def upperPiece : SmoothPiece (ι := Fin 1) (upperPath R) 0 (R/2) where
  positive := by linarith [Rpos R]
  localExtension _ ht := ⟨upperArc R,short_arc_mem R ht,fun _ _ => rfl⟩

noncomputable def upperPieces : Pieces (ι := Fin 1) (upperPath R) 0 (R/2) :=
  .cons (upperPiece R) (.singleton _)

noncomputable def upperPiecewise : PiecewiseSmooth (ι := Fin 1) (upperPath R) 0 (R/2) :=
  ⟨upperPieces R⟩

/-- Math Workspace anchor: h-81057b59eb047d44
Exact actual chart coordinate and actual coordinate derivative along the arc. -/
theorem upperPath_coord (t : ℝ) (ht : t ∈ Ioo (-R) R) :
    upperChart R (upperPath R t) = axisPoint t :=
  (upperChart R).right_inv (upperPath_target R ht)

/-- Math Workspace anchor: h-81057b59eb047d44 -/
theorem upperPath_coord_deriv (t : ℝ) (ht : t ∈ Ioo (-R) R) :
    deriv (upperChart R ∘ upperPath R) t = axisPoint 1 := by
  have HE : (upperChart R ∘ upperPath R) =ᶠ[𝓝 t] axisPoint := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact upperPath_coord R u hu
  rw [HE.deriv_eq]
  exact ((hasDerivAt_id t).smul_const (EuclideanSpace.basisFun (Fin 1) ℝ 0)).deriv

/-- Math Workspace anchor: h-81057b59eb047d44
The genuine metric speed in the specified horizontal coordinates. -/
theorem upper_speed (t : ℝ) (ht : t ∈ (upperArc R).domain) :
    openSpeed (circleMetric R) (upperArc R) t = R/Real.sqrt (R^2-t^2) := by
  have hdom : t ∈ Ioo (-R) R := ht
  have hp : upperPath R t ∈ (upperChart R).source := (upperChart R).map_target (upperPath_target R hdom)
  rw [openSpeed_chart (circleMetric R) (upperArc R) ht (upper_mem R) hp]
  change Real.sqrt (chartValue (circleMetric R).bilinear (upper_mem R)
      (upperChart R (upperPath R t),deriv (upperChart R ∘ upperPath R) t,
        deriv (upperChart R ∘ upperPath R) t)) = _
  rw [chartValue_formula _ _ ((upperChart R).map_source hp),upperPath_coord_deriv R t hdom]
  simp only [Fin.sum_univ_one,axisPoint_read,one_mul,mul_one]
  rw [chartCoeff_at _ _ hp,upper_metric_coeff R _ hp]
  change Real.sqrt (R^2/(R^2-((upperPath R t : RadiusCircle R) : Plane) 0 ^ 2)) = _
  rw [upperPath_coe R t hdom,point_x,Real.sqrt_div (sq_nonneg R),Real.sqrt_sq (Rpos R).le]

private theorem upper_piece_speed (t : ℝ) (ht : t ∈ Icc 0 (R/2)) :
    pieceSpeed (circleMetric R) (upperPiece R) t = R/Real.sqrt (R^2-t^2) := by
  rw [pieceSpeed_eq (circleMetric R) (upperPiece R) ht ((upperPiece R).localExtension t ht)
    (short_arc_mem R ht)]
  exact upper_speed R t (short_arc_mem R ht)

/-- Math Workspace anchor: h-81057b59eb047d44
The actual length integral in the horizontal coordinate, as required. -/
theorem upper_length_integral :
    curveLength (circleMetric R) (upperPath R) (upperPiecewise R) =
      ∫ x in (0:ℝ)..R/2, R/Real.sqrt (R^2-x^2) := by
  rw [curveLength_eq_sum _ _ (upperPieces R),upperPieces,lengthSum,lengthSum,add_zero]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by linarith [Rpos R])]
  intro t ht
  exact upper_piece_speed R t ht

private theorem primitive_derivative (x : ℝ) (hx : -R < x ∧ x < R) :
    HasDerivAt (fun u : ℝ => R * Real.arcsin (u/R)) (R/Real.sqrt (R^2-x^2)) x := by
  have hdiv : -1 < x/R ∧ x/R < 1 :=
    ⟨(lt_div_iff₀ (Rpos R)).mpr (by linarith [hx.1]),(div_lt_iff₀ (Rpos R)).mpr (by linarith [hx.2])⟩
  have H := ((Real.hasDerivAt_arcsin hdiv.1.ne' hdiv.2.ne).scomp x
    ((hasDerivAt_id x).div_const R)).const_mul R
  have Hscale : R * Real.sqrt (1-(x/R)^2) = Real.sqrt (R^2-x^2) := by
    simpa only [neg_div,neg_sq] using sqrt_scale R x
  rw [← Hscale]
  have Hs : 0 < Real.sqrt (1-(x/R)^2) := by
    apply Real.sqrt_pos_of_pos
    nlinarith [mul_pos (show 0 < 1-x/R by linarith [hdiv.2]) (show 0 < 1+x/R by linarith [hdiv.1])]
  convert H using 1
  simp only [smul_eq_mul]
  field_simp [ne_of_gt (Rpos R),Hs.ne']

/-- Math Workspace anchor: h-81057b59eb047d44
The stated actual short arc length follows from the horizontal integral
and the explicit derivative of its arcsine primitive. -/
theorem upper_short_length :
    curveLength (circleMetric R) (upperPath R) (upperPiecewise R) = Real.pi*R/6 := by
  rw [upper_length_integral]
  have hle : (0:ℝ) ≤ R/2 := by linarith [Rpos R]
  have HT (x : ℝ) (hx : x ∈ Icc 0 (R/2)) : -R < x ∧ x < R :=
    ⟨by linarith [hx.1,Rpos R],by linarith [hx.2,Rpos R]⟩
  have HI : IntervalIntegrable (fun x : ℝ => R/Real.sqrt (R^2-x^2)) volume 0 (R/2) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hle
    apply continuousOn_const.div (continuousOn_const.sub (continuous_id.pow 2).continuousOn).sqrt
    intro x hx
    exact (Real.sqrt_pos_of_pos (radius_sqrt_pos R (HT x hx))).ne'
  have HD : ∀ x ∈ uIcc 0 (R/2), HasDerivAt (fun u : ℝ => R*Real.arcsin (u/R))
      (R/Real.sqrt (R^2-x^2)) x := by
    rw [uIcc_of_le hle]
    exact fun x hx => primitive_derivative R x (HT x hx)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt HD HI]
  have H : R/2/R = (1/2:ℝ) := by field_simp [ne_of_gt (Rpos R)]
  have Hsin : Real.arcsin (1/2) = Real.pi/6 :=
    Real.arcsin_eq_of_sin_eq Real.sin_pi_div_six ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  rw [H,Hsin,zero_div,Real.arcsin_zero,mul_zero,sub_zero]
  ring

/-- Math Workspace anchor: h-81057b59eb047d44
The exact two Cartesian endpoints of this actual arc. -/
theorem upper_short_endpoints :
    (upperPath R 0 : Plane) = planePoint 0 R ∧
      (upperPath R (R/2) : Plane) = planePoint (R/2) (Real.sqrt 3*R/2) := by
  constructor
  · rw [upperPath_coe R 0 ⟨by linarith [Rpos R],Rpos R⟩]
    simp [Real.sqrt_sq (Rpos R).le]
  · rw [upperPath_coe R (R/2) ⟨by linarith [Rpos R],by linarith [Rpos R]⟩]
    congr 1
    have H : R^2-(R/2)^2 = (Real.sqrt 3*R/2)^2 := by
      calc
        _ = 3*R^2/4 := by ring
        _ = _ := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    rw [H,Real.sqrt_sq (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Rpos R).le) (by norm_num))]

/-- Math Workspace anchor: h-81057b59eb047d44
The horizontal-coordinate metric coefficient really diverges on approaching
the right-hand boundary from the allowed side. -/
theorem upper_coeff_tendsto :
    Tendsto (fun x : ℝ => R^2/(R^2-x^2)) (𝓝[<] R) atTop := by
  have HD : Tendsto (fun x : ℝ => R^2-x^2) (𝓝[<] R) (𝓝 0) := by
    have H := (continuous_const.sub (continuous_id.pow 2) :
      Continuous (fun x : ℝ => R^2-x^2)).continuousAt (x := R)
    simpa using H.tendsto.mono_left nhdsWithin_le_nhds
  have Hp : ∀ᶠ x in 𝓝[<] R, 0 < R^2-x^2 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (show -R < R by linarith [Rpos R]))] with x hx hleft
    exact radius_sqrt_pos R ⟨hleft,hx⟩
  have HD' : Tendsto (fun x : ℝ => R^2-x^2) (𝓝[<] R) (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨HD,Hp⟩
  simpa only [Function.comp_def,div_eq_mul_inv] using
    (tendsto_inv_nhdsGT_zero.comp HD').const_mul_atTop (sq_pos_of_pos (Rpos R))

/-- Math Workspace anchor: h-81057b59eb047d44
At the same boundary point, the genuine angle chart has a strictly positive
metric coefficient; the metric itself is not degenerate. -/
theorem boundary_metric_regular :
    matrixOf ((circleMetric R).bilinear (basePoint R)) (angleChart_mem R (basePoint R))
      (circle_center_source R (basePoint R)) = Matrix.diagonal ![R^2] ∧ 0 < R^2 ∧
      ¬ ∃ v : Tangent Axis (basePoint R), v ≠ 0 ∧ ∀ w, (circleMetric R).bilinear _ v w = 0 :=
  ⟨circle_angular_matrix R _ _ (circle_center_source R _),sq_pos_of_pos (Rpos R),
    metric_nondegenerate (circleMetric R) (basePoint R)⟩


noncomputable def horizontalRead (p : RadiusCircle R) : Axis := axisPoint ((p : Plane) 0)

/-- Math Workspace anchor: h-81057b59eb047d44
At the right-hand point the horizontal-coordinate derivative in the actual
angular chart vanishes, rather than being an invertible change of coordinates. -/
theorem horizontal_boundary_deriv_zero :
    fderiv ℝ (horizontalRead R ∘ (angleChart R (basePoint R)).symm)
      (angleChart R (basePoint R) (basePoint R)) = 0 := by
  have HE : horizontalRead R ∘ (angleChart R (basePoint R)).symm =
      fun x : Axis => axisPoint (R*Real.cos (x 0)) := by
    funext x
    change axisPoint (rotatedPoint R (basePoint R) (x 0) 0) = _
    simp [rotatedPoint,basePoint,point_x,point_y]
  have Hcenter : angleChart R (basePoint R) (basePoint R) = axisPoint 0 := by
    change axisPoint (Real.arctan (relY R (basePoint R) (basePoint R)/
      relX R (basePoint R) (basePoint R))) = _
    rw [(relative_center R _).1,(relative_center R _).2,zero_div,Real.arctan_zero]
  rw [HE,Hcenter]
  let q := axisPoint 0
  have HD := ((Real.hasDerivAt_cos (pr q)).const_mul R).smul_const (EuclideanSpace.basisFun (Fin 1) ℝ 0)
  have H := HD.hasFDerivAt.comp q pr.hasFDerivAt
  change fderiv ℝ ((fun t : ℝ => (R*Real.cos t) • EuclideanSpace.basisFun (Fin 1) ℝ 0) ∘ pr) q = _
  rw [H.fderiv]
  have Hq : pr q = 0 := axisPoint_read 0
  simp [Hq,ContinuousLinearMap.zero_comp]

/-- Math Workspace anchor: h-81057b59eb047d44
No legitimate smooth chart around the right point can agree with the
horizontal coordinate even locally. This is a genuine Jacobian obstruction. -/
theorem no_horizontal_chart {e : OpenPartialHomeomorph (RadiusCircle R) Axis}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Axis)) ∞ (RadiusCircle R))
    (hp : basePoint R ∈ e.source) :
    ¬ ((e : RadiusCircle R → Axis) =ᶠ[𝓝 (basePoint R)] horizontalRead R) := by
  intro H
  let c := angleChart R (basePoint R)
  have hc : c ∈ maximalAtlas (𝓘(ℝ,Axis)) ∞ (RadiusCircle R) := angleChart_mem R _
  have hcs : basePoint R ∈ c.source := circle_center_source R _
  have HC := c.continuousOn_symm.continuousAt (c.open_target.mem_nhds (c.map_source hcs))
  have HT : Tendsto c.symm (𝓝 (c (basePoint R))) (𝓝 (basePoint R)) := by
    simpa [c.left_inv hcs] using HC.tendsto
  have H' := H.comp_tendsto HT
  have HD := H'.fderiv_eq (𝕜 := ℝ)
  have HJ : (Matrix.of (jacobian e c (basePoint R)) : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    ext i j
    change fderiv ℝ (e ∘ c.symm) (c (basePoint R)) (EuclideanSpace.basisFun (Fin 1) ℝ j) i = 0
    rw [HD]
    change fderiv ℝ (horizontalRead R ∘ (angleChart R (basePoint R)).symm)
      (angleChart R (basePoint R) (basePoint R)) (EuclideanSpace.basisFun (Fin 1) ℝ j) i = 0
    rw [horizontal_boundary_deriv_zero R]
    rfl
  have HD' := jacobian_det_ne_zero he hp hc hcs
  rw [HJ,Matrix.det_zero (show Nonempty (Fin 1) from ⟨0⟩)] at HD'
  exact HD' rfl

end MathLibrary.DifferentialGeometry.UpperCircle
