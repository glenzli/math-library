import MathLibrary.DifferentialGeometry.PolarMetrics
import MathLibrary.DifferentialGeometry.LengthReparametrization
import MathLibrary.DifferentialGeometry.CircleMetrics

namespace MathLibrary.DifferentialGeometry.CoordinateLengths
open Set Filter Manifold ChartedSpace IsManifold Matrix MeasureTheory
open scoped Matrix Topology ContDiff Real
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.PolarMetrics
open MathLibrary.DifferentialGeometry.PiecewiseLength
open MathLibrary.DifferentialGeometry.LengthReparametrization
open MathLibrary.DifferentialGeometry.CircleMetrics (Axis axisPoint axisPoint_eta axisPoint_read)

private theorem point_x (x y : ℝ) : planePoint x y 0 = x := by simp [planePoint,planeSingle]
private theorem point_y (x y : ℝ) : planePoint x y 1 = y := by simp [planePoint,planeSingle]
private theorem point_eta (p : Plane) : planePoint (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> simp [point_x,point_y]

private noncomputable def pr0 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
private noncomputable def pr1 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1

/-- Actual coordinate map (x,y) ↦ (x,y+εx²/2). -/
noncomputable def shearMap (ε : ℝ) (p : Plane) : Plane := planePoint (p 0) (p 1+ε*(p 0)^2/2)

/-- Math Workspace anchor: h-73172d39b4105e61 -/
theorem shear_smooth (ε : ℝ) : ContDiff ℝ ∞ (shearMap ε) :=
  (pr0.contDiff.smul contDiff_const).add
    ((pr1.contDiff.add ((contDiff_const.mul (pr0.contDiff.pow 2)).div_const 2)).smul contDiff_const)

/-- Math Workspace anchor: h-73172d39b4105e61 -/
theorem shear_inverse (ε : ℝ) (p : Plane) : shearMap (-ε) (shearMap ε p) = p := by
  simp only [shearMap,point_x,point_y]
  rw [show p 1+ε*(p 0)^2/2 + -ε*(p 0)^2/2 = p 1 by ring,point_eta]

/-- The genuine global smooth chart and its literal inverse. -/
noncomputable def shearChart : OpenPartialHomeomorph Plane Plane where
  toFun := shearMap 1
  invFun := shearMap (-1)
  source := univ
  target := univ
  map_source' := mapsTo_univ _ _
  map_target' := mapsTo_univ _ _
  left_inv' p _ := by simpa using shear_inverse 1 p
  right_inv' p _ := by simpa using shear_inverse (-1) p
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := (shear_smooth 1).continuous.continuousOn
  continuousOn_invFun := (shear_smooth (-1)).continuous.continuousOn

/-- Math Workspace anchor: h-73172d39b4105e61 -/
theorem shear_mem : shearChart ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Plane := by
  apply StructureGroupoid.mem_maximalAtlas_of_mem_groupoid
  rw [contDiffGroupoid,mem_groupoid_of_pregroupoid]
  simp only [contDiffPregroupoid,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm]
  simpa [shearChart] using And.intro (shear_smooth 1).contDiffOn (shear_smooth (-1)).contDiffOn

theorem shear_source (p : Plane) : p ∈ shearChart.source := mem_univ _

/-- Math Workspace anchor: h-73172d39b4105e61
The genuine differential of the coordinate map and of its inverse. -/
theorem shear_derivative (ε : ℝ) (p w : Plane) :
    fderiv ℝ (shearMap ε) p w = planePoint (w 0) (w 1+ε*p 0*w 0) := by
  have H0 := (pr0.hasFDerivAt (x := p)).smul_const (planeSingle 0 1)
  have H1 := ((pr1.hasFDerivAt (x := p)).add (((pr0.hasFDerivAt (x := p)).pow 2).const_mul ε |>.mul_const (2:ℝ)⁻¹)).smul_const (planeSingle 1 1)
  have H := H0.add H1
  have HF : shearMap ε = (fun y : Plane => pr0 y • planeSingle 0 1) +
      (fun y : Plane => ((⇑pr1 + fun z => ε*(pr0 z)^2*(2:ℝ)⁻¹) y) • planeSingle 1 1) := by
    funext y
    rfl
  rw [HF,H.fderiv]
  ext i
  fin_cases i
  · simp [pr0,pr1,planePoint,planeSingle,ContinuousLinearMap.smulRight_apply,mul_assoc]
  · simp [pr0,pr1,planePoint,planeSingle,ContinuousLinearMap.smulRight_apply,mul_assoc]
    ring

/-- Exact coordinate matrix of the stated tensor. -/
noncomputable def shearMatrix (p : Plane) : Matrix (Fin 2) (Fin 2) ℝ := !![1+(p 0)^2,p 0;p 0,1]

noncomputable def shearField : BilinField (ι := Fin 2) (M := Plane) := cartesianField shearMatrix

/-- Math Workspace anchor: h-73172d39b4105e61 -/
theorem shear_cartesian (p : Plane) :
    matrixOf (shearField p) xy_mem (xy_source p) = shearMatrix p :=
  cartesian_matrix _ p

/-- Math Workspace anchor: h-73172d39b4105e61
Exact equality of bilinear forms with the textbook tensor dx²+(dy+x dx)². -/
theorem shear_reading (p : Plane) (v w : Tangent Plane p) :
    shearField p v w =
      dx0 p v * dx0 p w + (dy1 p v+p 0*dx0 p v)*(dy1 p w+p 0*dx0 p w) := by
  rw [tensor_expansion _ xy_mem (xy_source p) v w,shear_cartesian]
  simp [shearMatrix,Fin.sum_univ_two,dx0,dy1]
  ring

/-- Math Workspace anchor: h-73172d39b4105e61
The actual field is smooth in all legitimate charts, symmetric and strictly positive. -/
noncomputable def shearMetric : RiemannianMetric (ι := Fin 2) (M := Plane) where
  bilinear := shearField
  symmetric p v w := by rw [shear_reading,shear_reading]; ring
  positive p := by
    intro v hv
    rw [shear_reading,← sq,← sq]
    by_contra h
    have Hx : dx0 p v = 0 := by nlinarith [sq_nonneg (dy1 p v+p 0*dx0 p v)]
    have Hy : dy1 p v = 0 := by
      simp [Hx] at h
      nlinarith
    apply hv
    apply (coordinateLinearEquiv xy_mem (xy_source p)).injective
    ext i
    fin_cases i
    · simpa [dx0,dx_component] using Hx
    · simpa [dy1,dx_component] using Hy
  smooth := by
    apply cartesian_smooth
    intro i j
    fin_cases i <;> fin_cases j
    · exact contDiff_const.add (pr0.contDiff.pow 2)
    · exact pr0.contDiff
    · exact pr0.contDiff
    · exact contDiff_const

/-- Math Workspace anchor: h-73172d39b4105e61
Coordinate derivatives du=dx and dv=dy+x dx on actual quotient tangent vectors. -/
theorem shear_cotangent (p : Plane) (v : Tangent Plane p) :
    dx shear_mem (shear_source p) 0 v = dx0 p v ∧
      dx shear_mem (shear_source p) 1 v = dy1 p v+p 0*dx0 p v := by
  have H := vector_component_change shear_mem (shear_source p) xy_mem (xy_source p) v
  constructor
  · have H0 := H 0
    simp only [jacobian,Fin.sum_univ_two] at H0
    rw [dx_component]
    change coordinateLinearEquiv shear_mem (shear_source p) v 0 =
      fderiv ℝ (shearMap 1) p (EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 * coordinateLinearEquiv xy_mem (xy_source p) v 0 +
      fderiv ℝ (shearMap 1) p (EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 * coordinateLinearEquiv xy_mem (xy_source p) v 1 at H0
    simpa [shear_derivative,EuclideanSpace.basisFun_apply,point_x,dx0,dx_component] using H0
  · have H1 := H 1
    simp only [jacobian,Fin.sum_univ_two] at H1
    rw [dx_component]
    change coordinateLinearEquiv shear_mem (shear_source p) v 1 =
      fderiv ℝ (shearMap 1) p (EuclideanSpace.basisFun (Fin 2) ℝ 0) 1 * coordinateLinearEquiv xy_mem (xy_source p) v 0 +
      fderiv ℝ (shearMap 1) p (EuclideanSpace.basisFun (Fin 2) ℝ 1) 1 * coordinateLinearEquiv xy_mem (xy_source p) v 1 at H1
    simp [shear_derivative,EuclideanSpace.basisFun_apply,point_y] at H1
    simpa [dx0,dy1,dx_component,add_comm] using H1

/-- Math Workspace anchor: h-73172d39b4105e61
The actual shear chart matrix is identity; no abstract fictitious chart. -/
theorem shear_identity (p : Plane) :
    matrixOf (shearField p) shear_mem (shear_source p) = 1 := by
  have H (v w : Tangent Plane p) := shear_reading p v w
  ext i j
  rw [matrix_apply]
  rw [H]
  rw [← (shear_cotangent p (coordBasis shear_mem (shear_source p) i)).2,
    ← (shear_cotangent p (coordBasis shear_mem (shear_source p) j)).2,
    ← (shear_cotangent p (coordBasis shear_mem (shear_source p) i)).1,
    ← (shear_cotangent p (coordBasis shear_mem (shear_source p) j)).1]
  fin_cases i <;> fin_cases j <;> simp [dx_on_basis]

/-- The actual curve with Cartesian coordinates (t,t−t²/2). -/
noncomputable def shearCurve (t : ℝ) : Plane := planePoint t (t-t^2/2)

/-- Math Workspace anchor: h-73172d39b4105e61 -/
theorem shearCurve_coordinates : shearChart ∘ shearCurve = fun t => planePoint t t := by
  funext t
  change planePoint (shearCurve t 0) (shearCurve t 1+1*(shearCurve t 0)^2/2) = _
  simp only [shearCurve,point_x,point_y,one_mul]
  congr 1
  ring

theorem shearCurve_smooth : ContMDiff (𝓘(ℝ,ℝ)) (𝓘(ℝ,Plane)) ∞ shearCurve :=
  ((contDiff_id.smul contDiff_const).add
    ((contDiff_id.sub ((contDiff_id.pow 2).div_const 2)).smul contDiff_const)).contMDiff

/-- Covers any actual global smooth path on its closed interval by one legal finite piece. -/
noncomputable def globalArc {ι : Type*} [Fintype ι] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model (ι := ι)) M] [IsManifold (𝓘(ℝ,Model (ι := ι))) ∞ M]
    (γ : ℝ → M) (hγ : ContMDiff (𝓘(ℝ,ℝ)) (𝓘(ℝ,Model (ι := ι))) ∞ γ)
    (a b : ℝ) : OpenCurve (ι := ι) (M := M) :=
  ⟨a-1,b+1,γ,hγ.contMDiffOn⟩

private theorem globalArc_mem {ι : Type*} [Fintype ι] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model (ι := ι)) M] [IsManifold (𝓘(ℝ,Model (ι := ι))) ∞ M]
    (γ : ℝ → M) (hγ : ContMDiff (𝓘(ℝ,ℝ)) (𝓘(ℝ,Model (ι := ι))) ∞ γ)
    {a b t : ℝ} (ht : t ∈ Icc a b) : t ∈ (globalArc γ hγ a b).domain := by
  change a-1 < t ∧ t < b+1
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

noncomputable def globalPiece {ι : Type*} [Fintype ι] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model (ι := ι)) M] [IsManifold (𝓘(ℝ,Model (ι := ι))) ∞ M]
    (γ : ℝ → M) (hγ : ContMDiff (𝓘(ℝ,ℝ)) (𝓘(ℝ,Model (ι := ι))) ∞ γ)
    {a b : ℝ} (hab : a < b) : SmoothPiece (ι := ι) γ a b where
  positive := hab
  localExtension _t ht := ⟨globalArc γ hγ a b,globalArc_mem γ hγ ht,fun _ _ => rfl⟩

noncomputable def globalPieces {ι : Type*} [Fintype ι] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model (ι := ι)) M] [IsManifold (𝓘(ℝ,Model (ι := ι))) ∞ M]
    (γ : ℝ → M) (hγ : ContMDiff (𝓘(ℝ,ℝ)) (𝓘(ℝ,Model (ι := ι))) ∞ γ)
    {a b : ℝ} (hab : a < b) : Pieces (ι := ι) γ a b :=
  .cons (globalPiece γ hγ hab) (.singleton b)

noncomputable def globalPiecewise {ι : Type*} [Fintype ι] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model (ι := ι)) M] [IsManifold (𝓘(ℝ,Model (ι := ι))) ∞ M]
    (γ : ℝ → M) (hγ : ContMDiff (𝓘(ℝ,ℝ)) (𝓘(ℝ,Model (ι := ι))) ∞ γ)
    {a b : ℝ} (hab : a < b) : PiecewiseSmooth (ι := ι) γ a b :=
  ⟨globalPieces γ hγ hab⟩

private theorem global_length_integral {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Model (ι := ι)) M]
    [IsManifold (𝓘(ℝ,Model (ι := ι))) ∞ M] (g : RiemannianMetric (ι := ι) (M := M))
    (γ : ℝ → M) (hγ : ContMDiff (𝓘(ℝ,ℝ)) (𝓘(ℝ,Model (ι := ι))) ∞ γ)
    {a b : ℝ} (hab : a < b) :
    curveLength g γ (globalPiecewise γ hγ hab) = ∫ t in a..b, openSpeed g (globalArc γ hγ a b) t := by
  rw [curveLength_eq_sum _ _ (globalPieces γ hγ hab),globalPieces,lengthSum,lengthSum,add_zero]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab.le]
  intro t ht
  exact pieceSpeed_eq _ _ ht ((globalPiece γ hγ hab).localExtension t ht) (globalArc_mem γ hγ ht)

/-- Math Workspace anchor: h-73172d39b4105e61
The actual derivative of γ in the specified shear chart is the vector (1,1). -/
theorem shearCurve_velocity (t : ℝ) :
    deriv (shearChart ∘ shearCurve) t = planePoint 1 1 := by
  rw [shearCurve_coordinates]
  exact ((hasDerivAt_id t).smul_const (planeSingle 0 1) |>.add
    ((hasDerivAt_id t).smul_const (planeSingle 1 1))).deriv

/-- Math Workspace anchor: h-73172d39b4105e61
The true metric and chart derivative compute the actual local speed √2. -/
theorem shearCurve_speed (t : ℝ) (ht : t ∈ (globalArc shearCurve shearCurve_smooth 0 1).domain) :
    openSpeed shearMetric (globalArc shearCurve shearCurve_smooth 0 1) t = Real.sqrt 2 := by
  rw [openSpeed_chart shearMetric _ ht shear_mem (shear_source _)]
  change Real.sqrt (chartValue shearField shear_mem
    (shearChart (shearCurve t),deriv (shearChart ∘ shearCurve) t,deriv (shearChart ∘ shearCurve) t)) = _
  rw [chartValue_formula _ shear_mem (shearChart.map_source (shear_source (shearCurve t))),shearCurve_velocity]
  simp only [chartCoeff_at shearField shear_mem (shear_source (shearCurve t)),shear_identity,
    Fin.sum_univ_two,Matrix.one_apply,point_x,point_y]
  norm_num

/-- Math Workspace anchor: h-73172d39b4105e61 -/
theorem shearCurve_length :
    curveLength shearMetric shearCurve (globalPiecewise shearCurve shearCurve_smooth (show (0:ℝ)<1 by norm_num)) =
      Real.sqrt 2 := by
  rw [global_length_integral shearMetric shearCurve shearCurve_smooth (show (0:ℝ)<1 by norm_num)]
  have H : ∫ t in (0:ℝ)..1, openSpeed shearMetric (globalArc shearCurve shearCurve_smooth 0 1) t =
      ∫ _t in (0:ℝ)..1, Real.sqrt 2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num)]
    intro t ht
    exact shearCurve_speed t (globalArc_mem shearCurve shearCurve_smooth ht)
  rw [H,intervalIntegral.integral_const]
  simp


/-- Math Workspace anchor: h-64c336008a808013
The one-dimensional model is precisely the real line, isometrically and with
the literal scalar coordinate as inverse. -/
noncomputable def lineIsometry : ℝ ≃ₗᵢ[ℝ] Axis where
  toFun := axisPoint
  invFun x := x 0
  left_inv := axisPoint_read
  right_inv := axisPoint_eta
  map_add' x y := by simp [axisPoint,add_smul]
  map_smul' r x := by
    change (r*x) • EuclideanSpace.basisFun (Fin 1) ℝ 0 = r • (x • EuclideanSpace.basisFun (Fin 1) ℝ 0)
    exact SemigroupAction.mul_smul r x _
  norm_map' x := by
    change ‖axisPoint x‖ = ‖x‖
    rw [axisPoint,norm_smul,OrthonormalBasis.norm_eq_one,mul_one]

/-- Math Workspace anchor: h-64c336008a808013
In the exact scalar chart the real line metric is the tensor (dx)². -/
theorem real_line_metric_reading (p : Axis) (v w : Tangent Axis p) :
    (flatMetric (ι := Fin 1)).bilinear p v w =
      dx flatChart_mem (flatChart_source p) 0 v * dx flatChart_mem (flatChart_source p) 0 w := by
  change flatField p v w = _
  rw [tensor_expansion _ flatChart_mem (flatChart_source p),flat_matrix]
  simp

/-- The literal real line path f, written in its isometric one-dimensional
chart. The actual scalar point can be recovered at every parameter. -/
noncomputable def linePath (f : ℝ → ℝ) (t : ℝ) : Axis := axisPoint (f t)

@[simp] theorem linePath_scalar (f : ℝ → ℝ) (t : ℝ) : linePath f t 0 = f t := axisPoint_read _

theorem linePath_smooth (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContMDiff (𝓘(ℝ,ℝ)) (𝓘(ℝ,Axis)) ∞ (linePath f) :=
  (hf.smul_const _).contMDiff

/-- Math Workspace anchor: h-64c336008a808013
The actual curve-class speed for dx² is exactly the absolute scalar derivative. -/
theorem line_speed (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    {a b t d : ℝ} (ht : t ∈ (globalArc (linePath f) (linePath_smooth f hf) a b).domain)
    (hd : HasDerivAt f d t) :
    openSpeed flatMetric (globalArc (linePath f) (linePath_smooth f hf) a b) t = |d| := by
  rw [flat_openSpeed _ ht]
  change ‖deriv (linePath f) t‖ = _
  have HD : HasDerivAt (linePath f) (axisPoint d) t := hd.smul_const _
  rw [HD.deriv]
  exact lineIsometry.norm_map d

/-- Math Workspace anchor: h-64c336008a808013
The literal metric length of a smooth scalar path on any nontrivial closed interval. -/
theorem line_length_integral (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hab : a < b) (d : ℝ → ℝ)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (d t) t) :
    curveLength flatMetric (linePath f) (globalPiecewise _ (linePath_smooth f hf) hab) =
      ∫ t in a..b, |d t| := by
  rw [global_length_integral flatMetric (linePath f) (linePath_smooth f hf) hab]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab.le]
  intro t ht
  exact line_speed f hf (globalArc_mem _ _ ht) (hd t ht)

def cubicParam (s : ℝ) : ℝ := s^3

def returningParam (s : ℝ) : ℝ := 4*s*(1-s)

theorem cubic_smooth : ContDiff ℝ ∞ cubicParam := contDiff_id.pow 3

theorem returning_smooth : ContDiff ℝ ∞ returningParam :=
  (contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)

/-- Math Workspace anchor: h-64c336008a808013 -/
theorem cubic_derivative (s : ℝ) : HasDerivAt cubicParam (3*s^2) s := by
  simpa [cubicParam] using (hasDerivAt_id s).pow 3

/-- Math Workspace anchor: h-64c336008a808013 -/
theorem returning_derivative (s : ℝ) : HasDerivAt returningParam (4-8*s) s := by
  have H := ((hasDerivAt_id s).const_mul (4:ℝ)).mul
    ((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s))
  convert H using 1
  simp
  ring

/-- Math Workspace anchor: h-64c336008a808013 -/
theorem cubic_strict : StrictMonoOn cubicParam (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cubic_smooth.continuous.continuousOn
  intro t ht
  rw [interior_Icc] at ht
  rw [(cubic_derivative t).deriv]
  exact mul_pos (by norm_num) (sq_pos_of_pos ht.1)

/-- Math Workspace anchor: h-64c336008a808013 -/
theorem cubic_image : cubicParam '' Icc 0 1 = Icc 0 1 := by
  rw [cubic_smooth.continuous.continuousOn.image_Icc_of_monotoneOn (by norm_num)
    cubic_strict.monotoneOn]
  norm_num [cubicParam]

/-- Math Workspace anchor: h-64c336008a808013 -/
theorem cubic_zero_endpoint_derivative : deriv cubicParam 0 = 0 := by
  rw [(cubic_derivative 0).deriv]
  norm_num

/-- Math Workspace anchor: h-64c336008a808013
The concrete original parameter φ meets the actual piecewise smooth, strictly
monotone and onto assumptions of 7.7, despite φ′(0)=0. -/
theorem cubic_reparam_condition :
    Nonempty (ScalarPieces cubicParam 0 1) ∧ StrictMonoOn cubicParam (Icc 0 1) ∧
    MapsTo cubicParam (Icc 0 1) (Icc 0 1) ∧ SurjOn cubicParam (Icc 0 1) (Icc 0 1) := by
  have H : ScalarPiece cubicParam 0 1 :=
    { positive := by norm_num
      localExtension := fun t ht =>
        { left := -1
          right := 2
          toFun := cubicParam
          mem := ⟨by linarith [ht.1],by linarith [ht.2]⟩
          smooth := cubic_smooth.contDiffOn
          agrees := fun _ _ => rfl } }
  exact ⟨⟨.cons H (.singleton _)⟩,cubic_strict,
    fun t ht => cubic_image ▸ mem_image_of_mem _ ht,fun t ht => cubic_image.symm ▸ ht⟩

/-- Math Workspace anchor: h-64c336008a808013 -/
theorem returning_first_half : StrictMonoOn returningParam (Icc 0 (1/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) returning_smooth.continuous.continuousOn
  intro t ht
  rw [interior_Icc] at ht
  rw [(returning_derivative t).deriv]
  linarith [ht.2]

/-- Math Workspace anchor: h-64c336008a808013 -/
theorem returning_second_half : StrictAntiOn returningParam (Icc (1/2) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) returning_smooth.continuous.continuousOn
  intro t ht
  rw [interior_Icc] at ht
  rw [(returning_derivative t).deriv]
  linarith [ht.1]

/-- Math Workspace anchor: h-64c336008a808013 -/
theorem returning_half_images :
    returningParam '' Icc 0 (1/2) = Icc 0 1 ∧
      returningParam '' Icc (1/2) 1 = Icc 0 1 := by
  constructor
  · rw [returning_smooth.continuous.continuousOn.image_Icc_of_monotoneOn (by norm_num)
      returning_first_half.monotoneOn]
    norm_num [returningParam]
  · rw [returning_smooth.continuous.continuousOn.image_Icc_of_antitoneOn (by norm_num)
      returning_second_half.antitoneOn]
    norm_num [returningParam]

/-- Math Workspace anchor: h-64c336008a808013 -/
theorem returning_image : returningParam '' Icc 0 1 = Icc 0 1 := by
  calc
    _ = returningParam '' (Icc 0 (1/2) ∪ Icc (1/2) 1) := by
      rw [Icc_union_Icc_eq_Icc (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) ≤ 1 by norm_num)]
    _ = _ := by rw [image_union,returning_half_images.1,returning_half_images.2,union_self]

/-- Math Workspace anchor: h-64c336008a808013
Exact nonmonotonicity, even though both endpoints and the midpoint are legal. -/
theorem returning_not_strict :
    ¬ StrictMonoOn returningParam (Icc 0 1) ∧ ¬ StrictAntiOn returningParam (Icc 0 1) := by
  constructor <;> intro H
  · have H' := H (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,by norm_num⟩)
      (show (1:ℝ) ∈ Icc 0 1 from ⟨by norm_num,le_rfl⟩) (by norm_num)
    norm_num [returningParam] at H'
  · have H' := H (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,by norm_num⟩)
      (show (1:ℝ) ∈ Icc 0 1 from ⟨by norm_num,le_rfl⟩) (by norm_num)
    norm_num [returningParam] at H'

/-- Math Workspace anchor: h-64c336008a808013
The second parameter is genuinely smooth and onto, but fails both monotonicity alternatives. -/
theorem returning_reparam_failure :
    ContDiff ℝ ∞ returningParam ∧ MapsTo returningParam (Icc 0 1) (Icc 0 1) ∧
      SurjOn returningParam (Icc 0 1) (Icc 0 1) ∧
      ¬ (StrictMonoOn returningParam (Icc 0 1) ∨ StrictAntiOn returningParam (Icc 0 1)) :=
  ⟨returning_smooth,fun _t ht => returning_image ▸ mem_image_of_mem _ ht,
    fun _t ht => returning_image.symm ▸ ht,
    fun h => h.elim returning_not_strict.1 returning_not_strict.2⟩

private theorem cubic_integral : (∫ t in (0:ℝ)..1, 3*t^2) = 1 := by
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun t _ => cubic_derivative t)
    ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1)
  simpa [cubicParam] using H

/-- Math Workspace anchor: h-64c336008a808013 -/
theorem cubic_length :
    curveLength flatMetric (linePath cubicParam)
      (globalPiecewise _ (linePath_smooth _ cubic_smooth) (show (0:ℝ)<1 by norm_num)) = 1 := by
  rw [line_length_integral cubicParam cubic_smooth (show (0:ℝ)<1 by norm_num)
    (fun t => 3*t^2) (fun t _ => cubic_derivative t)]
  have H : ∫ t in (0:ℝ)..1, |3*t^2| = ∫ t in (0:ℝ)..1, 3*t^2 := by
    apply intervalIntegral.integral_congr
    intro t _
    exact abs_of_nonneg (show 0 ≤ 3*t^2 by positivity)
  rw [H,cubic_integral]

/-- Math Workspace anchor: h-64c336008a808013
Length integral on the actual first and second halves, preserving both traversals. -/
theorem returning_integrals :
    (∫ t in (0:ℝ)..(1/2), |4-8*t|) = 1 ∧
      (∫ t in (1/2:ℝ)..1, |4-8*t|) = 1 := by
  constructor
  · have H : ∫ t in (0:ℝ)..(1/2), |4-8*t| = ∫ t in (0:ℝ)..(1/2), (4-8*t) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by norm_num)]
      intro t ht
      exact abs_of_nonneg (show 0 ≤ 4-8*t by linarith [ht.2])
    rw [H]
    have HD := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0:ℝ)) (b := 1/2) (fun t _ => returning_derivative t)
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 (1/2))
    rw [HD]
    norm_num [returningParam]
  · have H : ∫ t in (1/2:ℝ)..1, |4-8*t| = ∫ t in (1/2:ℝ)..1, -(4-8*t) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by norm_num)]
      intro t ht
      exact abs_of_nonpos (show 4-8*t ≤ 0 by linarith [ht.1])
    rw [H,intervalIntegral.integral_neg]
    have HD := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (1/2:ℝ)) (b := 1) (fun t _ => returning_derivative t)
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable (1/2) 1)
    rw [HD]
    norm_num [returningParam]

/-- Math Workspace anchor: h-64c336008a808013
The genuine length of the returning path is two, not the length of its set image. -/
theorem returning_length :
    curveLength flatMetric (linePath returningParam)
      (globalPiecewise _ (linePath_smooth _ returning_smooth) (show (0:ℝ)<1 by norm_num)) = 2 := by
  rw [line_length_integral returningParam returning_smooth (show (0:ℝ)<1 by norm_num)
    (fun t => 4-8*t) (fun t _ => returning_derivative t)]
  have HI (a b : ℝ) : IntervalIntegrable (fun t : ℝ => |4-8*t|) volume a b :=
    (continuous_const.sub (continuous_const.mul continuous_id)).abs.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (HI 0 (1/2)) (HI (1/2) 1),
      returning_integrals.1,returning_integrals.2]
  norm_num

/-- Math Workspace anchor: h-64c336008a808013
These are exactly the two stated compositions of the original real line path
γ(t)=t, not different independently defined curves. -/
theorem line_compositions :
    linePath id ∘ cubicParam = linePath cubicParam ∧
      linePath id ∘ returningParam = linePath returningParam := ⟨rfl,rfl⟩

end MathLibrary.DifferentialGeometry.CoordinateLengths
