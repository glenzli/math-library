import MathLibrary.DifferentialGeometry.RiemannianMetrics
import MathLibrary.DifferentialGeometry.OneFormPullback
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Real.StarOrdered

namespace MathLibrary.DifferentialGeometry.PolarMetrics
open Set Filter Manifold ChartedSpace IsManifold Matrix
open scoped Matrix ContDiff Topology Real
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics

private theorem point_x (x y : ℝ) : planePoint x y 0 = x := by simp [planePoint,planeSingle]
private theorem point_y (x y : ℝ) : planePoint x y 1 = y := by simp [planePoint,planeSingle]
private theorem point_eta (p : Plane) : planePoint (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> simp [point_x,point_y]

/-- Actual fields specified by Cartesian matrices of the genuine tangent spaces. -/
noncomputable def cartesianField (G : Plane → Matrix (Fin 2) (Fin 2) ℝ) :
    BilinField (ι := Fin 2) (M := Plane) :=
  fun p => Matrix.toBilin (coordBasis xy_mem (xy_source p)) (G p)

/-- Math Workspace anchor: h-142516c52c91015f -/
theorem cartesian_matrix (G : Plane → Matrix (Fin 2) (Fin 2) ℝ) (p : Plane) :
    matrixOf (cartesianField G p) xy_mem (xy_source p) = G p := by
  simp [matrixOf,cartesianField,LinearMap.BilinForm.toMatrix_toBilin]

/-- Math Workspace anchor: h-142516c52c91015f
Smooth on any actual chart, not merely the single Cartesian chart. -/
theorem cartesian_smooth (G : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (HG : ∀ i j, ContDiff ℝ ∞ (fun p => G p i j)) :
    SmoothBilinField (cartesianField G) := by
  intro e he
  apply (smooth_chart_iff _ he).mpr
  intro i j
  have HF : ContDiffOn ℝ ∞ e.symm e.target :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas he)
  have HD := HF.fderiv_of_isOpen e.open_target (m := ∞) (by simp)
  have HJ (a b : Fin 2) : ContDiffOn ℝ ∞
      (fun x => fderiv ℝ e.symm x (EuclideanSpace.basisFun (Fin 2) ℝ b) a) e.target := by
    let pr : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) a
    exact pr.contDiff.comp_contDiffOn (HD.clm_apply contDiffOn_const)
  let J : Plane → Matrix (Fin 2) (Fin 2) ℝ :=
    fun x => Matrix.of fun a b => fderiv ℝ e.symm x (EuclideanSpace.basisFun (Fin 2) ℝ b) a
  have HC (a b : Fin 2) : ContDiffOn ℝ ∞ (fun x => G (e.symm x) a b) e.target :=
    (HG a b).comp_contDiffOn HF
  have HS : ContDiffOn ℝ ∞
      (fun x => ((J x)ᵀ * G (e.symm x) * J x) i j) e.target := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,J,Matrix.of_apply]
    exact ContDiffOn.sum (fun b _ =>
      (ContDiffOn.sum (fun a _ => (HJ a i).mul (HC a b))).mul (HJ b j))
  apply HS.congr
  intro x hx
  let p := e.symm x
  have hp : p ∈ e.source := e.map_target hx
  have Hx : e p = x := e.right_inv hx
  have H := chartCoeff_at (cartesianField G) he hp i j
  rw [Hx,matrix_change _ xy_mem (xy_source p) he hp,cartesian_matrix] at H
  have HJ' : (Matrix.of (jacobian xyChart e p) : Matrix (Fin 2) (Fin 2) ℝ) = J x := by
    ext a b
    simp only [Matrix.of_apply,J,jacobian,Hx]
    rfl
  rw [HJ'] at H
  exact H

/-- The actual Euclidean metric, with ordinary dot products in Cartesian coordinates. -/
noncomputable def euclideanField : BilinField (ι := Fin 2) (M := Plane) :=
  cartesianField (fun _ => 1)

/-- Math Workspace anchor: h-142516c52c91015f -/
theorem euclidean_matrix (p : Plane) :
    matrixOf (euclideanField p) xy_mem (xy_source p) = 1 :=
  cartesian_matrix _ p

/-- Math Workspace anchor: h-142516c52c91015f -/
theorem euclidean_reading (p : Plane) (v w : Tangent Plane p) :
    euclideanField p v w = dx0 p v * dx0 p w + dy1 p v * dy1 p w := by
  rw [bilin_reading _ xy_mem (xy_source p),euclidean_matrix,Matrix.one_mulVec]
  simp [dotProduct,Fin.sum_univ_two,column,dx0,dy1,dx_component]

/-- Math Workspace anchor: h-142516c52c91015f -/
noncomputable def euclideanMetric : RiemannianMetric (ι := Fin 2) (M := Plane) where
  bilinear := euclideanField
  symmetric p := ((posDef_iff _ xy_mem (xy_source p)).mpr
    (by rw [euclidean_matrix]; exact Matrix.PosDef.one)).1
  positive p := ((posDef_iff _ xy_mem (xy_source p)).mpr
    (by rw [euclidean_matrix]; exact Matrix.PosDef.one)).2
  smooth := cartesian_smooth _ (fun _ _ => contDiff_const)

def polarSource : Set Plane := {p | 0 < p 0}
def polarTarget : Set Plane := {p | 0 < p 0 ∧ -(Real.pi/2) < p 1 ∧ p 1 < Real.pi/2}

noncomputable def polarForward (p : Plane) : Plane :=
  planePoint (Real.sqrt ((p 0)^2+(p 1)^2)) (Real.arctan (p 1/p 0))

noncomputable def polarInverse (q : Plane) : Plane :=
  planePoint (q 0 * Real.cos (q 1)) (q 0 * Real.sin (q 1))

/-- Math Workspace anchor: h-142516c52c91015f -/
theorem polar_maps_source : MapsTo polarForward polarSource polarTarget := by
  intro p hp
  change 0 < p 0 at hp
  simp only [polarTarget,mem_setOf_eq,polarForward,point_x,point_y]
  exact ⟨Real.sqrt_pos.2 (by nlinarith [sq_pos_of_pos hp,sq_nonneg (p 1)]),
    Real.neg_pi_div_two_lt_arctan _,Real.arctan_lt_pi_div_two _⟩

/-- Math Workspace anchor: h-142516c52c91015f -/
theorem polar_maps_target : MapsTo polarInverse polarTarget polarSource := by
  intro q hq
  change 0 < q 0 ∧ -(Real.pi/2) < q 1 ∧ q 1 < Real.pi/2 at hq
  simp only [polarSource,mem_setOf_eq,polarInverse,point_x]
  exact mul_pos hq.1 (Real.cos_pos_of_mem_Ioo ⟨hq.2.1,hq.2.2⟩)

/-- Math Workspace anchor: h-142516c52c91015f -/
theorem polar_left_inverse : LeftInvOn polarInverse polarForward polarSource := by
  intro p hp
  change 0 < p 0 at hp
  have hR : 0 < Real.sqrt ((p 0)^2+(p 1)^2) :=
    Real.sqrt_pos.2 (by nlinarith [sq_pos_of_pos hp,sq_nonneg (p 1)])
  have h1 : 1+(p 1/p 0)^2 = ((p 0)^2+(p 1)^2)/(p 0)^2 := by
    field_simp [hp.ne']
  have h2 : Real.sqrt (1+(p 1/p 0)^2) = Real.sqrt ((p 0)^2+(p 1)^2)/(p 0) := by
    rw [h1,Real.sqrt_div (by positivity),Real.sqrt_sq hp.le]
  simp only [polarInverse,polarForward,point_x,point_y,Real.cos_arctan,Real.sin_arctan,h2]
  have hx : Real.sqrt ((p 0)^2+(p 1)^2) * (1/(Real.sqrt ((p 0)^2+(p 1)^2)/p 0)) = p 0 := by
    field_simp [hp.ne',hR.ne']
  have hy : Real.sqrt ((p 0)^2+(p 1)^2) *
      (p 1/p 0/(Real.sqrt ((p 0)^2+(p 1)^2)/p 0)) = p 1 := by
    field_simp [hp.ne',hR.ne']
  rw [hx,hy,point_eta]

/-- Math Workspace anchor: h-142516c52c91015f -/
theorem polar_right_inverse : RightInvOn polarInverse polarForward polarTarget := by
  intro q hq
  change 0 < q 0 ∧ -(Real.pi/2) < q 1 ∧ q 1 < Real.pi/2 at hq
  have hc := Real.cos_pos_of_mem_Ioo (show q 1 ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from hq.2)
  have H : (q 0 * Real.cos (q 1))^2+(q 0 * Real.sin (q 1))^2 = (q 0)^2 := by
    calc
      _ = (q 0)^2*(Real.cos (q 1)^2+Real.sin (q 1)^2) := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq,mul_one]
  have Ht : q 0 * Real.sin (q 1) / (q 0 * Real.cos (q 1)) = Real.tan (q 1) := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hq.1.ne',hc.ne']
  simp only [polarForward,polarInverse,point_x,point_y,H,Real.sqrt_sq hq.1.le,Ht,
    Real.arctan_tan hq.2.1 hq.2.2,point_eta]

private noncomputable def pr0 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
private noncomputable def pr1 : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1

/-- Math Workspace anchor: h-142516c52c91015f -/
theorem polar_forward_smooth : ContDiffOn ℝ ∞ polarForward polarSource := by
  have HR : ContDiffOn ℝ ∞ (fun p : Plane => Real.sqrt ((p 0)^2+(p 1)^2)) polarSource :=
    ((pr0.contDiff.pow 2).add (pr1.contDiff.pow 2)).contDiffOn.sqrt (by
      intro p hp
      change 0 < p 0 at hp
      change (p 0)^2 + (p 1)^2 ≠ 0
      exact ne_of_gt (by nlinarith [sq_pos_of_pos hp,sq_nonneg (p 1)]))
  have Hθ : ContDiffOn ℝ ∞ (fun p : Plane => Real.arctan (p 1/p 0)) polarSource :=
    Real.contDiff_arctan.comp_contDiffOn
      (pr1.contDiff.contDiffOn.div pr0.contDiff.contDiffOn (fun _ hp => ne_of_gt hp))
  exact (HR.smul contDiffOn_const).add (Hθ.smul contDiffOn_const)

/-- Math Workspace anchor: h-142516c52c91015f -/
theorem polar_inverse_smooth : ContDiff ℝ ∞ polarInverse :=
  ((pr0.contDiff.mul (Real.contDiff_cos.comp pr1.contDiff)).smul contDiff_const).add
    ((pr0.contDiff.mul (Real.contDiff_sin.comp pr1.contDiff)).smul contDiff_const)

/-- Math Workspace anchor: h-142516c52c91015f -/
noncomputable def polarChart : OpenPartialHomeomorph Plane Plane where
  toFun := polarForward
  invFun := polarInverse
  source := polarSource
  target := polarTarget
  map_source' := polar_maps_source
  map_target' := polar_maps_target
  left_inv' := polar_left_inverse
  right_inv' := polar_right_inverse
  open_source := isOpen_lt continuous_const pr0.continuous
  open_target := (isOpen_lt continuous_const pr0.continuous).inter
    ((isOpen_lt continuous_const pr1.continuous).inter (isOpen_lt pr1.continuous continuous_const))
  continuousOn_toFun := polar_forward_smooth.continuousOn
  continuousOn_invFun := polar_inverse_smooth.continuous.continuousOn

/-- Math Workspace anchor: h-142516c52c91015f -/
theorem polar_mem : polarChart ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Plane := by
  apply StructureGroupoid.mem_maximalAtlas_of_mem_groupoid
  rw [contDiffGroupoid,mem_groupoid_of_pregroupoid]
  simp only [contDiffPregroupoid,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm]
  simpa [polarChart] using And.intro polar_forward_smooth polar_inverse_smooth.contDiffOn

private noncomputable def toPair : Plane →L[ℝ] ℝ × ℝ := pr0.prod pr1
private noncomputable def ofPair : (ℝ × ℝ) →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (planeSingle 0 1) +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (planeSingle 1 1)

/-- Math Workspace anchor: h-142516c52c91015f
Reuse the standard polar coordinate inverse derivative and transport it to the
actual EuclideanSpace model which supports our curve-quotient tangent spaces. -/
theorem polar_inverse_derivative (p w : Plane) :
    fderiv ℝ polarInverse p w =
      planePoint (Real.cos (p 1) * w 0 - p 0 * Real.sin (p 1) * w 1)
        (Real.sin (p 1) * w 0 + p 0 * Real.cos (p 1) * w 1) := by
  have H := ofPair.hasFDerivAt.comp p
    ((hasFDerivAt_polarCoord_symm (toPair p)).comp p toPair.hasFDerivAt)
  have He : polarInverse = ofPair ∘ polarCoord.symm ∘ toPair := rfl
  rw [He,H.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  change ofPair (fderivPolarCoordSymm (p 0,p 1) (w 0,w 1)) = _
  rw [fderivPolarCoordSymm,Matrix.toLin_finTwoProd_toContinuousLinearMap]
  ext i
  fin_cases i <;> simp [ofPair,planePoint,planeSingle,sub_eq_add_neg,mul_assoc]

/-- Math Workspace anchor: h-142516c52c91015f
The matrix of the genuine derivative of the inverse on the entire model,
including the non-chart extension r=0. -/
theorem inverse_derivative_matrix (q : Plane) :
    (Matrix.of (fun i j : Fin 2 =>
      fderiv ℝ polarInverse q (EuclideanSpace.basisFun (Fin 2) ℝ j) i)) =
      !![Real.cos (q 1),-q 0 * Real.sin (q 1);Real.sin (q 1),q 0*Real.cos (q 1)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [polar_inverse_derivative,EuclideanSpace.basisFun_apply,point_x,point_y,neg_mul]

/-- Math Workspace anchor: h-142516c52c91015f -/
theorem polar_det (q : Plane) :
    (Matrix.of (fun i j : Fin 2 =>
      fderiv ℝ polarInverse q (EuclideanSpace.basisFun (Fin 2) ℝ j) i)).det = q 0 := by
  rw [inverse_derivative_matrix,Matrix.det_fin_two_of]
  simp only [neg_mul,sub_neg_eq_add]
  calc
    _ = q 0 * (Real.cos (q 1)^2 + Real.sin (q 1)^2) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq,mul_one]

private theorem polar_gram (q : Plane) :
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos (q 1),-q 0 * Real.sin (q 1);
      Real.sin (q 1),q 0*Real.cos (q 1)]
    Jᵀ * J = Matrix.diagonal ![1,(q 0)^2] := by
  intro J
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J,Matrix.mul_apply,Fin.sum_univ_two] <;>
    nlinarith [Real.cos_sq_add_sin_sq (q 1)]

/-- Math Workspace anchor: h-142516c52c91015f
The actual inverse-coordinate Jacobian in any legitimate local branch. -/
theorem any_polar_jacobian {e : OpenPartialHomeomorph Plane Plane}
    (H : EqOn e.symm polarInverse e.target) {p : Plane} (hp : p ∈ e.source) :
    (Matrix.of (jacobian xyChart e p) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.cos (e p 1),-e p 0 * Real.sin (e p 1);Real.sin (e p 1),e p 0*Real.cos (e p 1)] := by
  have hq := e.map_source hp
  have He : (e.symm : Plane → Plane) =ᶠ[𝓝 (e p)] polarInverse :=
    by filter_upwards [e.open_target.mem_nhds hq] with x hx; exact H hx
  have HC : xyChart ∘ e.symm = (e.symm : Plane → Plane) := rfl
  change (Matrix.of (fun i j : Fin 2 =>
    fderiv ℝ (xyChart ∘ e.symm) (e p) (EuclideanSpace.basisFun (Fin 2) ℝ j) i)) = _
  rw [HC,He.fderiv_eq]
  exact inverse_derivative_matrix (e p)

/-- Math Workspace anchor: h-142516c52c91015f
The same expression holds in any actual local angular chart whose inverse is
the polar inverse, not just in the right-half-plane chart. -/
theorem any_polar_metric {e : OpenPartialHomeomorph Plane Plane}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Plane)
    (H : EqOn e.symm polarInverse e.target) {p : Plane} (hp : p ∈ e.source) :
    matrixOf (euclideanField p) he hp = Matrix.diagonal ![1,(e p 0)^2] := by
  rw [matrix_change _ xy_mem (xy_source p) he hp,euclidean_matrix,any_polar_jacobian H hp,Matrix.mul_one]
  exact polar_gram (e p)

/-- Math Workspace anchor: h-142516c52c91015f
At radius zero no restriction of the extended inverse can be a smooth
coordinate inverse, since its actual Jacobian has zero determinant. -/
theorem no_polar_chart_zero_radius {e : OpenPartialHomeomorph Plane Plane}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Plane)
    (H : EqOn e.symm polarInverse e.target) {p : Plane} (hp : p ∈ e.source) :
    e p 0 ≠ 0 := by
  have HJ := jacobian_det_ne_zero xy_mem (xy_source p) he hp
  rw [any_polar_jacobian H hp,← inverse_derivative_matrix (e p),polar_det] at HJ
  exact HJ

/-- Math Workspace anchor: h-142516c52c91015f -/
theorem polar_metric_matrix {p : Plane} (hp : p ∈ polarChart.source) :
    matrixOf (euclideanField p) polar_mem hp = Matrix.diagonal ![1,(polarChart p 0)^2] :=
  any_polar_metric polar_mem (fun _ _ => rfl) hp

/-- Math Workspace anchor: h-142516c52c91015f -/
theorem polar_basis_lengths {p : Plane} (hp : p ∈ polarChart.source) :
    Real.sqrt (euclideanField p (coordBasis polar_mem hp 0) (coordBasis polar_mem hp 0)) = 1 ∧
    Real.sqrt (euclideanField p (coordBasis polar_mem hp 1) (coordBasis polar_mem hp 1)) = polarChart p 0 := by
  have Hr : 0 < polarChart p 0 := (polarChart.map_source hp).1
  constructor
  · rw [← matrix_apply,polar_metric_matrix hp]
    simp
  · rw [← matrix_apply,polar_metric_matrix hp]
    simpa [Matrix.diagonal_apply] using Real.sqrt_sq Hr.le

/-- Math Workspace anchor: h-142516c52c91015f -/
theorem polar_tensor_reading {p : Plane} (hp : p ∈ polarChart.source) (v w : Tangent Plane p) :
    euclideanField p v w = dx polar_mem hp 0 v * dx polar_mem hp 0 w +
      (polarChart p 0)^2 * (dx polar_mem hp 1 v * dx polar_mem hp 1 w) := by
  rw [tensor_expansion _ polar_mem hp,polar_metric_matrix hp]
  simp [Fin.sum_univ_two,Matrix.diagonal_apply]

/-- Math Workspace anchor: h-142516c52c91015f -/
theorem polar_origin_collapses (θ : ℝ) :
    polarInverse (planePoint 0 θ) = 0 ∧
    fderiv ℝ polarInverse (planePoint 0 θ) (planeSingle 1 1) = 0 := by
  simp [polarInverse,polar_inverse_derivative,planePoint,planeSingle]

/-- Math Workspace anchor: h-142516c52c91015f -/
theorem polar_origin_not_chart :
    ¬ Function.Injective (fun θ : ℝ => polarInverse (planePoint 0 θ)) := by
  intro h
  have H : polarInverse (planePoint 0 0) = polarInverse (planePoint 0 1) := by
    rw [(polar_origin_collapses 0).1,(polar_origin_collapses 1).1]
  exact zero_ne_one (h H)

/-- Math Workspace anchor: h-142516c52c91015f
The real Cartesian metric is nondegenerate even at the origin. -/
theorem euclidean_origin_nondegenerate :
    matrixOf (euclideanField (0:Plane)) xy_mem (xy_source 0) = 1 ∧
      ¬ ∃ v, v ≠ 0 ∧ ∀ w, euclideanField (0:Plane) v w = 0 :=
  ⟨euclidean_matrix 0,metric_nondegenerate euclideanMetric 0⟩

/-- Actual globally defined diagonal degenerate field. -/
noncomputable def radiusField : BilinField (ι := Fin 2) (M := Plane) :=
  cartesianField (fun p => Matrix.diagonal ![1,(p 0)^2+(p 1)^2])

/-- Math Workspace anchor: h-214bbd78635e0d6e -/
theorem radius_matrix (p : Plane) :
    matrixOf (radiusField p) xy_mem (xy_source p) = Matrix.diagonal ![1,(p 0)^2+(p 1)^2] :=
  cartesian_matrix _ p

/-- Math Workspace anchor: h-214bbd78635e0d6e -/
theorem radius_reading (p : Plane) (v w : Tangent Plane p) :
    radiusField p v w = dx0 p v * dx0 p w +
      ((p 0)^2+(p 1)^2)*(dy1 p v * dy1 p w) := by
  rw [tensor_expansion _ xy_mem (xy_source p),radius_matrix]
  simp [Fin.sum_univ_two,Matrix.diagonal_apply,dx0,dy1]

/-- Math Workspace anchor: h-214bbd78635e0d6e -/
theorem radius_smooth : SmoothBilinField radiusField := by
  apply cartesian_smooth
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> try exact contDiff_const
  exact (pr0.contDiff.pow 2).add (pr1.contDiff.pow 2)

/-- Math Workspace anchor: h-214bbd78635e0d6e -/
theorem radius_symm (p : Plane) (v w : Tangent Plane p) :
    radiusField p v w = radiusField p w v := by
  rw [radius_reading,radius_reading]
  ring

/-- Math Workspace anchor: h-214bbd78635e0d6e -/
theorem radius_positive {p : Plane} (hp : p ≠ 0) (v : Tangent Plane p) (hv : v ≠ 0) :
    0 < radiusField p v v := by
  have HR : 0 < (p 0)^2+(p 1)^2 := by
    by_contra! h
    have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0),sq_nonneg (p 1)]
    have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0),sq_nonneg (p 1)]
    apply hp
    ext i
    fin_cases i <;> assumption
  have HM : (matrixOf (radiusField p) xy_mem (xy_source p)).PosDef := by
    rw [radius_matrix,Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> simp
    positivity
  exact ((posDef_iff _ xy_mem (xy_source p)).mpr HM).2 v hv

/-- Math Workspace anchor: h-214bbd78635e0d6e
The restriction to the genuine punctured open domain has all local metric
conditions on the ambient smooth tangent spaces. -/
theorem radius_metric_on_punctured :
    IsOpen ({0}ᶜ : Set Plane) ∧ SmoothBilinField radiusField ∧
    (∀ p ∈ ({0}ᶜ : Set Plane), ∀ v w, radiusField p v w = radiusField p w v) ∧
    (∀ p ∈ ({0}ᶜ : Set Plane), ∀ v, v ≠ 0 → 0 < radiusField p v v) :=
  ⟨isClosed_singleton.isOpen_compl,radius_smooth,fun p _ => radius_symm p,
    fun _ hp => radius_positive hp⟩

/-- Math Workspace anchor: h-214bbd78635e0d6e
The actual nonzero coordinate vector ∂y at the origin is in the full left radical. -/
theorem radius_origin_radical :
    coordBasis xy_mem (xy_source (0:Plane)) 1 ≠ 0 ∧
    ∀ w, radiusField (0:Plane) (coordBasis xy_mem (xy_source (0:Plane)) 1) w = 0 := by
  constructor
  · exact (coordBasis xy_mem (xy_source (0:Plane))).ne_zero 1
  · intro w
    rw [radius_reading]
    simp [dx0,dy1,dx_on_basis]

/-- Math Workspace anchor: h-214bbd78635e0d6e -/
theorem radius_origin_singular {e : OpenPartialHomeomorph Plane Plane}
    (he : e ∈ maximalAtlas (𝓘(ℝ,Plane)) ∞ Plane) (hp : (0:Plane) ∈ e.source) :
    (matrixOf (radiusField (0:Plane)) he hp).det = 0 := by
  apply (degeneracy_iff _ he hp).mp
  exact ⟨_,radius_origin_radical.1,radius_origin_radical.2⟩

/-- Math Workspace anchor: h-214bbd78635e0d6e -/
theorem radius_not_global_metric :
    ¬ ∃ g : RiemannianMetric (ι := Fin 2) (M := Plane), g.bilinear = radiusField := by
  rintro ⟨g,hg⟩
  have H := metric_nondegenerate g 0
  rw [hg] at H
  exact H ⟨_,radius_origin_radical.1,radius_origin_radical.2⟩

end MathLibrary.DifferentialGeometry.PolarMetrics
