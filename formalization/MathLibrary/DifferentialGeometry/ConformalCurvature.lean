import MathLibrary.DifferentialGeometry.CurvatureExamples
import MathLibrary.DifferentialGeometry.GeodesicConformalCircle
import MathLibrary.DifferentialGeometry.ExteriorDerivative
import MathLibrary.DifferentialGeometry.FlatJacobi

namespace MathLibrary.DifferentialGeometry.ConformalCurvature
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators Matrix Real
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.ConnectionCurvature
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
open MathLibrary.DifferentialGeometry.SectionalCurvature
open MathLibrary.DifferentialGeometry.VariationCurvature
open MathLibrary.DifferentialGeometry.FlatJacobi
open MathLibrary.DifferentialGeometry.CurvatureExamples (K_coordinate)
open MathLibrary.DifferentialGeometry.GeodesicConformalCircle (scaleMetric scale_matrix diagonal_inverse_eval christoffel_eval)
open MathLibrary.DifferentialGeometry.AlternatingForms

noncomputable section
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
section General
variable {U : Opens Plane} [Nonempty ↥U]

/-- Actual exponentiation of a genuinely smooth scalar. -/
def expScalar (f : Scalar U) : Scalar U :=
  ⟨fun p => Real.exp (f p),Real.contDiff_exp.contMDiff.comp f.contMDiff⟩

omit [Nonempty ↥U] in
@[simp] theorem expScalar_apply (f : Scalar U) (p : U) : expScalar f p=Real.exp (f p) := rfl

theorem expScalar_partial (f : Scalar U) (i : Fin 2) :
    partialD i (expScalar f)=expScalar f*partialD i f := by
  apply ContMDiffMap.ext
  intro p
  change fderiv ℝ (fun x => Real.exp (chartFunction f x)) (p:Plane)
    (EuclideanSpace.basisFun (Fin 2) ℝ i)=Real.exp (f p)*partialD i f p
  rw [fderiv_exp (chartFunction_diff f p),ContinuousLinearMap.smul_apply,smul_eq_mul]
  have H : chartFunction f (p:Plane)=f p := by
    unfold chartFunction
    change f ((coordinates U).symm (coordinates U p))=f p
    rw [(coordinates U).left_inv (coordinates_source p)]
  rw [H]
  rfl

theorem partialD_neg (i : Fin 2) (f : Scalar U) : partialD i (-f)=-partialD i f :=
  map_neg (partialLinear i) f

def conformalWeight (u : Scalar U) : Scalar U := expScalar ((2:ℝ) • u)

def frameWeight (u : Scalar U) : Scalar U := expScalar (-u)

omit [Nonempty ↥U] in
theorem conformalWeight_pos (u : Scalar U) (p : U) : 0<conformalWeight u p :=
  Real.exp_pos _

omit [Nonempty ↥U] in
theorem frameWeight_pos (u : Scalar U) (p : U) : 0<frameWeight u p :=
  Real.exp_pos _

theorem conformalWeight_partial (u : Scalar U) (i : Fin 2) :
    partialD i (conformalWeight u)=conformalWeight u*((2:ℝ) • partialD i u) := by
  rw [conformalWeight,expScalar_partial,partial_smul]

theorem frameWeight_partial (u : Scalar U) (i : Fin 2) :
    partialD i (frameWeight u)= -(frameWeight u*partialD i u) := by
  rw [frameWeight,expScalar_partial,partialD_neg,mul_neg]

omit [Nonempty ↥U] in
theorem frameWeight_norm (u : Scalar U) (p : U) :
    conformalWeight u p*(frameWeight u p)^2=1 := by
  simp only [conformalWeight,frameWeight,expScalar_apply,ContMDiffMap.coe_smul,Pi.smul_apply,smul_eq_mul,ContMDiffMap.coe_neg,Pi.neg_apply]
  rw [pow_two,← Real.exp_add,← Real.exp_add]
  rw [show 2*u p+(-u p+ -u p)=0 by ring,Real.exp_zero]

/-- In an arbitrary actual open conformal coordinate chart, the
matrix condition is precisely the given metric g=e^(2u)(dx²+dy²). -/
def IsConformal (g : Metric U) (u : Scalar U) : Prop :=
  ∀ i j : Fin 2, metricMatrix g i j=if i=j then conformalWeight u else 0

variable (g : Metric U) (u : Scalar U) (hg : IsConformal g u)

include hg in
theorem conformal_metric_read (p : U) (i j : Fin 2) :
    g.bilinear p (tangentBasis p i) (tangentBasis p j)=
      if i=j then conformalWeight u p else 0 := by
  change metricMatrix g i j p=_
  rw [hg i j]
  split_ifs <;> rfl

include hg in
theorem conformal_inverse (p : U) (i j : Fin 2) :
    inverseMetric g i j p = if i=j then (conformalWeight u p)⁻¹ else 0 := by
  have h : (metricMatrix g).map (ContMDiffMap.evalRingHom p)=
      !![conformalWeight u p,0;0,conformalWeight u p] := by
    ext i j
    rw [Matrix.map_apply]
    change metricMatrix g i j p=_
    rw [hg i j]
    fin_cases i <;> fin_cases j <;> rfl
  have H := diagonal_inverse_eval g p _ _ (conformalWeight_pos u p).ne' (conformalWeight_pos u p).ne' h
  have Hij := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m i j) H
  change inverseMetric g i j p=
    (!![(conformalWeight u p)⁻¹,0;0,(conformalWeight u p)⁻¹] : Matrix (Fin 2) (Fin 2) ℝ) i j at Hij
  rw [Hij]
  fin_cases i <;> fin_cases j <;> rfl

include hg in
theorem conformal_partial_matrix (p : U) (k i j : Fin 2) :
    partialD k (metricMatrix g i j) p =
      if i=j then conformalWeight u p*(2*partialD k u p) else 0 := by
  rw [hg i j]
  split_ifs
  · rw [conformalWeight_partial]
    simp [ContMDiffMap.coe_mul,ContMDiffMap.coe_smul,smul_eq_mul]
    ring
  · rw [partial_zero]
    rfl

include hg in
theorem conformal_christoffel (k i j : Fin 2) :
    christoffel g k i j=
      (if j=k then partialD i u else 0)+(if i=k then partialD j u else 0)-
      (if i=j then partialD k u else 0) := by
  apply ContMDiffMap.ext
  intro p
  rw [christoffel_eval]
  simp only [conformal_inverse g u hg,conformal_partial_matrix g u hg]
  have h := (conformalWeight_pos u p).ne'
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp <;> field_simp [h]

include hg in
theorem conformal_coeff (k i j : Fin 2) :
    coefficients (leviCivita g) k i j=
      (if j=k then partialD i u else 0)+(if i=k then partialD j u else 0)-
      (if i=j then partialD k u else 0) := by
  rw [leviCivita_coefficients,conformal_christoffel g u hg]

/-- Genuine normalized coordinate frame, realized as actual smooth
tangent sections and multiplied by the positive factor e^(-u). -/
def orthoFrame (u : Scalar U) (i : Fin 2) : CoordinateConnection.Field U := scale (frameWeight u) (unit i)

theorem orthoFrame_realization (u : Scalar U) (i : Fin 2) (p : U) :
    realize (orthoFrame u i) p=frameWeight u p • tangentBasis p i := by
  rw [orthoFrame,scale_realization,unit_realization]

include hg in
theorem orthoFrame_inner (p : U) (i j : Fin 2) :
    g.bilinear p (realize (orthoFrame u i) p) (realize (orthoFrame u j) p)=
      if i=j then 1 else 0 := by
  rw [orthoFrame_realization,orthoFrame_realization]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,conformal_metric_read g u hg]
  split_ifs
  · calc
      _ = conformalWeight u p*(frameWeight u p)^2 := by ring
      _ = _ := frameWeight_norm u p
  · ring

def omegaScalar (u : Scalar U) (X : CoordinateConnection.Field U) : Scalar U :=
  -(partialD 1 u)*X 0+partialD 0 u*X 1

include hg in
/-- The actual connection derivative, computed from the true connection
and smooth scaled tangent fields (not an independent rotation law). -/
theorem nabla_frame_one (X : CoordinateConnection.Field U) :
    (leviCivita g).nabla X (orthoFrame u 0)=scale (omegaScalar u X) (orthoFrame u 1) := by
  rw [nabla_formula]
  funext k
  fin_cases k <;>
    simp [connectionFormula,orthoFrame,scale,omegaScalar,unit,Fin.sum_univ_two,direction,
      conformal_coeff g u hg,frameWeight_partial] <;> ring

include hg in
theorem nabla_frame_two (X : CoordinateConnection.Field U) :
    (leviCivita g).nabla X (orthoFrame u 1)=scale (-omegaScalar u X) (orthoFrame u 0) := by
  rw [nabla_formula]
  funext k
  fin_cases k <;>
    simp [connectionFormula,orthoFrame,scale,omegaScalar,unit,Fin.sum_univ_two,direction,
      conformal_coeff g u hg,frameWeight_partial] <;> ring

/-- Actual linear covector with the original coefficients, on the
true quotient tangent fiber of this real coordinate domain. -/
def omega (u : Scalar U) (p : U) : Cotangent Plane p :=
  (-(partialD 1 u p)) • dx coordinates_mem (coordinates_source p) 0 +
    partialD 0 u p • dx coordinates_mem (coordinates_source p) 1

theorem omega_read (u : Scalar U) (p : U) (X : CoordinateConnection.Field U) :
    omega u p (realize X p)=omegaScalar u X p := by
  have H (i : Fin 2) : dx coordinates_mem (coordinates_source p) i (realize X p)=X i p := by
    change (tangentBasis p).dualBasis i (realize X p)=_
    rw [Basis.dualBasis_apply,realize_coordinate]
  simp [omega,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,H,omegaScalar]

include hg in
theorem omega_actual (p : U) (X : CoordinateConnection.Field U) :
    omega u p (realize X p)=g.bilinear p
      (realize ((leviCivita g).nabla X (orthoFrame u 0)) p) (realize (orthoFrame u 1) p) := by
  rw [omega_read,nabla_frame_one g u hg,scale_realization,map_smul,LinearMap.smul_apply,
    smul_eq_mul,orthoFrame_inner g u hg]
  simp

theorem omega_basis (u : Scalar U) (p : U) (i : Fin 2) :
    omega u p (tangentBasis p i)=if i=0 then -(partialD 1 u p) else partialD 0 u p := by
  fin_cases i <;>
    simp [omega,tangentBasis,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,dx_on_basis]

theorem omega_smooth (u : Scalar U) : SmoothOneForm (omega u) := by
  rw [smooth_iff_cover]
  intro p
  refine ⟨coordinates U,coordinates_mem,coordinates_source p,?_⟩
  intro i
  have H : ContDiffOn ℝ ∞ (chartFunction (if i=0 then -(partialD 1 u) else partialD 0 u)) (U:Set Plane) :=
    chartFunction_smooth _
  rw [← coordinates_target] at H
  apply H.congr
  intro x hx
  simp only [coordinateCoeff,dif_pos hx]
  change omega u ((coordinates U).symm x) (tangentBasis ((coordinates U).symm x) i)=_
  rw [omega_basis]
  split_ifs <;> rfl

def laplace (u : Scalar U) : Scalar U :=
  partialD 0 (partialD 0 u)+partialD 1 (partialD 1 u)

include hg in
theorem conformal_curvature_component (k : Fin 2) :
    curvature (leviCivita g) (unit 0) (unit 1) (unit 1) k =
      if k=0 then -(laplace u) else 0 := by
  rw [curvatureMatrix_read]
  fin_cases k <;>
    simp [curvatureMatrix,targetDelta,Gamma,Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply,
      conformal_coeff g u hg,Fin.sum_univ_two,partialD_neg,laplace] <;> ring
  rw [partial_comm 0 1 u,sub_self]

include hg in
theorem conformal_curvature_vector (p : U) :
    curvatureAt (leviCivita g) p (tangentBasis p 0) (tangentBasis p 1) (tangentBasis p 1)=
      (-(laplace u p)) • tangentBasis p 0 := by
  apply (tangentBasis p).repr.injective
  ext k
  rw [curvatureAt_coord,conformal_curvature_component g u hg]
  fin_cases k <;> simp [Basis.repr_self]

include hg in
theorem conformal_gauss_curvature (p : U) :
    sectionalCurvature g p (wholeSection p rfl)=-(laplace u p)/(conformalWeight u p) := by
  rw [K_coordinate,sectionalRatio,curvature4,conformal_curvature_vector g u hg,map_smul,
    LinearMap.smul_apply,smul_eq_mul,gramDet]
  simp [conformal_metric_read g u hg]
  field_simp [(conformalWeight_pos u p).ne']

omit [Nonempty ↥U] in
theorem negative_weight_reciprocal (u : Scalar U) (p : U) :
    (conformalWeight u p)⁻¹=Real.exp (-2*u p) := by
  simp only [conformalWeight,expScalar_apply,ContMDiffMap.coe_smul,Pi.smul_apply,smul_eq_mul]
  rw [← Real.exp_neg]
  congr 1
  ring

/-- The coordinate exterior derivative of the actual connection form:
its true coefficient functions are the above proved omega readings. -/
theorem omega_coordinate_exterior (u : Scalar U) (p : U) :
    ExteriorDerivative.exterior
      (ExteriorDerivative.planeForm (chartFunction (-(partialD 1 u))) (chartFunction (partialD 0 u))) (p:Plane)=
      laplace u p • wedgeTwo (dx0 (p:Plane)) (dy1 (p:Plane)) := by
  rw [ExteriorDerivative.plane_exterior_formula _ _ U.isOpen
    (chartFunction_smooth _) (chartFunction_smooth _) p.property]
  change (partialD 0 (partialD 0 u) p-partialD 1 (-(partialD 1 u)) p) • _=_
  rw [partialD_neg]
  change (_- -partialD 1 (partialD 1 u) p) • _=_
  rw [sub_neg_eq_add]
  rfl

include hg in
/-- Math Workspace anchor: h-bb23bc07bb394a7c
The original conformal curvature formula in an arbitrary actual
coordinate chart and the true normalized-frame connection one-form. -/
theorem conformal_connection_and_curvature (p : U) (X : CoordinateConnection.Field U) :
    omega u p (realize X p)=g.bilinear p
      (realize ((leviCivita g).nabla X (orthoFrame u 0)) p) (realize (orthoFrame u 1) p) ∧
    omega u p (realize X p)=omegaScalar u X p ∧
    sectionalCurvature g p (wholeSection p rfl)=
      -Real.exp (-2*u p)*laplace u p := by
  refine ⟨omega_actual g u hg p X,omega_read u p X,?_⟩
  rw [conformal_gauss_curvature g u hg,div_eq_mul_inv,negative_weight_reciprocal]
  ring

end General


/-- The actual exercise's functions on the full Cartesian plane. -/
def sphereDen (p : Plane) : ℝ := 1+p 0^2+p 1^2

theorem sphereDen_pos (p : Plane) : 0<sphereDen p := by unfold sphereDen; positivity

theorem sphereDen_smooth : ContDiff ℝ ∞ sphereDen := by unfold sphereDen; fun_prop

def sphereRaw (p : Plane) : ℝ := Real.log 2-Real.log (sphereDen p)

theorem sphereRaw_smooth : ContDiff ℝ ∞ sphereRaw :=
  contDiff_const.sub (sphereDen_smooth.log fun p => (sphereDen_pos p).ne')

def sphereU : Scalar (flatDomain 2) :=
  ⟨fun p => sphereRaw (p:Plane),sphereRaw_smooth.contMDiff.comp contMDiff_subtype_val⟩

theorem sphereDen_derivative (p w : Plane) :
    fderiv ℝ sphereDen p w=2*p 0*w 0+2*p 1*w 1 := by
  let pr0 : Plane→L[ℝ] ℝ := EuclideanSpace.proj 0
  let pr1 : Plane→L[ℝ] ℝ := EuclideanSpace.proj 1
  have H₀ := (pr0.hasFDerivAt (x:=p)).pow 2
  have H₁ := (pr1.hasFDerivAt (x:=p)).pow 2
  have H := ((hasFDerivAt_const (1:ℝ) p).add H₀).add H₁
  change HasFDerivAt sphereDen _ p at H
  rw [H.fderiv]
  simp [pr0,pr1,nsmul_eq_mul]

theorem sphereRaw_derivative (p w : Plane) :
    fderiv ℝ sphereRaw p w= -(2*p 0*w 0+2*p 1*w 1)/sphereDen p := by
  have Hd : DifferentiableAt ℝ sphereDen p := sphereDen_smooth.differentiable (by simp) p
  have H := ((hasFDerivAt_const (Real.log 2) p).sub
    (Hd.hasFDerivAt.log (sphereDen_pos p).ne'))
  change HasFDerivAt sphereRaw _ p at H
  rw [H.fderiv]
  simp [sphereDen_derivative,smul_eq_mul]
  ring

theorem sphereRaw_partial (p : Plane) (i : Fin 2) :
    fderiv ℝ sphereRaw p (EuclideanSpace.basisFun (Fin 2) ℝ i)= -2*p i/sphereDen p := by
  rw [sphereRaw_derivative]
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

theorem chartFunction_flat (f : Scalar (flatDomain 2)) (p : Plane) :
    chartFunction f p=f ⟨p,by simp [flatDomain]⟩ := by
  have h : p∈(coordinates (flatDomain 2)).target := by rw [coordinates_target]; simp [flatDomain]
  change f ((coordinates (flatDomain 2)).symm p)=_
  congr 1
  apply Subtype.ext
  exact (coordinates (flatDomain 2)).right_inv h

def sphereRawFirst (i : Fin 2) (p : Plane) : ℝ := -2*p i/sphereDen p

theorem sphereU_partial (p : ↥(flatDomain 2)) (i : Fin 2) :
    partialD i sphereU p=sphereRawFirst i (p:Plane) := by
  have H : chartFunction sphereU=sphereRaw := by
    funext p
    rw [chartFunction_flat]
    rfl
  change fderiv ℝ (chartFunction sphereU) (p:Plane) _=_
  rw [H,sphereRaw_partial]
  rfl

theorem sphereRaw_second (p : Plane) (i : Fin 2) :
    fderiv ℝ (sphereRawFirst i) p (EuclideanSpace.basisFun (Fin 2) ℝ i)=
      -2/sphereDen p+4*(p i)^2/(sphereDen p)^2 := by
  let pr : Plane→L[ℝ] ℝ := EuclideanSpace.proj i
  have H₀ := pr.hasFDerivAt (x:=p) |>.const_mul (-2:ℝ)
  have Hd : DifferentiableAt ℝ sphereDen p := sphereDen_smooth.differentiable (by simp) p
  have H₁ := (hasDerivAt_inv (sphereDen_pos p).ne').comp_hasFDerivAt p Hd.hasFDerivAt
  have H := H₀.mul H₁
  change HasFDerivAt (sphereRawFirst i) _ p at H
  rw [H.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    sphereDen_derivative]
  fin_cases i <;> simp [pr,EuclideanSpace.basisFun_apply] <;> ring

theorem sphereU_second (p : ↥(flatDomain 2)) (i : Fin 2) :
    partialD i (partialD i sphereU) p=
      -2/sphereDen (p:Plane)+4*((p:Plane) i)^2/(sphereDen (p:Plane))^2 := by
  have H : chartFunction (partialD i sphereU)=sphereRawFirst i := by
    funext q
    rw [chartFunction_flat,sphereU_partial]
  change fderiv ℝ (chartFunction (partialD i sphereU)) (p:Plane) _=_
  rw [H,sphereRaw_second]

theorem sphereU_laplace (p : ↥(flatDomain 2)) :
    laplace sphereU p= -4/(sphereDen (p:Plane))^2 := by
  change partialD 0 (partialD 0 sphereU) p+partialD 1 (partialD 1 sphereU) p=_
  rw [sphereU_second,sphereU_second]
  field_simp [(sphereDen_pos (p:Plane)).ne']
  unfold sphereDen
  ring

theorem sphereU_weight (p : ↥(flatDomain 2)) :
    conformalWeight sphereU p=4/(sphereDen (p:Plane))^2 := by
  simp only [conformalWeight,expScalar_apply,ContMDiffMap.coe_smul,Pi.smul_apply,smul_eq_mul]
  change Real.exp (2*(Real.log 2-Real.log (sphereDen (p:Plane))))=_
  rw [show (2*(Real.log 2-Real.log (sphereDen (p:Plane))))=
    (Real.log 2-Real.log (sphereDen (p:Plane)))+(Real.log 2-Real.log (sphereDen (p:Plane))) by ring,
    Real.exp_add,Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<2),Real.exp_log (sphereDen_pos _)]
  ring

/-- The exercise's actual smooth metric, obtained by scaling the
true Euclidean tangent pairing rather than assuming a sphere. -/
def sphereConformalMetric : Metric (flatDomain 2) :=
  scaleMetric (flatMetric 2) (conformalWeight sphereU) (conformalWeight_pos sphereU)

theorem sphereConformal_isConformal : IsConformal sphereConformalMetric sphereU := by
  intro i j
  rw [sphereConformalMetric,scale_matrix,metricMatrix_apply,flat_metric_coeff]
  split_ifs <;> simp

/-- Math Workspace anchor: h-10370547f07724d3
The original exercise: calculate the actual Gaussian curvature from
the given coordinate conformal metric, without identifying a sphere. -/
theorem sphere_conformal_curvature (p : ↥(flatDomain 2)) :
    sectionalCurvature sphereConformalMetric p (wholeSection p rfl)=1 := by
  rw [conformal_gauss_curvature sphereConformalMetric sphereU sphereConformal_isConformal,
    sphereU_laplace,sphereU_weight]
  field_simp [(sphereDen_pos (p:Plane)).ne']

end
end MathLibrary.DifferentialGeometry.ConformalCurvature
