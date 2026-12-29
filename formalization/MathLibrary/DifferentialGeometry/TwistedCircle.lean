import MathLibrary.DifferentialGeometry.HeisSubmersion
import MathLibrary.DifferentialGeometry.TorusContact

namespace MathLibrary.DifferentialGeometry.TwistedCircle
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module Matrix
open scoped Topology ContDiff BigOperators Matrix InnerProductSpace Real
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
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.VariationCurvature (targetCoordinate targetCoordinate_partial Gamma targetDelta curvatureMatrix curvatureAt_coordinate_read)
open MathLibrary.DifferentialGeometry.FlatJacobi
open MathLibrary.DifferentialGeometry.CurvatureExamples (vec3 vec3_0 vec3_1 vec3_2)
open MathLibrary.DifferentialGeometry.CircleMetrics
open MathLibrary.DifferentialGeometry.FlatCylinderCut (circleParam_local_coordinate)
open MathLibrary.DifferentialGeometry.TorusContact (circle_surj)
open MathLibrary.DifferentialGeometry.RiemannianDistance (nativeTangentEquiv)
open MathLibrary.DifferentialGeometry.ExteriorDerivative (modelCoord)
open MathLibrary.DifferentialGeometry.AlternatingForms (wedgeTwo wedgeTwo_apply Alt)

noncomputable section
local notation "Three" => Euclidean 3
local notation "Plane" => Euclidean 2
local notation "U" => flatDomain 3
local notation "P" => ↥U
local notation "T" p => (Tangent Three p)
local notation "S" => Scalar U
local notation "F" => CoordinateConnection.Field U

def C (r : ℝ) : S := ContMDiffMap.const r
@[simp] theorem C_read (r : ℝ) (p : P) : C r p=r := rfl
@[simp] theorem C_zero : C 0=0 := rfl

def xc : S := targetCoordinate 0
def a (k : ℝ) : S := C k*xc

def eta (k : ℝ) (p : P) : (T p) →ₗ[ℝ] ℝ :=
  flatDx 2 p+a k p • flatDx 1 p

theorem eta_read (k : ℝ) (p : P) (v : T p) :
    eta k p v=flatDx 2 p v+k*xc p*flatDx 1 p v := by
  simp [eta,a,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

def tensor (k ε : ℝ) (p : P) : TangentBilin (ι:=Fin 3) p :=
  (flatDx 0 p).smulRight (flatDx 0 p)+(flatDx 1 p).smulRight (flatDx 1 p)+
    ε^2 • (eta k p).smulRight (eta k p)

theorem tensor_read (k ε : ℝ) (p : P) (u v : T p) :
    tensor k ε p u v=flatDx 0 p u*flatDx 0 p v+flatDx 1 p u*flatDx 1 p v+
      ε^2*eta k p u*eta k p v := by
  simp [tensor,LinearMap.smulRight_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem tensor_positive (k ε : ℝ) (he : 0<ε) (p : P) (v : T p) (hv : v≠0) :
    0<tensor k ε p v v := by
  rw [tensor_read]
  have Hη : 0≤ε^2*eta k p v*eta k p v := by rw [mul_assoc,←sq]; positivity
  by_contra! H
  have h0 : flatDx 0 p v=0 := by nlinarith [sq_nonneg (flatDx 1 p v)]
  have h1 : flatDx 1 p v=0 := by nlinarith [sq_nonneg (flatDx 0 p v)]
  have hz : ε^2*eta k p v*eta k p v=0 := by nlinarith
  have hη : eta k p v=0 := by
    rw [mul_assoc,←sq,mul_eq_zero] at hz
    exact sq_eq_zero_iff.mp (hz.resolve_left (pow_ne_zero _ he.ne'))
  have h2 : flatDx 2 p v=0 := by rwa [eta_read,h1,mul_zero,add_zero] at hη
  apply hv
  apply (tangentBasis p).repr.injective
  ext i
  simp only [map_zero,Finsupp.zero_apply]
  fin_cases i
  · simpa only [flatDx_reading] using h0
  · simpa only [flatDx_reading] using h1
  · simpa only [flatDx_reading] using h2

theorem tensor_smooth (k ε : ℝ) : SmoothBilinField (tensor k ε) := by
  rw [smooth_field_iff]
  intro e he i j
  have hx : ContDiffOn ℝ ∞ (xc ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp (xc.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  have h0i := dFunction_smooth (@targetCoordinate 3 U 0).contMDiff e he i
  have h0j := dFunction_smooth (@targetCoordinate 3 U 0).contMDiff e he j
  have h1i := dFunction_smooth (@targetCoordinate 3 U 1).contMDiff e he i
  have h1j := dFunction_smooth (@targetCoordinate 3 U 1).contMDiff e he j
  have h2i := dFunction_smooth (@targetCoordinate 3 U 2).contMDiff e he i
  have h2j := dFunction_smooth (@targetCoordinate 3 U 2).contMDiff e he j
  have hxk : ContDiffOn ℝ ∞ (fun x => k*xc (e.symm x)) e.target := contDiffOn_const.mul hx
  have hε : ContDiffOn ℝ ∞ (fun _ : Three => ε^2) e.target := contDiffOn_const
  apply (((h0i.mul h0j).add (h1i.mul h1j)).add
    ((hε.mul (h2i.add (hxk.mul h1i))).mul (h2j.add (hxk.mul h1j)))).congr
  intro x hx'
  rw [chartCoeff,dif_pos hx',matrix_apply,tensor_read,eta_read,eta_read]
  simp only [flatDx,coordinateCoeff,dif_pos hx']

def metric (k ε : ℝ) (he : 0<ε) : Metric U where
  bilinear := tensor k ε
  positive := tensor_positive k ε he
  symmetric p u v := by simp only [tensor_read]; ring
  smooth := tensor_smooth k ε

theorem metric_matrix (k ε : ℝ) (he : 0<ε) :
    metricMatrix (metric k ε he)=!![1,0,0;0,1+C (ε^2)*a k*a k,C (ε^2)*a k;0,C (ε^2)*a k,C (ε^2)] := by
  ext i j p
  change tensor k ε p (tangentBasis p i) (tangentBasis p j)=_
  simp only [tensor_read,eta_read,flatDx_reading,Basis.repr_self,Finsupp.single_apply]
  fin_cases i <;> fin_cases j <;> simp [a,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,ContMDiffMap.coe_mul,ContMDiffMap.coe_add]

theorem inverse_matrix (k ε : ℝ) (he : 0<ε) :
    inverseMetric (metric k ε he)=!![1,0,0;0,1,-a k;0,-a k,C ((ε^2)⁻¹)+a k*a k] := by
  apply Matrix.left_inv_eq_left_inv (inverseMetric_mul (metric k ε he))
  rw [metric_matrix]
  ext i j p
  fin_cases i <;> fin_cases j <;> simp [a,Matrix.mul_apply,Fin.sum_univ_three]
  all_goals field_simp [he.ne']; ring

@[simp] theorem partial_C (i : Fin 3) (r : ℝ) : partialD i (C r)=0 := by
  have H : C r=r • (1:S) := by
    ext p
    rw [C_read]
    simp [ContMDiffMap.coe_smul]
  rw [H,partial_smul,partial_one,smul_zero]
theorem partial_a (k : ℝ) (i : Fin 3) : partialD i (a k)=if i=0 then C k else 0 := by
  simp only [a,partial_mul,partial_C,zero_mul,zero_add,xc,targetCoordinate_partial]
  split <;> simp
theorem partial_neg_local (i : Fin 3) (f : S) : partialD i (-f)= -partialD i f :=
  map_neg (partialLinear i) f

def gamma (k ε : ℝ) (l i j : Fin 3) : S :=
  if l=0 ∧ i=1 ∧ j=1 then -C (ε^2*k)*a k
  else if l=0 ∧ ((i=1∧j=2)∨(i=2∧j=1)) then C (-ε^2*k/2)
  else if l=1 ∧ ((i=0∧j=1)∨(i=1∧j=0)) then C (ε^2*k/2)*a k
  else if l=2 ∧ ((i=0∧j=1)∨(i=1∧j=0)) then C (k/2)-C (ε^2*k/2)*a k*a k
  else if l=1 ∧ ((i=0∧j=2)∨(i=2∧j=0)) then C (ε^2*k/2)
  else if l=2 ∧ ((i=0∧j=2)∨(i=2∧j=0)) then -C (ε^2*k/2)*a k
  else 0

theorem actual_christoffel (k ε : ℝ) (he : 0<ε) (l i j : Fin 3) :
    christoffel (metric k ε he) l i j=gamma k ε l i j := by
  rw [christoffel_formula,inverse_matrix,metric_matrix]
  apply ContMDiffMap.ext
  intro p
  fin_cases l <;> fin_cases i <;> fin_cases j <;>
    simp [gamma,Fin.sum_univ_three,partial_add,partial_mul,a,xc,targetCoordinate_partial,MathLibrary.DifferentialGeometry.HeisSubmersion.half_read]
  all_goals field_simp [he.ne'] <;> ring

def LC (k ε : ℝ) (he : 0<ε) : Connection U := leviCivita (metric k ε he)
theorem LC_actual (k ε : ℝ) (he : 0<ε) (A B : F) :
    (LC k ε he).nabla A B=connectionFormula (gamma k ε) A B := by
  change (ofCoefficients (christoffel (metric k ε he))).nabla A B=_
  rw [ofCoefficients_formula,show christoffel (metric k ε he)=gamma k ε from
    funext fun l=>funext fun i=>funext fun j=>actual_christoffel k ε he l i j]

def X : F := unit 0
def Y (k : ℝ) : F := unit 1-scale (a k) (unit 2)
def V : F := unit 2

theorem Y_read (k : ℝ) (i : Fin 3) : Y k i=if i=1 then 1 else if i=2 then -a k else 0 := by
  fin_cases i <;> simp [Y]

theorem read_field (A : F) (p : P) (i : Fin 3) : flatDx i p (realize A p)=A i p :=
  MathLibrary.DifferentialGeometry.HeisSubmersion.flat_read_realization A p i

theorem X_eta (k : ℝ) (p : P) : eta k p (realize X p)=0 := by simp [eta_read,read_field,X]
theorem Y_eta (k : ℝ) (p : P) : eta k p (realize (Y k) p)=0 := by simp [eta_read,read_field,Y_read,a]
theorem V_eta (k : ℝ) (p : P) : eta k p (realize V p)=1 := by simp [eta_read,read_field,V]

theorem frame_pairings (k ε : ℝ) (p : P) :
    tensor k ε p (realize X p) (realize X p)=1 ∧
    tensor k ε p (realize (Y k) p) (realize (Y k) p)=1 ∧
    tensor k ε p (realize V p) (realize V p)=ε^2 ∧
    tensor k ε p (realize X p) (realize (Y k) p)=0 ∧
    tensor k ε p (realize X p) (realize V p)=0 ∧
    tensor k ε p (realize (Y k) p) (realize V p)=0 := by
  simp only [tensor_read,X_eta,Y_eta,V_eta,read_field]
  simp [X,Y_read,V]

theorem horizontal_span (k : ℝ) (p : P) (u : T p) :
    eta k p u=0 ↔ ∃ b c : ℝ,u=b • realize X p+c • realize (Y k) p := by
  constructor
  · intro h
    refine ⟨flatDx 0 p u,flatDx 1 p u,?_⟩
    apply (tangentBasis p).repr.injective
    ext i
    have h2 : flatDx 2 p u= -(k*xc p)*flatDx 1 p u := by
      rw [eta_read] at h
      linarith
    fin_cases i <;> simp [X,Y_read,a,flatDx_reading] at h2 ⊢
    all_goals rw [h2]; ring
  · rintro ⟨b,c,rfl⟩
    simp [map_smul,X_eta,Y_eta]

theorem bracket_XY (k : ℝ) : bracket X (Y k)= -k • V := by
  funext i
  apply ContMDiffMap.ext
  intro p
  fin_cases i <;> simp [bracket,direction,X,Y_read,V,partial_a,partial_neg_local]

theorem bracket_XV : bracket X V=0 := by simp [X,V]
theorem bracket_YV (k : ℝ) : bracket (Y k) V=0 := by
  funext i
  fin_cases i <;> simp [bracket,direction,Y_read,V,partial_a,partial_neg_local]

theorem nabla_XX (k ε : ℝ) (he : 0<ε) : (LC k ε he).nabla X X=0 := by
  rw [LC_actual]; funext i; apply ContMDiffMap.ext; intro p
  fin_cases i <;> simp [connectionFormula,direction,X,gamma,Fin.sum_univ_three]
theorem nabla_YY (k ε : ℝ) (he : 0<ε) : (LC k ε he).nabla (Y k) (Y k)=0 := by
  rw [LC_actual]; funext i; apply ContMDiffMap.ext; intro p
  fin_cases i <;> simp [connectionFormula,direction,Y_read,gamma,partial_neg_local,Fin.sum_univ_three,partial_mul,partial_C,a,xc,targetCoordinate_partial]; ring
theorem nabla_VV (k ε : ℝ) (he : 0<ε) : (LC k ε he).nabla V V=0 := by
  rw [LC_actual]; funext i; apply ContMDiffMap.ext; intro p
  fin_cases i <;> simp [connectionFormula,direction,V,gamma,Fin.sum_univ_three]
theorem nabla_XY (k ε : ℝ) (he : 0<ε) : (LC k ε he).nabla X (Y k)=(-k/2) • V := by
  rw [LC_actual]; funext i; apply ContMDiffMap.ext; intro p
  fin_cases i <;> simp [connectionFormula,direction,X,Y_read,V,gamma,partial_neg_local,Fin.sum_univ_three,partial_mul,partial_C,a,xc,targetCoordinate_partial] <;> ring
theorem nabla_YX (k ε : ℝ) (he : 0<ε) : (LC k ε he).nabla (Y k) X=(k/2) • V := by
  rw [LC_actual]; funext i; apply ContMDiffMap.ext; intro p
  fin_cases i <;> simp [connectionFormula,direction,X,Y_read,V,gamma,Fin.sum_univ_three,a] <;> ring
theorem nabla_XV (k ε : ℝ) (he : 0<ε) : (LC k ε he).nabla X V=(ε^2*k/2) • Y k := by
  rw [LC_actual]; funext i; apply ContMDiffMap.ext; intro p
  fin_cases i <;> simp [connectionFormula,direction,X,Y_read,V,gamma,Fin.sum_univ_three,a]
theorem nabla_VX (k ε : ℝ) (he : 0<ε) : (LC k ε he).nabla V X=(ε^2*k/2) • Y k := by
  rw [LC_actual]; funext i; apply ContMDiffMap.ext; intro p
  fin_cases i <;> simp [connectionFormula,direction,X,Y_read,V,gamma,Fin.sum_univ_three,a]
theorem nabla_YV (k ε : ℝ) (he : 0<ε) : (LC k ε he).nabla (Y k) V=(-ε^2*k/2) • X := by
  rw [LC_actual]; funext i; apply ContMDiffMap.ext; intro p
  fin_cases i <;> simp [connectionFormula,direction,X,Y_read,V,gamma,Fin.sum_univ_three,a]
theorem nabla_VY (k ε : ℝ) (he : 0<ε) : (LC k ε he).nabla V (Y k)=(-ε^2*k/2) • X := by
  rw [LC_actual]; funext i; apply ContMDiffMap.ext; intro p
  fin_cases i <;> simp [connectionFormula,direction,X,Y_read,V,gamma,partial_neg_local,Fin.sum_univ_three,partial_mul,partial_C,a,xc,targetCoordinate_partial]

theorem R_XYY (k ε : ℝ) (he : 0<ε) :
    curvature (LC k ε he) X (Y k) (Y k)=(-3*ε^2*k^2/4) • X := by
  rw [curvature,nabla_YY,nabla_XY,bracket_XY,map_zero,map_smul,nabla_YV,map_smul,LinearMap.smul_apply,nabla_VY]
  funext i; apply ContMDiffMap.ext; intro p; simp [smul_eq_mul]; ring
theorem R_XVV (k ε : ℝ) (he : 0<ε) :
    curvature (LC k ε he) X V V=(ε^4*k^2/4) • X := by
  rw [curvature,nabla_VV,nabla_XV,bracket_XV,map_zero,map_zero,map_smul,nabla_VY]
  funext i; apply ContMDiffMap.ext; intro p; simp [smul_eq_mul]; ring
theorem R_YVV (k ε : ℝ) (he : 0<ε) :
    curvature (LC k ε he) (Y k) V V=(ε^4*k^2/4) • Y k := by
  rw [curvature,nabla_VV,nabla_YV,bracket_YV,map_zero,map_zero,map_smul,nabla_VX]
  funext i; apply ContMDiffMap.ext; intro p; simp [smul_eq_mul]; ring

/-- A nonzero mutually orthogonal pair really spans a two-dimensional
tangent subspace in the source's original sectional-curvature definition. -/
theorem orthogonal_pair_independent (k ε : ℝ) (he : 0<ε) (p : P) (u v : T p)
    (hu : tensor k ε p u u≠0) (hv : tensor k ε p v v≠0)
    (huv : tensor k ε p u v=0) : LinearIndependent ℝ (![u,v]:Fin 2→T p) := by
  have hvu : tensor k ε p v u=0 := by
    rw [show tensor k ε p v u=tensor k ε p u v from (metric k ε he).symmetric p v u,huv]
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have H₀ := congrArg (fun w => tensor k ε p u w) hc
  have H₁ := congrArg (fun w => tensor k ε p v w) hc
  simp [Fin.sum_univ_two,map_add,map_smul,smul_eq_mul,huv,hvu] at H₀ H₁
  fin_cases i
  · exact H₀.resolve_right hu
  · exact H₁.resolve_right hv

def planeFrom (p : P) (u v : T p) (h : LinearIndependent ℝ (![u,v]:Fin 2→T p)) :
    SectionPlane p where
  carrier := Submodule.span ℝ (Set.range (![u,v]:Fin 2→T p))
  dim_two := by simpa using Module.finrank_eq_card_basis (Basis.span h)

theorem planeFrom_section (k ε : ℝ) (he : 0<ε) (p : P) (u v : T p)
    (h : LinearIndependent ℝ (![u,v]:Fin 2→T p)) :
    sectionalCurvature (metric k ε he) p (planeFrom p u v h)=
      sectionalRatio (metric k ε he) p u v := by
  let b : Basis (Fin 2) ℝ (planeFrom p u v h).carrier := Basis.span h
  have h0 : (b 0 : T p)=u := by
    change (Basis.span h 0 : T p)=u
    rw [Basis.coe_span_apply]
    rfl
  have h1 : (b 1 : T p)=v := by
    change (Basis.span h 1 : T p)=v
    rw [Basis.coe_span_apply]
    rfl
  rw [sectionalCurvature_eq _ _ _ b,h0,h1]

theorem mixed_curvature_vector (k ε : ℝ) (he : 0<ε) (p : P) (u : T p)
    (hu : eta k p u=0) :
    curvatureAt (LC k ε he) p u (realize V p) (realize V p)=(ε^4*k^2/4) • u := by
  obtain ⟨b,c,rfl⟩ := (horizontal_span k p u).mp hu
  rw [curvatureAt_add_first,curvatureAt_smul_first,curvatureAt_smul_first,
    curvatureAt_fields,curvatureAt_fields,R_XVV,R_YVV,realize_smul,realize_smul,smul_add]
  module

theorem horizontal_section (k ε : ℝ) (he : 0<ε) (p : P) :
    sectionalRatio (metric k ε he) p (realize X p) (realize (Y k) p)= -3*ε^2*k^2/4 := by
  obtain ⟨hXX,hYY,_,hXY,_,_⟩ := frame_pairings k ε p
  unfold sectionalRatio gramDet curvature4
  change tensor k ε p (curvatureAt (LC k ε he) p (realize X p) (realize (Y k) p) (realize (Y k) p)) (realize X p)/
    (tensor k ε p (realize X p) (realize X p)*tensor k ε p (realize (Y k) p) (realize (Y k) p)-
      (tensor k ε p (realize X p) (realize (Y k) p))^2)=_
  rw [curvatureAt_fields,R_XYY,realize_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,hXX,hYY,hXY]
  ring

theorem mixed_section (k ε : ℝ) (he : 0<ε) (p : P) (u : T p)
    (hu : eta k p u=0) (hun : tensor k ε p u u=1) :
    sectionalRatio (metric k ε he) p u (realize V p)=ε^2*k^2/4 := by
  obtain ⟨_,_,hVV,_,_,_⟩ := frame_pairings k ε p
  have hUV : tensor k ε p u (realize V p)=0 := by simp [tensor_read,hu,read_field,V]
  unfold sectionalRatio gramDet curvature4
  change tensor k ε p (curvatureAt (LC k ε he) p u (realize V p) (realize V p)) u/
    (tensor k ε p u u*tensor k ε p (realize V p) (realize V p)-(tensor k ε p u (realize V p))^2)=_
  rw [mixed_curvature_vector k ε he p u hu,map_smul,LinearMap.smul_apply,smul_eq_mul,hun,hVV,hUV]
  field_simp [he.ne']; ring

theorem zero_gamma (ε : ℝ) (l i j : Fin 3) : gamma 0 ε l i j=0 := by
  simp [gamma,a]

theorem untwisted_flat (ε : ℝ) (he : 0<ε) (p : P) (u v w : T p) :
    curvatureAt (LC 0 ε he) p u v w=0 := by
  have H (i : Fin 3) : Gamma (LC 0 ε he) i=0 := by
    ext l j
    rw [Gamma,LC,leviCivita_coefficients,actual_christoffel,zero_gamma,Matrix.zero_apply]
  have HD (i : Fin 3) : targetDelta i (0 : Matrix (Fin 3) (Fin 3) S)=0 := by
    ext l j; simp [targetDelta]
  apply (tangentBasis p).repr.injective
  ext l
  rw [curvatureAt_coordinate_read]
  simp [curvatureMatrix,H,HD]

/-- The actual exterior derivative of the smooth pulled-back circle one-form. -/
def ambientCovector (k : ℝ) (q : Three) : Three→L[ℝ]ℝ :=
  modelCoord 2+(k*q 0) • modelCoord 1

def ambientForm (k : ℝ) (q : Three) : Three [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0:Fin 1) (ambientCovector k q)

theorem ambient_form_apply (k : ℝ) (q : Three) (v : Fin 1→Three) :
    ambientForm k q v=v 0 2+k*q 0*v 0 1 := rfl

theorem ambient_form_smooth (k : ℝ) : ContDiff ℝ ∞ (ambientForm k) := by
  have H : ContDiff ℝ ∞ (fun q : Three=>k*q 0) := contDiff_const.mul (modelCoord (n:=3) 0).contDiff
  let L : (Three→L[ℝ]ℝ) ≃ₗᵢ[ℝ] (Three [⋀^Fin 1]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.ofSubsingletonLIE (0:Fin 1)
  exact L.contDiff.comp (contDiff_const.add (H.smul contDiff_const))

theorem form_coeff_derivative (k : ℝ) (q w v : Three) :
    fderiv ℝ (fun r : Three=>w 2+k*r 0*w 1) q v=k*v 0*w 1 := by
  have H := (((modelCoord (n:=3) 0).hasFDerivAt (x:=q)).const_mul k).mul_const (w 1)
  have H := H.const_add (w 2)
  change HasFDerivAt (fun r : Three=>w 2+k*r 0*w 1) _ q at H
  rw [H.fderiv]
  simp [ContinuousLinearMap.smul_apply,smul_eq_mul,modelCoord]
  ring

theorem ambient_exterior (k : ℝ) (q : Three) (v : Fin 2→Three) :
    extDeriv (ambientForm k) q v=k*(v 0 0*v 1 1-v 1 0*v 0 1) := by
  rw [extDeriv_apply ((ambient_form_smooth k).contDiffAt.differentiableAt (by simp)),Fin.sum_univ_two]
  have H₀ : Fin.removeNth (0:Fin 2) v=(fun _ : Fin 1=>v 1) := by funext j; fin_cases j; rfl
  have H₁ : Fin.removeNth (1:Fin 2) v=(fun _ : Fin 1=>v 0) := by funext j; fin_cases j; rfl
  rw [H₀,H₁]
  simp only [ambient_form_apply,Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul]
  rw [form_coeff_derivative,form_coeff_derivative]
  ring

/-- Actual trivial circle bundle, with the genuine radius-one circle
and centered angular charts. The local angular coordinate is a
translation of the real covering parameter; no global angle is assumed. -/
abbrev Total := Plane × RadiusCircle 1
abbrev Model := Plane × Axis
local notation "I" => 𝓘(ℝ,Model)
instance totalCharted : ChartedSpace Model Total :=
  (inferInstance : ChartedSpace (ModelProd Plane Axis) Total)
instance totalManifold : IsManifold I ∞ Total := by
  rw [modelWithCornersSelf_prod]
  exact (inferInstance : IsManifold ((𝓘(ℝ,Plane)).prod (𝓘(ℝ,Axis))) ∞ Total)

def coverLinear : Three≃ₗ[ℝ]Model where
  toFun q := (planePoint (q 0) (q 1),axisPoint (q 2))
  invFun v := vec3 (v.1 0) (v.1 1) (v.2 0)
  left_inv q := by ext i; fin_cases i <;> simp [planePoint,planeSingle]
  right_inv v := by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [planePoint,planeSingle]
    · simp
  map_add' u v := by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [planePoint,planeSingle]
    · simp [axisPoint,add_smul]
  map_smul' r v := by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [planePoint,planeSingle]
    · simp [axisPoint,SemigroupAction.mul_smul]

def cover (q : Three) : Total := ( (coverLinear q).1,circleParam 1 (q 2))
def coverFlat (q : P) : Total := cover (q:Three)

def totalQuotient : Plane × AddCircle (2*Real.pi)≃ₜTotal :=
  (Homeomorph.refl Plane).prodCongr
    (AddCircle.homeomorphCircle'.trans MathLibrary.DifferentialGeometry.FlatCylinderCut.normalizedHomeo.symm)

theorem cover_actual_quotient (q : Three) :
    cover q=totalQuotient ((coverLinear q).1,((q 2):AddCircle (2*Real.pi))) := by
  apply Prod.ext
  · rfl
  · apply MathLibrary.DifferentialGeometry.FlatCylinderCut.normalizedHomeo.injective
    change normalized 1 (circleParam 1 (q 2))=
      MathLibrary.DifferentialGeometry.FlatCylinderCut.normalizedHomeo
        (MathLibrary.DifferentialGeometry.FlatCylinderCut.normalizedHomeo.symm
          (AddCircle.homeomorphCircle' (q 2)))
    rw [Homeomorph.apply_symm_apply,normalized_param,AddCircle.homeomorphCircle'_apply_mk]

theorem cover_smooth : ContMDiff (𝓘(ℝ,Three)) I ∞ cover := by
  have H₀ : ContMDiff (𝓘(ℝ,Three)) (𝓘(ℝ,Plane)) ∞ (fun q => (coverLinear q).1) :=
    ((ContinuousLinearMap.fst ℝ Plane Axis).comp coverLinear.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.contMDiff
  have H₁ : ContMDiff (𝓘(ℝ,Three)) (𝓘(ℝ,Axis)) ∞ (fun q : Three => circleParam 1 (q 2)) :=
    (circleParam_smooth 1).comp (modelCoord (n:=3) 2).contDiff.contMDiff
  rw [modelWithCornersSelf_prod]
  exact H₀.prodMk H₁

theorem coverFlat_smooth : ContMDiff (𝓘(ℝ,Three)) I ∞ coverFlat :=
  cover_smooth.comp contMDiff_subtype_val

theorem cover_surjective : Function.Surjective coverFlat := by
  rintro ⟨p,u⟩
  obtain ⟨θ,hθ⟩ := circle_surj u
  refine ⟨⟨vec3 (p 0) (p 1) θ,by simp [flatDomain]⟩,?_⟩
  apply Prod.ext
  · ext i; fin_cases i <;> simp [coverFlat,cover,coverLinear,planePoint,planeSingle]
  · simpa [coverFlat,cover] using hθ

def totalChart (p : Total) : OpenPartialHomeomorph Total Model :=
  (chartAt Plane p.1).prod (angleChart 1 p.2)

theorem total_chart_eq (p : Total) : totalChart p=chartAt Model p := rfl
theorem total_chart_source (p : Total) : p∈(totalChart p).source := mem_chart_source _ _
theorem total_chart_mem (p : Total) : totalChart p∈maximalAtlas I ∞ Total := chart_mem_maximalAtlas _

theorem cover_chart_formula (q r : Three) (h : |r 2-q 2|<Real.pi/2) :
    totalChart (cover q) (cover r)=coverLinear r-(0,axisPoint (q 2)) := by
  apply Prod.ext
  · change (coverLinear r).1=(coverLinear r).1-0
    rw [sub_zero]
  · change angleForward 1 (circleParam 1 (q 2)) (circleParam 1 (r 2))=axisPoint (r 2)-axisPoint (q 2)
    rw [circleParam_local_coordinate _ _ h]
    simp [axisPoint,sub_smul]

theorem cover_chart_eventual (q : Three) :
    totalChart (cover q) ∘ cover=ᶠ[𝓝 q] fun r => coverLinear r-(0,axisPoint (q 2)) := by
  have hc : ContinuousAt (fun r : Three => |r 2-q 2|) q := by fun_prop
  have H : ∀ᶠ r in 𝓝 q, |r 2-q 2|<Real.pi/2 := by
    change (fun r : Three=>|r 2-q 2|) ⁻¹' Iio (Real.pi/2)∈𝓝 q
    exact hc.preimage_mem_nhds (isOpen_Iio.mem_nhds (by simp [Real.pi_pos]))
  filter_upwards [H] with r hr
  exact cover_chart_formula q r hr

theorem cover_local_inverse (q : Three) (p : Total) (hp : p∈(totalChart (cover q)).source) :
    cover (coverLinear.symm (totalChart (cover q) p+(0,axisPoint (q 2))))=p := by
  have H : circleParam 1 (q 2+angleForward 1 (circleParam 1 (q 2)) p.2 0)=p.2 := by
    apply normalized_injective 1
    rw [normalized_param,Circle.exp_add,←normalized_param 1 (q 2),←normalized_rotate]
    rw [axisPoint_eta,angular_left_inv 1 (circleParam 1 (q 2)) hp.2]
  apply Prod.ext
  · change (coverLinear (coverLinear.symm _)).1=p.1
    rw [LinearEquiv.apply_symm_apply]
    change p.1+0=p.1
    rw [add_zero]
  · have hread (b : Model) : coverLinear.symm b 2=b.2 0 := by
      change vec3 (b.1 0) (b.1 1) (b.2 0) 2=b.2 0
      rw [vec3_2]
    change circleParam 1 (coverLinear.symm (totalChart (cover q) p+(0,axisPoint (q 2))) 2)=p.2
    rw [hread]
    change circleParam 1 ((angleForward 1 (circleParam 1 (q 2)) p.2+axisPoint (q 2)) 0)=p.2
    simp only [PiLp.add_apply,axisPoint_read]
    rw [add_comm]
    exact H

def totalRead (p : Total) : Tangent Model p ≃ₗ[ℝ] Three :=
  (nativeTangentEquiv p).trans coverLinear.symm

def sourceRead (p : P) : Tangent Three p ≃ₗ[ℝ] Three :=
  coordinateLinearEquiv coordinates_mem (coordinates_source p)

theorem source_read (p : P) (v : T p) (i : Fin 3) :
    sourceRead p v i=flatDx i p v := by
  rw [flatDx_reading]
  unfold sourceRead
  rw [← dx_component coordinates_mem (coordinates_source p) i v,dx,Basis.dualBasis_apply]
  rfl

theorem cover_flat_composition : coverFlat ∘ (coordinates U).symm=cover := by
  funext q
  have H : q∈(coordinates U).target := by rw [coordinates_target]; simp [flatDomain]
  change cover (((coordinates U).symm q:P):Three)=cover q
  congr 1
  exact (coordinates U).right_inv H

theorem cover_tangent (q : P) (v : T q) :
    totalRead (coverFlat q) (differential coverFlat coverFlat_smooth v)=sourceRead q v := by
  have H := differential_linear_coordinate_formula coverFlat_smooth coordinates_mem
    (coordinates_source q) (total_chart_mem (coverFlat q)) (total_chart_source (coverFlat q)) v
  change nativeTangentEquiv (coverFlat q) (differential coverFlat coverFlat_smooth v)=
    fderiv ℝ (totalChart (coverFlat q) ∘ coverFlat ∘ (coordinates U).symm) (q:Three) (sourceRead q v) at H
  rw [cover_flat_composition] at H
  change nativeTangentEquiv (coverFlat q) (differential coverFlat coverFlat_smooth v)=
    fderiv ℝ (totalChart (cover (q:Three)) ∘ cover) (q:Three) (sourceRead q v) at H
  rw [(cover_chart_eventual (q:Three)).fderiv_eq] at H
  have HD : HasFDerivAt (fun r : Three=>coverLinear r-(0,axisPoint ((q:Three) 2)))
      coverLinear.toContinuousLinearEquiv.toContinuousLinearMap (q:Three) :=
    coverLinear.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.sub_const _
  rw [HD.fderiv] at H
  change coverLinear.symm (nativeTangentEquiv _ (differential coverFlat coverFlat_smooth v))=_
  rw [H]
  exact coverLinear.symm_apply_apply _

/-- These are true inverse differentials of local covering charts. -/
def liftTangent (q : P) : Tangent Model (coverFlat q)≃ₗ[ℝ]T q :=
  (totalRead (coverFlat q)).trans (sourceRead q).symm

theorem lift_inverse (q : P) (v : T q) :
    liftTangent q (differential coverFlat coverFlat_smooth v)=v := by
  change (sourceRead q).symm (totalRead (coverFlat q) (differential coverFlat coverFlat_smooth v))=_
  rw [cover_tangent,LinearEquiv.symm_apply_apply]

theorem inverse_lift (q : P) (v : Tangent Model (coverFlat q)) :
    differential coverFlat coverFlat_smooth (liftTangent q v)=v := by
  apply (totalRead (coverFlat q)).injective
  rw [cover_tangent]
  exact (sourceRead q).apply_symm_apply _

def totalEta (k : ℝ) (p : Total) : Tangent Model p→ₗ[ℝ]ℝ :=
  (modelCoord 2).toLinearMap.comp (totalRead p).toLinearMap+
  (k*p.1 0) • (modelCoord 1).toLinearMap.comp (totalRead p).toLinearMap

theorem total_eta_read (k : ℝ) (p : Total) (v : Tangent Model p) :
    totalEta k p v=totalRead p v 2+k*p.1 0*totalRead p v 1 := rfl

def totalMetric (k ε : ℝ) (p : Total) (u v : Tangent Model p) : ℝ :=
  totalRead p u 0*totalRead p v 0+totalRead p u 1*totalRead p v 1+
    ε^2*totalEta k p u*totalEta k p v

theorem cover_base_read (q : P) (i : Fin 2) :
    (coverFlat q).1 i=(q:Three) (Fin.castSucc i) := by
  fin_cases i <;> simp [coverFlat,cover,coverLinear,planePoint,planeSingle]

theorem cover_eta_actual (k : ℝ) (q : P) (v : T q) :
    totalEta k (coverFlat q) (differential coverFlat coverFlat_smooth v)=eta k q v := by
  rw [total_eta_read,eta_read,cover_tangent,source_read,source_read,cover_base_read]
  rfl

theorem cover_metric_actual (k ε : ℝ) (q : P) (u v : T q) :
    totalMetric k ε (coverFlat q) (differential coverFlat coverFlat_smooth u)
      (differential coverFlat coverFlat_smooth v)=tensor k ε q u v := by
  rw [totalMetric,tensor_read,cover_eta_actual,cover_eta_actual,cover_tangent,cover_tangent]
  simp only [source_read]

theorem total_positive (k ε : ℝ) (he : 0<ε) (p : Total) (v : Tangent Model p) (hv : v≠0) :
    0<totalMetric k ε p v v := by
  obtain ⟨q,rfl⟩ := cover_surjective p
  have hn : liftTangent q v≠0 := fun h=>hv ((liftTangent q).injective (by rw [h,map_zero]))
  have H := tensor_positive k ε he q (liftTangent q v) hn
  rwa [←cover_metric_actual,inverse_lift] at H

/-- The exterior derivative on the actual total space, using local
lifts of its actual global one-form in the genuine covering charts. -/
def totalDx (p : Total) (i : Fin 3) : Tangent Model p→ₗ[ℝ]ℝ :=
  (modelCoord i).toLinearMap.comp (totalRead p).toLinearMap

def totalDEta (k : ℝ) (p : Total) : Alt (Tangent Model p) 2 :=
  k • wedgeTwo (totalDx p 0) (totalDx p 1)

theorem ambient_eta_actual (k : ℝ) (q : P) (v : T q) :
    ambientForm k (q:Three) (fun _=>sourceRead q v)=eta k q v := by
  rw [ambient_form_apply,source_read,source_read,eta_read]
  rfl

theorem total_deta_actual (k : ℝ) (q : P) (v : Fin 2→T q) :
    totalDEta k (coverFlat q) (fun i=>differential coverFlat coverFlat_smooth (v i))=
      extDeriv (ambientForm k) (q:Three) (fun i=>sourceRead q (v i)) := by
  rw [ambient_exterior,totalDEta,AlternatingMap.smul_apply,wedgeTwo_apply]
  simp only [totalDx,LinearMap.comp_apply,LinearEquiv.coe_coe,cover_tangent,smul_eq_mul]
  rfl

/-- The actual base curvature form and its skew endomorphism, on the
Euclidean base plane, as in the paired solution. -/
def baseJ (k : ℝ) (u : Plane) : Plane := planePoint (-k*u 1) (k*u 0)

def omega (k : ℝ) (u v : Plane) : ℝ := k*(u 0*v 1-u 1*v 0)

theorem baseJ_read (k : ℝ) (u : Plane) :
    baseJ k u 0= -k*u 1 ∧ baseJ k u 1=k*u 0 := by
  simp [baseJ,planePoint,planeSingle]

theorem baseJ_pairing (k : ℝ) (u v : Plane) : inner ℝ (baseJ k u) v=omega k u v := by
  rw [PiLp.inner_apply,Fin.sum_univ_two,(baseJ_read k u).1,(baseJ_read k u).2]
  change v 0*(-k*u 1)+v 1*(k*u 0)=_
  unfold omega
  ring

theorem baseJ_norm (k : ℝ) (u : Plane) (hu : ‖u‖=1) : ‖baseJ k u‖=|k| := by
  have H : ‖baseJ k u‖^2=k^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,(baseJ_read k u).1,(baseJ_read k u).2]
    have h : u 0^2+u 1^2=1 := by
      have hh : ‖u‖^2=1 := by rw [hu,one_pow]
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two] at hh
      simpa [Real.norm_eq_abs,sq_abs] using hh
    simp only [Real.norm_eq_abs,sq_abs]
    linear_combination k^2*h
  nlinarith [norm_nonneg (baseJ k u),abs_nonneg k,sq_abs k]

theorem omega_unit_pair (k : ℝ) (u v : Plane) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (horth : inner ℝ u v=0) : |omega k u v|=|k| := by
  have h1 : u 0^2+u 1^2=1 := by
    have hh : ‖u‖^2=1 := by rw [hu,one_pow]
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two] at hh
    simpa [Real.norm_eq_abs,sq_abs] using hh
  have h2 : v 0^2+v 1^2=1 := by
    have hh : ‖v‖^2=1 := by rw [hv,one_pow]
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two] at hh
    simpa [Real.norm_eq_abs,sq_abs] using hh
  have h3 : u 0*v 0+u 1*v 1=0 := by
    rw [PiLp.inner_apply,Fin.sum_univ_two] at horth
    change v 0*u 0+v 1*u 1=0 at horth
    linarith
  have hdet : (u 0*v 1-u 1*v 0)^2=1 := by
    calc
      _=(u 0^2+u 1^2)*(v 0^2+v 1^2)-(u 0*v 0+u 1*v 1)^2 := by ring
      _=1 := by rw [h1,h2,h3]; norm_num
  have hsq : |omega k u v|^2=|k|^2 := by
    rw [sq_abs,sq_abs,omega,mul_pow,hdet,mul_one]
  nlinarith [abs_nonneg (omega k u v),abs_nonneg k]

theorem total_untwisted_product (ε : ℝ) (p : Total) (u v : Tangent Model p) :
    totalMetric 0 ε p u v=totalRead p u 0*totalRead p v 0+
      totalRead p u 1*totalRead p v 1+ε^2*totalRead p u 2*totalRead p v 2 := by
  simp [totalMetric,total_eta_read]

/-- Actual coordinate sectional curvature of the metric pulled back
along a locally invertible lift. The metric equality above establishes
this as its genuine local Riemannian sectional read on the quotient. -/
def localSection (k ε : ℝ) (he : 0<ε) (q : P)
    (u v : Tangent Model (coverFlat q)) : ℝ :=
  sectionalRatio (metric k ε he) q (liftTangent q u) (liftTangent q v)

def liftX (q : P) := differential coverFlat coverFlat_smooth (realize X q)
def liftY (k : ℝ) (q : P) := differential coverFlat coverFlat_smooth (realize (Y k) q)
def liftV (q : P) := differential coverFlat coverFlat_smooth (realize V q)

theorem lift_horizontal_plane (k : ℝ) (q : P) (u : Tangent Model (coverFlat q)) :
    totalEta k (coverFlat q) u=0 ↔ ∃ b c : ℝ,u=b • liftX q+c • liftY k q := by
  constructor
  · intro hu
    have H : eta k q (liftTangent q u)=0 := by rwa [←cover_eta_actual,inverse_lift]
    obtain ⟨b,c,h⟩ := (horizontal_span k q _).mp H
    exact ⟨b,c,by rw [←inverse_lift q u,h,map_add,map_smul,map_smul]; rfl⟩
  · rintro ⟨b,c,rfl⟩
    simp only [map_add,map_smul,liftX,liftY,cover_eta_actual,X_eta,Y_eta,smul_zero,add_zero]

theorem quotient_horizontal_curvature (k ε : ℝ) (he : 0<ε) (q : P) :
    localSection k ε he q (liftX q) (liftY k q)= -3*ε^2*k^2/4 := by
  rw [localSection,liftX,liftY,lift_inverse,lift_inverse,horizontal_section]

theorem quotient_mixed_curvature (k ε : ℝ) (he : 0<ε) (q : P)
    (u : Tangent Model (coverFlat q)) (hu : totalEta k (coverFlat q) u=0)
    (hun : totalMetric k ε (coverFlat q) u u=1) :
    localSection k ε he q u (liftV q)=ε^2*k^2/4 := by
  have Hη : eta k q (liftTangent q u)=0 := by rwa [←cover_eta_actual,inverse_lift]
  have Hn : tensor k ε q (liftTangent q u) (liftTangent q u)=1 := by
    rwa [←cover_metric_actual,inverse_lift]
  rw [localSection,liftV,lift_inverse,mixed_section k ε he q _ Hη Hn]

theorem horizontal_read_true_plane (k ε : ℝ) (he : 0<ε) (q : P) :
    ∃ h : LinearIndependent ℝ (![realize X q,realize (Y k) q]:Fin 2→T q),
      sectionalCurvature (metric k ε he) q (planeFrom q _ _ h)=
        localSection k ε he q (liftX q) (liftY k q) := by
  obtain ⟨hX,hY,_,hXY,_,_⟩ := frame_pairings k ε q
  have h := orthogonal_pair_independent k ε he q _ _ (by rw [hX]; norm_num)
    (by rw [hY]; norm_num) hXY
  refine ⟨h,?_⟩
  rw [planeFrom_section,localSection,liftX,liftY,lift_inverse,lift_inverse]

theorem mixed_read_true_plane (k ε : ℝ) (he : 0<ε) (q : P)
    (u : Tangent Model (coverFlat q)) (hu : totalEta k (coverFlat q) u=0)
    (hun : totalMetric k ε (coverFlat q) u u=1) :
    ∃ h : LinearIndependent ℝ (![liftTangent q u,realize V q]:Fin 2→T q),
      sectionalCurvature (metric k ε he) q (planeFrom q _ _ h)=
        localSection k ε he q u (liftV q) := by
  have Hη : eta k q (liftTangent q u)=0 := by rwa [←cover_eta_actual,inverse_lift]
  have Hn : tensor k ε q (liftTangent q u) (liftTangent q u)=1 := by
    rwa [←cover_metric_actual,inverse_lift]
  have hUV : tensor k ε q (liftTangent q u) (realize V q)=0 := by
    simp [tensor_read,Hη,read_field,V]
  have hVV := (frame_pairings k ε q).2.2.1
  have h := orthogonal_pair_independent k ε he q _ _ (by rw [Hn]; norm_num)
    (by rw [hVV]; positivity) hUV
  refine ⟨h,?_⟩
  rw [planeFrom_section,localSection,liftV,lift_inverse]

theorem quotient_untwisted_flat (ε : ℝ) (he : 0<ε) (q : P)
    (u v w : Tangent Model (coverFlat q)) :
    differential coverFlat coverFlat_smooth
      (curvatureAt (LC 0 ε he) q (liftTangent q u) (liftTangent q v) (liftTangent q w))=0 := by
  rw [untwisted_flat,map_zero]

theorem mixed_unit_exists (k ε : ℝ) (q : P) :
    totalEta k (coverFlat q) (liftX q)=0 ∧
    totalMetric k ε (coverFlat q) (liftX q) (liftX q)=1 := by
  rw [liftX,cover_eta_actual,X_eta,cover_metric_actual,(frame_pairings k ε q).1]
  exact ⟨rfl,rfl⟩

/-- Math Workspace anchor: h-130907af587b356e
Exercise 23.3. The flat-base genuine circle-bundle metric, its local
coordinate Levi-Civita calculation, its horizontal and all mixed
curvatures, and the untwisted actual zero curvature. -/
theorem exercise_23_3 (k ε : ℝ) (he : 0<ε) (q : P) :
    localSection k ε he q (liftX q) (liftY k q)= -3*ε^2*k^2/4 ∧
    (∀ u : Tangent Model (coverFlat q),totalEta k (coverFlat q) u=0→
      totalMetric k ε (coverFlat q) u u=1→localSection k ε he q u (liftV q)=ε^2*k^2/4) ∧
    (k≠0→localSection k ε he q (liftX q) (liftY k q)<0 ∧
      0<localSection k ε he q (liftX q) (liftV q)) ∧
    (k=0→∀ u v w : Tangent Model (coverFlat q),
      differential coverFlat coverFlat_smooth
        (curvatureAt (LC k ε he) q (liftTangent q u) (liftTangent q v) (liftTangent q w))=0) := by
  refine ⟨quotient_horizontal_curvature k ε he q,quotient_mixed_curvature k ε he q,?_,?_⟩
  · intro hk
    rw [quotient_horizontal_curvature,quotient_mixed_curvature k ε he q _ (mixed_unit_exists k ε q).1 (mixed_unit_exists k ε q).2]
    constructor <;> nlinarith [sq_pos_of_pos he,sq_pos_of_ne_zero hk,mul_pos (sq_pos_of_pos he) (sq_pos_of_ne_zero hk)]
  · intro h u v w
    subst k
    exact quotient_untwisted_flat ε he q u v w

end
end MathLibrary.DifferentialGeometry.TwistedCircle
