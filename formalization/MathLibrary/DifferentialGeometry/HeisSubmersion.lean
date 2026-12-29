import MathLibrary.DifferentialGeometry.WarpedSectional
import MathLibrary.DifferentialGeometry.CurvatureExamples
import MathLibrary.DifferentialGeometry.FlatJacobi

namespace MathLibrary.DifferentialGeometry.HeisSubmersion
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module Matrix MeasureTheory
open scoped Topology ContDiff BigOperators Matrix InnerProductSpace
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
open MathLibrary.DifferentialGeometry.RicciCurvature
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.VariationCurvature (targetCoordinate targetCoordinate_partial)
open MathLibrary.DifferentialGeometry.FlatJacobi
open MathLibrary.DifferentialGeometry.CurvatureExamples (vec3 vec3_0 vec3_1 vec3_2)

noncomputable section
local notation "Space3" => Euclidean 3
local notation "Plane" => Euclidean 2
local notation "U" => flatDomain 3
local notation "P" => ↥U
local notation "T" p => (Tangent Space3 p)
local notation "S" => Scalar U
local notation "F" => CoordinateConnection.Field U

def xCoord : S := targetCoordinate 0

def eta (p : P) : (T p) →ₗ[ℝ] ℝ := flatDx 2 p-xCoord p • flatDx 1 p

/-- The true original metric dx²+dy²+(dz−xdy)², on the actual curve
quotient tangent spaces of the whole Euclidean three-dimensional domain. -/
def heisTensor (p : P) : TangentBilin (ι:=Fin 3) p :=
  (flatDx 0 p).smulRight (flatDx 0 p)+(flatDx 1 p).smulRight (flatDx 1 p)+(eta p).smulRight (eta p)

theorem eta_read (p : P) (v : T p) : eta p v=flatDx 2 p v-xCoord p*flatDx 1 p v := by
  simp [eta,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]

theorem heis_read (p : P) (u v : T p) :
    heisTensor p u v=flatDx 0 p u*flatDx 0 p v+flatDx 1 p u*flatDx 1 p v+eta p u*eta p v := by
  simp [heisTensor,LinearMap.smulRight_apply,smul_eq_mul]

theorem heis_positive (p : P) (v : T p) (hv : v≠0) : 0<heisTensor p v v := by
  rw [heis_read]
  by_contra! H
  have H0 : flatDx 0 p v=0 := by nlinarith [sq_nonneg (flatDx 1 p v),sq_nonneg (eta p v)]
  have H1 : flatDx 1 p v=0 := by nlinarith [sq_nonneg (flatDx 0 p v),sq_nonneg (eta p v)]
  have Hη : eta p v=0 := by nlinarith [sq_nonneg (flatDx 0 p v),sq_nonneg (flatDx 1 p v)]
  have H2 : flatDx 2 p v=0 := by rwa [eta_read,H1,mul_zero,sub_zero] at Hη
  apply hv
  apply (tangentBasis p).repr.injective
  ext i
  simp only [map_zero,Finsupp.zero_apply]
  fin_cases i
  · simpa only [flatDx_reading] using H0
  · simpa only [flatDx_reading] using H1
  · simpa only [flatDx_reading] using H2

theorem heis_smooth : SmoothBilinField heisTensor := by
  rw [smooth_field_iff]
  intro e he i j
  have hx : ContDiffOn ℝ ∞ (xCoord ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp (xCoord.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  have h0i := dFunction_smooth (@targetCoordinate 3 U 0).contMDiff e he i
  have h0j := dFunction_smooth (@targetCoordinate 3 U 0).contMDiff e he j
  have h1i := dFunction_smooth (@targetCoordinate 3 U 1).contMDiff e he i
  have h1j := dFunction_smooth (@targetCoordinate 3 U 1).contMDiff e he j
  have h2i := dFunction_smooth (@targetCoordinate 3 U 2).contMDiff e he i
  have h2j := dFunction_smooth (@targetCoordinate 3 U 2).contMDiff e he j
  apply (((h0i.mul h0j).add (h1i.mul h1j)).add ((h2i.sub (hx.mul h1i)).mul (h2j.sub (hx.mul h1j)))).congr
  intro x hx'
  rw [chartCoeff,dif_pos hx',matrix_apply,heis_read,eta_read,eta_read]
  simp only [flatDx,coordinateCoeff,dif_pos hx',Function.comp_apply]

def heisMetric : Metric U where
  bilinear := heisTensor
  positive := heis_positive
  symmetric p u v := by simp only [heis_read]; ring
  smooth := heis_smooth

theorem heis_matrix : metricMatrix heisMetric=!![1,0,0;0,1+xCoord*xCoord,-xCoord;0,-xCoord,1] := by
  ext i j p
  change heisTensor p (tangentBasis p i) (tangentBasis p j)=_
  simp only [heis_read,eta_read,flatDx_reading,Basis.repr_self,Finsupp.single_apply]
  fin_cases i <;> fin_cases j <;> simp [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,ContMDiffMap.coe_mul,ContMDiffMap.coe_add,ContMDiffMap.coe_neg]

theorem heis_inverse_matrix : inverseMetric heisMetric=!![1,0,0;0,1,xCoord;0,xCoord,1+xCoord*xCoord] := by
  apply Matrix.left_inv_eq_left_inv (inverseMetric_mul heisMetric)
  rw [heis_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three]
  all_goals ring

theorem x_partial (i : Fin 3) : partialD i xCoord=if i=0 then 1 else 0 := targetCoordinate_partial i 0

theorem partial_neg_local (i : Fin 3) (f : S) : partialD i (-f)= -partialD i f :=
  map_neg (partialLinear i) f

@[simp] theorem half_read (p : P) : halfScalar U p=(1/2:ℝ) := rfl

def gamma (k i j : Fin 3) : S :=
  if k=0 ∧ i=1 ∧ j=1 then -xCoord
  else if k=0 ∧ ((i=1∧j=2)∨(i=2∧j=1)) then halfScalar U
  else if k=1 ∧ ((i=0∧j=1)∨(i=1∧j=0)) then halfScalar U*xCoord
  else if k=2 ∧ ((i=0∧j=1)∨(i=1∧j=0)) then halfScalar U*(xCoord*xCoord-1)
  else if k=1 ∧ ((i=0∧j=2)∨(i=2∧j=0)) then -halfScalar U
  else if k=2 ∧ ((i=0∧j=2)∨(i=2∧j=0)) then -halfScalar U*xCoord
  else 0

theorem actual_christoffel (k i j : Fin 3) : christoffel heisMetric k i j=gamma k i j := by
  rw [christoffel_formula,heis_inverse_matrix,heis_matrix]
  apply ContMDiffMap.ext
  intro p
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [gamma,Fin.sum_univ_three,partial_add,partial_mul,partial_neg_local,x_partial] <;> ring

def heisLC : Connection U := leviCivita heisMetric

theorem true_LC : TorsionFree heisLC ∧ MetricCompatible heisLC (metricTensor heisMetric) :=
  leviCivita_properties heisMetric

theorem actual_lc_formula (A B : F) : heisLC.nabla A B=connectionFormula gamma A B := by
  change (ofCoefficients (christoffel heisMetric)).nabla A B=_
  rw [ofCoefficients_formula,show christoffel heisMetric=gamma from funext fun k=>funext fun i=>funext fun j=>actual_christoffel k i j]

/-- The genuine orthonormal frame X=∂x, Y=∂y+x∂z, Z=∂z. -/
def X : F := unit 0
def Y : F := unit 1+scale xCoord (unit 2)
def Z : F := unit 2

theorem Y_read (i : Fin 3) : Y i=if i=1 then 1 else if i=2 then xCoord else 0 := by
  fin_cases i <;> simp [Y]

theorem flat_read_realization (A : F) (p : P) (i : Fin 3) : flatDx i p (realize A p)=A i p := by
  rw [flatDx_reading,realize_coordinate]

theorem Xη (p : P) : eta p (realize X p)=0 := by
  simp [eta_read,flat_read_realization,X]
theorem Yη (p : P) : eta p (realize Y p)=0 := by
  simp [eta_read,flat_read_realization,Y_read]
theorem Zη (p : P) : eta p (realize Z p)=1 := by
  simp [eta_read,flat_read_realization,Z]

theorem frame_pairings (p : P) :
    heisMetric.bilinear p (realize X p) (realize X p)=1 ∧
    heisMetric.bilinear p (realize Y p) (realize Y p)=1 ∧
    heisMetric.bilinear p (realize Z p) (realize Z p)=1 ∧
    heisMetric.bilinear p (realize X p) (realize Y p)=0 ∧
    heisMetric.bilinear p (realize X p) (realize Z p)=0 ∧
    heisMetric.bilinear p (realize Y p) (realize Z p)=0 := by
  change heisTensor p _ _=1 ∧ heisTensor p _ _=1 ∧ heisTensor p _ _=1 ∧ heisTensor p _ _=0 ∧ heisTensor p _ _=0 ∧ heisTensor p _ _=0
  simp only [heis_read,Xη,Yη,Zη,flat_read_realization]
  simp [X,Y_read,Z]

theorem bracket_XY : bracket X Y=Z := by
  funext k
  fin_cases k <;> simp [bracket,direction,X,Y_read,Z,x_partial]

theorem bracket_XZ : bracket X Z=0 := by simp [X,Z]

theorem bracket_YZ : bracket Y Z=0 := by
  funext k
  fin_cases k <;> simp [bracket,direction,Y_read,Z,x_partial]

/-- Compute the needed covariant derivatives using the true coordinate
Christoffel symbols. The values are consequences, not assumptions. -/
theorem nabla_XY : heisLC.nabla X Y=(1/2:ℝ) • Z := by
  rw [actual_lc_formula]
  funext k
  apply ContMDiffMap.ext
  intro p
  fin_cases k <;> simp [connectionFormula,direction,X,Y_read,Z,gamma,Fin.sum_univ_three,x_partial]
  all_goals ring

theorem nabla_YY : heisLC.nabla Y Y=0 := by
  rw [actual_lc_formula]
  funext k
  apply ContMDiffMap.ext
  intro p
  fin_cases k <;> simp [connectionFormula,direction,Y_read,gamma,Fin.sum_univ_three,x_partial]
  all_goals ring

theorem nabla_YZ : heisLC.nabla Y Z=(1/2:ℝ) • X := by
  rw [actual_lc_formula]
  funext k
  apply ContMDiffMap.ext
  intro p
  fin_cases k <;> simp [connectionFormula,direction,X,Y_read,Z,gamma,Fin.sum_univ_three]

theorem nabla_ZY : heisLC.nabla Z Y=(1/2:ℝ) • X := by
  rw [actual_lc_formula]
  funext k
  apply ContMDiffMap.ext
  intro p
  fin_cases k <;> simp [connectionFormula,direction,X,Y_read,Z,gamma,Fin.sum_univ_three,x_partial]

theorem actual_curvature_field : curvature heisLC X Y Y=(-3/4:ℝ) • X := by
  rw [curvature,nabla_YY,nabla_XY,bracket_XY,map_zero,map_smul,nabla_YZ,nabla_ZY]
  funext k
  apply ContMDiffMap.ext
  intro p
  simp [smul_eq_mul]
  ring

/-- The actual Euclidean projection to the ordinary base plane. -/
def baseLinear : Space3→L[ℝ] Plane :=
  (EuclideanSpace.proj (0:Fin 3) : Space3→L[ℝ] ℝ).smulRight (planeSingle 0 1)+
  (EuclideanSpace.proj (1:Fin 3) : Space3→L[ℝ] ℝ).smulRight (planeSingle 1 1)

theorem baseLinear_read (q : Space3) : baseLinear q=planePoint (q 0) (q 1) := by
  simp [baseLinear,planePoint]

def baseMap (p : P) : Plane := baseLinear (p:Space3)

theorem baseMap_smooth : ContMDiff (𝓘(ℝ,Space3)) (𝓘(ℝ,Plane)) ∞ baseMap :=
  baseLinear.contDiff.contMDiff.comp contMDiff_subtype_val

theorem baseMap_surj : Function.Surjective baseMap := by
  intro q
  refine ⟨⟨vec3 (q 0) (q 1) 0,by simp [flatDomain]⟩,?_⟩
  rw [baseMap,baseLinear_read,vec3_0,vec3_1]
  ext i
  fin_cases i <;> simp [planePoint,planeSingle]

def dp (p : P) : (T p) →ₗ[ℝ] Tangent Plane (baseMap p) := differential baseMap baseMap_smooth

theorem dp_read (p : P) (v : T p) :
    dx0 (baseMap p) (dp p v)=flatDx 0 p v ∧ dy1 (baseMap p) (dp p v)=flatDx 1 p v := by
  have H := differential_linear_coordinate_formula baseMap_smooth coordinates_mem (coordinates_source p)
    xy_mem (xy_source (baseMap p)) v
  have Hchart : (xyChart ∘ baseMap ∘ (coordinates U).symm)=baseLinear := by
    funext q
    have ht : q∈(coordinates U).target := by rw [coordinates_target]; simp [flatDomain]
    change baseLinear (((coordinates U).symm q : P) : Space3)=baseLinear q
    rw [←coordinates_apply ((coordinates U).symm q),(coordinates U).right_inv ht]
  rw [Hchart,ContinuousLinearMap.fderiv] at H
  change coordinateLinearEquiv xy_mem (xy_source (baseMap p)) (dp p v)=baseLinear _ at H
  simp only [dx0,dy1,dx_component,H,baseLinear_read,planePoint,planeSingle]
  constructor <;> rw [flatDx_reading,tangent_reading] <;> simp

theorem base_vertical_iff (p : P) (v : T p) : dp p v=0 ↔ flatDx 0 p v=0 ∧ flatDx 1 p v=0 := by
  obtain ⟨H0,H1⟩ := dp_read p v
  constructor
  · intro H
    rw [H,map_zero] at H0 H1
    exact ⟨H0.symm,H1.symm⟩
  · intro Hv
    apply (coordinateLinearEquiv xy_mem (xy_source (baseMap p))).injective
    ext i
    simp only [map_zero,PiLp.zero_apply]
    fin_cases i
    · have HH : (coordinateLinearEquiv xy_mem (xy_source (baseMap p)) (dp p v)) 0=0 := by
        rw [←dx_component]
        change dx0 (baseMap p) (dp p v)=0
        rw [H0,Hv.1]
      exact HH
    · have HH : (coordinateLinearEquiv xy_mem (xy_source (baseMap p)) (dp p v)) 1=0 := by
        rw [←dx_component]
        change dy1 (baseMap p) (dp p v)=0
        rw [H1,Hv.2]
      exact HH

theorem base_vertical_span (p : P) (v : T p) : dp p v=0 ↔ ∃ t : ℝ,v=t • realize Z p := by
  rw [base_vertical_iff]
  constructor
  · rintro ⟨H0,H1⟩
    refine ⟨flatDx 2 p v,?_⟩
    apply (tangentBasis p).repr.injective
    ext i
    simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,realize_coordinate,Z,unit_apply,flatDx_reading]
    fin_cases i <;> simp [flatDx_reading] at H0 H1 ⊢
    · exact H0
    · exact H1
  · rintro ⟨t,rfl⟩
    simp [map_smul,flat_read_realization,Z]

/-- The true horizontal space defined from the metric and true kernel. -/
def IsHorizontal (p : P) (v : T p) : Prop :=
  ∀ w : T p,dp p w=0→heisMetric.bilinear p w v=0

theorem horizontal_iff_eta (p : P) (v : T p) : IsHorizontal p v ↔ eta p v=0 := by
  constructor
  · intro H
    have Hv := H (realize Z p) ((base_vertical_span p _).2 ⟨1,by simp⟩)
    change heisTensor p (realize Z p) v=0 at Hv
    simp only [heis_read,Zη,flat_read_realization] at Hv
    simpa [Z] using Hv
  · intro H w hw
    obtain ⟨t,rfl⟩ := (base_vertical_span p w).1 hw
    change heisTensor p (t • realize Z p) v=0
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,heis_read,H]
    simp [flat_read_realization,Z]

theorem horizontal_span (p : P) (v : T p) : IsHorizontal p v ↔
    ∃ a b : ℝ,v=a • realize X p+b • realize Y p := by
  rw [horizontal_iff_eta]
  constructor
  · intro H
    refine ⟨flatDx 0 p v,flatDx 1 p v,?_⟩
    apply (tangentBasis p).repr.injective
    ext i
    simp only [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,realize_coordinate,flatDx_reading]
    fin_cases i <;> simp [X,Y_read]
    rw [eta_read,flatDx_reading,flatDx_reading,sub_eq_zero] at H
    rw [H]
    ring
  · rintro ⟨a,b,rfl⟩
    rw [map_add,map_smul,map_smul,Xη,Yη,smul_zero,smul_zero,add_zero]

theorem horizontal_frame (p : P) : IsHorizontal p (realize X p) ∧ IsHorizontal p (realize Y p) :=
  ⟨(horizontal_iff_eta p _).2 (Xη p),(horizontal_iff_eta p _).2 (Yη p)⟩

theorem actual_horizontal_lifts (p : P) :
    dx0 (baseMap p) (dp p (realize X p))=1 ∧ dy1 (baseMap p) (dp p (realize X p))=0 ∧
    dx0 (baseMap p) (dp p (realize Y p))=0 ∧ dy1 (baseMap p) (dp p (realize Y p))=1 := by
  obtain ⟨HX0,HX1⟩ := dp_read p (realize X p)
  obtain ⟨HY0,HY1⟩ := dp_read p (realize Y p)
  rw [HX0,HX1,HY0,HY1]
  simp [flat_read_realization,X,Y_read]

theorem dp_surjective (p : P) : Function.Surjective (dp p) := by
  intro w
  obtain ⟨HX0,HX1,HY0,HY1⟩ := actual_horizontal_lifts p
  let v := dx0 (baseMap p) w • realize X p+dy1 (baseMap p) w • realize Y p
  refine ⟨v,?_⟩
  apply (coordinateLinearEquiv xy_mem (xy_source (baseMap p))).injective
  ext i
  fin_cases i
  · change (coordinateLinearEquiv xy_mem (xy_source (baseMap p)) (dp p v)) 0=
      (coordinateLinearEquiv xy_mem (xy_source (baseMap p)) w) 0
    rw [←dx_component,←dx_component]
    change dx0 (baseMap p) (dp p v)=dx0 (baseMap p) w
    simp [v,map_add,map_smul,smul_eq_mul,HX0,HY0]
  · change (coordinateLinearEquiv xy_mem (xy_source (baseMap p)) (dp p v)) 1=
      (coordinateLinearEquiv xy_mem (xy_source (baseMap p)) w) 1
    rw [←dx_component,←dx_component]
    change dy1 (baseMap p) (dp p v)=dy1 (baseMap p) w
    simp [v,map_add,map_smul,smul_eq_mul,HX1,HY1]

theorem horizontal_isometry (p : P) (u v : T p) (hu : IsHorizontal p u) (hv : IsHorizontal p v) :
    heisMetric.bilinear p u v=dx0 (baseMap p) (dp p u)*dx0 (baseMap p) (dp p v)+
      dy1 (baseMap p) (dp p u)*dy1 (baseMap p) (dp p v) := by
  change heisTensor p u v=_
  rw [heis_read,(horizontal_iff_eta p u).1 hu,(horizontal_iff_eta p v).1 hv]
  obtain ⟨HU0,HU1⟩ := dp_read p u
  obtain ⟨HV0,HV1⟩ := dp_read p v
  rw [HU0,HU1,HV0,HV1,mul_zero,add_zero]

def verticalProjection (p : P) (v : T p) : T p := eta p v • realize Z p

theorem vertical_projection_actual (p : P) (v : T p) :
    dp p (verticalProjection p v)=0 ∧ IsHorizontal p (v-verticalProjection p v) := by
  constructor
  · exact (base_vertical_span p _).2 ⟨eta p v,rfl⟩
  · rw [horizontal_iff_eta,verticalProjection,map_sub,map_smul,Zη,smul_eq_mul,mul_one,sub_self]

theorem actual_A_XY (p : P) : (1/2:ℝ) • verticalProjection p (realize (bracket X Y) p)=(1/2:ℝ) • realize Z p := by
  rw [bracket_XY,verticalProjection,Zη,one_smul]

def horPair (p : P) : Fin 2→T p := ![realize X p,realize Y p]

theorem horPair_li (p : P) : LinearIndependent ℝ (horPair p) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have H0 := congrArg (flatDx 0 p) hg
  have H1 := congrArg (flatDx 1 p) hg
  simp [Fin.sum_univ_two,horPair,map_add,map_smul,flat_read_realization,X,Y_read] at H0 H1
  fin_cases i <;> assumption

def horizontalPlane (p : P) : SectionPlane p where
  carrier := Submodule.span ℝ (Set.range (horPair p))
  dim_two := by simpa using Module.finrank_eq_card_basis (Basis.span (horPair_li p))

def horizontalBasis (p : P) : Basis (Fin 2) ℝ (horizontalPlane p).carrier := Basis.span (horPair_li p)

theorem horizontalPlane_actual (p : P) (v : T p) : v∈(horizontalPlane p).carrier↔IsHorizontal p v := by
  rw [horizontal_iff_eta]
  constructor
  · intro Hv
    have H : (horizontalPlane p).carrier ≤ (eta p).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change eta p (horPair p i)=0
      fin_cases i <;> simp [horPair,Xη,Yη]
    exact H Hv
  · intro Hv
    obtain ⟨a,b,rfl⟩ := (horizontal_span p v).1 ((horizontal_iff_eta p v).2 Hv)
    have hX : realize X p∈(horizontalPlane p).carrier := Submodule.subset_span ⟨0,rfl⟩
    have hY : realize Y p∈(horizontalPlane p).carrier := Submodule.subset_span ⟨1,rfl⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ a hX) (Submodule.smul_mem _ b hY)

theorem true_horizontal_curvature (p : P) : sectionalCurvature heisMetric p (horizontalPlane p)= -3/4 := by
  let b := horizontalBasis p
  have h0 : (b 0 : T p)=realize X p := by
    change (Basis.span (horPair_li p) 0 : T p)=_
    rw [Basis.coe_span_apply]
    rfl
  have h1 : (b 1 : T p)=realize Y p := by
    change (Basis.span (horPair_li p) 1 : T p)=_
    rw [Basis.coe_span_apply]
    rfl
  obtain ⟨hXX,hYY,_,hXY,_,_⟩ := frame_pairings p
  rw [sectionalCurvature_eq _ _ _ b,h0,h1,sectionalRatio,gramDet,hXX,hYY,hXY,curvature4,curvatureAt_fields]
  change heisMetric.bilinear p (realize (curvature heisLC X Y Y) p) (realize X p)/(1*1-0^2)=_
  rw [actual_curvature_field,realize_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,hXX]
  norm_num

/-- Four genuine affine C∞ pieces of the lifted rectangle, no extra
hypotheses on the signed side lengths a,b or on the initial height z. -/
def rectStart (a b z : ℝ) (k : Fin 4) : Space3 :=
  ![vec3 0 0 z,vec3 a 0 z,vec3 a b (z+a*b),vec3 0 b (z+a*b)] k

def rectVelocity (a b : ℝ) (k : Fin 4) : Space3 :=
  ![vec3 a 0 0,vec3 0 b (a*b),vec3 (-a) 0 0,vec3 0 (-b) 0] k

def liftedEdge (a b z : ℝ) (k : Fin 4) : C2Curve U allTime :=
  flatLine (rectStart a b z k) (rectVelocity a b k)

theorem liftedEdge_deriv (a b z : ℝ) (k : Fin 4) (t : ℝ) :
    deriv (liftedEdge a b z k).x t=rectVelocity a b k := flatLine_velocity _ _ _

theorem liftedEdge_read (a b z : ℝ) (k : Fin 4) (t : ℝ) : (liftedEdge a b z k).x t=
    ![vec3 (a*t) 0 z,vec3 a (b*t) (z+a*b*t),vec3 (a*(1-t)) b (z+a*b),vec3 0 (b*(1-t)) (z+a*b)] k := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [liftedEdge,flatLine,rectStart,rectVelocity,smul_eq_mul] <;> ring

/-- The actual differential condition on every smooth curve tangent:
its vertical covector vanishes exactly when dz/dt=x dy/dt. -/
theorem horizontal_curve_equation (γ : C1Curve U allTime) (t : ↥allTime) :
    IsHorizontal (point γ t) (curveVelocity γ t) ↔ deriv γ.x t 2=γ.x t 0*deriv γ.x t 1 := by
  rw [horizontal_iff_eta,eta_read,flatDx_reading,flatDx_reading,velocity_reading,velocity_reading,sub_eq_zero]
  rfl

theorem liftedEdge_horizontal (a b z : ℝ) (k : Fin 4) (t : ↥allTime) :
    IsHorizontal (point (liftedEdge a b z k).toC1Curve t) (curveVelocity (liftedEdge a b z k).toC1Curve t) := by
  rw [horizontal_iff_eta,eta_read,flatDx_reading,flatDx_reading,velocity_reading,velocity_reading]
  change deriv (liftedEdge a b z k).x t 2-(liftedEdge a b z k).x t 0*deriv (liftedEdge a b z k).x t 1=0
  rw [liftedEdge_deriv,liftedEdge_read]
  fin_cases k <;> simp [rectVelocity]

theorem lifted_rectangle_projects (a b z : ℝ) (k : Fin 4) (t : ↥allTime) :
    baseMap (point (liftedEdge a b z k).toC1Curve t)=
      ![planePoint (a*t) 0,planePoint a (b*t),planePoint (a*(1-t)) b,planePoint 0 (b*(1-t))] k := by
  change baseLinear ((liftedEdge a b z k).x t)=_
  rw [baseLinear_read,liftedEdge_read]
  fin_cases k <;> rfl

/-- The z displacement is forced for every actual C¹ horizontal lift of an
individual prescribed base edge on [0,1], not just our affine choice. -/
theorem any_horizontal_edge_displacement (a b z : ℝ) (k : Fin 4) (γ : C1Curve U allTime)
    (hbase : ∀ t∈Icc (0:ℝ) 1,γ.x t 0=(liftedEdge a b z k).x t 0 ∧
      γ.x t 1=(liftedEdge a b z k).x t 1)
    (hh : ∀ t : ↥allTime,(t:ℝ)∈Icc 0 1 → IsHorizontal (point γ t) (curveVelocity γ t)) :
    γ.x 1 2-γ.x 0 2=rectVelocity a b k 2 := by
  let zfun : ℝ→ℝ := fun t=>γ.x t 2
  have hc : ContinuousOn zfun (Icc (0:ℝ) 1) := by
    have H : ContDiffOn ℝ 1 γ.x (Icc (0:ℝ) 1) := γ.c1.mono (by simp [allTime])
    exact (EuclideanSpace.proj (2:Fin 3)).continuous.comp_continuousOn H.continuousOn
  have Hderiv : ∀ t∈Ioo (0:ℝ) 1,HasDerivAt zfun (rectVelocity a b k 2) t := by
    intro t ht
    let ts : ↥allTime := ⟨t,by simp [allTime]⟩
    have hder := curve_hasDeriv γ ts
    have hy := (EuclideanSpace.proj (1:Fin 3)).hasFDerivAt.comp_hasDerivAt t hder
    have hy' := (EuclideanSpace.proj (1:Fin 3)).hasFDerivAt.comp_hasDerivAt t (curve_hasDeriv (liftedEdge a b z k).toC1Curve ts)
    have hEq : (fun u : ℝ=>γ.x u 1)=ᶠ[𝓝 t] (fun u=>(liftedEdge a b z k).x u 1) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
      exact (hbase u hu).2
    have hY : deriv γ.x t 1=rectVelocity a b k 1 := by
      have hD := hEq.deriv_eq
      change deriv ((EuclideanSpace.proj (1:Fin 3) : Space3→L[ℝ] ℝ) ∘ γ.x) t =
        deriv ((EuclideanSpace.proj (1:Fin 3) : Space3→L[ℝ] ℝ) ∘ (liftedEdge a b z k).x) t at hD
      rw [hy.deriv,hy'.deriv] at hD
      change deriv γ.x t 1=deriv (liftedEdge a b z k).x t 1 at hD
      rwa [liftedEdge_deriv] at hD
    have H := (horizontal_curve_equation γ ts).1 (hh ts (Ioo_subset_Icc_self ht))
    change deriv γ.x t 2=γ.x t 0*deriv γ.x t 1 at H
    rw [hY,(hbase t (Ioo_subset_Icc_self ht)).1,liftedEdge_read] at H
    have hZ : deriv γ.x t 2=rectVelocity a b k 2 := by
      fin_cases k <;> simpa [rectVelocity] using H
    have hz := (EuclideanSpace.proj (2:Fin 3)).hasFDerivAt.comp_hasDerivAt t hder
    change HasDerivAt zfun (deriv γ.x t 2) t at hz
    rwa [hZ] at hz
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ)≤1) hc Hderiv
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ=>rectVelocity a b k 2) volume 0 1)
  simpa [zfun,intervalIntegral.integral_const,smul_eq_mul] using H.symm

theorem any_lifted_rectangle_displacement (a b z : ℝ) (γ : Fin 4→C1Curve U allTime)
    (hbase : ∀ k t,t∈Icc (0:ℝ) 1→(γ k).x t 0=(liftedEdge a b z k).x t 0 ∧
      (γ k).x t 1=(liftedEdge a b z k).x t 1)
    (hh : ∀ k (t : ↥allTime),(t:ℝ)∈Icc 0 1→IsHorizontal (point (γ k) t) (curveVelocity (γ k) t))
    (h0 : (γ 0).x 1=(γ 1).x 0) (h1 : (γ 1).x 1=(γ 2).x 0) (h2 : (γ 2).x 1=(γ 3).x 0) :
    (γ 3).x 1 2-(γ 0).x 0 2=a*b := by
  have H (k : Fin 4) := any_horizontal_edge_displacement a b z k (γ k) (hbase k) (hh k)
  have Q0 := H 0
  have Q1 := H 1
  have Q2 := H 2
  have Q3 := H 3
  have G0 := congrArg (fun q : Space3=>q 2) h0
  have G1 := congrArg (fun q : Space3=>q 2) h1
  have G2 := congrArg (fun q : Space3=>q 2) h2
  simp [rectVelocity] at Q0 Q1 Q2 Q3
  linarith

theorem lifted_rectangle_join (a b z : ℝ) :
    (liftedEdge a b z 0).x 1=(liftedEdge a b z 1).x 0 ∧
    (liftedEdge a b z 1).x 1=(liftedEdge a b z 2).x 0 ∧
    (liftedEdge a b z 2).x 1=(liftedEdge a b z 3).x 0 := by
  simp [liftedEdge_read]

theorem lifted_rectangle_displacement (a b z : ℝ) :
    (liftedEdge a b z 0).x 0=vec3 0 0 z ∧
    (liftedEdge a b z 3).x 1=vec3 0 0 (z+a*b) ∧
    (liftedEdge a b z 3).x 1 2-(liftedEdge a b z 0).x 0 2=a*b := by
  simp [liftedEdge_read]

/-- Math Workspace anchor: h-13304489545defad
The exact horizontal sectional curvature and lifted rectangular displacement
of the actual submersion, derived without a general O'Neill theorem. -/
theorem exercise_22_2 (p : P) (a b z : ℝ) :
    IsHorizontal p (realize X p) ∧ IsHorizontal p (realize Y p) ∧
    heisMetric.bilinear p (realize X p) (realize X p)=1 ∧
    heisMetric.bilinear p (realize Y p) (realize Y p)=1 ∧
    heisMetric.bilinear p (realize X p) (realize Y p)=0 ∧
    bracket X Y=Z ∧ (1/2:ℝ) • verticalProjection p (realize (bracket X Y) p)=(1/2:ℝ) • realize Z p ∧
    sectionalCurvature heisMetric p (horizontalPlane p)= -3/4 ∧
    (∀ k t,IsHorizontal (point (liftedEdge a b z k).toC1Curve t) (curveVelocity (liftedEdge a b z k).toC1Curve t)) ∧
    (liftedEdge a b z 3).x 1 2-(liftedEdge a b z 0).x 0 2=a*b := by
  obtain ⟨hXX,hYY,_,hXY,_,_⟩ := frame_pairings p
  exact ⟨(horizontal_frame p).1,(horizontal_frame p).2,hXX,hYY,hXY,bracket_XY,actual_A_XY p,true_horizontal_curvature p,
    liftedEdge_horizontal a b z,(lifted_rectangle_displacement a b z).2.2⟩

end
end MathLibrary.DifferentialGeometry.HeisSubmersion
