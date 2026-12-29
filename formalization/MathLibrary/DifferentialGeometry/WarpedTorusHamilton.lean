import MathLibrary.DifferentialGeometry.FlatTorusCut
import MathLibrary.DifferentialGeometry.ExteriorDerivative
import Mathlib.Analysis.Calculus.Deriv.Shift

namespace MathLibrary.DifferentialGeometry.WarpedTorusHamilton
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators Matrix InnerProductSpace Real
open MathLibrary.DifferentialGeometry.CircleMetrics
open MathLibrary.DifferentialGeometry.FlatTorusCut
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback (planePoint)
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.RiemannianDistance (nativeTangentEquiv)
open MathLibrary.DifferentialGeometry.AlternatingForms (Alt wedgeTwo wedgeTwo_apply)
open MathLibrary.DifferentialGeometry.ExteriorDerivative (modelCoord)

noncomputable section
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The periods 2X, 2Y are arbitrary positive periods. The positive smooth
warp is actually periodic, so it descends to the true quotient torus. -/
structure Warp where
  X : ℝ
  Y : ℝ
  Xpos : 0<X
  Ypos : 0<Y
  a : ℝ→ℝ
  smooth : ContDiff ℝ ∞ a
  pos : ∀ x, 0<a x
  periodic : Function.Periodic a (2*X)

def project (W : Warp) : Plane→Torus := torusPoint W.X W.Y

theorem project_surj (W : Warp) : Function.Surjective (project W) :=
  torusPoint_surjective W.X W.Y W.Xpos W.Ypos

def chosenLift (W : Warp) (p : Torus) : Plane := Classical.choose (project_surj W p)

theorem chosen_lift_projects (W : Warp) (p : Torus) : project W (chosenLift W p)=p :=
  Classical.choose_spec (project_surj W p)

theorem same_lift_value (W : Warp) (u v : Plane) (h : project W u=project W v) :
    W.a (u 0)=W.a (v 0) := by
  obtain ⟨k,_,hk,_⟩ := (torusPoint_eq W.X W.Y W.Xpos W.Ypos u v).mp h
  rw [hk]
  exact (W.periodic.int_mul k) _

theorem periodic_derivative (W : Warp) : Function.Periodic (deriv W.a) (2*W.X) := by
  intro x
  rw [← deriv_comp_add_const W.a (2*W.X) x]
  have H : (fun y=>W.a (y+2*W.X))=W.a := funext W.periodic
  rw [H]

theorem same_lift_derivative (W : Warp) (u v : Plane) (h : project W u=project W v) :
    deriv W.a (u 0)=deriv W.a (v 0) := by
  obtain ⟨k,_,hk,_⟩ := (torusPoint_eq W.X W.Y W.Xpos W.Ypos u v).mp h
  rw [hk]
  exact ((periodic_derivative W).int_mul k) _

def aValue (W : Warp) (p : Torus) := W.a (chosenLift W p 0)
def aPrime (W : Warp) (p : Torus) := deriv W.a (chosenLift W p 0)

theorem aValue_read (W : Warp) (q : Plane) : aValue W (project W q)=W.a (q 0) :=
  same_lift_value W _ q (chosen_lift_projects W _)

theorem aPrime_read (W : Warp) (q : Plane) : aPrime W (project W q)=deriv W.a (q 0) :=
  same_lift_derivative W _ q (chosen_lift_projects W _)

theorem aValue_pos (W : Warp) (p : Torus) : 0<aValue W p := W.pos _

local notation "IT" => 𝓘(ℝ,TorusModel)

theorem aValue_smooth (W : Warp) : ContMDiff IT 𝓘(ℝ) ∞ (aValue W) := by
  intro p
  obtain ⟨q,rfl⟩ := project_surj W p
  have hp := torusChart_source (project W q)
  have H := (physicalChart_smooth W.X W.Y W.Xpos W.Ypos (project W q)).contMDiffAt
    ((torusChart (project W q)).open_source.mem_nhds hp)
  have HC : ContDiff ℝ ∞ (fun v : Plane=>W.a ((q+v) 0)) :=
    W.smooth.comp ((EuclideanSpace.proj 0 : Plane→L[ℝ] ℝ).contDiff.comp (contDiff_const.add contDiff_id))
  apply (HC.contMDiff.contMDiffAt.comp (project W q) H).congr_of_eventuallyEq
  filter_upwards [(torusChart (project W q)).open_source.mem_nhds hp] with r hr
  change aValue W r=W.a ((q+physicalChart W.X W.Y (project W q) r) 0)
  have Hinv := torusPoint_chart_inverse W.X W.Y W.Xpos W.Ypos q r hr
  change project W (q+physicalChart W.X W.Y (project W q) r)=r at Hinv
  exact (congrArg (aValue W) Hinv.symm).trans (aValue_read W _)

/-- Actual physical tangent coordinates on the real torus, from the
original curve-quotient tangent space and the actual covering derivative. -/
def baseRead (W : Warp) (p : Torus) : Tangent TorusModel p ≃ₗ[ℝ] Plane :=
  (nativeTangentEquiv p).trans (scaledEquiv W.X W.Y W.Xpos W.Ypos).symm

def baseVec (W : Warp) (p : Torus) (i : Fin 2) : Tangent TorusModel p :=
  (baseRead W p).symm (EuclideanSpace.basisFun (Fin 2) ℝ i)

def baseDx (W : Warp) (p : Torus) (i : Fin 2) : Tangent TorusModel p→ₗ[ℝ] ℝ :=
  (modelCoord i).toLinearMap.comp (baseRead W p).toLinearMap

theorem base_read (W : Warp) (p : Torus) (v : Tangent TorusModel p) (i : Fin 2) :
    baseDx W p i v=baseRead W p v i := rfl

theorem base_basis_read (W : Warp) (p : Torus) (i j : Fin 2) :
    baseDx W p i (baseVec W p j)=(if i=j then 1 else 0) := by
  rw [base_read,baseVec,LinearEquiv.apply_symm_apply]
  simp [EuclideanSpace.basisFun_apply]

theorem base_decomp (W : Warp) (p : Torus) (v : Tangent TorusModel p) :
    v=baseDx W p 0 v • baseVec W p 0+baseDx W p 1 v • baseVec W p 1 := by
  apply (baseRead W p).injective
  rw [map_add,map_smul,map_smul,baseVec,baseVec,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  ext i
  fin_cases i <;> simp [baseDx,EuclideanSpace.basisFun_apply] <;> rfl

/-- The true metric dx²+a(x)²dy² on the actual tangent fibers. -/
def metric (W : Warp) (p : Torus) (u v : Tangent TorusModel p) : ℝ :=
  baseDx W p 0 u*baseDx W p 0 v+(aValue W p)^2*(baseDx W p 1 u*baseDx W p 1 v)

theorem metric_pos (W : Warp) (p : Torus) (v : Tangent TorusModel p) (hv : v≠0) :
    0<metric W p v v := by
  have H : baseDx W p 0 v≠0 ∨ baseDx W p 1 v≠0 := by
    by_contra! hh
    have e := base_decomp W p v
    rw [hh.1,hh.2,zero_smul,zero_smul,add_zero] at e
    exact hv e
  unfold metric
  rw [← pow_two,← pow_two]
  rcases H with h|h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_pos (aValue_pos W p)) (sq_pos_of_ne_zero h))

theorem metric_matrix (W : Warp) (p : Torus) :
    (fun i j=>metric W p (baseVec W p i) (baseVec W p j))=
      (!![1,0;0,(aValue W p)^2] : Matrix (Fin 2) (Fin 2) ℝ) := by
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [metric,base_basis_read]

/-- This is an actual bilinear tensor on genuine tangent quotients. -/
def metricTensor (W : Warp) (p : Torus) : Tangent TorusModel p→ₗ[ℝ] (Tangent TorusModel p→ₗ[ℝ] ℝ) :=
  (baseDx W p 0).smulRight (baseDx W p 0)+
    (aValue W p)^2 • (baseDx W p 1).smulRight (baseDx W p 1)

theorem metricTensor_read (W : Warp) (p : Torus) (v w : Tangent TorusModel p) :
    metricTensor W p v w=metric W p v w := by
  simp [metricTensor,metric,LinearMap.add_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,smul_eq_mul]

theorem project_quotient_read (W : Warp) (q : Plane) (v : Tangent Plane q) :
    baseRead W (project W q) (differential (project W) (torusPoint_smooth W.X W.Y) v)=nativeTangentEquiv q v := by
  have H := differential_linear_coordinate_formula (torusPoint_smooth W.X W.Y) (chart_mem_maximalAtlas q)
    (mem_chart_source Plane q) (torusChart_mem (project W q)) (torusChart_source (project W q)) v
  change nativeTangentEquiv (project W q) (differential (project W) (torusPoint_smooth W.X W.Y) v)=
    fderiv ℝ (torusChart (torusPoint W.X W.Y q) ∘ torusPoint W.X W.Y) q (nativeTangentEquiv q v) at H
  rw [(torusPoint_chart_eventual W.X W.Y W.Xpos W.Ypos q).fderiv_eq] at H
  have Hd := ((scaledEquiv W.X W.Y W.Xpos W.Ypos).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp q
    ((ContinuousLinearMap.id ℝ Plane).hasFDerivAt.sub_const q)).fderiv
  change fderiv ℝ (fun x : Plane=>scaledEquiv W.X W.Y W.Xpos W.Ypos (x-q)) q=_ at Hd
  rw [Hd] at H
  change (scaledEquiv W.X W.Y W.Xpos W.Ypos).symm (nativeTangentEquiv _ (differential (project W)
    (torusPoint_smooth W.X W.Y) v))=_
  rw [H]
  exact (scaledEquiv W.X W.Y W.Xpos W.Ypos).symm_apply_apply _

/-- Exact pullback of the true metric by every genuine local torus lift:
the coefficient a(x)² is smooth and periodic, the first coefficient one. -/
theorem metric_actual_pullback (W : Warp) (q : Plane) (u v : Tangent Plane q) :
    metric W (project W q) (differential (project W) (torusPoint_smooth W.X W.Y) u)
      (differential (project W) (torusPoint_smooth W.X W.Y) v)=
      (show Plane from nativeTangentEquiv q u) 0*(show Plane from nativeTangentEquiv q v) 0+
      (W.a (q 0))^2*((show Plane from nativeTangentEquiv q u) 1*(show Plane from nativeTangentEquiv q v) 1) := by
  rw [metric,base_read,base_read,base_read,base_read,project_quotient_read,project_quotient_read,aValue_read]

/-- True covector identified by its two readings on the original tangent
basis; every original linear functional is represented exactly once. -/
def covector (W : Warp) (p : Torus) (u : Plane) : Tangent TorusModel p→ₗ[ℝ] ℝ :=
  u 0 • baseDx W p 0+u 1 • baseDx W p 1

theorem covector_read (W : Warp) (p : Torus) (u : Plane) (v : Tangent TorusModel p) :
    covector W p u v=u 0*baseDx W p 0 v+u 1*baseDx W p 1 v := rfl

theorem covector_basis (W : Warp) (p : Torus) (u : Plane) (i : Fin 2) :
    covector W p u (baseVec W p i)=u i := by
  fin_cases i <;> simp [covector_read,base_basis_read]

def covectorCoordinates (W : Warp) (p : Torus) (f : Tangent TorusModel p→ₗ[ℝ] ℝ) : Plane :=
  planePoint (f (baseVec W p 0)) (f (baseVec W p 1))

theorem covector_left (W : Warp) (p : Torus) (u : Plane) :
    covectorCoordinates W p (covector W p u)=u := by
  ext i
  fin_cases i <;> simp [covectorCoordinates,covector_basis,planePoint,planeSingle]

theorem covector_right (W : Warp) (p : Torus) (f : Tangent TorusModel p→ₗ[ℝ] ℝ) :
    covector W p (covectorCoordinates W p f)=f := by
  ext v
  rw [covector_read]
  simp only [covectorCoordinates]
  have H := congrArg f (base_decomp W p v)
  rw [map_add,map_smul,map_smul] at H
  simp [planePoint,planeSingle,smul_eq_mul,mul_comm] at H ⊢
  exact H.symm

def actualCotangentEquiv (W : Warp) (p : Torus) : Plane≃(Tangent TorusModel p→ₗ[ℝ] ℝ) where
  toFun := covector W p
  invFun := covectorCoordinates W p
  left_inv := covector_left W p
  right_inv := covector_right W p

def sharp (W : Warp) (p : Torus) (u : Plane) : Tangent TorusModel p :=
  (baseRead W p).symm (planePoint (u 0) (u 1/(aValue W p)^2))

theorem sharp_read (W : Warp) (p : Torus) (u : Plane) :
    baseDx W p 0 (sharp W p u)=u 0 ∧
      baseDx W p 1 (sharp W p u)=u 1/(aValue W p)^2 := by
  simp [base_read,sharp,planePoint,planeSingle]

theorem sharp_actual (W : Warp) (p : Torus) (u : Plane) (v : Tangent TorusModel p) :
    metric W p (sharp W p u) v=covector W p u v := by
  rw [metric,covector_read,(sharp_read W p u).1,(sharp_read W p u).2]
  field_simp [(aValue_pos W p).ne']

/-- Actual cotangent bundle through the proven unit-free global physical
covector trivialization. The base is the genuine quotient torus. -/
abbrev Phase := Torus×Plane
abbrev PhaseModel := TorusModel×Plane
abbrev Coord := Plane×Plane
local notation "IP" => 𝓘(ℝ,PhaseModel)
local notation "IC" => 𝓘(ℝ,Coord)

instance phaseCharted : ChartedSpace PhaseModel Phase :=
  (inferInstance : ChartedSpace (ModelProd TorusModel Plane) Phase)
instance phaseManifold : IsManifold IP ∞ Phase := by
  rw [modelWithCornersSelf_prod]
  exact (inferInstance : IsManifold ((𝓘(ℝ,TorusModel)).prod (𝓘(ℝ,Plane))) ∞ Phase)

def phaseChart (p : Phase) : OpenPartialHomeomorph Phase PhaseModel :=
  (torusChart p.1).prod (OpenPartialHomeomorph.refl Plane)

theorem phase_chart_mem (p : Phase) : phaseChart p∈maximalAtlas IP ∞ Phase := chart_mem_maximalAtlas _
theorem phase_chart_source (p : Phase) : p∈(phaseChart p).source := mem_chart_source _ _

def phaseLinear (W : Warp) : Coord≃ₗ[ℝ] PhaseModel :=
  (scaledEquiv W.X W.Y W.Xpos W.Ypos).prodCongr (LinearEquiv.refl ℝ Plane)

def phaseRead (W : Warp) (p : Phase) : Tangent PhaseModel p≃ₗ[ℝ] Coord :=
  (nativeTangentEquiv p).trans (phaseLinear W).symm

def phaseCover (W : Warp) (q : Coord) : Phase := (project W q.1,q.2)

theorem phaseCover_surj (W : Warp) : Function.Surjective (phaseCover W) := by
  rintro ⟨p,u⟩
  obtain ⟨q,h⟩:=project_surj W p
  exact ⟨(q,u),Prod.ext h rfl⟩

theorem phaseCover_smooth (W : Warp) : ContMDiff IC IP ∞ (phaseCover W) := by
  have Hf : ContMDiff IC (𝓘(ℝ,Plane)) ∞ (Prod.fst : Coord→Plane) :=
    (ContinuousLinearMap.fst ℝ Plane Plane).contDiff.contMDiff
  have Hs : ContMDiff IC (𝓘(ℝ,Plane)) ∞ (Prod.snd : Coord→Plane) :=
    (ContinuousLinearMap.snd ℝ Plane Plane).contDiff.contMDiff
  rw [show (𝓘(ℝ,PhaseModel))=(𝓘(ℝ,TorusModel)).prod (𝓘(ℝ,Plane)) from modelWithCornersSelf_prod]
  exact ((torusPoint_smooth W.X W.Y).comp Hf).prodMk Hs

theorem phaseCover_chart_eventual (W : Warp) (q : Coord) :
    phaseChart (phaseCover W q) ∘ phaseCover W=ᶠ[𝓝 q]
      fun r=>phaseLinear W (r-(q.1,0)) := by
  have H := (continuous_fst.continuousAt : ContinuousAt (Prod.fst : Coord→Plane) q).eventually
    (torusPoint_chart_eventual W.X W.Y W.Xpos W.Ypos q.1)
  filter_upwards [H] with r hr
  apply Prod.ext
  · exact hr
  · simp [phaseChart,phaseCover,phaseLinear]

theorem phaseCover_derivative (W : Warp) (q : Coord) :
    mfderiv IC IP (phaseCover W) q=(phaseLinear W).toContinuousLinearEquiv.toContinuousLinearMap := by
  unfold mfderiv
  rw [if_pos ((phaseCover_smooth W q).mdifferentiableAt (by simp))]
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
    modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
  change fderiv ℝ (phaseChart (phaseCover W q) ∘ phaseCover W) q=_
  rw [(phaseCover_chart_eventual W q).fderiv_eq]
  exact ((phaseLinear W).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp q
    ((ContinuousLinearMap.id ℝ Coord).hasFDerivAt.sub_const (q.1,0))).fderiv

def localLift (W : Warp) (q : Coord) (p : Phase) : Coord :=
  (q.1+physicalChart W.X W.Y (project W q.1) p.1,p.2)

theorem localLift_inverse (W : Warp) (q : Coord) {p : Phase}
    (hp : p∈(phaseChart (phaseCover W q)).source) : phaseCover W (localLift W q p)=p :=
  Prod.ext (torusPoint_chart_inverse W.X W.Y W.Xpos W.Ypos q.1 p.1 hp.1) rfl

theorem localLift_smooth (W : Warp) (q : Coord) :
    ContMDiffOn IP IC ∞ (localLift W q) (phaseChart (phaseCover W q)).source := by
  have Hf : ContMDiff IP IT ∞ (Prod.fst : Phase→Torus) := by
    rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  have Hs : ContMDiff IP (𝓘(ℝ,Plane)) ∞ (Prod.snd : Phase→Plane) := by
    rw [modelWithCornersSelf_prod]; exact contMDiff_snd
  have H := (physicalChart_smooth W.X W.Y W.Xpos W.Ypos (project W q.1)).comp
    (Hf.contMDiffOn (s:=(phaseChart (phaseCover W q)).source)) (fun p hp=>hp.1)
  exact (contMDiffOn_const.add H).prodMk_space Hs.contMDiffOn

theorem phase_quotient_read (W : Warp) (q : Coord) (v : Tangent Coord q) :
    phaseRead W (phaseCover W q) (differential (phaseCover W) (phaseCover_smooth W) v)=nativeTangentEquiv q v := by
  have H := differential_linear_coordinate_formula (phaseCover_smooth W) (chart_mem_maximalAtlas q)
    (mem_chart_source Coord q) (phase_chart_mem (phaseCover W q)) (phase_chart_source (phaseCover W q)) v
  change nativeTangentEquiv (phaseCover W q) (differential (phaseCover W) (phaseCover_smooth W) v)=
    fderiv ℝ (phaseChart (phaseCover W q) ∘ phaseCover W) q (nativeTangentEquiv q v) at H
  rw [(phaseCover_chart_eventual W q).fderiv_eq] at H
  have Hd := ((phaseLinear W).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp q
    ((ContinuousLinearMap.id ℝ Coord).hasFDerivAt.sub_const (q.1,0))).fderiv
  change fderiv ℝ (fun r : Coord=>phaseLinear W (r-(q.1,0))) q=_ at Hd
  rw [Hd] at H
  change (phaseLinear W).symm (nativeTangentEquiv _ (differential (phaseCover W) (phaseCover_smooth W) v))=_
  rw [H]
  exact (phaseLinear W).symm_apply_apply _

def baseProjection (p : Phase) : Torus := p.1
def momentumProjection (p : Phase) : Plane := p.2
theorem baseProjection_smooth : ContMDiff IP IT ∞ baseProjection := by
  rw [modelWithCornersSelf_prod]; exact contMDiff_fst
theorem momentumProjection_smooth : ContMDiff IP (𝓘(ℝ,Plane)) ∞ momentumProjection := by
  rw [modelWithCornersSelf_prod]; exact contMDiff_snd

theorem baseProjection_native (p : Phase) :
    mfderiv IP IT baseProjection p=ContinuousLinearMap.fst ℝ TorusModel Plane := by
  unfold mfderiv
  rw [if_pos (baseProjection_smooth.mdifferentiableAt (by simp))]
  simp only [writtenInExtChartAt,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
  change fderiv ℝ (torusChart p.1 ∘ baseProjection ∘ (phaseChart p).symm) (phaseChart p p)=_
  have H : torusChart p.1 ∘ baseProjection ∘ (phaseChart p).symm=ᶠ[𝓝 (phaseChart p p)]
      fun r : PhaseModel=>r.1 := by
    filter_upwards [(phaseChart p).open_target.mem_nhds ((phaseChart p).map_source (phase_chart_source p))] with r hr
    exact (torusChart p.1).right_inv hr.1
  rw [H.fderiv_eq]
  exact (ContinuousLinearMap.fst ℝ TorusModel Plane).fderiv

theorem momentumProjection_native (p : Phase) :
    mfderiv IP (𝓘(ℝ,Plane)) momentumProjection p=ContinuousLinearMap.snd ℝ TorusModel Plane := by
  unfold mfderiv
  rw [if_pos (momentumProjection_smooth.mdifferentiableAt (by simp))]
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
    modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ,Function.id_comp]
  change fderiv ℝ (ContinuousLinearMap.snd ℝ TorusModel Plane) _=_
  exact (ContinuousLinearMap.snd ℝ TorusModel Plane).fderiv

theorem baseProjection_quotient (W : Warp) (p : Phase) (v : Tangent PhaseModel p) :
    baseRead W p.1 (differential baseProjection baseProjection_smooth v)=(phaseRead W p v).1 := by
  have H := differential_linear_coordinate_formula baseProjection_smooth (phase_chart_mem p) (phase_chart_source p)
    (torusChart_mem p.1) (torusChart_source p.1) v
  change nativeTangentEquiv p.1 (differential baseProjection baseProjection_smooth v)=
    fderiv ℝ (torusChart p.1 ∘ baseProjection ∘ (phaseChart p).symm) (phaseChart p p) (nativeTangentEquiv p v) at H
  have He : torusChart p.1 ∘ baseProjection ∘ (phaseChart p).symm=ᶠ[𝓝 (phaseChart p p)]
      fun r : PhaseModel=>r.1 := by
    filter_upwards [(phaseChart p).open_target.mem_nhds ((phaseChart p).map_source (phase_chart_source p))] with r hr
    exact (torusChart p.1).right_inv hr.1
  rw [He.fderiv_eq] at H
  change _=(fderiv ℝ (ContinuousLinearMap.fst ℝ TorusModel Plane) _) (nativeTangentEquiv p v) at H
  rw [(ContinuousLinearMap.fst ℝ TorusModel Plane).fderiv] at H
  change (scaledEquiv W.X W.Y W.Xpos W.Ypos).symm (nativeTangentEquiv p.1
    (differential baseProjection baseProjection_smooth v))=_
  rw [H]
  rfl

/-- Actual canonical one-form on the true cotangent bundle. -/
def canonical (W : Warp) (p : Phase) : Tangent PhaseModel p→ₗ[ℝ] ℝ :=
  (covector W p.1 p.2).comp (differential baseProjection baseProjection_smooth)

theorem canonical_read (W : Warp) (p : Phase) (v : Tangent PhaseModel p) :
    canonical W p v=p.2 0*(phaseRead W p v).1 0+p.2 1*(phaseRead W p v).1 1 := by
  rw [canonical,LinearMap.comp_apply,covector_read,base_read,base_read]
  exact congrArg (fun u : Plane=>p.2 0*u 0+p.2 1*u 1) (baseProjection_quotient W p v)

def readX (W : Warp) (p : Phase) (i : Fin 2) : Tangent PhaseModel p→ₗ[ℝ] ℝ :=
  ((modelCoord i).toLinearMap.comp (LinearMap.fst ℝ Plane Plane)).comp (phaseRead W p).toLinearMap
def readP (W : Warp) (p : Phase) (i : Fin 2) : Tangent PhaseModel p→ₗ[ℝ] ℝ :=
  ((modelCoord i).toLinearMap.comp (LinearMap.snd ℝ Plane Plane)).comp (phaseRead W p).toLinearMap

def omega (W : Warp) (p : Phase) : Alt (Tangent PhaseModel p) 2 :=
  wedgeTwo (readX W p 0) (readP W p 0)+wedgeTwo (readX W p 1) (readP W p 1)

theorem omega_read (W : Warp) (p : Phase) (u v : Tangent PhaseModel p) :
    omega W p ![u,v]=(phaseRead W p u).1 0*(phaseRead W p v).2 0-
      (phaseRead W p v).1 0*(phaseRead W p u).2 0+
      ((phaseRead W p u).1 1*(phaseRead W p v).2 1-
      (phaseRead W p v).1 1*(phaseRead W p u).2 1) := by
  simp [omega,wedgeTwo_apply,AlternatingMap.add_apply,readX,readP,LinearMap.comp_apply]
  rfl

/-- Genuine continuous one-form on the physical local phase cover. -/
def coordX (i : Fin 2) : Coord→L[ℝ] ℝ :=
  (modelCoord i).comp (ContinuousLinearMap.fst ℝ Plane Plane)
def coordP (i : Fin 2) : Coord→L[ℝ] ℝ :=
  (modelCoord i).comp (ContinuousLinearMap.snd ℝ Plane Plane)

def liftForm (q : Coord) : Coord [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0:Fin 1) (q.2 0 • coordX 0+q.2 1 • coordX 1)

theorem liftForm_apply (q : Coord) (v : Fin 1→Coord) :
    liftForm q v=q.2 0*(v 0).1 0+q.2 1*(v 0).1 1 := rfl

theorem liftForm_smooth : ContDiff ℝ ∞ liftForm :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=Coord) (F:=ℝ) (0:Fin 1)).contDiff.comp
    (((coordP 0).contDiff.smul contDiff_const).add ((coordP 1).contDiff.smul contDiff_const))

theorem canonical_pullback (W : Warp) (q : Coord) (v : Tangent Coord q) :
    canonical W (phaseCover W q) (differential (phaseCover W) (phaseCover_smooth W) v)=
      liftForm q (fun _=>nativeTangentEquiv q v) := by
  rw [canonical_read,liftForm_apply,phase_quotient_read]
  rfl

theorem liftForm_derivative (q w v : Coord) :
    fderiv ℝ (fun r : Coord=>r.2 0*w.1 0+r.2 1*w.1 1) q v=
      v.2 0*w.1 0+v.2 1*w.1 1 := by
  have H := (((coordP 0).hasFDerivAt (x:=q) |>.mul_const (w.1 0)).add ((coordP 1).hasFDerivAt (x:=q) |>.mul_const (w.1 1)))
  change HasFDerivAt (fun r : Coord=>r.2 0*w.1 0+r.2 1*w.1 1) _ q at H
  rw [H.fderiv]
  simp [coordP,modelCoord,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,smul_eq_mul]
  ring

theorem liftForm_exterior (q : Coord) (u : Fin 2→Coord) :
    extDeriv liftForm q u=(u 0).2 0*(u 1).1 0+(u 0).2 1*(u 1).1 1-
      ((u 1).2 0*(u 0).1 0+(u 1).2 1*(u 0).1 1) := by
  rw [extDeriv_apply (liftForm_smooth.contDiffAt.differentiableAt (by simp)),Fin.sum_univ_two]
  have H₀ : Fin.removeNth (0:Fin 2) u=(fun _ : Fin 1=>u 1) := by funext i; fin_cases i; rfl
  have H₁ : Fin.removeNth (1:Fin 2) u=(fun _ : Fin 1=>u 0) := by funext i; fin_cases i; rfl
  rw [H₀,H₁]
  norm_num [liftForm_apply]
  rw [liftForm_derivative,liftForm_derivative]
  ring

/-- True Ω=-dλ in all genuine local phase lifts, not a postulated
Hamiltonian equation. -/
theorem omega_actual (W : Warp) (q : Coord) (v : Fin 2→Tangent Coord q) :
    omega W (phaseCover W q) (fun i=>differential (phaseCover W) (phaseCover_smooth W) (v i))=
      -extDeriv liftForm q (fun i=>nativeTangentEquiv q (v i)) := by
  rw [liftForm_exterior]
  have H : v= ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  nth_rw 1 [H]
  change omega W (phaseCover W q) ![differential (phaseCover W) (phaseCover_smooth W) (v 0),
    differential (phaseCover W) (phaseCover_smooth W) (v 1)]=_
  rw [omega_read,phase_quotient_read,phase_quotient_read]
  ring

/-- Actual kinetic energy, proved by the metric inverse, all positive warps. -/
def energy (W : Warp) (p : Phase) : ℝ :=
  (p.2 0^2 + p.2 1^2/(aValue W p.1)^2)/2

theorem energy_from_metric (W : Warp) (p : Phase) :
    energy W p=metric W p.1 (sharp W p.1 p.2) (sharp W p.1 p.2)/2 := by
  rw [energy,metric,(sharp_read W p.1 p.2).1,(sharp_read W p.1 p.2).2]
  field_simp [(aValue_pos W p.1).ne']

def liftedEnergy (W : Warp) (q : Coord) : ℝ :=
  (q.2 0^2+q.2 1^2/(W.a (q.1 0))^2)/2

theorem energy_cover (W : Warp) (q : Coord) : energy W (phaseCover W q)=liftedEnergy W q := by
  rw [energy,phaseCover,aValue_read,liftedEnergy]

theorem liftedEnergy_smooth (W : Warp) : ContDiff ℝ ∞ (liftedEnergy W) := by
  have H : ContDiff ℝ ∞ (fun q : Coord=>W.a (q.1 0)) := W.smooth.comp (coordX 0).contDiff
  exact (((coordP 0).contDiff.pow 2).add (((coordP 1).contDiff.pow 2).div (H.pow 2)
    (fun q=>pow_ne_zero _ (W.pos (q.1 0)).ne'))).div_const 2

theorem energy_smooth (W : Warp) : ContMDiff IP 𝓘(ℝ) ∞ (energy W) := by
  intro p
  obtain ⟨q,rfl⟩:=phaseCover_surj W p
  have H := (localLift_smooth W q).contMDiffAt
    ((phaseChart (phaseCover W q)).open_source.mem_nhds (phase_chart_source (phaseCover W q)))
  apply ((liftedEnergy_smooth W).contMDiff.contMDiffAt.comp (phaseCover W q) H).congr_of_eventuallyEq
  filter_upwards [(phaseChart (phaseCover W q)).open_source.mem_nhds (phase_chart_source (phaseCover W q))] with r hr
  change energy W r=liftedEnergy W (localLift W q r)
  rw [← energy_cover,localLift_inverse W q hr]

theorem liftedEnergy_derivative (W : Warp) (q u : Coord) :
    fderiv ℝ (liftedEnergy W) q u=
      q.2 0*u.2 0+q.2 1/(W.a (q.1 0))^2*u.2 1-
      q.2 1^2*deriv W.a (q.1 0)/(W.a (q.1 0))^3*u.1 0 := by
  have HS : DifferentiableAt ℝ W.a (q.1 0) := W.smooth.contDiffAt.differentiableAt (by simp)
  have HA := (HS.hasDerivAt.hasFDerivAt.comp q ((coordX 0).hasFDerivAt (x:=q)))
  have HB := HA.pow 2
  have HI := (hasFDerivAt_inv (pow_ne_zero 2 (W.pos (q.1 0)).ne')).comp q HB
  have H := ((((coordP 0).hasFDerivAt (x:=q)).pow 2).add
    ((((coordP 1).hasFDerivAt (x:=q)).pow 2).mul HI)).const_mul (1/2:ℝ)
  change HasFDerivAt (fun r : Coord=>(1/2:ℝ)*(r.2 0^2+r.2 1^2*((W.a (r.1 0))^2)⁻¹)) _ q at H
  have He : liftedEnergy W=(fun r : Coord=>(1/2:ℝ)*(r.2 0^2+r.2 1^2*((W.a (r.1 0))^2)⁻¹)) := by
    funext r
    simp [liftedEnergy,div_eq_mul_inv]
    ring
  rw [He,H.fderiv]
  simp [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    smul_eq_mul,coordP,coordX,modelCoord]
  field_simp [(W.pos (q.1 0)).ne']
  ring

def energyDifferential (W : Warp) (p : Phase) (v : Tangent PhaseModel p) : ℝ :=
  mfderiv IP 𝓘(ℝ) (energy W) p (nativeTangentEquiv p v)

theorem energyDifferential_read (W : Warp) (p : Phase) (v : Tangent PhaseModel p) :
    energyDifferential W p v=
      p.2 0*(phaseRead W p v).2 0+p.2 1/(aValue W p.1)^2*(phaseRead W p v).2 1-
      p.2 1^2*aPrime W p.1/(aValue W p.1)^3*(phaseRead W p v).1 0 := by
  obtain ⟨q,rfl⟩:=phaseCover_surj W p
  let u := phaseRead W (phaseCover W q) v
  have H := mfderiv_comp_apply q ((energy_smooth W (phaseCover W q)).mdifferentiableAt (by simp))
    ((phaseCover_smooth W q).mdifferentiableAt (by simp)) u
  have He : energy W ∘ phaseCover W=liftedEnergy W := funext (energy_cover W)
  rw [He,mfderiv_eq_fderiv,phaseCover_derivative] at H
  change fderiv ℝ (liftedEnergy W) q u=
    mfderiv IP 𝓘(ℝ) (energy W) (phaseCover W q) (phaseLinear W u) at H
  have Hu : phaseLinear W u=nativeTangentEquiv (phaseCover W q) v :=
    (phaseLinear W).apply_symm_apply _
  rw [Hu,liftedEnergy_derivative] at H
  exact H.symm.trans (by simp [phaseCover,aValue_read,aPrime_read,u])

/-- Computed from the actual canonical symplectic equation, not assumed:
q̇=(p_x,p_y/a²), ṗ=(p_y²a'/a³,0). -/
def hamiltonCoords (W : Warp) (p : Phase) : Coord :=
  (planePoint (p.2 0) (p.2 1/(aValue W p.1)^2),
    planePoint (p.2 1^2*aPrime W p.1/(aValue W p.1)^3) 0)

def hamiltonField (W : Warp) (p : Phase) : Tangent PhaseModel p :=
  (phaseRead W p).symm (hamiltonCoords W p)

theorem hamilton_read (W : Warp) (p : Phase) :
    phaseRead W p (hamiltonField W p)=hamiltonCoords W p :=
  (phaseRead W p).apply_symm_apply _

theorem hamilton_equation (W : Warp) (p : Phase) (v : Tangent PhaseModel p) :
    omega W p ![hamiltonField W p,v]=energyDifferential W p v := by
  rw [omega_read,hamilton_read,energyDifferential_read]
  simp [hamiltonCoords,planePoint,planeSingle]
  ring

theorem hamilton_unique (W : Warp) (p : Phase) (v : Tangent PhaseModel p)
    (H : ∀ w : Tangent PhaseModel p,omega W p ![v,w]=energyDifferential W p w) :
    v=hamiltonField W p := by
  have h (u : Coord) := H ((phaseRead W p).symm u)
  simp only [omega_read,energyDifferential_read,LinearEquiv.apply_symm_apply] at h
  have H₀:=h (0,planePoint 1 0)
  have H₁:=h (0,planePoint 0 1)
  have H₂:=h (planePoint 1 0,0)
  have H₃:=h (planePoint 0 1,0)
  simp [planePoint,planeSingle] at H₀ H₁ H₂ H₃
  apply (phaseRead W p).injective
  rw [hamilton_read]
  apply Prod.ext
  · ext i; fin_cases i
    · simpa [hamiltonCoords,planePoint,planeSingle] using H₀
    · simpa [hamiltonCoords,planePoint,planeSingle] using H₁
  · ext i; fin_cases i
    · have H' : (phaseRead W p v).2 0=p.2 1^2*aPrime W p.1/(aValue W p.1)^3 := by linarith
      simpa [hamiltonCoords,planePoint,planeSingle] using H'
    · simpa [hamiltonCoords,planePoint,planeSingle] using H₃

theorem energy_hamilton_zero (W : Warp) (p : Phase) : energyDifferential W p (hamiltonField W p)=0 := by
  rw [← hamilton_equation W p (hamiltonField W p),omega_read]
  ring

/-- Actual C¹ trajectories in the source's true cotangent manifold.
The equation uses their real manifold derivative and the proved genuine
Hamilton field; no conservation law is part of the definition. -/
def trajectoryVelocity (z : ℝ→Phase) (t : ℝ) : Tangent PhaseModel (z t) :=
  (nativeTangentEquiv (z t)).symm (mfderiv 𝓘(ℝ) IP z t 1)

def IsOrbit (W : Warp) (J : Opens ℝ) (z : ℝ→Phase) : Prop :=
  ContMDiffOn 𝓘(ℝ) IP 1 z J ∧
    ∀ t∈J,trajectoryVelocity z t=hamiltonField W (z t)

theorem orbit_native_velocity (W : Warp) (J : Opens ℝ) (z : ℝ→Phase) (h : IsOrbit W J z)
    (t : ℝ) (ht : t∈J) :
    mfderiv 𝓘(ℝ) IP z t 1=phaseLinear W (hamiltonCoords W (z t)) := by
  have H := congrArg (nativeTangentEquiv (z t)) (h.2 t ht)
  rw [trajectoryVelocity,LinearEquiv.apply_symm_apply] at H
  rw [H]
  change nativeTangentEquiv (z t) ((phaseRead W (z t)).symm (hamiltonCoords W (z t)))=_
  simp [phaseRead,LinearEquiv.trans_symm]
  rfl

theorem orbit_mdifferentiable (W : Warp) (J : Opens ℝ) (z : ℝ→Phase) (h : IsOrbit W J z)
    (t : ℝ) (ht : t∈J) : MDifferentiableAt 𝓘(ℝ) IP z t :=
  (h.1.contMDiffAt (J.isOpen.mem_nhds ht)).mdifferentiableAt (by norm_num)

theorem orbit_momentum_derivative (W : Warp) (J : Opens ℝ) (z : ℝ→Phase) (h : IsOrbit W J z)
    (t : ℝ) (ht : t∈J) :
    HasDerivAt (momentumProjection ∘ z) (hamiltonCoords W (z t)).2 t := by
  have H := mfderiv_comp_apply t ((momentumProjection_smooth (z t)).mdifferentiableAt (by simp))
    (orbit_mdifferentiable W J z h t ht) (1:ℝ)
  rw [momentumProjection_native,mfderiv_eq_fderiv] at H
  have Hv := congrArg (fun u : PhaseModel=>u.2) (orbit_native_velocity W J z h t ht)
  have HD := H.trans Hv
  change (fderiv ℝ (momentumProjection ∘ z) t) (1:ℝ)=(hamiltonCoords W (z t)).2 at HD
  rw [fderiv_apply_one_eq_deriv] at HD
  have Hd := (((momentumProjection_smooth.of_le (show (1:WithTop ℕ∞)≤∞ from WithTop.coe_le_coe.mpr le_top)).contMDiffAt.comp t
    (h.1.contMDiffAt (J.isOpen.mem_nhds ht))).contDiffAt.differentiableAt (by norm_num)).hasDerivAt
  rw [HD] at Hd
  exact Hd

theorem orbit_momentum_component (W : Warp) (J : Opens ℝ) (z : ℝ→Phase) (h : IsOrbit W J z)
    (t : ℝ) (ht : t∈J) (i : Fin 2) :
    HasDerivAt (fun r=>(z r).2 i) ((hamiltonCoords W (z t)).2 i) t :=
  (EuclideanSpace.proj i : Plane→L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    (orbit_momentum_derivative W J z h t ht)

theorem orbit_py_derivative (W : Warp) (J : Opens ℝ) (z : ℝ→Phase) (h : IsOrbit W J z)
    (t : ℝ) (ht : t∈J) : HasDerivAt (fun r=>(z r).2 1) 0 t := by
  simpa [hamiltonCoords,planePoint,planeSingle] using orbit_momentum_component W J z h t ht 1

theorem orbit_py_conserved (W : Warp) (J : Opens ℝ) (z : ℝ→Phase) (h : IsOrbit W J z)
    (hJ : (J:Set ℝ).OrdConnected) :
    ∃ ℓ : ℝ, ∀ t∈J,(z t).2 1=ℓ :=
  J.isOpen.exists_is_const_of_deriv_eq_zero hJ.isPreconnected
    (fun t ht=>(orbit_py_derivative W J z h t ht).differentiableAt.differentiableWithinAt)
    (fun t ht=>(orbit_py_derivative W J z h t ht).deriv)

theorem orbit_energy_derivative (W : Warp) (J : Opens ℝ) (z : ℝ→Phase) (h : IsOrbit W J z)
    (t : ℝ) (ht : t∈J) : HasDerivAt (energy W ∘ z) 0 t := by
  have H := mfderiv_comp_apply t ((energy_smooth W (z t)).mdifferentiableAt (by simp))
    (orbit_mdifferentiable W J z h t ht) (1:ℝ)
  rw [mfderiv_eq_fderiv] at H
  have HH : nativeTangentEquiv (z t) (hamiltonField W (z t))=phaseLinear W (hamiltonCoords W (z t)) := by
    simp [hamiltonField,phaseRead,LinearEquiv.trans_symm]
    rfl
  have Hv := congrArg (fun u : PhaseModel=>(mfderiv IP 𝓘(ℝ) (energy W) (z t)) u)
    ((orbit_native_velocity W J z h t ht).trans HH.symm)
  have HD := H.trans Hv
  change (fderiv ℝ (energy W ∘ z) t) (1:ℝ)=energyDifferential W (z t) (hamiltonField W (z t)) at HD
  rw [fderiv_apply_one_eq_deriv,energy_hamilton_zero] at HD
  have Hd := (((energy_smooth W).of_le (show (1:WithTop ℕ∞)≤∞ from WithTop.coe_le_coe.mpr le_top)).contMDiffAt.comp t
    (h.1.contMDiffAt (J.isOpen.mem_nhds ht))).contDiffAt.differentiableAt (by norm_num)
  rw [← HD]
  exact Hd.hasDerivAt

theorem orbit_energy_constant (W : Warp) (J : Opens ℝ) (z : ℝ→Phase) (h : IsOrbit W J z)
    (hJ : (J:Set ℝ).OrdConnected) : ∃ E : ℝ, ∀ t∈J, energy W (z t)=E :=
  J.isOpen.exists_is_const_of_deriv_eq_zero hJ.isPreconnected
    (fun t ht=>(orbit_energy_derivative W J z h t ht).differentiableAt.differentiableWithinAt)
    (fun t ht=>(orbit_energy_derivative W J z h t ht).deriv)

theorem unit_energy_equation (W : Warp) (p : Phase) (h : energy W p=1/2) :
    p.2 0^2=1-p.2 1^2/(aValue W p.1)^2 := by
  unfold energy at h
  linarith

/-- The energy condition is necessary only. It does not assert that the
entire energy-allowed set is reached by an arbitrary orbit. -/
theorem energy_allowed (W : Warp) (p : Phase) (ℓ : ℝ)
    (h : energy W p=1/2) (hℓ : p.2 1=ℓ) : |ℓ|≤aValue W p.1 := by
  have ha := aValue_pos W p.1
  have H := unit_energy_equation W p h
  rw [hℓ] at H
  field_simp [ha.ne'] at H
  have Hle : ℓ^2≤(aValue W p.1)^2 := by nlinarith [sq_nonneg (p.2 0*aValue W p.1)]
  rw [← sq_abs ℓ] at Hle
  exact (sq_le_sq₀ (abs_nonneg _) ha.le).mp Hle

theorem unit_orbit_allowed (W : Warp) (J : Opens ℝ) (z : ℝ→Phase) (h : IsOrbit W J z)
    (hJ : (J:Set ℝ).OrdConnected) (hu : ∀ t∈J,energy W (z t)=1/2) :
    ∃ ℓ : ℝ, ∀ t∈J,(z t).2 1=ℓ ∧ |ℓ|≤aValue W (z t).1 := by
  obtain ⟨ℓ,hℓ⟩:=orbit_py_conserved W J z h hJ
  exact ⟨ℓ,fun t ht=>⟨hℓ t ht,energy_allowed W (z t) ℓ (hu t ht) (hℓ t ht)⟩⟩

/-- Genuine base velocity formula in the actual product manifold. -/
theorem orbit_base_native (W : Warp) (J : Opens ℝ) (z : ℝ→Phase) (h : IsOrbit W J z)
    (t : ℝ) (ht : t∈J) :
    mfderiv 𝓘(ℝ) IT (baseProjection ∘ z) t 1=
      scaledEquiv W.X W.Y W.Xpos W.Ypos (hamiltonCoords W (z t)).1 := by
  have H := mfderiv_comp_apply t ((baseProjection_smooth (z t)).mdifferentiableAt (by simp))
    (orbit_mdifferentiable W J z h t ht) (1:ℝ)
  rw [baseProjection_native] at H
  exact H.trans (congrArg (fun u : PhaseModel=>u.1) (orbit_native_velocity W J z h t ht))

def orbitBaseVelocity (z : ℝ→Phase) (t : ℝ) : Tangent TorusModel (z t).1 :=
  (nativeTangentEquiv (z t).1).symm (mfderiv 𝓘(ℝ) IT (baseProjection ∘ z) t 1)

theorem orbit_base_read (W : Warp) (J : Opens ℝ) (z : ℝ→Phase) (h : IsOrbit W J z)
    (t : ℝ) (ht : t∈J) :
    baseRead W (z t).1 (orbitBaseVelocity z t)=(hamiltonCoords W (z t)).1 := by
  change (scaledEquiv W.X W.Y W.Xpos W.Ypos).symm (nativeTangentEquiv (z t).1
      ((nativeTangentEquiv (z t).1).symm _))=_
  rw [LinearEquiv.apply_symm_apply,orbit_base_native W J z h t ht,LinearEquiv.symm_apply_apply]

theorem orbit_unit_speed (W : Warp) (J : Opens ℝ) (z : ℝ→Phase) (h : IsOrbit W J z)
    (t : ℝ) (ht : t∈J) (hu : energy W (z t)=1/2) :
    metric W (z t).1 (orbitBaseVelocity z t) (orbitBaseVelocity z t)=1 := by
  have H := unit_energy_equation W (z t) hu
  rw [metric,base_read,base_read,orbit_base_read W J z h t ht]
  simp [hamiltonCoords,planePoint,planeSingle]
  field_simp [(aValue_pos W (z t).1).ne'] at H ⊢
  nlinarith

/-- The actual second angular circle's ambient velocity, with real metric
scale, computed from the true manifold chain rule. -/
theorem orbit_y_ambient_deriv (W : Warp) (J : Opens ℝ) (z : ℝ→Phase) (h : IsOrbit W J z)
    (t : ℝ) (ht : t∈J) :
    HasDerivAt (ambient2 ∘ baseProjection ∘ z)
      ((Real.pi/W.Y*((z t).2 1/(aValue W (z t).1)^2)) • quarterTurn ((z t).1.2:Plane)) t := by
  have hm := (baseProjection_smooth.mdifferentiableAt (by simp) (x:=z t)).comp t
    (orbit_mdifferentiable W J z h t ht)
  have H := mfderiv_comp_apply t ((ambient2_smooth (z t).1).mdifferentiableAt (by simp)) hm (1:ℝ)
  rw [mfderiv_eq_fderiv] at H
  have Hv := congrArg (fun u : TorusModel=>(mfderiv IT (𝓘(ℝ,Plane)) ambient2 (z t).1) u)
     (orbit_base_native W J z h t ht)
  have HD := H.trans Hv
  change _=(mfderiv IT (𝓘(ℝ,Plane)) ambient2 (z t).1)
    (scaledEquiv W.X W.Y W.Xpos W.Ypos (hamiltonCoords W (z t)).1) at HD
  rw [ambient2_derivative] at HD
  change (fderiv ℝ (ambient2 ∘ baseProjection ∘ z) t) (1:ℝ)=_ at HD
  rw [fderiv_apply_one_eq_deriv] at HD
  change deriv (ambient2 ∘ baseProjection ∘ z) t =
    axisPoint (Real.pi/W.Y*(hamiltonCoords W (z t)).1 1) 0 • quarterTurn ((z t).1.2:Plane) at HD
  rw [axisPoint_read] at HD
  simp [hamiltonCoords,planePoint,planeSingle] at HD
  rw [← HD]
  have hs : ContMDiffAt 𝓘(ℝ) IT 1 (baseProjection ∘ z) t :=
    (baseProjection_smooth.of_le (show (1:WithTop ℕ∞)≤∞ from WithTop.coe_le_coe.mpr le_top)).contMDiffAt.comp t
      (h.1.contMDiffAt (J.isOpen.mem_nhds ht))
  exact (((ambient2_smooth.of_le (show (1:WithTop ℕ∞)≤∞ from WithTop.coe_le_coe.mpr le_top)).contMDiffAt.comp t
    hs).contDiffAt.differentiableAt (by norm_num)).hasDerivAt

theorem orbit_x_ambient_deriv (W : Warp) (J : Opens ℝ) (z : ℝ→Phase) (h : IsOrbit W J z)
    (t : ℝ) (ht : t∈J) :
    HasDerivAt (ambient1 ∘ baseProjection ∘ z)
      ((Real.pi/W.X*(z t).2 0) • quarterTurn ((z t).1.1:Plane)) t := by
  have hm := (baseProjection_smooth.mdifferentiableAt (by simp) (x:=z t)).comp t
    (orbit_mdifferentiable W J z h t ht)
  have H := mfderiv_comp_apply t ((ambient1_smooth (z t).1).mdifferentiableAt (by simp)) hm (1:ℝ)
  rw [mfderiv_eq_fderiv] at H
  have Hv := congrArg (fun u : TorusModel=>(mfderiv IT (𝓘(ℝ,Plane)) ambient1 (z t).1) u)
     (orbit_base_native W J z h t ht)
  have HD := H.trans Hv
  change _=(mfderiv IT (𝓘(ℝ,Plane)) ambient1 (z t).1)
    (scaledEquiv W.X W.Y W.Xpos W.Ypos (hamiltonCoords W (z t)).1) at HD
  rw [ambient1_derivative] at HD
  change (fderiv ℝ (ambient1 ∘ baseProjection ∘ z) t) (1:ℝ)=_ at HD
  rw [fderiv_apply_one_eq_deriv] at HD
  change deriv (ambient1 ∘ baseProjection ∘ z) t =
    axisPoint (Real.pi/W.X*(hamiltonCoords W (z t)).1 0) 0 • quarterTurn ((z t).1.1:Plane) at HD
  rw [axisPoint_read] at HD
  simp [hamiltonCoords,planePoint,planeSingle] at HD
  rw [← HD]
  have hs : ContMDiffAt 𝓘(ℝ) IT 1 (baseProjection ∘ z) t :=
    (baseProjection_smooth.of_le (show (1:WithTop ℕ∞)≤∞ from WithTop.coe_le_coe.mpr le_top)).contMDiffAt.comp t
      (h.1.contMDiffAt (J.isOpen.mem_nhds ht))
  exact (((ambient1_smooth.of_le (show (1:WithTop ℕ∞)≤∞ from WithTop.coe_le_coe.mpr le_top)).contMDiffAt.comp t
    hs).contDiffAt.differentiableAt (by norm_num)).hasDerivAt

theorem zero_py_px_const (W : Warp) (J : Opens ℝ) (z : ℝ→Phase) (h : IsOrbit W J z)
    (hJ : (J:Set ℝ).OrdConnected) (hz : ∀ t∈J,(z t).2 1=0) :
    ∃ c : ℝ, ∀ t∈J,(z t).2 0=c := by
  have H (t : ℝ) (ht : t∈J) : HasDerivAt (fun r=>(z r).2 0) 0 t := by
    simpa [hamiltonCoords,planePoint,planeSingle,hz t ht] using orbit_momentum_component W J z h t ht 0
  exact J.isOpen.exists_is_const_of_deriv_eq_zero hJ.isPreconnected
    (fun t ht=>(H t ht).differentiableAt.differentiableWithinAt) (fun t ht=>(H t ht).deriv)

theorem zero_py_y_fixed (W : Warp) (J : Opens ℝ) (z : ℝ→Phase) (h : IsOrbit W J z)
    (hJ : (J:Set ℝ).OrdConnected) (hz : ∀ t∈J,(z t).2 1=0)
    (t₀ t : ℝ) (ht₀ : t₀∈J) (ht : t∈J) : (z t).1.2=(z t₀).1.2 := by
  have H (i : Fin 2) (r : ℝ) (hr : r∈J) :
      HasDerivAt (fun s=>((z s).1.2:Plane) i) 0 r := by
    have HD := orbit_y_ambient_deriv W J z h r hr
    rw [hz r hr] at HD
    simp at HD
    simpa using (EuclideanSpace.proj i : Plane→L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt r HD
  apply Subtype.ext
  ext i
  obtain ⟨c,hc⟩ := J.isOpen.exists_is_const_of_deriv_eq_zero hJ.isPreconnected
    (fun r hr=>(H i r hr).differentiableAt.differentiableWithinAt) (fun r hr=>(H i r hr).deriv)
  exact (hc t ht).trans (hc t₀ ht₀).symm

/-- Complete zero-momentum classification on the genuine orbit: y is a
fixed point of the actual coordinate circle, p_x is one fixed sign, and
the true x circle has the constant signed physical velocity. -/
theorem zero_momentum_circle (W : Warp) (J : Opens ℝ) (z : ℝ→Phase) (h : IsOrbit W J z)
    (hJ : (J:Set ℝ).OrdConnected) (hu : ∀ t∈J,energy W (z t)=1/2)
    (hz : ∀ t∈J,(z t).2 1=0) (t₀ : ℝ) (ht₀ : t₀∈J) :
    ∃ ε : ℝ, (ε=1 ∨ ε= -1) ∧ ∀ t∈J,
      (z t).2 0=ε ∧ (z t).1.2=(z t₀).1.2 ∧
      baseRead W (z t).1 (orbitBaseVelocity z t)=planePoint ε 0 ∧
      metric W (z t).1 (orbitBaseVelocity z t) (orbitBaseVelocity z t)=1 ∧
      HasDerivAt (ambient1 ∘ baseProjection ∘ z)
        ((Real.pi/W.X*ε) • quarterTurn ((z t).1.1:Plane)) t := by
  obtain ⟨c,hc⟩:=zero_py_px_const W J z h hJ hz
  have H := unit_energy_equation W (z t₀) (hu t₀ ht₀)
  rw [hc t₀ ht₀,hz t₀ ht₀] at H
  have Hc : c^2=1 := by simpa using H
  have hcSign : c=1 ∨ c= -1 := by
    have Hfact : (c-1)*(c+1)=0 := by nlinarith
    rcases mul_eq_zero.mp Hfact with h|h
    · left; linarith
    · right; linarith
  refine ⟨c,hcSign,fun t ht=>⟨hc t ht,zero_py_y_fixed W J z h hJ hz t₀ t ht₀ ht,
    ?_,orbit_unit_speed W J z h t ht (hu t ht),?_⟩⟩
  · rw [orbit_base_read W J z h t ht,hamiltonCoords,hc t ht,hz t ht]
    simp
  · rw [← hc t ht]
    exact orbit_x_ambient_deriv W J z h t ht

/-- Math Workspace anchor: h-5744f7009c450a18
Original Exercise 20.5: true periodic warped torus Hamiltonian, actual
conserved momentum, energy-allowed region and genuine coordinate-circle
motion for zero conserved momentum. -/
theorem warped_torus_exercise (W : Warp) (J : Opens ℝ) (z : ℝ→Phase) (h : IsOrbit W J z)
    (hJ : (J:Set ℝ).OrdConnected) (hu : ∀ t∈J,energy W (z t)=1/2) :
    (∀ p : Phase, energy W p=metric W p.1 (sharp W p.1 p.2) (sharp W p.1 p.2)/2) ∧
    (∀ p : Phase,∀ v : Tangent PhaseModel p,omega W p ![hamiltonField W p,v]=energyDifferential W p v) ∧
    (∃ ℓ : ℝ, ∀ t∈J,(z t).2 1=ℓ ∧ |ℓ|≤aValue W (z t).1) ∧
    ((∀ t∈J,(z t).2 1=0) → ∀ t₀∈J, ∃ ε : ℝ,(ε=1 ∨ ε= -1) ∧ ∀ t∈J,
      (z t).2 0=ε ∧ (z t).1.2=(z t₀).1.2 ∧
      baseRead W (z t).1 (orbitBaseVelocity z t)=planePoint ε 0 ∧
      metric W (z t).1 (orbitBaseVelocity z t) (orbitBaseVelocity z t)=1) := by
  refine ⟨energy_from_metric W,hamilton_equation W,unit_orbit_allowed W J z h hJ hu,?_⟩
  intro hz t₀ ht₀
  obtain ⟨ε,he,H⟩:=zero_momentum_circle W J z h hJ hu hz t₀ ht₀
  exact ⟨ε,he,fun t ht=>⟨(H t ht).1,(H t ht).2.1,(H t ht).2.2.1,(H t ht).2.2.2.1⟩⟩

end
end MathLibrary.DifferentialGeometry.WarpedTorusHamilton
