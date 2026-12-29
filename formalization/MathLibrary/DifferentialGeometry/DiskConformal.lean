import MathLibrary.DifferentialGeometry.ConformalCurvature
import MathLibrary.DifferentialGeometry.DiskReadout
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace MathLibrary.DifferentialGeometry.DiskConformal
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module Matrix MeasureTheory
open scoped Topology ContDiff BigOperators Real InnerProductSpace Matrix ENNReal
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.SectionalCurvature
open MathLibrary.DifferentialGeometry.FlatJacobi
open MathLibrary.DifferentialGeometry.VariationCurvature (targetCoordinate targetCoordinate_partial)
open MathLibrary.DifferentialGeometry.ConformalCurvature
open MathLibrary.DifferentialGeometry.GeodesicConformalCircle (scaleMetric scale_matrix)
open MathLibrary.DifferentialGeometry.DiskReadout (boundaryMeasure boundary_measure_mass)
open MathLibrary.DifferentialGeometry.DiskFlux (UnitNormal norm_q q_squared)

noncomputable section
local notation "Plane" => Euclidean 2
local notation "U" => flatDomain 2
local notation "P" => ↥U

def point (x : Plane) : P := ⟨x,by simp [flatDomain]⟩

/-- Entire-plane smooth potential, subsequently restricted to the true
closed unit disk, so boundary derivatives are unambiguous. -/
def potential (a : ℝ) : Scalar U :=
  a • (targetCoordinate 0*targetCoordinate 0+targetCoordinate 1*targetCoordinate 1)

def rawPotential (a : ℝ) (x : Plane) : ℝ := a*(x 0^2+x 1^2)

theorem potential_read (a : ℝ) (p : P) : potential a p=rawPotential a (p:Plane) := by
  change a*((p:Plane) 0*(p:Plane) 0+(p:Plane) 1*(p:Plane) 1)=_
  simp only [rawPotential,pow_two]

theorem first_partial (a : ℝ) (i : Fin 2) :
    partialD i (potential a)=(2*a) • targetCoordinate i := by
  rw [potential,partial_smul,partial_add,partial_mul,partial_mul,
    targetCoordinate_partial,targetCoordinate_partial]
  apply ContMDiffMap.ext
  intro p
  fin_cases i <;> simp [ContMDiffMap.coe_smul,smul_eq_mul] <;> ring

theorem second_partial (a : ℝ) (i : Fin 2) :
    partialD i (partialD i (potential a))=(2*a) • 1 := by
  rw [first_partial,partial_smul,targetCoordinate_partial,if_pos rfl]

theorem laplace_potential (a : ℝ) : laplace (potential a)=(4*a) • 1 := by
  rw [laplace,second_partial,second_partial]
  apply ContMDiffMap.ext
  intro p
  simp [ContMDiffMap.coe_smul,smul_eq_mul]
  ring

def diskMetric (a : ℝ) : Metric U :=
  scaleMetric (flatMetric 2) (conformalWeight (potential a)) (conformalWeight_pos (potential a))

theorem disk_conformal (a : ℝ) : IsConformal (diskMetric a) (potential a) := by
  intro i j
  rw [diskMetric,scale_matrix,metricMatrix_apply,flat_metric_coeff]
  split_ifs <;> simp

def curvature (a : ℝ) (x : Plane) : ℝ :=
  sectionalCurvature (diskMetric a) (point x) (wholeSection (point x) rfl)

theorem weight_read (a : ℝ) (x : Plane) :
    conformalWeight (potential a) (point x)=Real.exp (2*rawPotential a x) := by
  change Real.exp (2*potential a (point x))=_
  rw [potential_read]
  rfl

theorem curvature_actual (a : ℝ) (x : Plane) :
    curvature a x= -(4*a)/Real.exp (2*rawPotential a x) := by
  rw [curvature,conformal_gauss_curvature (diskMetric a) (potential a) (disk_conformal a),
    laplace_potential,weight_read]
  simp [ContMDiffMap.coe_smul,smul_eq_mul]

/-- The true coordinate Gram matrix evaluated on the actual tangent
basis; the prior metric is the Euclidean unit matrix. -/
def gram (a : ℝ) (x : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  (metricMatrix (diskMetric a)).map (ContMDiffMap.evalRingHom (point x))

theorem gram_identity_scaled (a : ℝ) (x : Plane) :
    gram a x=Matrix.diagonal (fun _=>Real.exp (2*rawPotential a x)) := by
  ext i j
  rw [gram,Matrix.map_apply,Matrix.diagonal_apply]
  change metricMatrix (diskMetric a) i j (point x)=_
  rw [disk_conformal a i j]
  split_ifs <;> simp [weight_read]

/-- Actual Riemannian area density √det(g_ij) relative to the true
Euclidean area, calculated rather than preassigned. -/
def areaDensity (a : ℝ) (x : Plane) : ℝ := Real.sqrt (gram a x).det

theorem area_density (a : ℝ) (x : Plane) :
    areaDensity a x=Real.exp (2*rawPotential a x) := by
  rw [areaDensity,gram_identity_scaled,Matrix.det_diagonal,Fin.prod_univ_two,
    ←sq,Real.sqrt_sq (Real.exp_pos _).le]

theorem curvature_density (a : ℝ) (x : Plane) :
    curvature a x*areaDensity a x= -4*a := by
  rw [curvature_actual,area_density]
  field_simp [(Real.exp_pos _).ne']

theorem area_density_continuous (a : ℝ) : Continuous (areaDensity a) := by
  have H : areaDensity a=fun x=>Real.exp (2*rawPotential a x) := funext (area_density a)
  rw [H]
  unfold rawPotential
  fun_prop

/-- Euclidean closed disk and its actual Riemannian area measure. -/
def disk : Set Plane := Metric.closedBall 0 1
def diskVolume : Measure Plane := (volume : Measure Plane).restrict disk

def areaMeasure (a : ℝ) : Measure Plane :=
  diskVolume.withDensity (fun x=>ENNReal.ofReal (areaDensity a x))

def totalCurvature (a : ℝ) : ℝ := ∫ x, curvature a x ∂areaMeasure a

theorem disk_area : diskVolume.real univ=Real.pi := by
  rw [diskVolume,measureReal_restrict_apply_univ,measureReal_def,disk,
    EuclideanSpace.volume_closedBall_fin_two]
  simp [ENNReal.toReal_ofReal Real.pi_pos.le]

theorem total_curvature_integral (a : ℝ) : totalCurvature a= -4*Real.pi*a := by
  rw [totalCurvature,areaMeasure,
    integral_withDensity_eq_integral_toReal_smul]
  · have H : (fun x : Plane => (ENNReal.ofReal (areaDensity a x)).toReal • curvature a x)=
      fun _ => -4*a := by
      funext x
      rw [ENNReal.toReal_ofReal (by rw [area_density]; positivity),smul_eq_mul,mul_comm,curvature_density]
    rw [H,integral_const,disk_area,smul_eq_mul]
    ring
  · exact (area_density_continuous a).measurable.ennreal_ofReal
  · exact Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top

/-- The actual ambient derivative, in every direction, of the original
smooth potential. This is the Euclidean derivative, not a declared
boundary-normal formula. -/
theorem ambient_derivative (a : ℝ) (x v : Plane) :
    fderiv ℝ (rawPotential a) x v=2*a*(x 0*v 0+x 1*v 1) := by
  have H₀ := ((EuclideanSpace.proj (0:Fin 2) : Plane→L[ℝ]ℝ).hasFDerivAt (x:=x)).pow 2
  have H₁ := ((EuclideanSpace.proj (1:Fin 2) : Plane→L[ℝ]ℝ).hasFDerivAt (x:=x)).pow 2
  have H := (H₀.add H₁).const_mul a
  change HasFDerivAt (rawPotential a) _ x at H
  rw [H.fderiv]
  simp [ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

/-- The unit boundary is its actual Euclidean unit-normal circle, with
the outward direction equal to the unit radial vector itself. -/
theorem outward_unit (q : UnitNormal) : ‖(q:Plane)‖=1 := norm_q q

/-- Every actual differentiable circle curve has velocity orthogonal to
the unit radial vector. Thus the outward-tested vector really is normal
to the actual boundary, not merely a direction along an arbitrary ray. -/
theorem outward_orthogonal (q : UnitNormal) (γ : ℝ→Plane) (v : Plane)
    (h0 : γ 0=(q:Plane)) (hd : HasDerivAt γ v 0)
    (hγ : ∀ᶠ t in 𝓝 (0:ℝ),γ t∈Metric.sphere (0:Plane) 1) :
    inner ℝ (q:Plane) v=0 := by
  have H : (fun _ : ℝ=> (1:ℝ))=ᶠ[𝓝 (0:ℝ)] fun t=>‖γ t‖^2 := by
    filter_upwards [hγ] with t ht
    have h := Metric.mem_sphere.mp ht
    rw [dist_zero_right] at h
    rw [h,one_pow]
  have hh := (hd.norm_sq.congr_of_eventuallyEq H).unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  rw [h0] at hh
  linarith

theorem outward_leaves_disk (q : UnitNormal) (t : ℝ) (ht : 0<t) :
    (q:Plane)+t • (q:Plane)∉disk := by
  have H : (q:Plane)+t • (q:Plane)=(1+t) • (q:Plane) := by rw [add_smul,one_smul]
  rw [H,disk,Metric.mem_closedBall,dist_zero_right,norm_smul,outward_unit,Real.norm_eq_abs,
    abs_of_pos (by linarith : 0<1+t),mul_one]
  linarith

theorem inward_enters_disk (q : UnitNormal) (t : ℝ) (ht : 0<t) (hlt : t<1) :
    (q:Plane)-t • (q:Plane)∈Metric.ball (0:Plane) 1 := by
  have H : (q:Plane)-t • (q:Plane)=(1-t) • (q:Plane) := by rw [sub_smul,one_smul]
  rw [H,Metric.mem_ball,dist_zero_right,norm_smul,outward_unit,Real.norm_eq_abs,
    abs_of_pos (by linarith : 0<1-t),mul_one]
  linarith

def normalDerivative (a : ℝ) (q : UnitNormal) : ℝ :=
  fderiv ℝ (rawPotential a) (q:Plane) (q:Plane)

theorem outward_derivative (a : ℝ) (q : UnitNormal) : normalDerivative a q=2*a := by
  rw [normalDerivative,ambient_derivative]
  have h := q_squared q
  rw [pow_two,pow_two] at h
  rw [h,mul_one]

theorem outward_radial_curve_derivative (a : ℝ) (q : UnitNormal) :
    HasDerivAt (fun t : ℝ=>rawPotential a ((1+t) • (q:Plane))) (2*a) 0 := by
  have H : HasDerivAt (fun t : ℝ=>(1+t) • (q:Plane)) (q:Plane) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_add (1:ℝ)).smul_const (q:Plane))
  have hs : DifferentiableAt ℝ (rawPotential a) (q:Plane) := by unfold rawPotential; fun_prop
  have hs' : HasFDerivAt (rawPotential a) (fderiv ℝ (rawPotential a) (q:Plane)) ((1+0:ℝ) • (q:Plane)) := by
    simpa using hs.hasFDerivAt
  have hd := hs'.comp_hasDerivAt 0 H
  change HasDerivAt (fun t : ℝ=>rawPotential a ((1+t) • (q:Plane))) (normalDerivative a q) 0 at hd
  rwa [outward_derivative] at hd

/-- Actual arclength on the circle; this is independent of the
Riemannian disk-area calculation. -/
def outwardFlux (a : ℝ) : ℝ := ∫ q,normalDerivative a q ∂boundaryMeasure 1

theorem outward_flux_integral (a : ℝ) : outwardFlux a=4*Real.pi*a := by
  rw [outwardFlux,show normalDerivative a=(fun _ : UnitNormal=>2*a) from funext (outward_derivative a),
    integral_const,boundary_measure_mass 1 one_pos,smul_eq_mul]
  ring

/-- Math Workspace anchor: h-6294684f499f42aa
Exercise 24.5: actual closed disk, real quadratic potential,
curvature integrated against its true conformal area density, and the
independently computed true circle boundary flux. -/
theorem exercise_24_5 (a : ℝ) :
    (∀ x : Plane,curvature a x*areaDensity a x= -4*a) ∧
    totalCurvature a= -4*Real.pi*a ∧
    (∀ q : UnitNormal,normalDerivative a q=2*a) ∧
    outwardFlux a=4*Real.pi*a ∧
    totalCurvature a= -outwardFlux a ∧
    (a≠0 → outwardFlux a≠0 ∧ totalCurvature a≠0) := by
  refine ⟨curvature_density a,total_curvature_integral a,outward_derivative a,outward_flux_integral a,?_,?_⟩
  · rw [total_curvature_integral,outward_flux_integral]
    ring
  · intro ha
    rw [outward_flux_integral,total_curvature_integral]
    exact ⟨mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) ha,
      mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) ha⟩

end
end MathLibrary.DifferentialGeometry.DiskConformal
