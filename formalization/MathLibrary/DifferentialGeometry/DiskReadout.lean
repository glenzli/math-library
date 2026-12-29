import MathLibrary.DifferentialGeometry.DiskFlux
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace MathLibrary.DifferentialGeometry.DiskReadout
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace Real ENNReal
open MathLibrary.DifferentialGeometry.DiskFlux
open MathLibrary.DifferentialGeometry.CircleMetrics (RadiusCircle normalized normalized_injective circleParam circleParam_coe normalized_param quarterTurn)
open MathLibrary.DifferentialGeometry.OneFormPullback (planePoint)
open MathLibrary.DifferentialGeometry.CotangentOneForms (planeSingle)
open MathLibrary.DifferentialGeometry.FlatTorusCut (planePoint_norm_sq)

noncomputable section
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "lo" => (-(Real.pi/2))
local notation "hi" => (Real.pi/2)

/-- An actual parametrization of the unit circle, with each representative in
(-π,π]. Its boundary arc point is x=R q. -/
def normalParam (φ : ℝ) : UnitNormal := ⟨(circleParam 1 φ : Plane),by
  rw [Metric.mem_sphere,dist_zero_right,circleParam_coe]
  have H := planePoint_norm_sq (1*Real.cos φ) (1*Real.sin φ)
  nlinarith [Real.sin_sq_add_cos_sq φ,norm_nonneg (planePoint (1*Real.cos φ) (1*Real.sin φ))]⟩

theorem normalParam_read (φ : ℝ) : (normalParam φ : Plane)=planePoint (Real.cos φ) (Real.sin φ) := by
  change (circleParam 1 φ : Plane)=_
  rw [circleParam_coe,one_mul,one_mul]

theorem normalParam_continuous : Continuous normalParam := by
  have H : Continuous (fun φ : ℝ => planePoint (Real.cos φ) (Real.sin φ)) := by
    unfold planePoint
    fun_prop
  apply Continuous.subtype_mk
  change Continuous (fun φ : ℝ => (normalParam φ : Plane))
  simpa only [normalParam_read] using H

theorem normalParam_onto : Set.SurjOn normalParam (Ioc (-Real.pi) Real.pi) univ := by
  intro q _
  let p : RadiusCircle 1 := ⟨(q:Plane),by simpa using q_squared q⟩
  let φ := Complex.arg (normalized 1 p : ℂ)
  have hφ : φ∈Ioc (-Real.pi) Real.pi := ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
  have h : circleParam 1 φ=p := normalized_injective 1 (by rw [normalized_param,Circle.exp_arg])
  refine ⟨φ,hφ,?_⟩
  apply Subtype.ext
  change (circleParam 1 φ : Plane)=(q:Plane)
  rw [h]

theorem normalParam_injective : Set.InjOn normalParam (Ioc (-Real.pi) Real.pi) := by
  intro φ hφ ψ hψ H
  have HH := congrArg (fun q : UnitNormal => (q:Plane)) H
  have Hc : circleParam 1 φ=circleParam 1 ψ := Subtype.ext HH
  have He := congrArg (normalized 1) Hc
  rw [normalized_param,normalized_param,Circle.exp_eq_exp] at He
  obtain ⟨k,hk⟩ := He
  have h0 : k=0 := by
    by_contra Hn
    rcases lt_or_gt_of_ne Hn with Hk|Hk
    · have Hk' : (k:ℝ)≤-1 := by exact_mod_cast (show k≤-1 by omega)
      nlinarith [mul_nonneg (by linarith : 0≤-1-(k:ℝ)) Real.pi_pos.le,hφ.1,hψ.2]
    · have Hk' : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
      nlinarith [mul_nonneg (by linarith : 0≤(k:ℝ)-1) Real.pi_pos.le,hψ.1,hφ.2]
  simpa [h0] using hk

def physicalParam (R φ : ℝ) : Plane := boundary R (normalParam φ)

theorem physicalParam_read (R φ : ℝ) : physicalParam R φ=planePoint (R*Real.cos φ) (R*Real.sin φ) := by
  rw [physicalParam,boundary,normalParam_read]
  ext i
  fin_cases i <;> simp [planePoint,planeSingle]

theorem physicalParam_deriv (R φ : ℝ) : HasDerivAt (physicalParam R)
    (planePoint (-R*Real.sin φ) (R*Real.cos φ)) φ := by
  have H0 := (((Real.hasDerivAt_cos φ).const_mul R).smul_const (planeSingle 0 1))
  have H1 := (((Real.hasDerivAt_sin φ).const_mul R).smul_const (planeSingle 1 1))
  convert H0.add H1 using 1
  · funext s
    rw [physicalParam_read]
    simp [planePoint,planeSingle]
  · unfold planePoint
    congr 1
    ring

theorem physicalParam_speed (R : ℝ) (hR : 0<R) (φ : ℝ) : ‖deriv (physicalParam R) φ‖=R := by
  rw [(physicalParam_deriv R φ).deriv]
  have H := planePoint_norm_sq (-R*Real.sin φ) (R*Real.cos φ)
  have Htrig := congrArg (fun z : ℝ => z*R^2) (Real.sin_sq_add_cos_sq φ)
  nlinarith [norm_nonneg (planePoint (-R*Real.sin φ) (R*Real.cos φ))]

/-- Actual boundary arclength measure represented on the outward unit normals.
The map is bijective on a true full-turn chart; its radius-R speed is R. -/
def boundaryMeasure (R : ℝ) : Measure UnitNormal :=
  (ENNReal.ofReal R • (volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)).map normalParam

theorem boundary_measure_mass (R : ℝ) (hR : 0<R) : (boundaryMeasure R).real univ=2*Real.pi*R := by
  rw [boundaryMeasure,map_measureReal_apply normalParam_continuous.measurable MeasurableSet.univ,
    preimage_univ,measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal hR.le,
    measureReal_restrict_apply_univ,measureReal_def,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

instance boundaryMeasure_finite (R : ℝ) : IsFiniteMeasure (boundaryMeasure R) := by
  constructor
  rw [boundaryMeasure,Measure.map_apply normalParam_continuous.measurable MeasurableSet.univ,
    preimage_univ,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem boundary_circle_arclength (R : ℝ) (hR : 0<R) :
    (∫ φ in -Real.pi..Real.pi,‖deriv (physicalParam R) φ‖)=(boundaryMeasure R).real univ := by
  simp only [physicalParam_speed R hR,intervalIntegral.integral_const,smul_eq_mul,boundary_measure_mass R hR]
  ring

/-- The actual unnormalized incoming angular flux has density cos θ. -/
def incomingFlux : Measure ℝ := (2:ℝ≥0∞) • angleLaw

theorem incomingFlux_density : incomingFlux =
    ((volume : Measure ℝ).restrict (Ioc lo hi)).withDensity (fun θ => ENNReal.ofReal (Real.cos θ)) := by
  unfold incomingFlux angleLaw
  rw [←withDensity_smul' (2:ℝ≥0∞) (fun θ => ENNReal.ofReal (Real.cos θ/2)) (by norm_num)]
  congr 1
  funext θ
  simp only [Pi.smul_apply,smul_eq_mul]
  have h : (2:ℝ≥0∞)=ENNReal.ofReal 2 := by norm_num
  rw [h,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
  congr 1
  ring

theorem incomingFlux_mass : incomingFlux univ=2 := by
  simp [incomingFlux]

theorem incomingFlux_mass_real : incomingFlux.real univ=2 := by
  rw [measureReal_def,incomingFlux_mass]
  norm_num

instance incomingFlux_finite : IsFiniteMeasure incomingFlux := ⟨by rw [incomingFlux_mass]; norm_num⟩

/-- Actual squared radius integrated with unit-speed time along a true chord. -/
def readout (R : ℝ) (q : UnitNormal) (θ : ℝ) : ℝ :=
  ∫ t in 0..exitTime R θ,‖trajectory R q θ t‖^2

def readoutPolynomial (R θ : ℝ) : ℝ :=
  2*R^3*Real.cos θ-(4/3)*R^3*Real.cos θ^3

theorem readout_poly (R : ℝ) (q : UnitNormal) (θ : ℝ) : readout R q θ=readoutPolynomial R θ := by
  let A := exitTime R θ
  have H : (fun t : ℝ => ‖trajectory R q θ t‖^2) = fun t => (R^2+t^2)-A*t := by
    funext t
    rw [trajectory_squared]
    dsimp [A]
    ring
  have hInt : IntervalIntegrable (fun t : ℝ => R^2+t^2) volume 0 A := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hj : IntervalIntegrable (fun t : ℝ => A*t) volume 0 A := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hk : IntervalIntegrable (fun t : ℝ => t^2) volume 0 A := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hc : IntervalIntegrable (fun _ : ℝ => R^2) volume 0 A := intervalIntegrable_const
  change (∫ t in 0..A,‖trajectory R q θ t‖^2)=_
  rw [H,intervalIntegral.integral_sub hInt hj,intervalIntegral.integral_add hc hk,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_pow,integral_id]
  simp [A,exitTime,readoutPolynomial]
  ring

theorem readout_nonnegative (R : ℝ) (hR : 0<R) (q : UnitNormal) (θ : ℝ) (hθ : θ∈Ioo lo hi) :
    0≤readout R q θ := by
  unfold readout
  exact intervalIntegral.integral_nonneg (actual_chord R hR q θ hθ).1.le (fun _ _ => sq_nonneg _)

theorem readout_interval_integrable (R : ℝ) (q : UnitNormal) (θ : ℝ) :
    IntervalIntegrable (fun t=>‖trajectory R q θ t‖^2) volume 0 (exitTime R θ) := by
  apply Continuous.intervalIntegrable
  unfold trajectory
  fun_prop

theorem incoming_cos_square : (∫ θ in lo..hi,Real.cos θ^2)=Real.pi/2 := by
  rw [integral_cos_sq,Real.cos_pi_div_two,Real.cos_neg,Real.cos_pi_div_two]
  ring

theorem incoming_cos_fourth : (∫ θ in lo..hi,Real.cos θ^4)=3*Real.pi/8 := by
  have H := @integral_cos_pow lo hi 2
  norm_num [Real.cos_pi_div_two,Real.cos_neg,incoming_cos_square] at H
  linarith

theorem weighted_polynomial_integral (R : ℝ) :
    (∫ θ in lo..hi,Real.cos θ*readoutPolynomial R θ)=Real.pi*R^3/2 := by
  have H : (fun θ : ℝ => Real.cos θ*readoutPolynomial R θ) =
      fun θ => 2*R^3*Real.cos θ^2-((4/3)*R^3)*Real.cos θ^4 := by
    funext θ
    unfold readoutPolynomial
    ring
  rw [H,intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,incoming_cos_square,incoming_cos_fourth]
    ring
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop

theorem incoming_readout_integral (R : ℝ) :
    (∫ θ,readoutPolynomial R θ ∂incomingFlux)=Real.pi*R^3/2 := by
  rw [incomingFlux_density,integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun θ : ℝ=>ENNReal.ofReal (Real.cos θ)) by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have H : (∫ θ in Ioc lo hi,(ENNReal.ofReal (Real.cos θ)).toReal • readoutPolynomial R θ) =
      ∫ θ in Ioc lo hi,Real.cos θ*readoutPolynomial R θ := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro θ hθ
    have hc := Real.cos_nonneg_of_mem_Icc ⟨hθ.1.le,hθ.2⟩
    change (ENNReal.ofReal (Real.cos θ)).toReal • readoutPolynomial R θ = Real.cos θ*readoutPolynomial R θ
    rw [ENNReal.toReal_ofReal hc,smul_eq_mul]
  rw [H,←intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),weighted_polynomial_integral]

theorem fixed_entry_mean (R : ℝ) (q : UnitNormal) :
    (∫ θ,readout R q θ ∂angleLaw)=Real.pi*R^3/4 := by
  have H := incoming_readout_integral R
  rw [incomingFlux,integral_smul_measure] at H
  norm_num [smul_eq_mul] at H
  simp only [readout_poly]
  linarith

/-- True joint boundary/arclength and incoming angle law. The boundary
coordinate is the outward unit normal, not an abstract independent variable. -/
def fluxMeasure (R : ℝ) : Measure (UnitNormal × ℝ) :=
  (boundaryMeasure R).prod incomingFlux

instance fluxMeasure_finite (R : ℝ) : IsFiniteMeasure (fluxMeasure R) :=
  inferInstanceAs (IsFiniteMeasure ((boundaryMeasure R).prod incomingFlux))

theorem total_flux_real (R : ℝ) (hR : 0<R) : (fluxMeasure R).real univ=4*Real.pi*R := by
  rw [fluxMeasure,measureReal_def,←univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul,
    ←measureReal_def,←measureReal_def,boundary_measure_mass R hR,incomingFlux_mass_real]
  ring

theorem true_total_readout (R : ℝ) (hR : 0<R) :
    (∫ w,readout R w.1 w.2 ∂fluxMeasure R)=Real.pi^2*R^4 := by
  simp only [readout_poly,fluxMeasure]
  rw [integral_fun_snd,boundary_measure_mass R hR,incoming_readout_integral,smul_eq_mul]
  ring

/-- The true unit direction circle measure, obtained by the Euclidean polar
surface construction rather than by a prescribed algebraic constant. -/
def directionSurface : Measure UnitNormal := (volume : Measure Plane).toSphere

theorem disk_area (R : ℝ) (hR : 0<R) : (volume : Measure Plane).real (Metric.ball 0 R)=Real.pi*R^2 := by
  rw [measureReal_def,EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR.le,ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

theorem unit_direction_mass : directionSurface.real univ=2*Real.pi := by
  rw [directionSurface,Measure.toSphere_real_apply_univ,finrank_euclideanSpace_fin,disk_area 1 one_pos]
  norm_num

def radialCut (R : ℝ) : ℝ→ℝ := (Iio R).indicator (fun r=>r^2)

theorem radialCut_pullback (R : ℝ) (x : Plane) : radialCut R ‖x‖=(Metric.ball (0:Plane) R).indicator (fun p=>‖p‖^2) x := by
  unfold radialCut
  by_cases h : ‖x‖<R
  · rw [indicator_of_mem (show ‖x‖∈Iio R from h),indicator_of_mem (by simpa [Metric.mem_ball,dist_zero_right] using h)]
  · rw [indicator_of_notMem (show ‖x‖∉Iio R from h),indicator_of_notMem (by simpa [Metric.mem_ball,dist_zero_right] using h)]

theorem radial_integral (R : ℝ) (hR : 0<R) :
    (∫ r in Ioi (0:ℝ), r*radialCut R r) = R^4/4 := by
  have H : (fun r : ℝ=>r*radialCut R r) = (Iio R).indicator (fun r=>r^3) := by
    funext r
    by_cases h : r<R
    · rw [radialCut,indicator_of_mem (show r∈Iio R from h),indicator_of_mem (show r∈Iio R from h)]; ring
    · rw [radialCut,indicator_of_notMem (show r∉Iio R from h),indicator_of_notMem (show r∉Iio R from h),mul_zero]
  rw [H,setIntegral_indicator measurableSet_Iio]
  have hInter : Ioi (0:ℝ)∩Iio R=Ioo 0 R := rfl
  rw [hInter,setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := (volume:Measure ℝ))),
    ←intervalIntegral.integral_of_le hR.le,integral_pow]
  norm_num

theorem disk_moment (R : ℝ) (hR : 0<R) :
    (∫ x in Metric.ball (0:Plane) R,‖x‖^2)=Real.pi*R^4/2 := by
  have H := integral_fun_norm_addHaar (volume : Measure Plane) (radialCut R)
  simp only [radialCut_pullback,finrank_euclideanSpace_fin,disk_area 1 one_pos] at H
  rw [integral_indicator Metric.isOpen_ball.measurableSet] at H
  simp only [Nat.reduceSub,pow_one,one_pow,mul_one,nsmul_eq_mul,smul_eq_mul] at H
  rw [radial_integral R hR] at H
  linarith

/-- True Liouville product measure on Euclidean (base point, unit vector). -/
instance directionSurface_finite : IsFiniteMeasure directionSurface := inferInstanceAs (IsFiniteMeasure ((volume : Measure Plane).toSphere))

def interiorLiouville (R : ℝ) : Measure (Plane × UnitNormal) :=
  ((volume : Measure Plane).restrict (Metric.ball 0 R)).prod directionSurface

theorem true_interior_moment (R : ℝ) (hR : 0<R) :
    (∫ w,‖w.1‖^2 ∂interiorLiouville R)=Real.pi^2*R^4 := by
  rw [interiorLiouville,integral_fun_fst (fun x : Plane=>‖x‖^2),unit_direction_mass,disk_moment R hR,smul_eq_mul]
  ring

/-- Verify the original Santaló identity for this specified integrand by
independent computation on the actual two spaces. No general Santaló theorem
or Liouville-invariance consequence is assumed. -/
theorem disk_santalo_moment (R : ℝ) (hR : 0<R) :
    (∫ w,readout R w.1 w.2 ∂fluxMeasure R)=(∫ w,‖w.1‖^2 ∂interiorLiouville R) := by
  rw [true_total_readout R hR,true_interior_moment R hR]

def meanChordReadout (R : ℝ) : ℝ :=
  (∫ w,readout R w.1 w.2 ∂fluxMeasure R)/(fluxMeasure R).real univ

def meanUniformPointReadout (R : ℝ) : ℝ :=
  (∫ x in Metric.ball (0:Plane) R,‖x‖^2)/(volume : Measure Plane).real (Metric.ball 0 R)

theorem flux_mean_readout (R : ℝ) (hR : 0<R) : meanChordReadout R=Real.pi*R^3/4 := by
  rw [meanChordReadout,true_total_readout R hR,total_flux_real R hR]
  field_simp [Real.pi_ne_zero,hR.ne']

theorem point_mean_readout (R : ℝ) (hR : 0<R) : meanUniformPointReadout R=R^2/2 := by
  rw [meanUniformPointReadout,disk_moment R hR,disk_area R hR]
  field_simp [Real.pi_ne_zero,hR.ne']

/-- Normalized mean true arc length from the very same boundary flux. -/
def meanFluxLength (R : ℝ) : ℝ :=
  (∫ w,exitTime R w.2 ∂fluxMeasure R)/(fluxMeasure R).real univ

theorem mean_flux_length (R : ℝ) (hR : 0<R) : meanFluxLength R=Real.pi*R/2 := by
  rw [meanFluxLength,total_flux_real R hR,fluxMeasure,integral_fun_snd,boundary_measure_mass R hR,
    incomingFlux,integral_smul_measure,mean_actual_exit_time R hR,smul_eq_mul,smul_eq_mul]
  norm_num
  field_simp [Real.pi_ne_zero,hR.ne']
  ring

/-- Probability laws normalized from the genuine finite geometric measures,
not merely a ratio of prescribed numerical formulas. -/
def fluxProbability (R : ℝ) : Measure (UnitNormal × ℝ) :=
  ENNReal.ofReal (1/(4*Real.pi*R)) • fluxMeasure R

def pointProbability (R : ℝ) : Measure Plane :=
  ENNReal.ofReal (1/(Real.pi*R^2)) • (volume : Measure Plane).restrict (Metric.ball 0 R)

theorem fluxProbability_mass (R : ℝ) (hR : 0<R) : fluxProbability R univ=1 := by
  have hM : fluxMeasure R univ=ENNReal.ofReal (4*Real.pi*R) := by
    rw [←total_flux_real R hR,ofReal_measureReal]
  rw [fluxProbability,Measure.smul_apply,smul_eq_mul,hM,←ENNReal.ofReal_mul (by positivity)]
  have h : 1/(4*Real.pi*R)*(4*Real.pi*R)=1 := by field_simp [Real.pi_ne_zero,hR.ne']
  rw [h,ENNReal.ofReal_one]

theorem pointProbability_mass (R : ℝ) (hR : 0<R) : pointProbability R univ=1 := by
  have H : (volume : Measure Plane) (Metric.ball 0 R)=ENNReal.ofReal (Real.pi*R^2) := by
    rw [←disk_area R hR,ofReal_measureReal]
  rw [pointProbability,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter,H,
    ←ENNReal.ofReal_mul (by positivity)]
  have h : 1/(Real.pi*R^2)*(Real.pi*R^2)=1 := by field_simp [Real.pi_ne_zero,hR.ne']
  rw [h,ENNReal.ofReal_one]

theorem fluxProbability_mean (R : ℝ) (hR : 0<R) :
    (∫ w,readout R w.1 w.2 ∂fluxProbability R)=meanChordReadout R := by
  rw [fluxProbability,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    meanChordReadout,total_flux_real R hR]
  ring

theorem pointProbability_mean (R : ℝ) (hR : 0<R) :
    (∫ x,‖x‖^2 ∂pointProbability R)=meanUniformPointReadout R := by
  rw [pointProbability,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    meanUniformPointReadout,disk_area R hR]
  ring

theorem fluxProbability_true_mean_length (R : ℝ) (hR : 0<R) :
    (∫ w,(∫ t in 0..exitTime R w.2,‖deriv (trajectory R w.1 w.2) t‖) ∂fluxProbability R)=meanFluxLength R := by
  have H (q : UnitNormal) (θ : ℝ) : (∫ t in 0..exitTime R θ,‖deriv (trajectory R q θ) t‖)=exitTime R θ := by
    have h (t : ℝ) : ‖deriv (trajectory R q θ) t‖=1 := by rw [(trajectory_derivative R q θ t).deriv,direction_unit]
    simp only [h,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
  simp only [H,fluxProbability,integral_smul_measure,ENNReal.toReal_ofReal (by positivity : 0≤1/(4*Real.pi*R)),smul_eq_mul]
  rw [meanFluxLength,total_flux_real R hR]
  ring

theorem length_correction (R : ℝ) (hR : 0<R) :
    meanChordReadout R / meanFluxLength R=meanUniformPointReadout R := by
  rw [flux_mean_readout R hR,mean_flux_length R hR,point_mean_readout R hR]
  field_simp [Real.pi_ne_zero,hR.ne']
  ring

/-- Math Workspace anchor: h-e68b89d929632d98
Actual disk line-integrated squared-radius and independently computed interior
Liouville moment, with both normalized sampling laws and their precise length
correction. -/
theorem exercise_21_5 (R : ℝ) (hR : 0<R) :
    (∫ w,readout R w.1 w.2 ∂fluxMeasure R)=(∫ w,‖w.1‖^2 ∂interiorLiouville R) ∧
    (∫ w,‖w.1‖^2 ∂interiorLiouville R)=Real.pi^2*R^4 ∧
    (fluxMeasure R).real univ=4*Real.pi*R ∧
    meanChordReadout R=Real.pi*R^3/4 ∧
    meanUniformPointReadout R=R^2/2 ∧
    meanFluxLength R=Real.pi*R/2 ∧
    meanChordReadout R/meanFluxLength R=meanUniformPointReadout R :=
  ⟨disk_santalo_moment R hR,true_interior_moment R hR,total_flux_real R hR,
    flux_mean_readout R hR,point_mean_readout R hR,mean_flux_length R hR,length_correction R hR⟩

end
end MathLibrary.DifferentialGeometry.DiskReadout
