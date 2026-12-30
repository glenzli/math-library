import MathLibrary.DifferentialGeometry.SphereCircleTube
import MathLibrary.DifferentialGeometry.BoundaryGeodesicCurvature
import MathLibrary.DifferentialGeometry.FlatTorusCut

namespace MathLibrary.DifferentialGeometry.DoubleCircleTube
open Set MeasureTheory Metric Matrix Module
open scoped BigOperators Topology InnerProductSpace RealInnerProductSpace

noncomputable section
open MathLibrary.DifferentialGeometry.FiberMoment
  (E omega mass ballMeasure actual_mass first_moment mixed_moment onBall_integrable)
open MathLibrary.DifferentialGeometry.DoubleSphereTube (omega_two)
open MathLibrary.DifferentialGeometry.SphereCircleTube
  (circle_closest scalarDisk disk_meas disk_bounds disk_positive diskIndicator
    inner_real_radial coordinates coordinates_preserving normalCenter disk_translate
    CircleRadius circleShape circle_shape_actual circleMeasure circleUnitMeasure circle_length
    circleRadiusMap circleRadiusMap_continuous)
abbrev P := E 1
abbrev Ambient := WithLp 2 (P×P)

def circleProduct (R r : ℝ) : Set Ambient :=
  {p|p.fst∈Metric.sphere (0:P) R ∧ p.snd∈Metric.sphere (0:P) r}

def trueTube (R r e : ℝ) : Set Ambient := {p|infDist p (circleProduct R r)<e}

theorem distance_sq (p : Ambient) {R r : ℝ} (hR : 0<R) (hr : 0<r) :
    infDist p (circleProduct R r)^2=(‖p.fst‖-R)^2+(‖p.snd‖-r)^2 := by
  obtain ⟨u,hu,huD⟩ := circle_closest p.fst hR
  obtain ⟨v,hv,hvD⟩ := circle_closest p.snd hr
  let q : Ambient := WithLp.toLp 2 (u,v)
  have hq : q∈circleProduct R r := ⟨hu,hv⟩
  have Hdist (y : Ambient) : dist p y^2=dist p.fst y.fst^2+dist p.snd y.snd^2 := by
    rw [dist_eq_norm,WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have hv' : dist p q^2=(‖p.fst‖-R)^2+(‖p.snd‖-r)^2 := by
    rw [Hdist]
    change dist p.fst u^2+dist p.snd v^2=_
    rw [huD,hvD,sq_abs,sq_abs]
  have heq : infDist p (circleProduct R r)=dist p q := by
    refine le_antisymm (infDist_le_dist_of_mem hq) ?_
    apply (le_infDist ⟨q,hq⟩).mpr
    intro y hy
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    rw [hv',Hdist]
    have A := abs_dist_sub_le p.fst y.fst (0:P)
    have B := abs_dist_sub_le p.snd y.snd (0:P)
    rw [Metric.mem_sphere.mp hy.1,dist_zero_right] at A
    rw [Metric.mem_sphere.mp hy.2,dist_zero_right] at B
    have HA := (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mpr A
    have HB := (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mpr B
    rw [sq_abs] at HA HB
    linarith
  rw [heq,hv']

def tubeRegion (R r e : ℝ) : Set (P×P) :=
  {p|(‖p.1‖,‖p.2‖)∈scalarDisk R r e}

theorem tube_eq {R r e : ℝ} (hR : 0<R) (hr : 0<r) (he : 0<e) :
    trueTube R r e=(WithLp.ofLp : Ambient→P×P) ⁻¹' tubeRegion R r e := by
  ext p
  change infDist p (circleProduct R r)<e ↔ (‖p.fst‖-R)^2+(‖p.snd‖-r)^2<e^2
  rw [←distance_sq p hR hr,sq_lt_sq₀ infDist_nonneg he.le]

theorem region_meas (R r e : ℝ) : MeasurableSet (tubeRegion R r e) := by
  have H : Continuous (fun p : P×P=>(‖p.1‖-R)^2+(‖p.2‖-r)^2) := by fun_prop
  exact (isOpen_lt H continuous_const).measurableSet

theorem tube_projection_nonzero {R r e : ℝ} (he : 0<e) (hR : e<R) (hr : e<r)
    {p : Ambient} (hp : p∈trueTube R r e) : p.fst≠0 ∧ p.snd≠0 := by
  rw [tube_eq (he.trans hR) (he.trans hr) he] at hp
  have H := disk_positive he hR hr (show (‖p.fst‖,‖p.snd‖)∈scalarDisk R r e from hp)
  exact ⟨norm_pos_iff.mp H.1,norm_pos_iff.mp H.2⟩

theorem region_finite {R r e : ℝ} (he : 0<e) :
    (volume.prod volume : Measure (P×P)) (tubeRegion R r e)≠⊤ := by
  have H : tubeRegion R r e⊆Metric.ball (0:P) (R+e) ×ˢ Metric.ball (0:P) (r+e) := by
    intro p hp
    obtain ⟨ha,hb⟩ := disk_bounds he (show (‖p.1‖,‖p.2‖)∈scalarDisk R r e from hp)
    exact ⟨by rw [Metric.mem_ball,dist_zero_right]; linarith [(abs_lt.mp ha).2],
      by rw [Metric.mem_ball,dist_zero_right]; linarith [(abs_lt.mp hb).2]⟩
  apply ne_of_lt
  calc
    _ ≤ (volume.prod volume : Measure (P×P)) (Metric.ball (0:P) (R+e) ×ˢ Metric.ball (0:P) (r+e)) :=
      measure_mono H
    _ < ⊤ := by rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top

def radialWeight (R r e : ℝ) : ℝ×ℝ→ℝ :=
  (scalarDisk R r e).indicator (fun p=>p.1*p.2)

theorem radialWeight_read (R r e t s : ℝ) :
    radialWeight R r e (t,s)=t*s*diskIndicator R r e t s := by
  by_cases H : (t,s)∈scalarDisk R r e
  · simp [radialWeight,diskIndicator,indicator_of_mem H]
  · simp [radialWeight,diskIndicator,indicator_of_notMem H]

theorem radialWeight_integrable {R r e : ℝ} (he : 0<e) :
    Integrable (radialWeight R r e) (volume.prod volume) := by
  rw [radialWeight,integrable_indicator_iff (disk_meas R r e)]
  have HC : Continuous (fun p : ℝ×ℝ=>p.1*p.2) := by fun_prop
  have HS : scalarDisk R r e⊆Icc (R-e) (R+e) ×ˢ Icc (r-e) (r+e) := by
    intro p hp
    obtain ⟨ha,hb⟩ := disk_bounds he hp
    exact ⟨⟨by linarith [(abs_lt.mp ha).1],by linarith [(abs_lt.mp ha).2]⟩,
      ⟨by linarith [(abs_lt.mp hb).1],by linarith [(abs_lt.mp hb).2]⟩⟩
  exact (HC.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set HS

theorem product_radial {R r e : ℝ} (he : 0<e) (hR : e<R) (hr : e<r) :
    (volume : Measure Ambient).real (trueTube R r e)=4*Real.pi^2*
      (∫ p : ℝ×ℝ,radialWeight R r e p) := by
  have H := (WithLp.volume_preserving_ofLp P P).measure_preimage
    (region_meas R r e).nullMeasurableSet
  rw [←tube_eq (he.trans hR) (he.trans hr) he] at H
  have hInt : Integrable ((tubeRegion R r e).indicator (fun _ : P×P=>(1:ℝ)))
      (volume.prod volume) := by
    rw [integrable_indicator_iff (region_meas R r e)]
    exact integrableOn_const (region_finite he)
  have HF := integral_prod _ hInt
  rw [integral_indicator (region_meas R r e),integral_const,smul_eq_mul,mul_one,
    measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,←measureReal_def] at HF
  have hF (x : P) (y : P) :
      (tubeRegion R r e).indicator (fun _ : P×P=>(1:ℝ)) (x,y)=
        diskIndicator R r e ‖x‖ ‖y‖ := by
    by_cases h : (‖x‖,‖y‖)∈scalarDisk R r e
    · rw [indicator_of_mem (show (x,y)∈tubeRegion R r e from h),diskIndicator,indicator_of_mem h]
    · rw [indicator_of_notMem (show (x,y)∉tubeRegion R r e from h),diskIndicator,indicator_of_notMem h]
  simp_rw [hF,inner_real_radial] at HF
  rw [measureReal_def,H,←measureReal_def]
  change (volume.prod volume : Measure (P×P)).real (tubeRegion R r e)=_
  rw [HF]
  have HG := integral_fun_norm_addHaar (volume : Measure P)
    (fun t=> 2*Real.pi*(∫ s in Ioi (0:ℝ),s*diskIndicator R r e t s))
  simp only [finrank_euclideanSpace_fin,Nat.reduceAdd,Nat.reduceSub,nsmul_eq_mul,smul_eq_mul,pow_one] at HG
  change (∫ x : P,2*Real.pi*(∫ s in Ioi (0:ℝ),s*diskIndicator R r e ‖x‖ s))=
    (2:ℝ)*(omega 1*(∫ t in Ioi (0:ℝ),t*(2*Real.pi*(∫ s in Ioi (0:ℝ),s*diskIndicator R r e t s)))) at HG
  rw [HG,omega_two]
  have hcomm : (∫ t in Ioi (0:ℝ),t*(2*Real.pi*(∫ s in Ioi (0:ℝ),s*diskIndicator R r e t s)))=
      2*Real.pi*(∫ t in Ioi (0:ℝ),∫ s in Ioi (0:ℝ),radialWeight R r e (t,s)) := by
    calc
      _ = ∫ t in Ioi (0:ℝ),2*Real.pi*(∫ s in Ioi (0:ℝ),radialWeight R r e (t,s)) := by
        apply integral_congr_ae
        filter_upwards [] with t
        have HT : (∫ s in Ioi (0:ℝ),radialWeight R r e (t,s))=
            t*(∫ s in Ioi (0:ℝ),s*diskIndicator R r e t s) := by
          rw [←integral_const_mul]
          apply integral_congr_ae
          filter_upwards [] with s
          rw [radialWeight_read]
          ring
        rw [HT]
        ring
      _ = _ := integral_const_mul _ _
  rw [hcomm]
  have hi (t : ℝ) : (∫ s in Ioi (0:ℝ),radialWeight R r e (t,s))=
      ∫ s,radialWeight R r e (t,s) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs
    rw [radialWeight,indicator_of_notMem]
    intro H
    exact hs (disk_positive he hR hr H).2
  simp_rw [hi]
  have ho : (∫ t in Ioi (0:ℝ),∫ s,radialWeight R r e (t,s))=
      ∫ t,∫ s,radialWeight R r e (t,s) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have H : (fun s=>radialWeight R r e (t,s))=(fun _ : ℝ=>0) := by
      funext s
      rw [radialWeight,indicator_of_notMem]
      intro h
      exact ht (disk_positive he hR hr h).1
    rw [H,integral_zero]
  rw [ho,←integral_prod _ (radialWeight_integrable he)]
  change _=4*Real.pi^2*(∫ p : ℝ×ℝ,radialWeight R r e p ∂volume.prod volume)
  ring

def density (R r : ℝ) (z : P) : ℝ := (1+z 0/R)*(1+z 1/r)

theorem weighted_disk {R r e : ℝ} (hR : 0<R) (hr : 0<r) (he : 0<e) :
    (∫ p : ℝ×ℝ,radialWeight R r e p)=
      R*r*(∫ z,density R r z ∂ballMeasure 1 e) := by
  have H := coordinates_preserving.integral_comp coordinates.measurableEmbedding (radialWeight R r e)
  rw [←H,←integral_add_right_eq_self (fun z : P=>radialWeight R r e (coordinates z)) (normalCenter R r)]
  have HE (z : P) : radialWeight R r e (coordinates (z+normalCenter R r))=
    (Metric.ball (0:P) e).indicator (fun z=>R*r*density R r z) z := by
    by_cases hz : z∈Metric.ball (0:P) e
    · rw [radialWeight,indicator_of_mem ((disk_translate R r e he z).mpr hz),indicator_of_mem hz]
      change (z 0+R)*(z 1+r)=R*r*density R r z
      unfold density
      field_simp [hR.ne',hr.ne']
      ring
    · rw [radialWeight,indicator_of_notMem (fun h=>hz ((disk_translate R r e he z).mp h)),indicator_of_notMem hz]
  simp_rw [HE]
  rw [integral_indicator Metric.isOpen_ball.measurableSet,integral_const_mul]
  rfl

theorem density_integral {R r e : ℝ} (hR : 0<R) (hr : 0<r) (he : 0<e) :
    (∫ z,density R r z ∂ballMeasure 1 e)=Real.pi*e^2 := by
  have H : density R r=(fun z=>1+z 0/R+z 1/r+(z 0*z 1)/(R*r)) := by
    funext z
    unfold density
    field_simp [hR.ne',hr.ne']
    ring
  rw [H]
  have i₀ : Integrable (fun _ : P=>(1:ℝ)) (ballMeasure 1 e) := onBall_integrable e continuous_const
  have i₁ : Integrable (fun z : P=>z 0/R) (ballMeasure 1 e) :=
    onBall_integrable e ((EuclideanSpace.proj 0).continuous.div_const R)
  have i₂ : Integrable (fun z : P=>z 1/r) (ballMeasure 1 e) :=
    onBall_integrable e ((EuclideanSpace.proj 1).continuous.div_const r)
  have i₃ : Integrable (fun z : P=>(z 0*z 1)/(R*r)) (ballMeasure 1 e) :=
    onBall_integrable e (((EuclideanSpace.proj 0).continuous.mul (EuclideanSpace.proj 1).continuous).div_const _)
  have H4 : (∫ z,1+z 0/R+z 1/r+(z 0*z 1)/(R*r) ∂ballMeasure 1 e)=
      (∫ z,1+z 0/R+z 1/r ∂ballMeasure 1 e)+(∫ z,(z 0*z 1)/(R*r) ∂ballMeasure 1 e) :=
    integral_add ((i₀.add i₁).add i₂) i₃
  have H3 : (∫ z,1+z 0/R+z 1/r ∂ballMeasure 1 e)=
      (∫ z,1+z 0/R ∂ballMeasure 1 e)+(∫ z,z 1/r ∂ballMeasure 1 e) :=
    integral_add (i₀.add i₁) i₂
  have H2 : (∫ z,1+z 0/R ∂ballMeasure 1 e)=
      (∫ _ : P,(1:ℝ) ∂ballMeasure 1 e)+(∫ z,z 0/R ∂ballMeasure 1 e) :=
    integral_add i₀ i₁
  rw [H4,H3,H2,integral_const,smul_eq_mul,mul_one,actual_mass 1 he,mass,omega_two,
    integral_div,integral_div,integral_div,first_moment,first_moment,mixed_moment e
      (by decide : (0:Fin 2)≠1)]
  simp

/-- The actual metric tube volume is computed from actual Lebesgue
measure, not assumed from a normal-coordinate volume formula. -/
theorem true_volume {R r e : ℝ} (he : 0<e) (hR : e<R) (hr : e<r) :
    (volume : Measure Ambient).real (trueTube R r e)=4*Real.pi^3*R*r*e^2 := by
  rw [product_radial he hR hr,weighted_disk (he.trans hR) (he.trans hr) he,
    density_integral (he.trans hR) (he.trans hr) he]
  ring

def shapeFirst (R : ℝ) (hR : 0<R) (p : CircleRadius R) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![circleShape R hR p,0]

def shapeSecond (r : ℝ) (hr : 0<r) (q : CircleRadius r) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![0,circleShape r hr q]

theorem actual_jacobian {R r : ℝ} (hR : 0<R) (hr : 0<r)
    (p : CircleRadius R) (q : CircleRadius r) (z : P) :
    Matrix.det (1-(z 0 • shapeFirst R hR p+z 1 • shapeSecond r hr q))=density R r z := by
  rw [shapeFirst,shapeSecond,circle_shape_actual,circle_shape_actual,Matrix.det_fin_two]
  simp [Matrix.smul_apply,density,div_eq_mul_inv]

/-- In the genuine two-dimensional tangent space the two normal
shape blocks are of rank one; their Gauss determinants vanish. -/
theorem gauss_flat {R r : ℝ} (hR : 0<R) (hr : 0<r)
    (p : CircleRadius R) (q : CircleRadius r) :
    (shapeFirst R hR p).det=0 ∧ (shapeSecond r hr q).det=0 := by
  rw [shapeFirst,shapeSecond,Matrix.det_fin_two,Matrix.det_fin_two]
  simp

def surfaceProduct (R r : ℝ) (hR : 0<R) (hr : 0<r) : Measure (CircleRadius R×CircleRadius r) :=
  (circleMeasure R hR).prod (circleMeasure r hr)

theorem circle_finite (R : ℝ) (hR : 0<R) : IsFiniteMeasure (circleMeasure R hR) := by
  letI : IsFiniteMeasure circleUnitMeasure := by unfold circleUnitMeasure; infer_instance
  refine ⟨?_⟩
  rw [circleMeasure,Measure.smul_apply,Measure.map_apply
    (circleRadiusMap_continuous R hR).measurable MeasurableSet.univ,preimage_univ]
  change ENNReal.ofReal R*circleUnitMeasure univ < ⊤
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem product_area (R r : ℝ) (hR : 0<R) (hr : 0<r) :
    (surfaceProduct R r hR hr).real univ=4*Real.pi^2*R*r := by
  letI := circle_finite R hR
  letI := circle_finite r hr
  rw [surfaceProduct,←Set.univ_prod_univ,measureReal_prod_prod,circle_length,circle_length]
  ring

def jacobianVolume (R r : ℝ) (hR : 0<R) (hr : 0<r) (e : ℝ) : ℝ :=
  ∫ p : CircleRadius R×CircleRadius r,
    (∫ z,Matrix.det (1-(z 0 • shapeFirst R hR p.1+z 1 • shapeSecond r hr p.2)) ∂ballMeasure 1 e)
      ∂surfaceProduct R r hR hr


open MathLibrary.DifferentialGeometry.OneFormPullback (planePoint)
open MathLibrary.DifferentialGeometry.CotangentOneForms (planeSingle)
open MathLibrary.DifferentialGeometry.GeodesicPlaneExamples (plane_hasDeriv)

def arc (R t : ℝ) : P := planePoint (R*Real.cos (t/R)) (R*Real.sin (t/R))

def arcT (R t : ℝ) : P := planePoint (-Real.sin (t/R)) (Real.cos (t/R))

theorem arc_mem (R t : ℝ) (hR : 0<R) : arc R t∈Metric.sphere (0:P) R := by
  rw [Metric.mem_sphere,dist_zero_right,←sq_eq_sq₀ (norm_nonneg _) hR.le,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  have H := congrArg (fun x : ℝ=>R^2*x) (Real.sin_sq_add_cos_sq (t/R))
  simp [arc,planePoint,planeSingle]
  nlinarith

theorem arc_derivative (R t : ℝ) (hR : 0<R) : HasDerivAt (arc R) (arcT R t) t := by
  have H := (hasDerivAt_id t).div_const R
  have hx := ((Real.hasDerivAt_cos (t/R)).comp t H).const_mul R
  have hy := ((Real.hasDerivAt_sin (t/R)).comp t H).const_mul R
  have hx' : R*(-Real.sin (t/R)*(1/R))= -Real.sin (t/R) := by field_simp [hR.ne']
  have hy' : R*(Real.cos (t/R)*(1/R))=Real.cos (t/R) := by field_simp [hR.ne']
  rw [hx'] at hx
  rw [hy'] at hy
  exact plane_hasDeriv hx hy

theorem arc_unit (R t : ℝ) : ⟪arcT R t,arcT R t⟫_ℝ=1 := by
  rw [real_inner_self_eq_norm_sq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  simp [arcT,planePoint,planeSingle,Real.sin_sq_add_cos_sq]

def productTangent (R r s t : ℝ) (v : ℝ×ℝ) : Ambient :=
  WithLp.toLp 2 (v.1 • arcT R s,v.2 • arcT r t)

/-- The actual two arclength derivatives of the embedded product have
identity Gram metric. Hence these local physical coordinates are flat. -/
theorem real_flat_gram (R r s t : ℝ) (u v : ℝ×ℝ) :
    ⟪productTangent R r s t u,productTangent R r s t v⟫_ℝ=u.1*v.1+u.2*v.2 := by
  rw [WithLp.prod_inner_apply]
  change ⟪u.1 • arcT R s,v.1 • arcT R s⟫_ℝ+⟪u.2 • arcT r t,v.2 • arcT r t⟫_ℝ=_
  simp only [real_inner_smul_left,real_inner_smul_right,arc_unit,mul_one]
  ring

open MathLibrary.DifferentialGeometry.BoundaryGeodesicCurvature
  (AngleCircle AngularCell angularCellOf angularCellSet angular_has_cells angular_seam_cell
    angular_open_homeomorph angular_cell_interior angle_equal_closed)
open MathLibrary.DifferentialGeometry.FlatCylinderCut (normalizedHomeo)

local instance periodFact : Fact (0<2*Real.pi) := ⟨by positivity⟩

def scaledCircleHomeo (R : ℝ) (hR : 0<R) : CircleRadius 1 ≃ₜ CircleRadius R where
  toFun := circleRadiusMap R hR
  invFun q := ⟨R⁻¹ • (q:P),by
    have H : ‖(q:P)‖=R := by rw [←dist_zero_right]; exact Metric.mem_sphere.mp q.property
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR),H,inv_mul_cancel₀ hR.ne']⟩
  left_inv p := by
    apply Subtype.ext
    change R⁻¹ • (R • (p:P))=(p:P)
    rw [smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
  right_inv q := by
    apply Subtype.ext
    change R • (R⁻¹ • (q:P))=(q:P)
    rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
  continuous_toFun := circleRadiusMap_continuous R hR
  continuous_invFun := (continuous_const.smul continuous_subtype_val).subtype_mk _

def unitCircleHomeo : MathLibrary.DifferentialGeometry.CircleMetrics.RadiusCircle 1 ≃ₜ CircleRadius 1 :=
  Homeomorph.setCongr (by
    ext p
    change p 0^2+p 1^2=(1:ℝ)^2 ↔ dist p 0=1
    rw [dist_zero_right,←sq_eq_sq₀ (norm_nonneg p) (by norm_num : (0:ℝ)≤1),
      EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two])

def angleHomeo (R : ℝ) (hR : 0<R) : AngleCircle ≃ₜ CircleRadius R :=
  ((AddCircle.homeomorphCircle'.trans normalizedHomeo.symm).trans unitCircleHomeo).trans
    (scaledCircleHomeo R hR)

abbrev Square := ↥(Icc (0:ℝ) (2*Real.pi)) × ↥(Icc (0:ℝ) (2*Real.pi))
abbrev Surface (R r : ℝ) := CircleRadius R×CircleRadius r
abbrev TorusCell := AngularCell×AngularCell

def torusHomeo (R r : ℝ) (hR : 0<R) (hr : 0<r) : AngleCircle×AngleCircle ≃ₜ Surface R r :=
  (angleHomeo R hR).prodCongr (angleHomeo r hr)

def squareMap (R r : ℝ) (hR : 0<R) (hr : 0<r) (p : Square) : Surface R r :=
  torusHomeo R r hR hr ((p.1:ℝ),(p.2:ℝ))

theorem square_continuous (R r : ℝ) (hR : 0<R) (hr : 0<r) :
    Continuous (squareMap R r hR hr) :=
  (torusHomeo R r hR hr).continuous.comp
    (((AddCircle.continuous_mk' (2*Real.pi)).comp (continuous_subtype_val.comp continuous_fst)).prodMk
      ((AddCircle.continuous_mk' (2*Real.pi)).comp (continuous_subtype_val.comp continuous_snd)))

theorem square_surjective (R r : ℝ) (hR : 0<R) (hr : 0<r) :
    Function.Surjective (squareMap R r hR hr) := by
  intro p
  let q := (torusHomeo R r hR hr).symm p
  let a := AddCircle.equivIco (2*Real.pi) 0 q.1
  let b := AddCircle.equivIco (2*Real.pi) 0 q.2
  refine ⟨(⟨a,⟨a.property.1,by simpa using a.property.2.le⟩⟩,
    ⟨b,⟨b.property.1,by simpa using b.property.2.le⟩⟩),?_⟩
  change torusHomeo R r hR hr ((a:ℝ),(b:ℝ))=p
  have HA : ((a:ℝ):AngleCircle)=q.1 := (AddCircle.equivIco (2*Real.pi) 0).symm_apply_apply q.1
  have HB : ((b:ℝ):AngleCircle)=q.2 := (AddCircle.equivIco (2*Real.pi) 0).symm_apply_apply q.2
  rw [HA,HB]
  exact (torusHomeo R r hR hr).apply_symm_apply p

theorem square_quotient (R r : ℝ) (hR : 0<R) (hr : 0<r) :
    Topology.IsQuotientMap (squareMap R r hR hr) := by
  letI : CompactSpace ↥(Icc (0:ℝ) (2*Real.pi)) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (square_continuous R r hR hr).isClosedMap.isQuotientMap
    (square_continuous R r hR hr) (square_surjective R r hR hr)

def endpointRelation (a b : ℝ) : Prop :=
  a=b ∨ (a=0 ∧ b=2*Real.pi) ∨ (a=2*Real.pi ∧ b=0)

theorem square_kernel (R r : ℝ) (hR : 0<R) (hr : 0<r) (p q : Square) :
    squareMap R r hR hr p=squareMap R r hR hr q ↔
      endpointRelation p.1 q.1 ∧ endpointRelation p.2 q.2 := by
  unfold squareMap endpointRelation
  rw [(torusHomeo R r hR hr).injective.eq_iff,Prod.mk.injEq,
    angle_equal_closed p.1.property q.1.property,angle_equal_closed p.2.property q.2.property]

def cellOf (R r : ℝ) (hR : 0<R) (hr : 0<r) (p : Surface R r) : TorusCell :=
  let q := (torusHomeo R r hR hr).symm p
  (angularCellOf q.1,angularCellOf q.2)

def actualCell (R r : ℝ) (hR : 0<R) (hr : 0<r) (c : TorusCell) : Set (Surface R r) :=
  {p|cellOf R r hR hr p=c}

theorem cell_partition (R r : ℝ) (hR : 0<R) (hr : 0<r) (p : Surface R r) :
    ∃! c : TorusCell,p∈actualCell R r hR hr c :=
  ⟨cellOf R r hR hr p,rfl,fun _ h=>h.symm⟩

theorem cell_nonempty (R r : ℝ) (hR : 0<R) (hr : 0<r) (c : TorusCell) :
    (actualCell R r hR hr c).Nonempty := by
  obtain ⟨a,ha⟩ := angular_has_cells c.1
  obtain ⟨b,hb⟩ := angular_has_cells c.2
  refine ⟨torusHomeo R r hR hr (a,b),?_⟩
  change cellOf R r hR hr (torusHomeo R r hR hr (a,b))=c
  unfold cellOf
  rw [(torusHomeo R r hR hr).symm_apply_apply]
  change (angularCellOf a,angularCellOf b)=c
  rw [ha,hb]

def cellHomeo (R r : ℝ) (hR : 0<R) (hr : 0<r) (c : TorusCell) :
    ↥(actualCell R r hR hr c) ≃ₜ (↥(angularCellSet c.1)×↥(angularCellSet c.2)) :=
  ((torusHomeo R r hR hr).symm.sets (show actualCell R r hR hr c=
      (torusHomeo R r hR hr).symm ⁻¹' (angularCellSet c.1 ×ˢ angularCellSet c.2) by
    ext p
    change cellOf R r hR hr p=c ↔ _
    unfold cellOf angularCellSet
    exact Prod.ext_iff)).trans (Homeomorph.Set.prod _ _)

def seamHomeo : ↥(angularCellSet .seam) ≃ₜ Unit where
  toFun _ := ()
  invFun _ := ⟨0,by exact (angular_seam_cell 0).mpr rfl⟩
  left_inv p := by
    apply Subtype.ext
    exact ((angular_seam_cell p.val).mp p.property).symm
  right_inv p := by cases p; rfl
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

def actualOpenFace (R r : ℝ) (hR : 0<R) (hr : 0<r) :
    ↥(actualCell R r hR hr (.openArc,.openArc)) ≃ₜ
      (↥(Ioo 0 (2*Real.pi))×↥(Ioo 0 (2*Real.pi))) :=
  (cellHomeo R r hR hr (.openArc,.openArc)).trans
    (angular_open_homeomorph.prodCongr angular_open_homeomorph)

def actualEdgeFirst (R r : ℝ) (hR : 0<R) (hr : 0<r) :
    ↥(actualCell R r hR hr (.openArc,.seam)) ≃ₜ (↥(Ioo 0 (2*Real.pi))×Unit) :=
  (cellHomeo R r hR hr (.openArc,.seam)).trans (angular_open_homeomorph.prodCongr seamHomeo)

def actualEdgeSecond (R r : ℝ) (hR : 0<R) (hr : 0<r) :
    ↥(actualCell R r hR hr (.seam,.openArc)) ≃ₜ (Unit×↥(Ioo 0 (2*Real.pi))) :=
  (cellHomeo R r hR hr (.seam,.openArc)).trans (seamHomeo.prodCongr angular_open_homeomorph)

def actualVertex (R r : ℝ) (hR : 0<R) (hr : 0<r) :
    ↥(actualCell R r hR hr (.seam,.seam)) ≃ₜ (Unit×Unit) :=
  (cellHomeo R r hR hr (.seam,.seam)).trans (seamHomeo.prodCongr seamHomeo)

theorem square_face_interior (R r : ℝ) (hR : 0<R) (hr : 0<r) (p : Square) :
    squareMap R r hR hr p∈actualCell R r hR hr (.openArc,.openArc) ↔
      (p.1:ℝ)∈Ioo 0 (2*Real.pi) ∧ (p.2:ℝ)∈Ioo 0 (2*Real.pi) := by
  change cellOf R r hR hr (squareMap R r hR hr p)=(AngularCell.openArc,AngularCell.openArc) ↔ _
  unfold cellOf squareMap
  rw [(torusHomeo R r hR hr).symm_apply_apply,Prod.mk.injEq,
    angular_cell_interior p.1,angular_cell_interior p.2]

def cellDim (c : TorusCell) : ℕ :=
  (match c.1 with | .seam=>0 | .openArc=>1)+(match c.2 with | .seam=>0 | .openArc=>1)

theorem cell_counts :
    (Finset.univ.filter (fun c : TorusCell=>cellDim c=0)).card=1 ∧
    (Finset.univ.filter (fun c : TorusCell=>cellDim c=1)).card=2 ∧
    (Finset.univ.filter (fun c : TorusCell=>cellDim c=2)).card=1 := by decide

/-- Euler characteristic of the actual square quotient CW presentation. -/
def torusEuler : ℤ := ∑ c : TorusCell,(-1:ℤ)^cellDim c

theorem euler_zero : torusEuler=0 := by decide

/-- Math Workspace anchor: h-7eff1f399d8a4190
Actual metric tube, genuine normal determinant and actual Euler cell
calculation give exactly the source formula (37.4). -/
theorem comparisons {R r e : ℝ} (he : 0<e) (hR : e<R) (hr : e<r) :
    (volume : Measure Ambient).real (trueTube R r e)=jacobianVolume R r (he.trans hR) (he.trans hr) e ∧
    (volume : Measure Ambient).real (trueTube R r e)=
      omega 1*e^2*(surfaceProduct R r (he.trans hR) (he.trans hr)).real univ+
        2*Real.pi*omega 1*e^4/4*(torusEuler:ℝ) := by
  rw [true_volume he hR hr]
  unfold jacobianVolume
  simp_rw [actual_jacobian (he.trans hR) (he.trans hr),
    density_integral (he.trans hR) (he.trans hr) he]
  rw [integral_const,smul_eq_mul,product_area,omega_two,euler_zero]
  push_cast
  constructor <;> ring

end
end MathLibrary.DifferentialGeometry.DoubleCircleTube
