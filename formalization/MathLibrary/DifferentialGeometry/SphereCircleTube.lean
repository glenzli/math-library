import MathLibrary.DifferentialGeometry.SphereTube5
import Mathlib.MeasureTheory.Constructions.Pi

namespace MathLibrary.DifferentialGeometry.SphereCircleTube
open Set MeasureTheory Metric Matrix Module
open scoped BigOperators Topology InnerProductSpace RealInnerProductSpace

noncomputable section
open MathLibrary.DifferentialGeometry.FiberMoment
  (E omega mass second ballMeasure actual_mass first_moment mixed_moment diagonal_moment
    onBall_integrable ball_invariant flip flip_read)
open MathLibrary.DifferentialGeometry.DoubleSphereTube (omega_two)
open MathLibrary.DifferentialGeometry.CurveTube4 (omega_three)
open MathLibrary.DifferentialGeometry.SphereTube
  (RadiusSphere radiusSurface sphere_area radiusHomeo unitSurface exists_radial_closest)

abbrev P := E 1
abbrev V := E 2
abbrev Ambient := WithLp 2 (V×P)

def normalProduct (R r : ℝ) : Set Ambient :=
  {p|p.fst∈Metric.sphere (0:V) R ∧ p.snd∈Metric.sphere (0:P) r}

def trueTube (R r e : ℝ) : Set Ambient := {p|infDist p (normalProduct R r)<e}

theorem circle_closest (x : P) {r : ℝ} (hr : 0<r) :
    ∃ y∈Metric.sphere (0:P) r,dist x y=|‖x‖-r| := by
  by_cases h : x=0
  · subst x
    let y : P := PiLp.single 2 0 r
    have hy : ‖y‖=r := by rw [show y=PiLp.single 2 0 r from rfl,PiLp.norm_single,
      Real.norm_eq_abs,abs_of_pos hr]
    refine ⟨y,by rwa [Metric.mem_sphere,dist_zero_right],?_⟩
    rw [dist_zero_left,hy,norm_zero,zero_sub,abs_neg,abs_of_pos hr]
  · have hn : 0<‖x‖ := norm_pos_iff.mpr h
    let y : P := (r/‖x‖) • x
    have hy : ‖y‖=r := by rw [show y=(r/‖x‖) • x from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (div_pos hr hn),div_mul_cancel₀ _ hn.ne']
    refine ⟨y,by rwa [Metric.mem_sphere,dist_zero_right],?_⟩
    rw [dist_eq_norm,show x-y=(1-r/‖x‖) • x by
      dsimp [y]; rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
    calc
      _ = |(1-r/‖x‖)*‖x‖| := by rw [abs_mul,abs_of_nonneg (norm_nonneg x)]
      _ = |‖x‖-r| := by congr 1; field_simp [hn.ne']

theorem distance_sq (p : Ambient) {R r : ℝ} (hR : 0<R) (hr : 0<r) :
    infDist p (normalProduct R r)^2=(‖p.fst‖-R)^2+(‖p.snd‖-r)^2 := by
  obtain ⟨u,hu,huD⟩ := exists_radial_closest (0:V) p.fst hR
  obtain ⟨v,hv,hvD⟩ := circle_closest p.snd hr
  let q : Ambient := WithLp.toLp 2 (u,v)
  have hq : q∈normalProduct R r := ⟨hu,hv⟩
  have Hdist (y : Ambient) : dist p y^2=dist p.fst y.fst^2+dist p.snd y.snd^2 := by
    rw [dist_eq_norm,WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have hv' : dist p q^2=(‖p.fst‖-R)^2+(‖p.snd‖-r)^2 := by
    rw [Hdist]
    change dist p.fst u^2+dist p.snd v^2=_
    rw [huD,hvD,dist_zero_right,sq_abs,sq_abs]
  have heq : infDist p (normalProduct R r)=dist p q := by
    refine le_antisymm (infDist_le_dist_of_mem hq) ?_
    apply (le_infDist ⟨q,hq⟩).mpr
    intro y hy
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    rw [hv',Hdist]
    have A := abs_dist_sub_le p.fst y.fst (0:V)
    have B := abs_dist_sub_le p.snd y.snd (0:P)
    rw [Metric.mem_sphere.mp hy.1,dist_zero_right] at A
    rw [Metric.mem_sphere.mp hy.2,dist_zero_right] at B
    have HA := (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mpr A
    have HB := (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mpr B
    rw [sq_abs] at HA HB
    linarith
  rw [heq,hv']

def scalarDisk (R r e : ℝ) : Set (ℝ×ℝ) :=
  {z|(z.1-R)^2+(z.2-r)^2<e^2}

def tubeRegion (R r e : ℝ) : Set (V×P) :=
  {p|(‖p.1‖,‖p.2‖)∈scalarDisk R r e}

theorem tube_eq {R r e : ℝ} (hR : 0<R) (hr : 0<r) (he : 0<e) :
    trueTube R r e=(WithLp.ofLp : Ambient→V×P) ⁻¹' tubeRegion R r e := by
  ext p
  change infDist p (normalProduct R r)<e ↔ (‖p.fst‖-R)^2+(‖p.snd‖-r)^2<e^2
  rw [←distance_sq p hR hr,sq_lt_sq₀ infDist_nonneg he.le]

theorem disk_meas (R r e : ℝ) : MeasurableSet (scalarDisk R r e) := by
  have H : Continuous (fun p : ℝ×ℝ=>(p.1-R)^2+(p.2-r)^2) := by fun_prop
  exact (isOpen_lt H continuous_const).measurableSet

theorem region_meas (R r e : ℝ) : MeasurableSet (tubeRegion R r e) := by
  have H : Continuous (fun p : V×P=>(‖p.1‖-R)^2+(‖p.2‖-r)^2) := by fun_prop
  exact (isOpen_lt H continuous_const).measurableSet

theorem disk_bounds {R r e : ℝ} (he : 0<e) {p : ℝ×ℝ}
    (hp : p∈scalarDisk R r e) : |p.1-R|<e ∧ |p.2-r|<e := by
  change (p.1-R)^2+(p.2-r)^2<e^2 at hp
  constructor
  · apply (sq_lt_sq₀ (abs_nonneg _) he.le).mp
    rw [sq_abs]
    nlinarith [sq_nonneg (p.2-r)]
  · apply (sq_lt_sq₀ (abs_nonneg _) he.le).mp
    rw [sq_abs]
    nlinarith [sq_nonneg (p.1-R)]

theorem disk_positive {R r e : ℝ} (he : 0<e) (hR : e<R) (hr : e<r)
    {p : ℝ×ℝ} (hp : p∈scalarDisk R r e) : 0<p.1 ∧ 0<p.2 := by
  obtain ⟨ha,hb⟩ := disk_bounds he hp
  exact ⟨by linarith [(abs_lt.mp ha).1],by linarith [(abs_lt.mp hb).1]⟩

theorem tube_projection_nonzero {R r e : ℝ} (he : 0<e) (hR : e<R) (hr : e<r)
    {p : Ambient} (hp : p∈trueTube R r e) : p.fst≠0 ∧ p.snd≠0 := by
  rw [tube_eq (he.trans hR) (he.trans hr) he] at hp
  have H := disk_positive he hR hr (show (‖p.fst‖,‖p.snd‖)∈scalarDisk R r e from hp)
  exact ⟨norm_pos_iff.mp H.1,norm_pos_iff.mp H.2⟩

theorem region_finite {R r e : ℝ} (he : 0<e) :
    (volume.prod volume : Measure (V×P)) (tubeRegion R r e)≠⊤ := by
  have H : tubeRegion R r e⊆Metric.ball (0:V) (R+e) ×ˢ Metric.ball (0:P) (r+e) := by
    intro p hp
    obtain ⟨ha,hb⟩ := disk_bounds he (show (‖p.1‖,‖p.2‖)∈scalarDisk R r e from hp)
    exact ⟨by rw [Metric.mem_ball,dist_zero_right]; linarith [(abs_lt.mp ha).2],
      by rw [Metric.mem_ball,dist_zero_right]; linarith [(abs_lt.mp hb).2]⟩
  apply ne_of_lt
  calc
    _ ≤ (volume.prod volume : Measure (V×P)) (Metric.ball (0:V) (R+e) ×ˢ Metric.ball (0:P) (r+e)) :=
      measure_mono H
    _ < ⊤ := by rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top

def diskIndicator (R r e : ℝ) (t s : ℝ) : ℝ :=
  (scalarDisk R r e).indicator (fun _ : ℝ×ℝ=>(1:ℝ)) (t,s)

def radialWeight (R r e : ℝ) : ℝ×ℝ→ℝ :=
  (scalarDisk R r e).indicator (fun p=>p.1^2*p.2)

theorem radialWeight_read (R r e t s : ℝ) :
    radialWeight R r e (t,s)=t^2*s*diskIndicator R r e t s := by
  by_cases H : (t,s)∈scalarDisk R r e
  · simp [radialWeight,diskIndicator,indicator_of_mem H]
  · simp [radialWeight,diskIndicator,indicator_of_notMem H]

theorem radialWeight_integrable {R r e : ℝ} (he : 0<e) :
    Integrable (radialWeight R r e) (volume.prod volume) := by
  rw [radialWeight,integrable_indicator_iff (disk_meas R r e)]
  have HC : Continuous (fun p : ℝ×ℝ=>p.1^2*p.2) := by fun_prop
  have HS : scalarDisk R r e⊆Icc (R-e) (R+e) ×ˢ Icc (r-e) (r+e) := by
    intro p hp
    obtain ⟨ha,hb⟩ := disk_bounds he hp
    exact ⟨⟨by linarith [(abs_lt.mp ha).1],by linarith [(abs_lt.mp ha).2]⟩,
      ⟨by linarith [(abs_lt.mp hb).1],by linarith [(abs_lt.mp hb).2]⟩⟩
  exact (HC.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set HS

theorem inner_real_radial (R r e t : ℝ) :
    (∫ y : P,diskIndicator R r e t ‖y‖)=
      2*Real.pi*(∫ s in Ioi (0:ℝ),s*diskIndicator R r e t s) := by
  have H := integral_fun_norm_addHaar (volume : Measure P) (diskIndicator R r e t)
  simp only [finrank_euclideanSpace_fin,Nat.reduceAdd,Nat.reduceSub,nsmul_eq_mul,smul_eq_mul,pow_one] at H
  change (∫ y : P,diskIndicator R r e t ‖y‖)=(2:ℝ)*(omega 1*(∫ s in Ioi (0:ℝ),s*diskIndicator R r e t s)) at H
  rw [omega_two] at H
  rw [H]
  ring

theorem product_radial {R r e : ℝ} (he : 0<e) (hR : e<R) (hr : e<r) :
    (volume : Measure Ambient).real (trueTube R r e)=8*Real.pi^2*
      (∫ p : ℝ×ℝ,radialWeight R r e p) := by
  have H := (WithLp.volume_preserving_ofLp V P).measure_preimage
    (region_meas R r e).nullMeasurableSet
  rw [←tube_eq (he.trans hR) (he.trans hr) he] at H
  have hInt : Integrable ((tubeRegion R r e).indicator (fun _ : V×P=>(1:ℝ)))
      (volume.prod volume) := by
    rw [integrable_indicator_iff (region_meas R r e)]
    exact integrableOn_const (region_finite he)
  have HF := integral_prod _ hInt
  rw [integral_indicator (region_meas R r e),integral_const,smul_eq_mul,mul_one,
    measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,←measureReal_def] at HF
  have hF (x : V) (y : P) :
      (tubeRegion R r e).indicator (fun _ : V×P=>(1:ℝ)) (x,y)=
        diskIndicator R r e ‖x‖ ‖y‖ := by
    by_cases h : (‖x‖,‖y‖)∈scalarDisk R r e
    · rw [indicator_of_mem (show (x,y)∈tubeRegion R r e from h),diskIndicator,indicator_of_mem h]
    · rw [indicator_of_notMem (show (x,y)∉tubeRegion R r e from h),diskIndicator,indicator_of_notMem h]
  simp_rw [hF,inner_real_radial] at HF
  rw [measureReal_def,H,←measureReal_def]
  change (volume.prod volume : Measure (V×P)).real (tubeRegion R r e)=_
  rw [HF]
  have HG := integral_fun_norm_addHaar (volume : Measure V)
    (fun t=> 2*Real.pi*(∫ s in Ioi (0:ℝ),s*diskIndicator R r e t s))
  simp only [finrank_euclideanSpace_fin,Nat.reduceAdd,Nat.reduceSub,nsmul_eq_mul,smul_eq_mul] at HG
  change (∫ x : V,2*Real.pi*(∫ s in Ioi (0:ℝ),s*diskIndicator R r e ‖x‖ s))=
    (3:ℝ)*(omega 2*(∫ t in Ioi (0:ℝ),t^2*(2*Real.pi*(∫ s in Ioi (0:ℝ),s*diskIndicator R r e t s)))) at HG
  rw [HG,omega_three]
  have hcomm : (∫ t in Ioi (0:ℝ),t^2*(2*Real.pi*(∫ s in Ioi (0:ℝ),s*diskIndicator R r e t s)))=
      2*Real.pi*(∫ t in Ioi (0:ℝ),∫ s in Ioi (0:ℝ),radialWeight R r e (t,s)) := by
    calc
      _ = ∫ t in Ioi (0:ℝ),2*Real.pi*(∫ s in Ioi (0:ℝ),radialWeight R r e (t,s)) := by
        apply integral_congr_ae
        filter_upwards [] with t
        have HT : (∫ s in Ioi (0:ℝ),radialWeight R r e (t,s))=
            t^2*(∫ s in Ioi (0:ℝ),s*diskIndicator R r e t s) := by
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
  change _=8*Real.pi^2*(∫ p : ℝ×ℝ,radialWeight R r e p ∂volume.prod volume)
  ring

def coordinates : P ≃ᵐ (ℝ×ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 2→ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem coordinates_preserving : MeasurePreserving coordinates :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

def normalCenter (R r : ℝ) : P := WithLp.toLp 2 ![R,r]

theorem disk_translate (R r e : ℝ) (he : 0<e) (z : P) :
    coordinates (z+normalCenter R r)∈scalarDisk R r e ↔ z∈Metric.ball 0 e := by
  change (z 0+R-R)^2+(z 1+r-r)^2<e^2 ↔ z∈Metric.ball 0 e
  rw [add_sub_cancel_right,add_sub_cancel_right,Metric.mem_ball,dist_zero_right,
    ←sq_lt_sq₀ (norm_nonneg z) he.le,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]

def density (R r : ℝ) (z : P) : ℝ := (1+z 0/R)^2*(1+z 1/r)

theorem weighted_disk {R r e : ℝ} (hR : 0<R) (hr : 0<r) (he : 0<e) :
    (∫ p : ℝ×ℝ,radialWeight R r e p)=
      R^2*r*(∫ z,density R r z ∂ballMeasure 1 e) := by
  have H := coordinates_preserving.integral_comp coordinates.measurableEmbedding (radialWeight R r e)
  rw [←H,←integral_add_right_eq_self (fun z : P=>radialWeight R r e (coordinates z)) (normalCenter R r)]
  have HE (z : P) : radialWeight R r e (coordinates (z+normalCenter R r))=
    (Metric.ball (0:P) e).indicator (fun z=>R^2*r*density R r z) z := by
    by_cases hz : z∈Metric.ball (0:P) e
    · rw [radialWeight,indicator_of_mem ((disk_translate R r e he z).mpr hz),indicator_of_mem hz]
      change (z 0+R)^2*(z 1+r)=R^2*r*density R r z
      unfold density
      field_simp [hR.ne',hr.ne']
      ring
    · rw [radialWeight,indicator_of_notMem (fun h=>hz ((disk_translate R r e he z).mp h)),indicator_of_notMem hz]
  simp_rw [HE]
  rw [integral_indicator Metric.isOpen_ball.measurableSet,integral_const_mul]
  rfl

theorem density_integral {R r e : ℝ} (hR : 0<R) (he : 0<e) :
    (∫ z,density R r z ∂ballMeasure 1 e)=Real.pi*e^2+Real.pi*e^4/(4*R^2) := by
  have hc : Continuous (density R r) := by unfold density; fun_prop
  let f : P→ℝ := fun z=>(1+z 0/R)^2
  have hf : Continuous f := by dsimp [f]; fun_prop
  have H := ball_invariant (flip (1:Fin 2)) e (density R r)
  have Hsum : (fun z=>density R r z+density R r (flip (1:Fin 2) z))=(fun z=>2*f z) := by
    funext z
    norm_num [density,f,flip_read]
    ring
  have HI := integral_add (onBall_integrable e hc) (onBall_integrable e (hc.comp (flip (1:Fin 2)).continuous))
  change (∫ z,density R r z+density R r (flip (1:Fin 2) z) ∂ballMeasure 1 e)=_ at HI
  rw [Hsum,integral_const_mul] at HI
  change 2*(∫ z,f z ∂ballMeasure 1 e)=(∫ z,density R r z ∂ballMeasure 1 e)+
    (∫ z,density R r (flip (1:Fin 2) z) ∂ballMeasure 1 e) at HI
  rw [H] at HI
  have HE : (∫ z,density R r z ∂ballMeasure 1 e)=∫ z,f z ∂ballMeasure 1 e := by linarith
  rw [HE]
  have HF : f=(fun z=>1+(2/R)*z 0+z 0^2/R^2) := by
    funext z
    dsimp [f]
    field_simp [hR.ne']
    ring
  rw [HF]
  have i₀ : Integrable (fun _ : P=>(1:ℝ)) (ballMeasure 1 e) := onBall_integrable e continuous_const
  have i₁ : Integrable (fun z => (2/R)*z 0) (ballMeasure 1 e) :=
    onBall_integrable e (continuous_const.mul (EuclideanSpace.proj 0).continuous)
  have i₂ : Integrable (fun z : P=>z 0^2/R^2) (ballMeasure 1 e) :=
    onBall_integrable e (((EuclideanSpace.proj 0).continuous.pow 2).div_const (R^2))
  have H3 : (∫ z,1+(2/R)*z 0+z 0^2/R^2 ∂ballMeasure 1 e)=
      (∫ z,1+(2/R)*z 0 ∂ballMeasure 1 e)+(∫ z,z 0^2/R^2 ∂ballMeasure 1 e) :=
    integral_add (i₀.add i₁) i₂
  have H2 : (∫ z,1+(2/R)*z 0 ∂ballMeasure 1 e)=
      (∫ _ : P,(1:ℝ) ∂ballMeasure 1 e)+(∫ z,(2/R)*z 0 ∂ballMeasure 1 e) :=
    integral_add i₀ i₁
  rw [H3,H2,integral_const,smul_eq_mul,mul_one,actual_mass 1 he,mass,omega_two,
    integral_const_mul,first_moment,integral_div,diagonal_moment he,second,omega_two]
  norm_num
  field_simp [hR.ne']

/-- Actual five-dimensional tube volume, no assumed normal-coordinate
volume identity; actual infDist, Haar polar integration and translated disk. -/
theorem true_volume {R r e : ℝ} (he : 0<e) (hR : e<R) (hr : e<r) :
    (volume : Measure Ambient).real (trueTube R r e)=8*Real.pi^3*R^2*r*e^2+2*Real.pi^3*r*e^4 := by
  rw [product_radial he hR hr,weighted_disk (he.trans hR) (he.trans hr) he,density_integral (he.trans hR) he]
  field_simp [(he.trans hR).ne']
  ring


open MathLibrary.DifferentialGeometry.FlatPolarDensity
  (normalBasis frame frame_inner outwardNormal outwardNormal_unit sphere_shape)
open MathLibrary.DifferentialGeometry.SidedTube (sphereS sphereMatrix sphere_shape_actual)

abbrev CircleRadius (r : ℝ) := Metric.sphere (0:P) r

def circleFrame (r : ℝ) (hr : 0<r) (q : CircleRadius r) : P :=
  frame (m:=1) (normalBasis (m:=1) (outwardNormal (m:=1) 0 r (q:P))
    (outwardNormal_unit (m:=1) 0 (q:P) hr (by
      rw [sub_zero,←dist_zero_right]
      exact Metric.mem_sphere.mp q.property))) 0

theorem circle_frame_unit (r : ℝ) (hr : 0<r) (q : CircleRadius r) :
    ⟪circleFrame r hr q,circleFrame r hr q⟫_ℝ=1 := by
  unfold circleFrame
  rw [frame_inner]
  simp

def circleShape (r : ℝ) (hr : 0<r) (q : CircleRadius r) : ℝ :=
  ⟪circleFrame r hr q,-(fderiv ℝ (outwardNormal (m:=1) 0 r) (q:P) (circleFrame r hr q))⟫_ℝ

theorem circle_shape_actual (r : ℝ) (hr : 0<r) (q : CircleRadius r) :
    circleShape r hr q= -r⁻¹ := by
  rw [circleShape,(sphere_shape (m:=1) 0 (q:P) (circleFrame r hr q) hr).1,
    inner_neg_right,real_inner_smul_right,circle_frame_unit,mul_one]

def shapeSphere (R : ℝ) (hR : 0<R) (p : RadiusSphere (0:V) R) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![sphereS 0 R hR p 0 0,sphereS 0 R hR p 0 1,0;
     sphereS 0 R hR p 1 0,sphereS 0 R hR p 1 1,0;
     0,0,0]

def shapeCircle (r : ℝ) (hr : 0<r) (q : CircleRadius r) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![0,0,circleShape r hr q]

theorem shape_sphere_diag (R : ℝ) (hR : 0<R) (p : RadiusSphere (0:V) R) :
    shapeSphere R hR p=Matrix.diagonal ![-R⁻¹,-R⁻¹,0] := by
  rw [shapeSphere,sphere_shape_actual,sphereMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply]

theorem shape_circle_diag (r : ℝ) (hr : 0<r) (q : CircleRadius r) :
    shapeCircle r hr q=Matrix.diagonal ![0,0,-r⁻¹] := by
  rw [shapeCircle,circle_shape_actual]

/-- Genuine outward normals along the respective factors do not change
in tangent directions to the other factor. -/
theorem cross_normal_derivatives (R r : ℝ) (p : V) (q : P) :
    fderiv ℝ (fun _ : P=>outwardNormal 0 R p) q=0 ∧
    fderiv ℝ (fun _ : V=>outwardNormal 0 r q) p=0 :=
  ⟨fderiv_const_apply _,fderiv_const_apply _⟩

theorem actual_jacobian {R r : ℝ} (hR : 0<R) (hr : 0<r)
    (p : RadiusSphere (0:V) R) (q : CircleRadius r) (z : P) :
    Matrix.det (1-(z 0 • shapeSphere R hR p+z 1 • shapeCircle r hr q))=
      density R r z := by
  rw [shape_sphere_diag,shape_circle_diag,Matrix.det_fin_three]
  simp [Matrix.smul_apply,density,div_eq_mul_inv]
  ring_nf
  simp

/-- Gauss contraction of the two actual shape blocks. The one-dimensional
block has trace²=trace(S²), so it contributes zero scalar curvature. -/
theorem gauss_contraction {R r : ℝ} (hR : 0<R) (hr : 0<r)
    (p : RadiusSphere (0:V) R) (q : CircleRadius r) :
    (shapeSphere R hR p).trace^2-((shapeSphere R hR p)*(shapeSphere R hR p)).trace=2/R^2 ∧
    (shapeCircle r hr q).trace^2-((shapeCircle r hr q)*(shapeCircle r hr q)).trace=0 := by
  rw [shape_sphere_diag,shape_circle_diag]
  norm_num [Fin.sum_univ_three,div_eq_mul_inv]
  simp [show (![-R⁻¹,-R⁻¹,0] : Fin 3→ℝ) 2=0 by rfl]
  simp only [←inv_pow]
  constructor <;> ring

def circleUnitMeasure : Measure (CircleRadius 1) := (volume : Measure P).toSphere

def circleRadiusMap (r : ℝ) (hr : 0<r) (p : CircleRadius 1) : CircleRadius r :=
  ⟨r • (p:P),by
    have hp : ‖(p:P)‖=1 := by
      have H := p.property
      simpa only [Metric.mem_sphere,dist_zero_right] using H
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hp,mul_one]⟩

theorem circleRadiusMap_continuous (r : ℝ) (hr : 0<r) :
    Continuous (circleRadiusMap r hr) :=
  (continuous_const.smul continuous_subtype_val).subtype_mk _

/-- The true circle arc-length measure is transported from Euclidean
polar surface measure by the radial scaling with length factor r. -/
def circleMeasure (r : ℝ) (hr : 0<r) : Measure (CircleRadius r) :=
  ENNReal.ofReal r • Measure.map (circleRadiusMap r hr) circleUnitMeasure

theorem circle_unit_length : circleUnitMeasure.real univ=2*Real.pi := by
  rw [circleUnitMeasure,Measure.toSphere_real_apply_univ,finrank_euclideanSpace_fin]
  change (2:ℝ)*omega 1=_
  rw [omega_two]

theorem circle_length (r : ℝ) (hr : 0<r) :
    (circleMeasure r hr).real univ=2*Real.pi*r := by
  rw [circleMeasure,measureReal_def,Measure.smul_apply,
    Measure.map_apply (circleRadiusMap_continuous r hr).measurable MeasurableSet.univ,
    preimage_univ,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hr.le]
  change r*circleUnitMeasure.real univ=_
  rw [circle_unit_length]
  ring

def productSurface (R r : ℝ) (hR : 0<R) (hr : 0<r) :
    Measure (RadiusSphere (0:V) R×CircleRadius r) :=
  (radiusSurface 0 R hR).prod (circleMeasure r hr)

theorem product_area (R r : ℝ) (hR : 0<R) (hr : 0<r) :
    (productSurface R r hR hr).real univ=8*Real.pi^2*R^2*r := by
  letI : IsFiniteMeasure unitSurface := by unfold unitSurface; infer_instance
  letI : IsFiniteMeasure (radiusSurface (0:V) R hR) := ⟨by
    rw [radiusSurface,Measure.smul_apply,
      Measure.map_apply (radiusHomeo (0:V) R hR).continuous.measurable MeasurableSet.univ,preimage_univ]
    change ENNReal.ofReal (R^2)*unitSurface univ < ⊤
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  letI : IsFiniteMeasure circleUnitMeasure := by unfold circleUnitMeasure; infer_instance
  letI : IsFiniteMeasure (circleMeasure r hr) := ⟨by
    rw [circleMeasure,Measure.smul_apply,Measure.map_apply
      (circleRadiusMap_continuous r hr).measurable MeasurableSet.univ,preimage_univ]
    change ENNReal.ofReal r*circleUnitMeasure univ < ⊤
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  rw [productSurface,←Set.univ_prod_univ,measureReal_prod_prod,sphere_area,circle_length]
  ring

def jacobianVolume (R r : ℝ) (hR : 0<R) (hr : 0<r) (e : ℝ) : ℝ :=
  ∫ p : RadiusSphere (0:V) R×CircleRadius r,
    (∫ z,Matrix.det (1-(z 0 • shapeSphere R hR p.1+z 1 • shapeCircle r hr p.2)) ∂ballMeasure 1 e)
      ∂productSurface R r hR hr

/-- Math Workspace anchor: h-736e9b9c07a54dde
Actual metric tube volume agrees with actual normal Jacobian integration.
The second coefficient comes only from the spherical factor, as the
circle's trace-square contribution cancels identically. -/
theorem comparisons {R r e : ℝ} (he : 0<e) (hR : e<R) (hr : e<r) :
    (volume : Measure Ambient).real (trueTube R r e)=
      jacobianVolume R r (he.trans hR) (he.trans hr) e ∧
    (volume : Measure Ambient).real (trueTube R r e)=
      (productSurface R r (he.trans hR) (he.trans hr)).real univ*
        (Real.pi*e^2+Real.pi*e^4/(4*R^2)) := by
  rw [true_volume he hR hr]
  unfold jacobianVolume
  simp_rw [actual_jacobian (he.trans hR) (he.trans hr),density_integral (he.trans hR) he]
  rw [integral_const,smul_eq_mul,product_area]
  constructor <;> field_simp [(he.trans hR).ne'] <;> ring

end
end MathLibrary.DifferentialGeometry.SphereCircleTube
