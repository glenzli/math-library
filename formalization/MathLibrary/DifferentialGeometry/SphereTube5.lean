import MathLibrary.DifferentialGeometry.DoubleSphereTube
import MathLibrary.DifferentialGeometry.CurveTube4
import MathLibrary.DifferentialGeometry.SidedTube
import Mathlib.MeasureTheory.Integral.Prod

namespace MathLibrary.DifferentialGeometry.SphereTube5
open Set MeasureTheory Metric Matrix Module
open scoped BigOperators Topology Interval

noncomputable section

open MathLibrary.DifferentialGeometry.FiberMoment
  (E omega mass second ballMeasure actual_mass first_moment diagonal_moment onBall_integrable)
open MathLibrary.DifferentialGeometry.SphereTube
  (RadiusSphere radiusSurface sphere_area sphere_distance exists_radial_closest sphereEuler sphere_euler)
open MathLibrary.DifferentialGeometry.CurveTube4 (omega_three)

abbrev P := E 1
abbrev V := E 2
abbrev Ambient := WithLp 2 (V×P)

def sphere5 (R : ℝ) : Set Ambient :=
  {p|p.fst∈Metric.sphere (0:V) R ∧ p.snd=0}

def tube5 (R e : ℝ) : Set Ambient :=
  {p|infDist p (sphere5 R)<e}

theorem dist_sq (p q : Ambient) :
    dist p q^2=‖p.fst-q.fst‖^2+‖p.snd-q.snd‖^2 := by
  rw [dist_eq_norm,WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- Exact metric distance to a true sphere in a three-dimensional linear
subspace, not a supplied shell formula. -/
theorem sphere5_distance_sq {R : ℝ} (hR : 0<R) (p : Ambient) :
    infDist p (sphere5 R)^2=(‖p.fst‖-R)^2+‖p.snd‖^2 := by
  obtain ⟨u,hu,hdu⟩ := exists_radial_closest (0:V) p.fst hR
  let q : Ambient := WithLp.toLp 2 (u,0)
  have hq : q∈sphere5 R := ⟨hu,rfl⟩
  have hqdist : dist p q^2=(‖p.fst‖-R)^2+‖p.snd‖^2 := by
    rw [dist_sq]
    change ‖p.fst-u‖^2+‖p.snd-0‖^2=_
    rw [←dist_eq_norm,hdu,dist_zero_right,sq_abs,sub_zero]
  have hclosest : infDist p (sphere5 R)=dist p q := by
    refine le_antisymm (infDist_le_dist_of_mem hq) ?_
    apply (le_infDist ⟨q,hq⟩).mpr
    intro y hy
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    rw [hqdist,dist_sq,hy.2,sub_zero]
    have H := abs_dist_sub_le p.fst y.fst (0:V)
    rw [Metric.mem_sphere.mp hy.1,dist_zero_right,dist_eq_norm] at H
    have Hsq := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr H
    rw [sq_abs] at Hsq
    linarith
  rw [hclosest,hqdist]

def radialRegion (R e : ℝ) : Set (V×P) :=
  {p|(‖p.1‖-R)^2+‖p.2‖^2<e^2}

theorem tube_as_region {R e : ℝ} (hR : 0<R) (he : 0<e) :
    tube5 R e=(WithLp.ofLp : Ambient→V×P) ⁻¹' radialRegion R e := by
  ext p
  change infDist p (sphere5 R)<e ↔ (‖p.fst‖-R)^2+‖p.snd‖^2<e^2
  rw [←sphere5_distance_sq hR p,sq_lt_sq₀ infDist_nonneg he.le]

theorem tube_nondegenerate {R e : ℝ} (hR : 0<R) (he : 0<e) (heR : e<R)
    {p : Ambient} (hp : p∈tube5 R e) : p.fst≠0 := by
  rw [tube_as_region hR he] at hp
  change (‖p.fst‖-R)^2+‖p.snd‖^2<e^2 at hp
  intro h
  rw [h,norm_zero,zero_sub,neg_sq] at hp
  nlinarith [sq_nonneg ‖p.snd‖,mul_pos (sub_pos.mpr heR) (add_pos hR he)]

theorem region_measurable (R e : ℝ) : MeasurableSet (radialRegion R e) := by
  have H : Continuous (fun p : V×P=>(‖p.1‖-R)^2+‖p.2‖^2) := by fun_prop
  exact (isOpen_lt H continuous_const).measurableSet

theorem region_finite {R e : ℝ} (he : 0<e) :
    (volume.prod volume : Measure (V×P)) (radialRegion R e)≠⊤ := by
  have H : radialRegion R e⊆Metric.ball (0:V) (R+e) ×ˢ Metric.ball (0:P) e := by
    intro p hp
    change (‖p.1‖-R)^2+‖p.2‖^2<e^2 at hp
    have ha : |‖p.1‖-R|<e := (sq_lt_sq₀ (abs_nonneg _) he.le).mp (by
      rw [sq_abs]; nlinarith [sq_nonneg ‖p.2‖])
    have hb : ‖p.2‖<e := (sq_lt_sq₀ (norm_nonneg _) he.le).mp (by
      nlinarith [sq_nonneg (‖p.1‖-R)])
    exact ⟨by rw [Metric.mem_ball,dist_zero_right]; linarith [(abs_lt.mp ha).2],by
      rwa [Metric.mem_ball,dist_zero_right]⟩
  apply ne_of_lt
  calc
    _ ≤ (volume.prod volume : Measure (V×P)) (Metric.ball (0:V) (R+e) ×ˢ Metric.ball (0:P) e) :=
      measure_mono H
    _ < ⊤ := by rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top

def radialCross (R e t : ℝ) : ℝ := Real.pi * max 0 (e^2-(t-R)^2)

theorem section_ball (R e : ℝ) (x : V) :
    {y : P|(x,y)∈radialRegion R e}=
      Metric.ball 0 (Real.sqrt (max 0 (e^2-(‖x‖-R)^2))) := by
  ext y
  change (‖x‖-R)^2+‖y‖^2<e^2 ↔ dist y 0<Real.sqrt (max 0 (e^2-(‖x‖-R)^2))
  rw [dist_zero_right,←sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
    Real.sq_sqrt (le_max_left _ _)]
  by_cases H : 0≤e^2-(‖x‖-R)^2
  · rw [max_eq_right H]
    constructor <;> intro h <;> linarith
  · rw [max_eq_left (le_of_not_ge H)]
    constructor <;> intro h <;> nlinarith [sq_nonneg ‖y‖]

theorem section_area (R e : ℝ) (x : V) :
    (volume : Measure P).real {y | (x,y)∈radialRegion R e}=radialCross R e ‖x‖ := by
  rw [section_ball,measureReal_def,EuclideanSpace.volume_ball_fin_two,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal Real.pi_pos.le,Real.sq_sqrt (le_max_left _ _)]
  unfold radialCross
  ring

theorem section_indicator (R e : ℝ) (x : V) :
    (∫ y,(radialRegion R e).indicator (fun _ : V×P=>(1:ℝ)) (x,y))=
      radialCross R e ‖x‖ := by
  have HS : MeasurableSet {y : P|(x,y)∈radialRegion R e} := by
    rw [section_ball]
    exact Metric.isOpen_ball.measurableSet
  have H : (fun y=>(radialRegion R e).indicator (fun _ : V×P=>(1:ℝ)) (x,y))=
      ({y : P|(x,y)∈radialRegion R e}).indicator (fun _=>(1:ℝ)) := by
    funext y
    by_cases h : (x,y)∈radialRegion R e
    · rw [indicator_of_mem h,indicator_of_mem (show y∈{y : P|(x,y)∈radialRegion R e} from h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (show y∉{y : P|(x,y)∈radialRegion R e} from h)]
  rw [H,integral_indicator HS,integral_const,smul_eq_mul,mul_one,
    measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,←measureReal_def,section_area]

/-- Fubini's theorem for the actual ambient product Lebesgue volume. -/
theorem tube_integral {R e : ℝ} (hR : 0<R) (he : 0<e) :
    (volume : Measure Ambient).real (tube5 R e)=∫ x : V,radialCross R e ‖x‖ := by
  have H := (WithLp.volume_preserving_ofLp V P).measure_preimage
    (region_measurable R e).nullMeasurableSet
  rw [←tube_as_region hR he] at H
  have hInt : Integrable ((radialRegion R e).indicator (fun _ : V×P=>(1:ℝ)))
      (volume.prod volume) := by
    rw [integrable_indicator_iff (region_measurable R e)]
    exact integrableOn_const (region_finite (R:=R) he)
  have HF := integral_prod _ hInt
  rw [integral_indicator (region_measurable R e),integral_const,smul_eq_mul,mul_one,
    measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter] at HF
  simp_rw [section_indicator] at HF
  rw [measureReal_def,H]
  exact HF

theorem radial_support {R e : ℝ} (he : 0<e) :
    (fun t=>t^2*radialCross R e t)=
      (Ioo (R-e) (R+e)).indicator (fun t=>Real.pi*t^2*(e^2-(t-R)^2)) := by
  funext t
  by_cases ht : t∈Ioo (R-e) (R+e)
  · have HA : |t-R|<e := abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have Hsq := (sq_lt_sq₀ (abs_nonneg _) he.le).mpr HA
    rw [sq_abs] at Hsq
    rw [indicator_of_mem ht,radialCross,max_eq_right (sub_nonneg.mpr Hsq.le)]
    ring
  · have HA : e≤|t-R| := by
      by_contra h
      have h' := abs_lt.mp (lt_of_not_ge h)
      exact ht ⟨by linarith [h'.1],by linarith [h'.2]⟩
    have Hsq := (sq_le_sq₀ he.le (abs_nonneg _)).mpr HA
    rw [sq_abs] at Hsq
    rw [indicator_of_notMem ht,radialCross,max_eq_left (sub_nonpos.mpr Hsq),mul_zero,mul_zero]

def primitive (R e t : ℝ) :=
  Real.pi*((e^2-R^2)*t^3/3+R*t^4/2-t^5/5)

theorem primitive_deriv (R e t : ℝ) :
    HasDerivAt (primitive R e) (Real.pi*t^2*(e^2-(t-R)^2)) t := by
  have H := (((((hasDerivAt_pow 3 t).const_mul (e^2-R^2)).div_const 3).add
    (((hasDerivAt_pow 4 t).const_mul R).div_const 2)).sub
    ((hasDerivAt_pow 5 t).div_const 5)).const_mul Real.pi
  convert H using 1
  ring

theorem radial_integral {R e : ℝ} (he : 0<e) (heR : e<R) :
    (∫ t in Ioi (0:ℝ),t^2*radialCross R e t)=
      Real.pi*(4*R^2*e^3/3+4*e^5/15) := by
  rw [radial_support he,setIntegral_indicator measurableSet_Ioo]
  have H : Ioi (0:ℝ)∩Ioo (R-e) (R+e)=Ioo (R-e) (R+e) := by
    ext t
    constructor
    · exact fun h=>h.2
    · exact fun h=>⟨(sub_pos.mpr heR).trans h.1,h⟩
  rw [H,setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := (volume:Measure ℝ))),
    ←intervalIntegral.integral_of_le (by linarith)]
  have hI : IntervalIntegrable (fun t=>Real.pi*t^2*(e^2-(t-R)^2)) volume (R-e) (R+e) := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>primitive_deriv R e t) hI]
  unfold primitive
  ring

/-- Actual metric tube volume from a genuine product-measure integral
and the true radial Haar change of variables in the three-space. -/
theorem exact_tube_volume {R e : ℝ} (hR : 0<R) (he : 0<e) (heR : e<R) :
    (volume : Measure Ambient).real (tube5 R e)=
      16*Real.pi^2*R^2*e^3/3+16*Real.pi^2*e^5/15 := by
  rw [tube_integral hR he]
  have H := integral_fun_norm_addHaar (volume : Measure V) (radialCross R e)
  simp only [finrank_euclideanSpace_fin,Nat.reduceAdd,Nat.reduceSub,nsmul_eq_mul,smul_eq_mul] at H
  rw [radial_integral he heR] at H
  change (∫ x : V,radialCross R e ‖x‖)=(3:ℝ)*(omega 2*(Real.pi*(4*R^2*e^3/3+4*e^5/15))) at H
  rw [omega_three] at H
  rw [H]
  ring

open MathLibrary.DifferentialGeometry.SidedTube (sphereS sphereMatrix sphere_shape_actual)

def embeddedShape (R : ℝ) (hR : 0<R) (p : RadiusSphere (0:V) R) (z : V) :=
  z 0 • sphereS (0:V) R hR p

def localDensity (R : ℝ) (z : V) : ℝ := (1+z 0/R)^2

/-- The existing genuine sphere shape is unchanged in its radial normal
direction; the additional ambient two-plane has constant normals. -/
theorem actual_local_density {R : ℝ} (hR : 0<R) (p : RadiusSphere (0:V) R) (z : V) :
    Matrix.det (1-embeddedShape R hR p z)=localDensity R z := by
  rw [embeddedShape,sphere_shape_actual,sphereMatrix,Matrix.det_fin_two]
  simp [Matrix.smul_apply,localDensity,div_eq_mul_inv]
  ring

theorem extra_normal_constant (w : P) (p : Ambient) :
    fderiv ℝ (fun _ : Ambient=>WithLp.toLp 2 ((0:V),w)) p=0 :=
  fderiv_const_apply _

theorem local_integral {R e : ℝ} (hR : 0<R) (he : 0<e) :
    (∫ z,localDensity R z ∂ballMeasure 2 e)=
      4*Real.pi*e^3/3+4*Real.pi*e^5/(15*R^2) := by
  have H : localDensity R=(fun z=>1+(2/R)*z 0+z 0^2/R^2) := by
    funext z
    unfold localDensity
    field_simp [hR.ne']
    ring
  rw [H]
  have i₀ : Integrable (fun _ : V=>(1:ℝ)) (ballMeasure 2 e) :=
    onBall_integrable e continuous_const
  have i₁ : Integrable (fun z=>(2/R)*z 0) (ballMeasure 2 e) :=
    onBall_integrable e (continuous_const.mul (EuclideanSpace.proj 0).continuous)
  have i₂ : Integrable (fun z : V=>z 0^2/R^2) (ballMeasure 2 e) :=
    onBall_integrable e (((EuclideanSpace.proj 0).continuous.pow 2).div_const (R^2))
  have H3 : (∫ z,1+(2/R)*z 0+z 0^2/R^2 ∂ballMeasure 2 e)=
      (∫ z,1+(2/R)*z 0 ∂ballMeasure 2 e)+(∫ z,z 0^2/R^2 ∂ballMeasure 2 e) :=
    integral_add (i₀.add i₁) i₂
  have H2 : (∫ z,1+(2/R)*z 0 ∂ballMeasure 2 e)=
      (∫ _ : V,(1:ℝ) ∂ballMeasure 2 e)+(∫ z,(2/R)*z 0 ∂ballMeasure 2 e) :=
    integral_add i₀ i₁
  change (∫ z,1+(2/R)*z 0+z 0^2/R^2 ∂ballMeasure 2 e)=_
  rw [H3,H2,integral_const,smul_eq_mul,mul_one,actual_mass 2 he,mass,omega_three,
    integral_const_mul,first_moment,integral_div,diagonal_moment he,second,omega_three]
  norm_num
  field_simp [hR.ne']
  ring

def localVolume (R : ℝ) (hR : 0<R) (e : ℝ) :=
   ∫ p,(∫ z,Matrix.det (1-embeddedShape R hR p z) ∂ballMeasure 2 e) ∂radiusSurface (0:V) R hR

/-- Math Workspace anchor: h-e2f37ef45fcd7d5b
The actual metric tube agrees with direct normal Jacobian integration and
the source's area/Euler formula, using the genuine sphere area and Euler
cell count already verified. -/
theorem comparisons {R e : ℝ} (hR : 0<R) (he : 0<e) (heR : e<R) :
    (volume : Measure Ambient).real (tube5 R e)=localVolume R hR e ∧
    (volume : Measure Ambient).real (tube5 R e)=
      omega 2*e^3*(radiusSurface (0:V) R hR).real univ+
        2*Real.pi*omega 2*e^5/5*(sphereEuler:ℝ) := by
  rw [exact_tube_volume hR he heR]
  constructor
  · unfold localVolume
    simp_rw [actual_local_density hR,local_integral hR he]
    rw [integral_const,smul_eq_mul,sphere_area]
    field_simp [hR.ne']
    ring
  · rw [omega_three,sphere_area,sphere_euler]
    push_cast
    ring

end
end MathLibrary.DifferentialGeometry.SphereTube5
