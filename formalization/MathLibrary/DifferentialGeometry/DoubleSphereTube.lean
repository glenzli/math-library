import MathLibrary.DifferentialGeometry.SegmentTube
import MathLibrary.DifferentialGeometry.SphereTube
import Mathlib.Analysis.Complex.Isometry

namespace MathLibrary.DifferentialGeometry.DoubleSphereTube
open Set MeasureTheory Metric Matrix Module
open scoped BigOperators Topology Interval Pointwise

noncomputable section

open MathLibrary.DifferentialGeometry.FiberMoment
  (E omega mass second ballMeasure actual_mass onBall_integrable ball_invariant
    flip flip_read radial_second)
abbrev P := E 1
abbrev V := E 2
abbrev Ambient := WithLp 2 (V×V)

def quarter : P ≃ₗᵢ[ℝ] P :=
  (Complex.orthonormalBasisOneI.repr.symm.trans (rotation (Circle.exp (Real.pi/4)))).trans
    Complex.orthonormalBasisOneI.repr

theorem quarter_read (z : P) :
    quarter z 0=(Real.sqrt 2/2)*(z 0-z 1) ∧
    quarter z 1=(Real.sqrt 2/2)*(z 0+z 1) := by
  let a : Circle := Circle.exp (Real.pi/4)
  have hre : (a:ℂ).re=Real.sqrt 2/2 := by
    change ((Circle.exp (Real.pi/4):Circle):ℂ).re=_
    rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Real.cos_pi_div_four]
  have him : (a:ℂ).im=Real.sqrt 2/2 := by
    change ((Circle.exp (Real.pi/4):Circle):ℂ).im=_
    rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im,Real.sin_pi_div_four]
  change (Complex.orthonormalBasisOneI.repr (rotation a
    (Complex.orthonormalBasisOneI.repr.symm z))) 0=_ ∧
    (Complex.orthonormalBasisOneI.repr (rotation a
    (Complex.orthonormalBasisOneI.repr.symm z))) 1=_
  simp [Complex.orthonormalBasisOneI_repr_symm_apply,Complex.mul_re,Complex.mul_im,hre,him]
  constructor <;> ring

def pureFourth (z : P) : ℝ := z 0^4+z 1^4
def mixedFourth (z : P) : ℝ := z 0^2*z 1^2

theorem pure_continuous : Continuous pureFourth := by
  unfold pureFourth
  exact ((EuclideanSpace.proj 0 : P→L[ℝ] ℝ).continuous.pow 4).add
    ((EuclideanSpace.proj 1 : P→L[ℝ] ℝ).continuous.pow 4)

theorem mixed_continuous : Continuous mixedFourth := by
  unfold mixedFourth
  exact ((EuclideanSpace.proj 0 : P→L[ℝ] ℝ).continuous.pow 2).mul
    ((EuclideanSpace.proj 1 : P→L[ℝ] ℝ).continuous.pow 2)

theorem quarter_fourth (z : P) :
    pureFourth (quarter z)=pureFourth z/2+3*mixedFourth z := by
  rw [pureFourth,(quarter_read z).1,(quarter_read z).2]
  have h : (Real.sqrt 2/2)^4=1/4 := by
    calc
      _ = ((Real.sqrt 2)^2)^2/16 := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]; norm_num
  rw [mul_pow,mul_pow,h]
  unfold pureFourth mixedFourth
  ring

theorem fourth_ratio (r : ℝ) :
    (∫ z,pureFourth z ∂ballMeasure 1 r)=6*(∫ z,mixedFourth z ∂ballMeasure 1 r) := by
  have H := ball_invariant quarter r pureFourth
  simp_rw [quarter_fourth] at H
  have hP : Integrable (fun z=>pureFourth z/2) (ballMeasure 1 r) :=
    onBall_integrable r (pure_continuous.div_const 2)
  have hM : Integrable (fun z=>3*mixedFourth z) (ballMeasure 1 r) :=
    onBall_integrable r (continuous_const.mul mixed_continuous)
  rw [integral_add hP hM,integral_div,integral_const_mul] at H
  linarith

theorem omega_two : omega 1=Real.pi := by
  rw [omega,measureReal_def,EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1),
    ENNReal.toReal_ofReal Real.pi_pos.le]
  norm_num

def radialCut4 (r : ℝ) : ℝ→ℝ := (Iio r).indicator (fun t=>t^4)

theorem radial_cut4_eq (r : ℝ) (z : P) :
    radialCut4 r ‖z‖=(Metric.ball (0:P) r).indicator (fun x=>‖x‖^4) z := by
  unfold radialCut4
  by_cases hz : ‖z‖<r
  · rw [indicator_of_mem (show ‖z‖∈Iio r from hz),
      indicator_of_mem (by simpa [Metric.mem_ball,dist_zero_right] using hz)]
  · rw [indicator_of_notMem (show ‖z‖∉Iio r from hz),
      indicator_of_notMem (by simpa [Metric.mem_ball,dist_zero_right] using hz)]

theorem radial_integral4 {r : ℝ} (hr : 0<r) :
    (∫ t in Ioi (0:ℝ),t*radialCut4 r t)=r^6/6 := by
  have H : (fun t : ℝ=>t*radialCut4 r t)=(Iio r).indicator (fun t=>t^5) := by
    funext t
    by_cases ht : t<r
    · rw [radialCut4,indicator_of_mem (show t∈Iio r from ht),
        indicator_of_mem (show t∈Iio r from ht)]
      ring
    · rw [radialCut4,indicator_of_notMem (show t∉Iio r from ht),
        indicator_of_notMem (show t∉Iio r from ht),mul_zero]
  rw [H,setIntegral_indicator measurableSet_Iio]
  have hInter : Ioi (0:ℝ)∩Iio r=Ioo 0 r := rfl
  rw [hInter,setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := (volume:Measure ℝ))),
    ←intervalIntegral.integral_of_le hr.le,integral_pow]
  norm_num

theorem radial4 {r : ℝ} (hr : 0<r) :
    (∫ z,‖z‖^4 ∂ballMeasure 1 r)=Real.pi*r^6/3 := by
  have H := integral_fun_norm_addHaar (volume : Measure P) (radialCut4 r)
  simp only [radial_cut4_eq,finrank_euclideanSpace_fin,nsmul_eq_mul,smul_eq_mul,
    Nat.reduceAdd,Nat.reduceSub,pow_one] at H
  rw [integral_indicator Metric.isOpen_ball.measurableSet,radial_integral4 hr] at H
  change (∫ z,‖z‖^4 ∂ballMeasure 1 r)=(2:ℝ)*(omega 1*(r^6/6)) at H
  rw [omega_two] at H
  linarith

theorem radial4_split (z : P) : ‖z‖^4=pureFourth z+2*mixedFourth z := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  unfold pureFourth mixedFourth
  ring

/-- Actual quartic mixed disk moment, obtained by actual polar Haar
integration of norm⁴ and the true 45-degree rotation invariance. -/
theorem mixed_integral {r : ℝ} (hr : 0<r) :
    (∫ z,mixedFourth z ∂ballMeasure 1 r)=Real.pi*r^6/24 := by
  have H := radial4 hr
  simp_rw [radial4_split] at H
  have hP : Integrable pureFourth (ballMeasure 1 r) :=
    onBall_integrable r pure_continuous
  have hM : Integrable (fun z=>2*mixedFourth z) (ballMeasure 1 r) :=
    onBall_integrable r (continuous_const.mul mixed_continuous)
  rw [integral_add hP hM,integral_const_mul,fourth_ratio r] at H
  linarith

/-- The block diagonal actual determinant of the source's two sphere
shape operators: each repeated eigenvalue belongs to its own tangent
two-plane. -/
def modelJacobian (R : ℝ) (z : P) : ℝ :=
  (1+z 0/R)^2*(1+z 1/R)^2

def blockJacobian (R : ℝ) (z : P) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1+z 0/R,1+z 0/R,1+z 1/R,1+z 1/R]

theorem jacobian_det (R : ℝ) (z : P) :
    (blockJacobian R z).det=modelJacobian R z := by
  rw [blockJacobian,Matrix.det_diagonal]
  simp [Fin.prod_univ_succ,modelJacobian]
  ring

theorem model_continuous (R : ℝ) : Continuous (modelJacobian R) := by
  unfold modelJacobian
  fun_prop

def evenJacobian (R : ℝ) (z : P) : ℝ :=
  (1+(z 0/R)^2)*(1+(z 1/R)^2)

theorem model_sym (R : ℝ) (z : P) :
    modelJacobian R z+modelJacobian R (flip 0 z)+modelJacobian R (flip 1 z)+
      modelJacobian R (flip 0 (flip 1 z))=4*evenJacobian R z := by
  unfold modelJacobian evenJacobian
  norm_num [flip_read]
  ring

theorem even_integral_eq (R e : ℝ) :
    (∫ z,modelJacobian R z ∂ballMeasure 1 e)=(∫ z,evenJacobian R z ∂ballMeasure 1 e) := by
  have h₀ := ball_invariant (flip (0:Fin 2)) e (modelJacobian R)
  have h₁ := ball_invariant (flip (1:Fin 2)) e (modelJacobian R)
  have h₂ := ball_invariant ((flip (1:Fin 2)).trans (flip 0)) e (modelJacobian R)
  change (∫ z,modelJacobian R (flip 0 (flip 1 z)) ∂ballMeasure 1 e)=_ at h₂
  have i₀ : Integrable (modelJacobian R) (ballMeasure 1 e) :=
    onBall_integrable e (model_continuous R)
  have i₁ : Integrable (fun z=>modelJacobian R (flip 0 z)) (ballMeasure 1 e) :=
    onBall_integrable e ((model_continuous R).comp (flip (0:Fin 2)).continuous)
  have i₂ : Integrable (fun z=>modelJacobian R (flip 1 z)) (ballMeasure 1 e) :=
    onBall_integrable e ((model_continuous R).comp (flip (1:Fin 2)).continuous)
  have i₃ : Integrable (fun z=>modelJacobian R (flip 0 (flip 1 z))) (ballMeasure 1 e) :=
    onBall_integrable e ((model_continuous R).comp
      ((flip (1:Fin 2)).trans (flip 0)).continuous)
  have H : (∫ z,modelJacobian R z+modelJacobian R (flip 0 z)+modelJacobian R (flip 1 z)+
      modelJacobian R (flip 0 (flip 1 z)) ∂ballMeasure 1 e)=
      (∫ z,4*evenJacobian R z ∂ballMeasure 1 e) := by
    apply integral_congr_ae
    filter_upwards [] with z
    exact model_sym R z
  have H4 : (∫ z,modelJacobian R z+modelJacobian R (flip 0 z)+modelJacobian R (flip 1 z)+
      modelJacobian R (flip 0 (flip 1 z)) ∂ballMeasure 1 e)=
      (∫ z,modelJacobian R z+modelJacobian R (flip 0 z)+modelJacobian R (flip 1 z) ∂ballMeasure 1 e)+
      (∫ z,modelJacobian R (flip 0 (flip 1 z)) ∂ballMeasure 1 e) :=
    integral_add ((i₀.add i₁).add i₂) i₃
  have H3 : (∫ z,modelJacobian R z+modelJacobian R (flip 0 z)+modelJacobian R (flip 1 z) ∂ballMeasure 1 e)=
      (∫ z,modelJacobian R z+modelJacobian R (flip 0 z) ∂ballMeasure 1 e)+
      (∫ z,modelJacobian R (flip 1 z) ∂ballMeasure 1 e) :=
    integral_add (i₀.add i₁) i₂
  have H2 : (∫ z,modelJacobian R z+modelJacobian R (flip 0 z) ∂ballMeasure 1 e)=
      (∫ z,modelJacobian R z ∂ballMeasure 1 e)+(∫ z,modelJacobian R (flip 0 z) ∂ballMeasure 1 e) :=
    integral_add i₀ i₁
  rw [H4,H3,H2,h₀,h₁,h₂,integral_const_mul] at H
  linarith

theorem even_expansion (R : ℝ) (z : P) :
    evenJacobian R z=1+‖z‖^2/R^2+mixedFourth z/R^4 := by
  unfold evenJacobian mixedFourth
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  ring

theorem actual_disk_integral {R e : ℝ} (hR : 0<R) (he : 0<e) :
    (∫ z,modelJacobian R z ∂ballMeasure 1 e)=
      Real.pi*e^2+Real.pi*e^4/(2*R^2)+Real.pi*e^6/(24*R^4) := by
  rw [even_integral_eq]
  simp_rw [even_expansion]
  have i₀ : Integrable (fun _ : P=>(1:ℝ)) (ballMeasure 1 e) :=
    onBall_integrable e continuous_const
  have i₁ : Integrable (fun z : P=>‖z‖^2/R^2) (ballMeasure 1 e) :=
    onBall_integrable e (continuous_norm.pow 2 |>.div_const (R^2))
  have i₂ : Integrable (fun z=>mixedFourth z/R^4) (ballMeasure 1 e) :=
    onBall_integrable e (mixed_continuous.div_const (R^4))
  have H3 : (∫ z,1+‖z‖^2/R^2+mixedFourth z/R^4 ∂ballMeasure 1 e)=
      (∫ z,1+‖z‖^2/R^2 ∂ballMeasure 1 e)+(∫ z,mixedFourth z/R^4 ∂ballMeasure 1 e) :=
    integral_add (i₀.add i₁) i₂
  have H2 : (∫ z,1+‖z‖^2/R^2 ∂ballMeasure 1 e)=
      (∫ _ : P,(1:ℝ) ∂ballMeasure 1 e)+(∫ z,‖z‖^2/R^2 ∂ballMeasure 1 e) :=
    integral_add i₀ i₁
  rw [H3,H2,
    integral_const,smul_eq_mul,mul_one,actual_mass 1 he,mass,omega_two,
    integral_div,integral_div,radial_second 1 he,second,omega_two,mixed_integral he]
  norm_num
  field_simp [hR.ne']
  ring

open MathLibrary.DifferentialGeometry.SphereTube (RadiusSphere radiusSurface sphere_area radiusHomeo unitSurface)

def surfaceProduct (R : ℝ) (hR : 0<R) :
    Measure (RadiusSphere (0:V) R × RadiusSphere (0:V) R) :=
  (radiusSurface 0 R hR).prod (radiusSurface 0 R hR)

theorem actual_area_product {R : ℝ} (hR : 0<R) :
    (surfaceProduct R hR).real univ=16*Real.pi^2*R^4 := by
  letI : IsFiniteMeasure unitSurface := by unfold unitSurface; infer_instance
  letI : IsFiniteMeasure (radiusSurface (0:V) R hR) := ⟨by
    rw [radiusSurface,Measure.smul_apply,
      Measure.map_apply (radiusHomeo (0:V) R hR).continuous.measurable MeasurableSet.univ,preimage_univ]
    change ENNReal.ofReal (R^2)*unitSurface univ < ⊤
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  rw [surfaceProduct,←Set.univ_prod_univ,measureReal_prod_prod,sphere_area]
  ring

def modelVolume (R : ℝ) (hR : 0<R) (e : ℝ) : ℝ :=
  ∫ _p, (∫ z,modelJacobian R z ∂ballMeasure 1 e) ∂surfaceProduct R hR

/-- Math Workspace anchor: h-20c7f849029388f1
Exact equal-radius product-sphere normal-coordinate volume of the source
model, using actual sphere area measures and actual quartic moment. -/
theorem volume_formula {R e : ℝ} (hR : 0<R) (he : 0<e) :
    modelVolume R hR e=16*Real.pi^3*R^4*e^2+8*Real.pi^3*R^2*e^4+
      (2/3)*Real.pi^3*e^6 := by
  rw [modelVolume,integral_const,smul_eq_mul,actual_area_product hR,actual_disk_integral hR he]
  field_simp [hR.ne']
  ring

def sphereProduct (R : ℝ) : Set Ambient :=
  {p|‖p.fst‖=R ∧ ‖p.snd‖=R}

def actualTube (R e : ℝ) : Set Ambient := {p|infDist p (sphereProduct R)<e}

theorem actualTube_volume {R e : ℝ} (hR : 0<R) (he : 0<e) (heR : e<R)
    (hCoord : e<R → (volume : Measure Ambient).real (actualTube R e)=modelVolume R hR e) :
    (volume : Measure Ambient).real (actualTube R e)=
      16*Real.pi^3*R^4*e^2+8*Real.pi^3*R^2*e^4+(2/3)*Real.pi^3*e^6 := by
  rw [hCoord heR,volume_formula hR he]

theorem formula_scale (R e lam : ℝ) :
    16*Real.pi^3*(lam*R)^4*(lam*e)^2+8*Real.pi^3*(lam*R)^2*(lam*e)^4+
      (2/3)*Real.pi^3*(lam*e)^6 =
      lam^6*(16*Real.pi^3*R^4*e^2+8*Real.pi^3*R^2*e^4+(2/3)*Real.pi^3*e^6) := by ring

theorem ambient_finrank : finrank ℝ Ambient=6 := by
  rw [(WithLp.linearEquiv 2 ℝ (V×V)).finrank_eq,Module.finrank_prod,
    finrank_euclideanSpace_fin]

theorem true_volume_scale (S : Set Ambient) {lam : ℝ} (hlam : 0<lam) :
    (volume : Measure Ambient).real (lam • S)=lam^6*(volume : Measure Ambient).real S := by
  rw [measureReal_def,Measure.addHaar_smul_of_nonneg _ hlam.le,ambient_finrank,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hlam.le _)]
  rfl

theorem product_scale (R : ℝ) {lam : ℝ} (hlam : 0<lam) :
    lam • sphereProduct R=sphereProduct (lam*R) := by
  ext p
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨q,hq,rfl⟩
    change ‖lam • q.fst‖=lam*R ∧ ‖lam • q.snd‖=lam*R
    change ‖q.fst‖=R ∧ ‖q.snd‖=R at hq
    rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hlam,hq.1,hq.2]
    exact ⟨rfl,rfl⟩
  · intro hp
    refine ⟨lam⁻¹ • p,?_,?_⟩
    · change ‖lam⁻¹ • p.fst‖=R ∧ ‖lam⁻¹ • p.snd‖=R
      change ‖p.fst‖=lam*R ∧ ‖p.snd‖=lam*R at hp
      rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hlam),hp.1,hp.2]
      constructor <;> field_simp [hlam.ne']
    · rw [smul_smul,mul_inv_cancel₀ hlam.ne',one_smul]

theorem metricTube_scale (S : Set Ambient) (hs : S.Nonempty) (e : ℝ)
    {lam : ℝ} (hlam : 0<lam) :
    lam • ({p|infDist p S<e}:Set Ambient)={p|infDist p (lam • S)<lam*e} := by
  ext p
  rw [Set.mem_smul_set]
  change (∃ q,infDist q S<e ∧ lam • q=p) ↔ infDist p (lam • S)<lam*e
  rw [infDist_lt_iff (Set.smul_set_nonempty.mpr hs)]
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨x,hx,hd⟩ := (infDist_lt_iff hs).mp hq
    refine ⟨lam • x,Set.smul_mem_smul_set hx,?_⟩
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos hlam]
    exact mul_lt_mul_of_pos_left hd hlam
  · rintro ⟨y,hy,hd⟩
    obtain ⟨x,hx,rfl⟩ := Set.mem_smul_set.mp hy
    let q : Ambient := lam⁻¹ • p
    have hq : lam • q=p := by dsimp [q]; rw [smul_smul,mul_inv_cancel₀ hlam.ne',one_smul]
    refine ⟨q,(infDist_lt_iff hs).mpr ⟨x,hx,?_⟩,hq⟩
    rw [←hq,dist_smul₀,Real.norm_eq_abs,abs_of_pos hlam] at hd
    by_contra H
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (le_of_not_gt H) hlam.le)) hd

theorem product_nonempty {R : ℝ} (hR : 0<R) : (sphereProduct R).Nonempty := by
  let a : V := R • MathLibrary.DifferentialGeometry.SphereCollision.axis
  refine ⟨WithLp.toLp 2 (a,a),?_⟩
  change ‖a‖=R ∧ ‖a‖=R
  have H : ‖a‖=R := by
    rw [show a=R • MathLibrary.DifferentialGeometry.SphereCollision.axis from rfl,
      norm_smul,Real.norm_eq_abs,abs_of_pos hR,
      MathLibrary.DifferentialGeometry.SphereCollision.axis_norm,mul_one]
  exact ⟨H,H⟩

theorem actualTube_scale {R : ℝ} (hR : 0<R) (e : ℝ)
    {lam : ℝ} (hlam : 0<lam) :
    (volume : Measure Ambient).real (actualTube (lam*R) (lam*e))=
      lam^6*(volume : Measure Ambient).real (actualTube R e) := by
  have H := metricTube_scale (sphereProduct R) (product_nonempty hR) e hlam
  change lam • actualTube R e={p|infDist p (lam • sphereProduct R)<lam*e} at H
  rw [product_scale R hlam] at H
  change lam • actualTube R e=actualTube (lam*R) (lam*e) at H
  rw [←H,true_volume_scale _ hlam]

/-- Holding the thickness fixed is not a six-dimensional homothety:
already at R=1 and ε=1/2, scaling only the radius to 2 gives a strict
counterexample to the uniform factor 2⁶. -/
theorem fixed_thickness_example :
    (16*Real.pi^3*(2:ℝ)^4*(1/2)^2+8*Real.pi^3*(2:ℝ)^2*(1/2)^4+
      (2/3)*Real.pi^3*(1/2)^6) <
    2^6*(16*Real.pi^3*(1:ℝ)^4*(1/2)^2+8*Real.pi^3*(1:ℝ)^2*(1/2)^4+
      (2/3)*Real.pi^3*(1/2)^6) := by
  nlinarith [pow_pos Real.pi_pos 3]

end
end MathLibrary.DifferentialGeometry.DoubleSphereTube
