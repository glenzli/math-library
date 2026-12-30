import MathLibrary.DifferentialGeometry.RotatingNormal
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace MathLibrary.DifferentialGeometry.FiberMoment

open Set MeasureTheory Metric
open scoped BigOperators Topology

noncomputable section

/-- A true Euclidean normal disk of any positive dimension k=m+1. -/
abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin (m+1))

variable {m : ℕ}

def ballMeasure (m : ℕ) (r : ℝ) : Measure (E m) :=
  volume.restrict (Metric.ball 0 r)

def omega (m : ℕ) : ℝ :=
  (volume : Measure (E m)).real (Metric.ball 0 1)

def mass (m : ℕ) (r : ℝ) : ℝ := omega m*r^(m+1)
def second (m : ℕ) (r : ℝ) : ℝ := omega m*r^(m+3)/(m+3:ℝ)

theorem omega_pos (m : ℕ) : 0<omega m := by
  rw [omega,measureReal_def]
  apply ENNReal.toReal_pos
  · exact (Metric.isOpen_ball.measure_pos volume ⟨0,Metric.mem_ball_self one_pos⟩).ne'
  · exact (measure_mono (Metric.ball_subset_closedBall : Metric.ball (0:E m) 1 ⊆ Metric.closedBall 0 1) |>.trans_lt ((isCompact_closedBall (0:E m) 1).measure_lt_top)).ne

theorem mass_pos (m : ℕ) {r : ℝ} (hr : 0<r) : 0<mass m r := by
  unfold mass
  exact mul_pos (omega_pos m) (pow_pos hr _)

theorem actual_mass (m : ℕ) {r : ℝ} (hr : 0<r) :
    (ballMeasure m r).real univ=mass m r := by
  rw [ballMeasure,measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    Measure.addHaar_ball_of_pos (volume : Measure (E m)) 0 hr,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  change r^(m+1)*omega m=mass m r
  unfold mass
  ring

theorem onBall_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℝ) {f : E m→F} (hf : Continuous f) : Integrable f (ballMeasure m r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:E m) r)).mono_set
    Metric.ball_subset_closedBall

def flip (i : Fin (m+1)) : E m ≃ₗᵢ[ℝ] E m :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun j : Fin (m+1) =>
    if j=i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

theorem flip_read (i j : Fin (m+1)) (z : E m) :
    flip i z j=if j=i then -z j else z j := by
  by_cases h : j=i <;> simp [flip,h,LinearIsometryEquiv.piLpCongrRight_apply]

def swap (i j : Fin (m+1)) : E m ≃ₗᵢ[ℝ] E m :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)

theorem swap_read_self (i j : Fin (m+1)) (z : E m) : swap i j z i=z j := by
  simp [swap,LinearIsometryEquiv.piLpCongrLeft_apply,Equiv.piCongrLeft']

/-- A true linear Euclidean isometry preserves the integral on the real
Lebesgue-measured disk, since it preserves both its norm and volume. -/
theorem ball_invariant (e : E m ≃ₗᵢ[ℝ] E m) (r : ℝ) (f : E m→ℝ) :
    (∫ z,f (e z) ∂ballMeasure m r)=(∫ z,f z ∂ballMeasure m r) := by
  have H := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    ((Metric.ball (0:E m) r).indicator f)
  have He : (fun z : E m=>(Metric.ball (0:E m) r).indicator f (e z))=
      (Metric.ball (0:E m) r).indicator (fun z=>f (e z)) := by
    funext z
    by_cases hz : ‖z‖<r
    · have h₁ : z∈Metric.ball (0:E m) r := by simpa [Metric.mem_ball,dist_zero_right] using hz
      have h₂ : e z∈Metric.ball (0:E m) r := by simpa [Metric.mem_ball,dist_zero_right,e.norm_map] using hz
      rw [indicator_of_mem h₁,indicator_of_mem h₂]
    · have h₁ : z∉Metric.ball (0:E m) r := by simpa [Metric.mem_ball,dist_zero_right] using hz
      have h₂ : e z∉Metric.ball (0:E m) r := by simpa [Metric.mem_ball,dist_zero_right,e.norm_map] using hz
      rw [indicator_of_notMem h₁,indicator_of_notMem h₂]
  rw [He,integral_indicator Metric.isOpen_ball.measurableSet,
    integral_indicator Metric.isOpen_ball.measurableSet] at H
  exact H

theorem first_moment (r : ℝ) (i : Fin (m+1)) :
    (∫ z,z i ∂ballMeasure m r)=0 := by
  have H := ball_invariant (flip i) r (fun z=>z i)
  simp only [flip_read,if_true] at H
  rw [integral_neg] at H
  linarith

theorem mixed_moment (r : ℝ) {i j : Fin (m+1)} (hij : i≠j) :
    (∫ z,z i*z j ∂ballMeasure m r)=0 := by
  have H := ball_invariant (flip i) r (fun z=>z i*z j)
  simp only [flip_read,if_true,if_neg (Ne.symm hij),neg_mul] at H
  rw [integral_neg] at H
  linarith

theorem diagonal_equal (r : ℝ) (i j : Fin (m+1)) :
    (∫ z,z i^2 ∂ballMeasure m r)=(∫ z,z j^2 ∂ballMeasure m r) := by
  have H := ball_invariant (swap i j) r (fun z=>z i^2)
  simp only [swap_read_self] at H
  exact H.symm

def radialCut (r : ℝ) : ℝ→ℝ := (Iio r).indicator (fun t=>t^2)

theorem radial_cut_eq (r : ℝ) (z : E m) :
    radialCut r ‖z‖=(Metric.ball (0:E m) r).indicator (fun x=>‖x‖^2) z := by
  unfold radialCut
  by_cases hz : ‖z‖<r
  · rw [indicator_of_mem (show ‖z‖∈Iio r from hz),
      indicator_of_mem (by simpa [Metric.mem_ball,dist_zero_right] using hz)]
  · rw [indicator_of_notMem (show ‖z‖∉Iio r from hz),
      indicator_of_notMem (by simpa [Metric.mem_ball,dist_zero_right] using hz)]

theorem radial_integral (m : ℕ) {r : ℝ} (hr : 0<r) :
    (∫ t in Ioi (0:ℝ),t^m*radialCut r t)=r^(m+3)/(m+3:ℝ) := by
  have H : (fun t : ℝ=>t^m*radialCut r t)=(Iio r).indicator (fun t=>t^(m+2)) := by
    funext t
    by_cases ht : t<r
    · rw [radialCut,indicator_of_mem (show t∈Iio r from ht),
        indicator_of_mem (show t∈Iio r from ht),pow_add]
    · rw [radialCut,indicator_of_notMem (show t∉Iio r from ht),
        indicator_of_notMem (show t∉Iio r from ht),mul_zero]
  rw [H,setIntegral_indicator measurableSet_Iio]
  have hInter : Ioi (0:ℝ)∩Iio r=Ioo 0 r := rfl
  rw [hInter,setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := (volume:Measure ℝ))),
    ← intervalIntegral.integral_of_le hr.le,integral_pow]
  norm_num [Nat.add_assoc]
  ring

/-- Polar decomposition of genuine Lebesgue volume on the ball computes
the full radial second moment, in arbitrary positive dimension. -/
theorem radial_second (m : ℕ) {r : ℝ} (hr : 0<r) :
    (∫ z,‖z‖^2 ∂ballMeasure m r)=(m+1:ℝ)*second m r := by
  have H := integral_fun_norm_addHaar (volume : Measure (E m)) (radialCut r)
  simp only [radial_cut_eq,finrank_euclideanSpace_fin,Nat.add_sub_cancel,nsmul_eq_mul,smul_eq_mul] at H
  rw [integral_indicator Metric.isOpen_ball.measurableSet,radial_integral m hr] at H
  change (∫ z,‖z‖^2 ∂ballMeasure m r)=(m+1:ℝ)*second m r
  unfold second omega
  convert H using 1
  push_cast
  ring

theorem squared_integrable (r : ℝ) (i : Fin (m+1)) :
    Integrable (fun z : E m=>z i^2) (ballMeasure m r) :=
  onBall_integrable r ((EuclideanSpace.proj i).continuous.pow 2)

theorem diagonal_moment {r : ℝ} (hr : 0<r) (i : Fin (m+1)) :
    (∫ z,z i^2 ∂ballMeasure m r)=second m r := by
  have Hnorm : (fun z : E m=>‖z‖^2)=(fun z=>∑ j : Fin (m+1),z j^2) :=
    funext EuclideanSpace.real_norm_sq_eq
  have HS : (∫ z,‖z‖^2 ∂ballMeasure m r)=
      ∑ j : Fin (m+1),∫ z,z j^2 ∂ballMeasure m r := by
    rw [Hnorm,integral_finset_sum _ (fun j _=>squared_integrable r j)]
  have HD : (∑ j : Fin (m+1),∫ z,z j^2 ∂ballMeasure m r)=
      (m+1:ℝ)*(∫ z,z i^2 ∂ballMeasure m r) := by
    simp_rw [diagonal_equal r _ i]
    simp
  rw [radial_second m hr,HD] at HS
  exact (mul_left_cancel₀ (by positivity : (m+1:ℝ)≠0) HS).symm

theorem cross_integrable (r : ℝ) (i j : Fin (m+1)) :
    Integrable (fun z : E m=>z i*z j) (ballMeasure m r) :=
  onBall_integrable r ((EuclideanSpace.proj i).continuous.mul (EuclideanSpace.proj j).continuous)

def weight (κ z : E m) : ℝ := 1-∑ j : Fin (m+1),κ j*z j

theorem weight_continuous (κ : E m) : Continuous (weight κ) := by
  unfold weight
  fun_prop

theorem weight_mass (κ : E m) {r : ℝ} (hr : 0<r) :
    (∫ z,weight κ z ∂ballMeasure m r)=mass m r := by
  have H : Integrable (fun z=>∑ j : Fin (m+1),κ j*z j) (ballMeasure m r) :=
    onBall_integrable r (by fun_prop)
  unfold weight
  have H1 : Integrable (fun _ : E m => (1:ℝ)) (ballMeasure m r) :=
    onBall_integrable r continuous_const
  have HS : (∫ z,∑ j : Fin (m+1),κ j*z j ∂ballMeasure m r) =
      ∑ j : Fin (m+1),∫ z,κ j*z j ∂ballMeasure m r :=
    integral_finset_sum _ (fun j _=>onBall_integrable r
      (continuous_const.mul (EuclideanSpace.proj j).continuous))
  rw [integral_sub H1 H,integral_const,smul_eq_mul,mul_one,actual_mass m hr,HS]
  simp [integral_const_mul,first_moment]

theorem weighted_coord (κ : E m) {r : ℝ} (hr : 0<r) (i : Fin (m+1)) :
    (∫ z,z i*weight κ z ∂ballMeasure m r)= -(second m r)*κ i := by
  have Hfun : (fun z : E m=>z i*weight κ z)=
      (fun z=>z i-∑ j : Fin (m+1),κ j*(z i*z j)) := by
    funext z
    unfold weight
    rw [mul_sub,mul_one,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have HF : Integrable (fun z=>∑ j : Fin (m+1),κ j*(z i*z j)) (ballMeasure m r) :=
    onBall_integrable r (by fun_prop)
  have H1 : Integrable (fun z : E m=>z i) (ballMeasure m r) :=
    onBall_integrable r (EuclideanSpace.proj i).continuous
  rw [Hfun,integral_sub H1 HF,
    first_moment,integral_finset_sum _ (fun j _=>(cross_integrable r i j).const_mul (κ j))]
  simp_rw [integral_const_mul]
  have Hdiag : (∑ j : Fin (m+1),κ j*(∫ z,z i*z j ∂ballMeasure m r))=
      κ i*second m r := by
    rw [Finset.sum_eq_single i]
    · simp_rw [← pow_two,diagonal_moment hr]
    · intro j _ hji
      rw [mixed_moment r (Ne.symm hji),mul_zero]
    · simp
  rw [Hdiag]
  ring

theorem weight_vector (κ : E m) {r : ℝ} (hr : 0<r) :
    (∫ z,weight κ z • z ∂ballMeasure m r)=-(second m r) • κ := by
  have H : Integrable (fun z=>weight κ z • z) (ballMeasure m r) :=
    onBall_integrable r ((weight_continuous κ).smul continuous_id)
  ext i
  change (EuclideanSpace.proj i) (∫ z,weight κ z • z ∂ballMeasure m r)=_
  rw [← (EuclideanSpace.proj i).integral_comp_comm H]
  change (∫ z,weight κ z*z i ∂ballMeasure m r)=-(second m r)*κ i
  simp_rw [mul_comm (weight κ _) _]
  exact weighted_coord κ hr i

section Physical
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

def moment (γ : W) (N : E m→L[ℝ] W) (κ : E m) (r : ℝ) : W :=
  ∫ z,weight κ z • (γ+N z) ∂ballMeasure m r

/-- Math Workspace anchor: h-e9a8a891d49518aa
The actual weighted mean of the physical affine normal-disk positions. -/
def mean (γ : W) (N : E m→L[ℝ] W) (κ : E m) (r : ℝ) : W :=
  (∫ z,weight κ z ∂ballMeasure m r)⁻¹ • moment γ N κ r

theorem first_vector_moment (γ : W) (N : E m→L[ℝ] W) (κ : E m) {r : ℝ} (hr : 0<r) :
    moment γ N κ r=mass m r • γ-second m r • N κ := by
  have hγ : Integrable (fun z=>weight κ z • γ) (ballMeasure m r) :=
    onBall_integrable r ((weight_continuous κ).smul continuous_const)
  have hN : Integrable (fun z=>weight κ z • N z) (ballMeasure m r) :=
    onBall_integrable r ((weight_continuous κ).smul N.continuous)
  have hV : Integrable (fun z=>weight κ z • z) (ballMeasure m r) :=
    onBall_integrable r ((weight_continuous κ).smul continuous_id)
  unfold moment
  simp_rw [smul_add]
  have H : (∫ z,weight κ z • γ+weight κ z • N z ∂ballMeasure m r)=
      (∫ z,weight κ z • γ ∂ballMeasure m r)+(∫ z,weight κ z • N z ∂ballMeasure m r) :=
    integral_add hγ hN
  rw [H,integral_smul_const,weight_mass κ hr]
  have HN : (∫ z,weight κ z • N z ∂ballMeasure m r)=
      N (∫ z,weight κ z • z ∂ballMeasure m r) := by
    rw [← N.integral_comp_comm hV]
    simp_rw [map_smul]
  rw [HN,weight_vector κ hr,map_smul,neg_smul,sub_eq_add_neg]

theorem second_mass_ratio (m : ℕ) {r : ℝ} (hr : 0<r) :
    second m r/mass m r=r^2/(m+3:ℝ) := by
  unfold second mass
  have hω := (omega_pos m).ne'
  have hp : r^(m+1)≠0 := pow_ne_zero _ hr.ne'
  have hD : (m+3:ℝ)≠0 := by positivity
  have H : r^(m+3)=r^(m+1)*r^2 := by rw [show m+3=m+1+2 by omega,pow_add]
  rw [H]
  field_simp [hω,hp,hD]

theorem mean_formula (γ : W) (N : E m→L[ℝ] W) (κ : E m) {r : ℝ} (hr : 0<r) :
    mean γ N κ r=γ-(r^2/(m+3:ℝ)) • N κ := by
  rw [mean,weight_mass κ hr,first_vector_moment γ N κ hr,smul_sub,smul_smul,
    inv_mul_cancel₀ (mass_pos m hr).ne',one_smul,smul_smul,mul_comm ((mass m r)⁻¹),
    ← div_eq_mul_inv,second_mass_ratio m hr]

theorem mean_bias (γ : W) (N : E m→L[ℝ] W) (κ : E m) {r : ℝ} (hr : 0<r) :
    mean γ N κ r-γ= -(r^2/(m+3:ℝ)) • N κ := by
  rw [mean_formula γ N κ hr,neg_smul]
  abel

/-- In a circular tube the true curvature vector is −u/R where u
is the outward radial unit direction. Hence the physical displacement
is a strictly positive multiple of that direction. The source's circular
curvature relation is used explicitly, not an assumed centroid. -/
theorem circle_outward
    (γ u : W) (N : E 1→L[ℝ] W) (κ : E 1) {R r : ℝ}
    (hR : 0<R) (hr : 0<r) (hκ : N κ=-(R⁻¹) • u) :
    mean γ N κ r-γ=(r^2/(4*R)) • u ∧ 0<r^2/(4*R) := by
  rw [mean_bias γ N κ hr,hκ,smul_smul]
  refine ⟨?_,by positivity⟩
  norm_num
  congr 1
  field_simp [hR.ne']

end Physical

section Circular

open MathLibrary.DifferentialGeometry.CurvatureExamples (vec3)
local notation "V" => EuclideanSpace ℝ (Fin 3)

def e₀ : V := vec3 1 0 0
def e₁ : V := vec3 0 1 0
def e₂ : V := vec3 0 0 1

def circleRadial (R s : ℝ) : V := Real.cos (s/R) • e₀+Real.sin (s/R) • e₁

def circlePosition (R s : ℝ) : V :=
  (R*Real.cos (s/R)) • e₀+(R*Real.sin (s/R)) • e₁

def circleT (R s : ℝ) : V := (-Real.sin (s/R)) • e₀+Real.cos (s/R) • e₁

theorem circle_position_deriv {R : ℝ} (hR : 0<R) (s : ℝ) :
    HasDerivAt (circlePosition R) (circleT R s) s := by
  have hθ := (hasDerivAt_id s).div_const R
  have hc : HasDerivAt (fun x=>R*Real.cos (x/R)) (-Real.sin (s/R)) s := by
    convert hθ.cos.const_mul R using 1
    simp only [id_eq]
    field_simp [hR.ne']
  have hs : HasDerivAt (fun x=>R*Real.sin (x/R)) (Real.cos (s/R)) s := by
    convert hθ.sin.const_mul R using 1
    simp only [id_eq]
    field_simp [hR.ne']
  exact (hc.smul_const e₀).add (hs.smul_const e₁)

theorem circle_tangent_deriv (R s : ℝ) :
    HasDerivAt (circleT R) (-(R⁻¹) • circleRadial R s) s := by
  have hθ := (hasDerivAt_id s).div_const R
  have H := (hθ.sin.neg.smul_const e₀).add (hθ.cos.smul_const e₁)
  convert H using 1
  unfold circleRadial
  simp only [id_eq,one_div]
  module

theorem circle_curvature {R : ℝ} (hR : 0<R) (s : ℝ) :
    deriv (deriv (circlePosition R)) s=-(R⁻¹) • circleRadial R s := by
  have H : deriv (circlePosition R)=circleT R :=
    funext fun t=>(circle_position_deriv hR t).deriv
  rw [H,(circle_tangent_deriv R s).deriv]

def circleNormal (R s : ℝ) : E 1→L[ℝ] V :=
  (EuclideanSpace.proj (0:Fin 2) : E 1→L[ℝ] ℝ).smulRight (-(circleRadial R s))+
    (EuclideanSpace.proj (1:Fin 2) : E 1→L[ℝ] ℝ).smulRight e₂

def circleK (R : ℝ) : E 1 := EuclideanSpace.single 0 R⁻¹

theorem circle_normal_curvature {R : ℝ} (hR : 0<R) (s : ℝ) :
    circleNormal R s (circleK R)=deriv (deriv (circlePosition R)) s := by
  rw [circle_curvature hR]
  simp [circleNormal,circleK,smul_neg,neg_smul]

theorem actual_circle_bias {R r : ℝ} (hR : 0<R) (hr : 0<r) (s : ℝ) :
    mean (circlePosition R s) (circleNormal R s) (circleK R) r-circlePosition R s=
      (r^2/(4*R)) • circleRadial R s := by
  apply (circle_outward _ _ _ _ hR hr _).1
  rw [circle_normal_curvature hR,circle_curvature hR]

theorem circle_tangent_period {R : ℝ} (hR : 0<R) :
    circleT R (2*Real.pi*R)=circleT R 0 := by
  have H : 2*Real.pi*R/R=2*Real.pi := mul_div_cancel_right₀ _ hR.ne'
  simp [circleT,H,Real.sin_two_pi,Real.cos_two_pi]

theorem circle_bias_cancels {R r : ℝ} (hR : 0<R) (hr : 0<r) :
    (∫ s in (0:ℝ)..(2*Real.pi*R),
      mean (circlePosition R s) (circleNormal R s) (circleK R) r-circlePosition R s)=0 := by
  simp_rw [actual_circle_bias hR hr]
  have H (s : ℝ) : HasDerivAt (fun t=>-(r^2/4) • circleT R t)
      ((r^2/(4*R)) • circleRadial R s) s := by
    convert (circle_tangent_deriv R s).const_smul (-(r^2/4)) using 1
    rw [smul_smul]
    congr 1
    field_simp [hR.ne']
  have HC : Continuous (fun s : ℝ=>(r^2/(4*R)) • circleRadial R s) := by
    unfold circleRadial
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>H s)
    (HC.intervalIntegrable _ _),circle_tangent_period hR,sub_self]

/-- The displayed circle parameter really has unit-speed tangent and unit
outward radial direction; both statements use the genuine Euclidean norm. -/
theorem circle_radial_tangent_unit (R s : ℝ) :
    ‖circleRadial R s‖=1 ∧ ‖circleT R s‖=1 := by
  have hr := EuclideanSpace.real_norm_sq_eq (circleRadial R s)
  have ht := EuclideanSpace.real_norm_sq_eq (circleT R s)
  simp [Fin.sum_univ_three,circleRadial,e₀,e₁,circleT] at hr ht
  constructor
  · rcases hr with h|h
    · exact h
    · have h' : ‖circleRadial R s‖= -1 := h
      linarith [norm_nonneg (circleRadial R s)]
  · rcases ht with h|h
    · simpa [circleT,e₀,e₁,neg_smul] using h
    · have h' : ‖circleT R s‖= -1 := by simpa [circleT,e₀,e₁,neg_smul] using h
      linarith [norm_nonneg (circleT R s)]

theorem circle_position_radial (R s : ℝ) : circlePosition R s=R • circleRadial R s := by
  unfold circlePosition circleRadial
  rw [smul_add,smul_smul,smul_smul]

theorem circle_radial_integral {R : ℝ} (hR : 0<R) :
    (∫ s in (0:ℝ)..(2*Real.pi*R),circleRadial R s)=0 := by
  have H (s : ℝ) : HasDerivAt (fun t=>-R • circleT R t) (circleRadial R s) s := by
    convert (circle_tangent_deriv R s).const_smul (-R) using 1
    rw [smul_smul,show (-R)*(-(R⁻¹))=1 by field_simp [hR.ne'],one_smul]
  have HC : Continuous (circleRadial R) := by unfold circleRadial; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>H s)
    (HC.intervalIntegrable _ _),circle_tangent_period hR,sub_self]

/-- In addition to cancellation of the signed bias, the actual weighted
normal-disk mean integrates to the center; the total weight is constant. -/
theorem circle_mean_integral {R r : ℝ} (hR : 0<R) (hr : 0<r) :
    (∫ s in (0:ℝ)..(2*Real.pi*R),
      mean (circlePosition R s) (circleNormal R s) (circleK R) r)=0 := by
  have HM (s : ℝ) :
      mean (circlePosition R s) (circleNormal R s) (circleK R) r =
        (R+r^2/(4*R)) • circleRadial R s := by
    rw [add_smul,←circle_position_radial,←actual_circle_bias hR hr s]
    abel
  simp_rw [HM]
  rw [intervalIntegral.integral_smul,circle_radial_integral hR,smul_zero]

end Circular
end
end MathLibrary.DifferentialGeometry.FiberMoment
