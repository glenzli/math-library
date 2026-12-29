import MathLibrary.ApproximationTheory.JacksonModulus
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace MathLibrary.ApproximationTheory
open Set Filter MeasureTheory Polynomial Polynomial.Chebyshev
open scoped BigOperators Topology Interval
noncomputable section

abbrev VPContinuous := C(JacksonInterval,ℝ)

def vpCosPoint (t : ℝ) : JacksonInterval :=
  ⟨Real.cos t, Real.neg_one_le_cos t, Real.cos_le_one t⟩

theorem vp_lift_apply (f : VPContinuous) (t : ℝ) : jacksonLift f t=f (vpCosPoint t) := rfl

theorem vp_lift_continuous (f : VPContinuous) : Continuous (jacksonLift f) :=
  f.continuous.comp (Real.continuous_cos.subtype_mk _)

theorem vp_lift_even (f : VPContinuous) (t : ℝ) : jacksonLift f (-t)=jacksonLift f t :=
  congrArg f (Subtype.ext (Real.cos_neg t))

theorem vp_lift_periodic (f : VPContinuous) : Function.Periodic (jacksonLift f) (2*Real.pi) :=
  fun t => congrArg f (Subtype.ext (Real.cos_add_two_pi t))

theorem vp_cos_surjective : Function.Surjective vpCosPoint :=
  fun x => ⟨Real.arccos x,Subtype.ext (Real.cos_arccos x.2.1 x.2.2)⟩

theorem vp_norm_lift_iff (f : VPContinuous) (B : ℝ) (hB : 0≤B) :
    ‖f‖≤B ↔ ∀ t : ℝ, |jacksonLift f t|≤B := by
  rw [ContinuousMap.norm_le _ hB]
  constructor
  · intro h t
    simpa [vp_lift_apply,Real.norm_eq_abs] using h (vpCosPoint t)
  · intro h x
    obtain ⟨t,rfl⟩ := vp_cos_surjective x
    simpa [vp_lift_apply,Real.norm_eq_abs] using h t

def vpCheb (k : ℕ) : VPContinuous := (T ℝ (k:ℤ)).toContinuousMapOn (Icc (-1:ℝ) 1)

theorem vp_cheb_cos (k : ℕ) (t : ℝ) :
    jacksonLift (vpCheb k) t=Real.cos ((k:ℝ)*t) := by
  change (T ℝ (k:ℤ)).eval (Real.cos t)=_
  rw [T_real_cos]
  simp

theorem vp_cheb_norm (k : ℕ) : ‖vpCheb k‖=1 := by
  apply le_antisymm
  · apply (vp_norm_lift_iff _ _ (by norm_num)).mpr
    intro t
    rw [vp_cheb_cos]
    exact abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  · have h := (vpCheb k).norm_coe_le_norm (vpCosPoint 0)
    rw [Real.norm_eq_abs,← vp_lift_apply,vp_cheb_cos,mul_zero,Real.cos_zero,abs_one] at h
    exact h

def vpCoefficient (f : VPContinuous) (k : ℕ) : ℝ :=
  (∫ t in -Real.pi..Real.pi,jacksonLift f t*Real.cos ((k:ℝ)*t))/(2*Real.pi)

private theorem vp_integral_cos (k : ℤ) :
    (∫ t in -Real.pi..Real.pi, Real.cos ((k:ℝ)*t)) =
      if k=0 then 2*Real.pi else 0 := by
  by_cases hk : k=0
  · subst k
    simp
    ring
  · have hkR : (k:ℝ)≠0 := by exact_mod_cast hk
    rw [intervalIntegral.integral_comp_mul_left _ hkR,integral_cos]
    have h1 : Real.sin ((k:ℝ)*Real.pi)=0 := Real.sin_int_mul_pi k
    have h2 : Real.sin ((k:ℝ)*(-Real.pi))=0 := by
      rw [mul_neg,Real.sin_neg,h1,neg_zero]
    simp [h1,hk]

private theorem vp_integral_cos_product (j k : ℕ) :
    (∫ t in -Real.pi..Real.pi, Real.cos ((j:ℝ)*t)*Real.cos ((k:ℝ)*t)) =
      if j=k then (if j=0 then 2*Real.pi else Real.pi) else 0 := by
  have hf : (fun t : ℝ => Real.cos ((j:ℝ)*t)*Real.cos ((k:ℝ)*t)) =
      fun t : ℝ => (1/2:ℝ)*(Real.cos (((j:ℤ)-(k:ℤ):ℤ)*t)+Real.cos (((j+k:ℤ):ℤ)*t)) := by
    funext t
    push_cast
    rw [sub_mul,add_mul,Real.cos_sub,Real.cos_add]
    ring
  rw [hf,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    vp_integral_cos,vp_integral_cos]
  split_ifs <;> (try omega) <;> ring

theorem vp_coefficient_cheb (j k : ℕ) :
    vpCoefficient (vpCheb j) k=if j=k then (if j=0 then 1 else 1/2) else 0 := by
  unfold vpCoefficient
  simp_rw [vp_cheb_cos]
  rw [vp_integral_cos_product]
  split_ifs
  · field_simp [Real.pi_ne_zero]
  · field_simp [Real.pi_ne_zero]
  · simp

theorem vp_coefficient_add (f g : VPContinuous) (k : ℕ) :
    vpCoefficient (f+g) k=vpCoefficient f k+vpCoefficient g k := by
  unfold vpCoefficient
  simp only [vp_lift_apply,ContinuousMap.add_apply,add_mul]
  rw [intervalIntegral.integral_add (by
    apply Continuous.intervalIntegrable
    exact (vp_lift_continuous f).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))) (by
    apply Continuous.intervalIntegrable
    exact (vp_lift_continuous g).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))]
  ring

theorem vp_coefficient_smul (r : ℝ) (f : VPContinuous) (k : ℕ) :
    vpCoefficient (r•f) k=r*vpCoefficient f k := by
  unfold vpCoefficient
  simp only [vp_lift_apply,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

def vpKernel (N : ℕ) (w : ℕ→ℝ) (t : ℝ) : ℝ :=
  w 0 + 2*∑ j ∈ Finset.range N, w (j+1)*Real.cos ((j+1:ℝ)*t)

def vpKernelPolynomial (N : ℕ) (w : ℕ→ℝ) : ℝ[X] :=
  Polynomial.C (w 0) + 2 • ∑ j ∈ Finset.range N,
    Polynomial.C (w (j+1))*T ℝ (j+1:ℤ)

theorem vp_kernel_polynomial_eval (N : ℕ) (w : ℕ→ℝ) (t : ℝ) :
    (vpKernelPolynomial N w).eval (Real.cos t)=vpKernel N w t := by
  simp [vpKernelPolynomial,vpKernel,Polynomial.eval_finset_sum,T_real_cos]

theorem vp_kernel_continuous (N : ℕ) (w : ℕ→ℝ) : Continuous (vpKernel N w) := by
  unfold vpKernel
  fun_prop

theorem vp_kernel_even (N : ℕ) (w : ℕ→ℝ) (t : ℝ) :
    vpKernel N w (-t)=vpKernel N w t := by
  simp [vpKernel,mul_neg,Real.cos_neg]

theorem vp_kernel_periodic (N : ℕ) (w : ℕ→ℝ) : Function.Periodic (vpKernel N w) (2*Real.pi) := by
  intro t
  unfold vpKernel
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [mul_add]
  have h := Real.cos_add_nat_mul_two_pi ((j+1:ℝ)*t) (j+1)
  push_cast at h
  exact h

theorem vp_kernel_integral (N : ℕ) (w : ℕ→ℝ) :
    (∫ t in -Real.pi..Real.pi,vpKernel N w t)=2*Real.pi*w 0 := by
  unfold vpKernel
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finset_sum]
  · simp only [intervalIntegral.integral_const,smul_eq_mul,sub_neg_eq_add]
    have h (j : ℕ) : (∫ t in -Real.pi..Real.pi,w (j+1)*Real.cos ((j+1:ℝ)*t))=0 := by
      rw [intervalIntegral.integral_const_mul]
      have hh := vp_integral_cos ((j:ℤ)+1)
      have he : (j:ℤ)+1≠0 := by omega
      rw [if_neg he] at hh
      push_cast at hh
      rw [hh,mul_zero]
    simp_rw [h,Finset.sum_const_zero,mul_zero,add_zero]
    ring
  · intro j _
    apply Continuous.intervalIntegrable
    fun_prop

def vpPolynomial (N : ℕ) (w : ℕ→ℝ) (f : VPContinuous) : ℝ[X] :=
  Polynomial.C (w 0*vpCoefficient f 0) +
    ∑ j ∈ Finset.range N,Polynomial.C (2*w (j+1)*vpCoefficient f (j+1))*T ℝ (j+1:ℤ)

def vpFilter (N : ℕ) (w : ℕ→ℝ) (f : VPContinuous) : VPContinuous :=
  (vpPolynomial N w f).toContinuousMapOn (Icc (-1:ℝ) 1)

theorem vp_polynomial_degree (N : ℕ) (w : ℕ→ℝ) (f : VPContinuous) :
    (vpPolynomial N w f).natDegree≤N := by
  unfold vpPolynomial
  apply (natDegree_add_le_of_le (m:=N) (n:=N) ?_ ?_).trans (max_self _).le
  · exact (natDegree_C _).le.trans (Nat.zero_le _)
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_T]
    have h : ((j:ℤ)+1).natAbs=j+1 := by omega
    rw [h]
    exact Nat.succ_le_of_lt (Finset.mem_range.mp hj)

theorem vp_filter_sum (N : ℕ) (w : ℕ→ℝ) (f : VPContinuous) :
    vpFilter N w f=(w 0*vpCoefficient f 0) • vpCheb 0+
      ∑ j ∈ Finset.range N,(2*w (j+1)*vpCoefficient f (j+1)) • vpCheb (j+1) := by
  ext x
  change (vpPolynomial N w f).eval (x:ℝ)=_
  simp [vpPolynomial,ContinuousMap.sum_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    vpCheb,smul_eq_mul,T_zero]
  rw [Polynomial.eval_finset_sum]
  simp

theorem vp_filter_add (N : ℕ) (w : ℕ→ℝ) (f g : VPContinuous) :
    vpFilter N w (f+g)=vpFilter N w f+vpFilter N w g := by
  simp_rw [vp_filter_sum,vp_coefficient_add,mul_add,add_smul,Finset.sum_add_distrib]
  abel

theorem vp_filter_smul (N : ℕ) (w : ℕ→ℝ) (r : ℝ) (f : VPContinuous) :
    vpFilter N w (r•f)=r•vpFilter N w f := by
  simp_rw [vp_filter_sum,vp_coefficient_smul,smul_add,Finset.smul_sum,smul_smul]
  congr 1
  · congr 1; ring
  · apply Finset.sum_congr rfl
    intro j _
    congr 1; ring

private theorem vp_sine_integral (f : VPContinuous) (k : ℕ) :
    (∫ t in -Real.pi..Real.pi,jacksonLift f t*Real.sin ((k:ℝ)*t))=0 := by
  let h (t : ℝ) := jacksonLift f t*Real.sin ((k:ℝ)*t)
  have he : ∀ t, h (-t)= -h t := by
    intro t
    simp [h,vp_lift_even,mul_neg,Real.sin_neg]
  have hneg := intervalIntegral.integral_comp_neg (a:= -Real.pi) (b:=Real.pi) h
  simp only [neg_neg,he,intervalIntegral.integral_neg] at hneg
  change (∫ t in -Real.pi..Real.pi,h t)=0
  linarith

private theorem vp_cos_integral_shift (f : VPContinuous) (k : ℕ) (θ : ℝ) :
    (∫ t in -Real.pi..Real.pi,jacksonLift f t*Real.cos ((k:ℝ)*(θ-t)))/(2*Real.pi)=
      vpCoefficient f k*Real.cos ((k:ℝ)*θ) := by
  have hg := vp_lift_continuous f
  have hfun : (fun t => jacksonLift f t*Real.cos ((k:ℝ)*(θ-t))) =
    fun t => Real.cos ((k:ℝ)*θ)*(jacksonLift f t*Real.cos ((k:ℝ)*t))+
      Real.sin ((k:ℝ)*θ)*(jacksonLift f t*Real.sin ((k:ℝ)*t)) := by
    funext t
    rw [mul_sub,Real.cos_sub]
    ring
  rw [hfun,intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,vp_sine_integral,mul_zero,add_zero]
  unfold vpCoefficient
  ring

theorem vp_filter_convolution (N : ℕ) (w : ℕ→ℝ) (f : VPContinuous) (θ : ℝ) :
    jacksonLift (vpFilter N w f) θ =
      (∫ t in -Real.pi..Real.pi,jacksonLift f (θ-t)*vpKernel N w t)/(2*Real.pi) := by
  let H (t : ℝ) := jacksonLift f t*vpKernel N w (θ-t)
  have hper : Function.Periodic H (2*Real.pi) := by
    intro t
    dsimp [H]
    rw [vp_lift_periodic,show θ-(t+2*Real.pi)=(θ-t-2*Real.pi) by ring]
    have hh := vp_kernel_periodic N w (θ-t-2*Real.pi)
    change vpKernel N w (θ-t-2*Real.pi+2*Real.pi)=_ at hh
    rw [sub_add_cancel] at hh
    rw [← hh]
  have hchange := intervalIntegral.integral_comp_sub_left (a:= -Real.pi) (b:=Real.pi) H θ
  have hshift := hper.intervalIntegral_add_eq (θ-Real.pi) (-Real.pi)
  rw [show θ-Real.pi+2*Real.pi=θ-(-Real.pi) by ring,show -Real.pi+2*Real.pi=Real.pi by ring] at hshift
  have hs : (∫ t in -Real.pi..Real.pi,jacksonLift f (θ-t)*vpKernel N w t)=
      ∫ t in -Real.pi..Real.pi, H t := by
    calc
      _ = ∫ t in -Real.pi..Real.pi,H (θ-t) := by
        apply intervalIntegral.integral_congr
        intro t _
        simp [H,sub_sub_cancel]
      _ = _ := hchange.trans hshift
  rw [hs,vp_filter_sum,vp_lift_apply,ContinuousMap.add_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,← vp_lift_apply,vp_cheb_cos]
  simp only [Nat.cast_zero,zero_mul,Real.cos_zero,smul_eq_mul,mul_one]
  have hfun : H = fun t => w 0*jacksonLift f t+
      2*∑ j ∈ Finset.range N, w (j+1)*(jacksonLift f t*Real.cos ((j+1:ℝ)*(θ-t))) := by
    funext t
    dsimp [H,vpKernel]
    rw [mul_add,← mul_assoc, mul_comm (jacksonLift f t) 2, mul_assoc,Finset.mul_sum]
    congr 1
    · ring
    · congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
  rw [hfun,intervalIntegral.integral_add (by have hh := vp_lift_continuous f; apply Continuous.intervalIntegrable; fun_prop)
    (by have hh := vp_lift_continuous f; apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_finset_sum]
  · rw [add_div,mul_div_assoc,mul_div_assoc,Finset.sum_div]
    congr 1
    · unfold vpCoefficient
      simp
    · simp only [ContinuousMap.smul_apply,smul_eq_mul,← vp_lift_apply,vp_cheb_cos,Nat.cast_add,Nat.cast_one]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_const_mul,mul_div_assoc]
      have hh := vp_cos_integral_shift f (j+1) θ
      push_cast at hh
      rw [hh]
      ring
  · intro j _
    have hh := vp_lift_continuous f
    apply Continuous.intervalIntegrable
    fun_prop

def vpKernelL1 (N : ℕ) (w : ℕ→ℝ) : ℝ :=
  (∫ t in -Real.pi..Real.pi, |vpKernel N w t|)/(2*Real.pi)

theorem vp_kernelL1_nonneg (N : ℕ) (w : ℕ→ℝ) : 0≤vpKernelL1 N w := by
  unfold vpKernelL1
  exact div_nonneg (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) (fun _ _ => abs_nonneg _)) (by positivity)

theorem vp_filter_norm_bound (N : ℕ) (w : ℕ→ℝ) (f : VPContinuous) :
    ‖vpFilter N w f‖≤vpKernelL1 N w*‖f‖ := by
  apply (vp_norm_lift_iff _ _ (mul_nonneg (vp_kernelL1_nonneg _ _) (norm_nonneg _))).mpr
  intro θ
  rw [vp_filter_convolution,abs_div,abs_of_pos (by positivity : 0<2*Real.pi)]
  apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr
  unfold vpKernelL1
  have hcont := vp_lift_continuous f
  have hK := vp_kernel_continuous N w
  calc
    _ ≤ ∫ t in -Real.pi..Real.pi, |jacksonLift f (θ-t)*vpKernel N w t| :=
      intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])
    _ ≤ ∫ t in -Real.pi..Real.pi, ‖f‖*|vpKernel N w t| := by
      apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)
      intro t _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((vp_norm_lift_iff f _ (norm_nonneg _)).mp le_rfl _) (abs_nonneg _)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      field_simp

def vpFilterLinear (N : ℕ) (w : ℕ→ℝ) : VPContinuous →L[ℝ] VPContinuous :=
  LinearMap.mkContinuous
    { toFun := vpFilter N w
      map_add' := vp_filter_add N w
      map_smul' := vp_filter_smul N w }
    (vpKernelL1 N w) (vp_filter_norm_bound N w)

theorem vp_filter_operator_upper (N : ℕ) (w : ℕ→ℝ) :
    ‖vpFilterLinear N w‖≤vpKernelL1 N w :=
  ContinuousLinearMap.opNorm_le_bound _ (vp_kernelL1_nonneg _ _) (vp_filter_norm_bound _ _)

theorem vp_filter_cheb (N : ℕ) (w : ℕ→ℝ) (k : ℕ) :
    vpFilter N w (vpCheb k) = (if k≤N then w k else 0) • vpCheb k := by
  rw [vp_filter_sum]
  simp_rw [vp_coefficient_cheb]
  by_cases hk : k=0
  · subst k
    simp
  · have hpos : 0<k := Nat.pos_of_ne_zero hk
    have h1 : (w 0*(if k=0 then (if k=0 then 1 else 1/2) else 0)) • vpCheb 0=0 := by simp [hk]
    rw [h1,zero_add]
    have he (j : ℕ) : (2*w (j+1)*(if k=j+1 then (if k=0 then 1 else 1/2) else 0)) • vpCheb (j+1) =
        if j=k-1 then w k • vpCheb k else 0 := by
      by_cases hj : j=k-1
      · have h : j+1=k := by omega
        rw [h]
        simp [hk,hj]
        congr 1
        ring
      · have hh : k≠j+1 := by omega
        simp [hj,hh]
    simp_rw [he]
    rw [Finset.sum_ite_eq']
    by_cases h : k≤N
    · simp [h,show k-1<N by omega]
    · simp [h,show ¬k-1<N by omega]

theorem vp_cheb_span (n : ℕ) :
    Submodule.span ℝ ((fun i : ℕ => vpCheb i) '' (Iio (n+1)))=poly_space (-1) 1 n := by
  unfold poly_space
  have he : degreeLE ℝ n=degreeLT ℝ (n+1) := by
    ext p
    rw [mem_degreeLE,mem_degreeLT]
    rw [← natDegree_le_iff_degree_le]
    constructor
    · intro hp
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hp)
    · intro hp
      by_cases hz : p=0
      · simp [hz]
      · rw [degree_eq_natDegree hz] at hp
        exact Nat.lt_succ_iff.mp (by exact_mod_cast hp)
  rw [he,← Sequence.span_degreeLT (chebyshevTsequence ℝ) (by simp),Submodule.map_span]
  congr 1
  rw [Set.image_image]
  rfl

theorem vp_filter_reproduction (N n : ℕ) (w : ℕ→ℝ) (hn : n≤N)
    (hw : ∀ k≤n,w k=1) (f : VPContinuous) (hf : f∈poly_space (-1) 1 n) :
    vpFilter N w f=f := by
  have hm : f∈Submodule.span ℝ ((fun i : ℕ => vpCheb i) '' (Iio (n+1))) := by rwa [vp_cheb_span]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨k,hk,rfl⟩
    have hkn : k≤n := by exact Nat.lt_succ_iff.mp hk
    rw [vp_filter_cheb,if_pos (hkn.trans hn),hw k hkn,one_smul]
  · change vpFilterLinear N w 0=0
    simp
  · intro u v _ _ hu hv
    rw [vp_filter_add,hu,hv]
  · intro r u _ hu
    rw [vp_filter_smul,hu]

def fejerWeight (m k : ℕ) : ℝ := max 0 (1-(k:ℝ)/m)

def fejerFilter (m : ℕ) (f : VPContinuous) : VPContinuous :=
  vpFilter (m-1) (fejerWeight m) f

def fejerKernel (m : ℕ) (t : ℝ) : ℝ := ‖jacksonS m t‖^2/m

theorem fejer_kernel_eq (m : ℕ) (hm : 0<m) (t : ℝ) :
    fejerKernel m t=vpKernel (m-1) (fejerWeight m) t := by
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  unfold fejerKernel vpKernel
  rw [jacksonS_squared_cosine]
  have hh : (∑ j ∈ Finset.range m, ((m:ℝ)-(j+1))*Real.cos ((j+1:ℝ)*t)) =
      ∑ j ∈ Finset.range (m-1), ((m:ℝ)-(j+1))*Real.cos ((j+1:ℝ)*t) := by
    have he : m-1+1=m := by omega
    conv_lhs => rw [← he,Finset.sum_range_succ,he]
    rw [Nat.cast_sub (by omega : 1≤m)]
    norm_num
  rw [hh,add_div,mul_div_assoc,Finset.sum_div,div_self hmp.ne']
  simp only [fejerWeight,Nat.cast_zero,zero_div,sub_zero,max_eq_right (by norm_num : (0:ℝ)≤1)]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : (j:ℝ)+1≤m := by exact_mod_cast (show j+1≤m by have := Finset.mem_range.mp hj; omega)
  have h1 : 0≤1-((j:ℝ)+1)/m := by
    have hh : ((j:ℝ)+1)/m≤1 := (div_le_iff₀ hmp).mpr (by simpa using hjm)
    linarith
  push_cast
  rw [max_eq_right h1]
  field_simp

theorem fejer_kernel_nonneg (m : ℕ) (t : ℝ) : 0≤fejerKernel m t := by unfold fejerKernel; positivity

theorem fejer_kernel_mass (m : ℕ) (hm : 0<m) :
    (∫ t in -Real.pi..Real.pi,fejerKernel m t)/(2*Real.pi)=1 := by
  simp_rw [fejer_kernel_eq m hm]
  rw [vp_kernel_integral]
  simp [fejerWeight,Real.pi_ne_zero]

theorem fejer_filter_convolution (m : ℕ) (hm : 0<m) (f : VPContinuous) (θ : ℝ) :
    jacksonLift (fejerFilter m f) θ=
      (∫ t in -Real.pi..Real.pi,jacksonLift f (θ-t)*fejerKernel m t)/(2*Real.pi) := by
  simp [fejerFilter,vp_filter_convolution,fejer_kernel_eq m hm]

theorem fejer_filter_norm (m : ℕ) (hm : 0<m) (f : VPContinuous) :
    ‖fejerFilter m f‖≤‖f‖ := by
  have hK : vpKernelL1 (m-1) (fejerWeight m)=1 := by
    unfold vpKernelL1
    simp_rw [← fejer_kernel_eq m hm,abs_of_nonneg (fejer_kernel_nonneg m _)]
    exact fejer_kernel_mass m hm
  have hh := vp_filter_norm_bound (m-1) (fejerWeight m) f
  rwa [hK,one_mul] at hh

theorem fejer_filter_multiplier (m : ℕ) (hm : 0<m) (k : ℕ) :
    fejerFilter m (vpCheb k)=fejerWeight m k • vpCheb k := by
  rw [fejerFilter,vp_filter_cheb]
  by_cases hk : k≤m-1
  · rw [if_pos hk]
  · rw [if_neg hk]
    have h : (m:ℝ)≤k := by exact_mod_cast (show m≤k by omega)
    have hm' : 0<(m:ℝ) := by exact_mod_cast hm
    have hh : 1-(k:ℝ)/m≤0 := by
      have h1 := (le_div_iff₀ hm').mpr (by simpa using h : 1*(m:ℝ)≤(k:ℝ))
      linarith
    rw [fejerWeight,max_eq_left hh]

theorem fejer_weight_outside (m k : ℕ) (hm : 0<m) (hk : m≤k) : fejerWeight m k=0 := by
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have h : (m:ℝ)≤k := by exact_mod_cast hk
  unfold fejerWeight
  apply max_eq_left
  rw [sub_nonpos]
  exact (le_div_iff₀ hm').mpr (by simpa using h)

theorem vp_filter_extend (N M : ℕ) (w : ℕ→ℝ) (hNM : N≤M)
    (hw : ∀ k, N<k → k≤M → w k=0) (f : VPContinuous) :
    vpFilter N w f=vpFilter M w f := by
  simp_rw [vp_filter_sum]
  congr 1
  apply Finset.sum_subset (Finset.range_subset_range.mpr hNM)
  intro j hj hnot
  have hh : w (j+1)=0 := hw (j+1) (by simp at hnot; omega) (by simpa using Finset.mem_range.mp hj)
  simp [hh]

def valleeWeight (n m k : ℕ) : ℝ :=
  ((m:ℝ)*fejerWeight m k-(n:ℝ)*fejerWeight n k)/((m:ℝ)-n)

theorem vallee_weight_formula (n m k : ℕ) (hn : 0<n) (hm : n<m) :
    valleeWeight n m k=if k≤n then 1 else if k<m then ((m:ℝ)-k)/((m:ℝ)-n) else 0 := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hm' : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hmn : (n:ℝ)<m := by exact_mod_cast hm
  have hmn' : (m:ℝ)-n≠0 := by linarith
  have hweight (l : ℕ) (hl : 0<l) (hk : k≤l) : (l:ℝ)*fejerWeight l k=(l:ℝ)-k := by
    have hl' : 0<(l:ℝ) := by exact_mod_cast hl
    have hk' : (k:ℝ)≤l := by exact_mod_cast hk
    have hh : 0≤1-(k:ℝ)/l := by
      rw [sub_nonneg]
      exact (div_le_iff₀ hl').mpr (by simpa using hk')
    rw [fejerWeight,max_eq_right hh]
    field_simp
  unfold valleeWeight
  by_cases hk : k≤n
  · rw [if_pos hk,hweight n hn hk,hweight m (by omega) (hk.trans hm.le)]
    field_simp
    ring
  · rw [if_neg hk,fejer_weight_outside n k hn (by omega),mul_zero,sub_zero]
    by_cases hkm : k<m
    · rw [if_pos hkm,hweight m (by omega) hkm.le]
    · rw [if_neg hkm,fejer_weight_outside m k (by omega) (by omega),mul_zero,zero_div]

theorem vallee_weight_bounds (n m k : ℕ) (hn : 0<n) (hm : n<m) :
    0≤valleeWeight n m k ∧ valleeWeight n m k≤1 := by
  rw [vallee_weight_formula n m k hn hm]
  split_ifs with h1 h2
  · norm_num
  · have hn' : (n:ℝ)<k := by exact_mod_cast (Nat.lt_of_not_ge h1)
    have h2' : (k:ℝ)<m := by exact_mod_cast h2
    constructor
    · exact div_nonneg (by linarith) (by linarith)
    · apply (div_le_iff₀ (by linarith : 0<(m:ℝ)-n)).mpr
      linarith
  · norm_num

def valleeFilter (n m : ℕ) (f : VPContinuous) : VPContinuous :=
  vpFilter (m-1) (valleeWeight n m) f

theorem vallee_filter_combination (n m : ℕ) (hn : 0<n) (hm : n<m) (f : VPContinuous) :
    valleeFilter n m f=(1/((m:ℝ)-n)) • ((m:ℝ) • fejerFilter m f-(n:ℝ) • fejerFilter n f) := by
  have hExt : fejerFilter n f=vpFilter (m-1) (fejerWeight n) f :=
    vp_filter_extend (n-1) (m-1) _ (by omega) (fun k hk _ => fejer_weight_outside n k hn (by omega)) f
  rw [hExt,valleeFilter,fejerFilter]
  simp_rw [vp_filter_sum]
  simp_rw [smul_sub,smul_add,Finset.smul_sum,smul_smul]
  rw [← sub_add_sub_comm]
  congr 1
  · rw [← sub_smul]
    congr 1
    unfold valleeWeight
    ring
  · rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← sub_smul]
    congr 1
    unfold valleeWeight
    ring

theorem vallee_filter_norm (n m : ℕ) (hn : 0<n) (hm : n<m) (f : VPContinuous) :
    ‖valleeFilter n m f‖≤((m:ℝ)+n)/((m:ℝ)-n)*‖f‖ := by
  have hmn : 0<(m:ℝ)-n := by exact sub_pos.mpr (by exact_mod_cast hm)
  have hn' : 0≤(n:ℝ) := by positivity
  have hm' : 0≤(m:ℝ) := by positivity
  rw [vallee_filter_combination n m hn hm,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<1/((m:ℝ)-n))]
  have h := norm_sub_le ((m:ℝ) • fejerFilter m f) ((n:ℝ) • fejerFilter n f)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hm',abs_of_nonneg hn'] at h
  calc
    _ ≤ (1/((m:ℝ)-n))*((m:ℝ)*‖fejerFilter m f‖+n*‖fejerFilter n f‖) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ (1/((m:ℝ)-n))*((m:ℝ)*‖f‖+n*‖f‖) := by
      gcongr
      · exact fejer_filter_norm m (by omega) f
      · exact fejer_filter_norm n hn f
    _ = _ := by ring

theorem vallee_operator_bound (n m : ℕ) (hn : 0<n) (hm : n<m) :
    ‖vpFilterLinear (m-1) (valleeWeight n m)‖≤((m:ℝ)+n)/((m:ℝ)-n) := by
  have hmn : 0<(m:ℝ)-n := sub_pos.mpr (by exact_mod_cast hm)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  exact vallee_filter_norm n m hn hm

theorem vallee_filter_reproduction (n m : ℕ) (hn : 0<n) (hm : n<m)
    (p : ℝ[X]) (hp : p.natDegree≤n) :
    valleeFilter n m (p.toContinuousMapOn (Icc (-1:ℝ) 1))=p.toContinuousMapOn (Icc (-1:ℝ) 1) := by
  apply vp_filter_reproduction (m-1) n _ (by omega)
  · intro k hk
    rw [vallee_weight_formula n m k hn hm,if_pos hk]
  · exact mem_poly_space.mpr ⟨p,hp,rfl⟩

/-- Math Workspace anchor: h-8f1ddcb207cfb349
实际 de la Vallée Poussin 滤波器的加权 Fejér 组合、平坦通带乘数、输出次数≤m−1、再现全部次数≤n、算子范数≤(m+n)/(m−n)、近最佳误差≤2m/(m−n)E_n；m=2n 时3及4。 -/
theorem vallee_filter_near_best (n m : ℕ) (hn : 0<n) (hm : n<m) (f : VPContinuous) :
    ‖f-valleeFilter n m f‖≤(2*(m:ℝ))/((m:ℝ)-n)*best_error (-1) 1 n f := by
  obtain ⟨p,hp,he,_⟩ := best_polynomial (-1) 1 n f
  let g := p.toContinuousMapOn (Icc (-1:ℝ) 1)
  have hr : valleeFilter n m g=g := vallee_filter_reproduction n m hn hm p hp
  have hsub : f-valleeFilter n m f=(f-g)-valleeFilter n m (f-g) := by
    change f-vpFilterLinear (m-1) (valleeWeight n m) f=(f-g)-vpFilterLinear (m-1) (valleeWeight n m) (f-g)
    rw [map_sub]
    change _ = (f-g)-(valleeFilter n m f-valleeFilter n m g)
    rw [hr]
    abel
  rw [hsub]
  calc
    _ ≤ ‖f-g‖+‖valleeFilter n m (f-g)‖ := norm_sub_le _ _
    _ ≤ ‖f-g‖+((m:ℝ)+n)/((m:ℝ)-n)*‖f-g‖ :=
      add_le_add_right (vallee_filter_norm n m hn hm (f-g)) _
    _ = _ := by
      change ‖f-p.toContinuousMapOn _‖+_ * ‖f-p.toContinuousMapOn _‖=_
      rw [he]
      have hne : (m:ℝ)-n≠0 := sub_ne_zero.mpr (by exact_mod_cast hm.ne')
      field_simp
      ring

theorem vallee_doubled (n : ℕ) (hn : 0<n) (f : VPContinuous) :
    ‖vpFilterLinear (2*n-1) (valleeWeight n (2*n))‖≤3 ∧
    ‖f-valleeFilter n (2*n) f‖≤4*best_error (-1) 1 n f := by
  have h1 := vallee_operator_bound n (2*n) hn (by omega)
  have h2 := vallee_filter_near_best n (2*n) hn (by omega) f
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  push_cast at h1 h2
  have h3 : ((2:ℝ)*n+n)/(2*n-n)=3 := by field_simp; ring
  have h4 : 2*(2*(n:ℝ))/(2*n-n)=4 := by field_simp; ring
  exact ⟨by rwa [h3] at h1,by rwa [h4] at h2⟩

theorem vallee_filter_cheb (n m k : ℕ) (hn : 0<n) (hm : n<m) :
    valleeFilter n m (vpCheb k)=valleeWeight n m k • vpCheb k := by
  rw [valleeFilter,vp_filter_cheb]
  by_cases hk : k≤m-1
  · rw [if_pos hk]
  · rw [if_neg hk,vallee_weight_formula n m k hn hm,if_neg (by omega),if_neg (by omega)]

/-- Math Workspace anchor: h-c72ef50e392b0edb
真实 V_(3,6) 作用于 1+2T₃+3T₄−6T₅+8T₆ 精确输出1+2T₃+2T₄−2T₅。 -/
theorem vallee_example_1 :
    valleeFilter 3 6 (vpCheb 0+(2:ℝ) • vpCheb 3+(3:ℝ) • vpCheb 4-(6:ℝ) • vpCheb 5+(8:ℝ) • vpCheb 6) =
      vpCheb 0+(2:ℝ) • vpCheb 3+(2:ℝ) • vpCheb 4-(2:ℝ) • vpCheb 5 := by
  change vpFilterLinear 5 (valleeWeight 3 6) _=_
  simp only [map_add,map_sub,map_smul]
  change valleeFilter 3 6 (vpCheb 0)+(2:ℝ) • valleeFilter 3 6 (vpCheb 3)+(3:ℝ) • valleeFilter 3 6 (vpCheb 4)-
    (6:ℝ) • valleeFilter 3 6 (vpCheb 5)+(8:ℝ) • valleeFilter 3 6 (vpCheb 6)=_
  simp_rw [vallee_filter_cheb 3 6 _ (by norm_num) (by norm_num),vallee_weight_formula 3 6 _ (by norm_num) (by norm_num),smul_smul]
  norm_num

/-- Math Workspace anchor: h-1e5456995724bfae
T_n 的实际最佳误差 E_n=0、Fejér 滤波后真实一致误差恰 n/m>0，因此任何有限常数无法给所述近最佳界。 -/
theorem fejer_non_reproduction (n m : ℕ) (hn : 0<n) (hm : n<m) :
    best_error (-1) 1 n (vpCheb n)=0 ∧
      ‖vpCheb n-fejerFilter m (vpCheb n)‖=(n:ℝ)/m ∧
      ∀ C : ℝ, ¬ ‖vpCheb n-fejerFilter m (vpCheb n)‖≤C*best_error (-1) 1 n (vpCheb n) := by
  have hp : vpCheb n∈poly_space (-1) 1 n := by
    apply mem_poly_space.mpr
    refine ⟨T ℝ (n:ℤ),?_,rfl⟩
    simp [natDegree_T]
  have he : best_error (-1) 1 n (vpCheb n)=0 := Metric.infDist_zero_of_mem hp
  have hm' : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hnm : (n:ℝ)<m := by exact_mod_cast hm
  have hh : ‖vpCheb n-fejerFilter m (vpCheb n)‖=(n:ℝ)/m := by
    rw [fejer_filter_multiplier m (by omega),fejerWeight,max_eq_right (by
      rw [sub_nonneg]
      exact (div_le_iff₀ hm').mpr (by simpa using hnm.le))]
    have hsub : vpCheb n-(1-(n:ℝ)/m) • vpCheb n=((n:ℝ)/m) • vpCheb n := by module
    rw [hsub,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hn' hm'),vp_cheb_norm,mul_one]
  refine ⟨he,hh,?_⟩
  intro C hc
  rw [he,hh,mul_zero] at hc
  exact (div_pos hn' hm').not_ge hc

/-- Math Workspace anchor: h-caa5443b7dde4f76
m−1≤23 且近最佳常数≤4 时 n 的最大值12，m=24,n=12 实际达到。 -/
theorem vallee_degree_budget (n m : ℕ) (_hn : 0<n) (hm : n<m) (hd : m-1≤23)
    (hc : 2*(m:ℝ)/((m:ℝ)-n)≤4) : n≤12 := by
  have hmn : 0<(m:ℝ)-n := by exact sub_pos.mpr (by exact_mod_cast hm)
  have he := (div_le_iff₀ hmn).mp hc
  have hh : (m:ℝ)≤24 := by exact_mod_cast (show m≤24 by omega)
  have h : (n:ℝ)≤12 := by linarith
  exact_mod_cast h

theorem vallee_degree_budget_attained (f : VPContinuous) :
    (vpPolynomial 23 (valleeWeight 12 24) f).natDegree≤23 ∧
    ‖f-valleeFilter 12 24 f‖≤4*best_error (-1) 1 12 f :=
  ⟨vp_polynomial_degree _ _ _,(vallee_doubled 12 (by norm_num) f).2⟩

def vpSignTest (N : ℕ) (w : ℕ→ℝ) (ε : ℝ) (he : 0<ε) : VPContinuous :=
  ⟨fun x =>
    (vpKernelPolynomial N w).eval (x:ℝ)/(|(vpKernelPolynomial N w).eval (x:ℝ)|+ε),
    by apply Continuous.div
       · exact (vpKernelPolynomial N w).continuous.comp continuous_subtype_val
       · fun_prop
       · intro x
         positivity⟩

theorem vp_sign_test_norm (N : ℕ) (w : ℕ→ℝ) (ε : ℝ) (he : 0<ε) :
    ‖vpSignTest N w ε he‖≤1 := by
  apply (ContinuousMap.norm_le _ (by norm_num)).mpr
  intro x
  change |(vpKernelPolynomial N w).eval (x:ℝ)/(|(vpKernelPolynomial N w).eval (x:ℝ)|+ε)|≤1
  have hp : 0 < |(vpKernelPolynomial N w).eval (x:ℝ)| + ε := by positivity
  rw [abs_div,abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  linarith

theorem vp_sign_test_angle (N : ℕ) (w : ℕ→ℝ) (ε : ℝ) (he : 0<ε) (t : ℝ) :
    jacksonLift (vpSignTest N w ε he) t=vpKernel N w t/(|vpKernel N w t|+ε) := by
  change (vpKernelPolynomial N w).eval (Real.cos t)/(|(vpKernelPolynomial N w).eval (Real.cos t)|+ε)=_
  rw [vp_kernel_polynomial_eval]

theorem vp_filter_operator_exact (N : ℕ) (w : ℕ→ℝ) :
    ‖vpFilterLinear N w‖=vpKernelL1 N w := by
  apply le_antisymm (vp_filter_operator_upper _ _)
  by_contra! h
  let ε := (vpKernelL1 N w-‖vpFilterLinear N w‖)/2
  have he : 0<ε := by dsimp [ε]; linarith
  let g := vpSignTest N w ε he
  have hg : ‖g‖≤1 := vp_sign_test_norm _ _ _ _
  have hb : jacksonLift (vpFilter N w g) 0 ≤ ‖vpFilterLinear N w‖ := by
    calc
      _ ≤ ‖vpFilter N w g‖ := le_trans (le_abs_self _) ((vp_norm_lift_iff _ _ (norm_nonneg _)).mp le_rfl 0)
      _ ≤ _ := (vpFilterLinear N w).unit_le_opNorm g hg
  have hc : jacksonLift (vpFilter N w g) 0 =
      (∫ t in -Real.pi..Real.pi,(vpKernel N w t)^2/(|vpKernel N w t|+ε))/(2*Real.pi) := by
    rw [vp_filter_convolution]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    change jacksonLift g (0-t)*vpKernel N w t=_
    rw [zero_sub,vp_lift_even]
    dsimp [g]
    rw [vp_sign_test_angle]
    ring
  have hm : (∫ t in -Real.pi..Real.pi,|vpKernel N w t|-ε) ≤
      ∫ t in -Real.pi..Real.pi,(vpKernel N w t)^2/(|vpKernel N w t|+ε) := by
    have hk := vp_kernel_continuous N w
    apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; apply Continuous.div; fun_prop; fun_prop; intro x; positivity)
    intro t _
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [sq_abs (vpKernel N w t),sq_nonneg ε]
  rw [intervalIntegral.integral_sub (by
    apply Continuous.intervalIntegrable; exact (vp_kernel_continuous N w).abs)
    intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul] at hm
  have hp : 0<2*Real.pi := by positivity
  have hb' := (div_le_iff₀ hp).mp (hc ▸ hb)
  have hh : (∫ t in -Real.pi..Real.pi,|vpKernel N w t|)=vpKernelL1 N w*(2*Real.pi) := by
    unfold vpKernelL1
    field_simp
  rw [hh] at hm
  dsimp [ε] at hm
  nlinarith [mul_pos (sub_pos.mpr h) Real.pi_pos]

def sharpFilter (n : ℕ) (f : VPContinuous) : VPContinuous := vpFilter n (fun _ => 1) f

def dirichletKernel (n : ℕ) (u : ℝ) : ℝ := vpKernel n (fun _ => 1) u

theorem sharp_operator_exact (n : ℕ) :
    ‖vpFilterLinear n (fun _ => 1)‖ = (∫ u in -Real.pi..Real.pi, |dirichletKernel n u|)/(2*Real.pi) :=
  vp_filter_operator_exact _ _

theorem dirichlet_kernel_succ (n : ℕ) (u : ℝ) :
    dirichletKernel (n+1) u=dirichletKernel n u+2*Real.cos ((n+1:ℝ)*u) := by
  unfold dirichletKernel vpKernel
  rw [Finset.sum_range_succ]
  ring

theorem dirichlet_kernel_sin (n : ℕ) (u : ℝ) :
    Real.sin (u/2)*dirichletKernel n u=Real.sin (((n:ℝ)+1/2)*u) := by
  induction n with
  | zero => simp [dirichletKernel,vpKernel]; ring_nf
  | succ n ih =>
    rw [dirichlet_kernel_succ,mul_add,ih]
    push_cast
    have he1 : ((n:ℝ)+1/2)*u=((n:ℝ)+1)*u-u/2 := by ring
    have he2 : ((n:ℝ)+1+1/2)*u=((n:ℝ)+1)*u+u/2 := by ring
    rw [he1,he2,Real.sin_sub,Real.sin_add]
    ring

theorem dirichlet_kernel_trig_bound (n : ℕ) (u : ℝ) :
    |dirichletKernel n u|≤2*(n:ℝ)+1 := by
  induction n with
  | zero => norm_num [dirichletKernel,vpKernel]
  | succ n ih =>
    rw [dirichlet_kernel_succ]
    have h := abs_add_le (dirichletKernel n u) (2*Real.cos ((n+1:ℝ)*u))
    rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))] at h
    have hc : |Real.cos ((n+1:ℝ)*u)|≤1 := abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    push_cast
    linarith

theorem dirichlet_kernel_inverse_bound (n : ℕ) (u : ℝ) (hu : 0<u) (hπ : u≤Real.pi) :
    |dirichletKernel n u|≤Real.pi/u := by
  have hs := Real.mul_le_sin (show 0≤u/2 by positivity) (show u/2≤Real.pi/2 by linarith)
  have hs' : u/Real.pi≤Real.sin (u/2) := by convert hs using 1; ring
  have hsp : 0≤Real.sin (u/2) := by
    have hh : 0<u/Real.pi := by positivity
    linarith
  have hh := congrArg abs (dirichlet_kernel_sin n u)
  rw [abs_mul,abs_of_nonneg hsp] at hh
  have hle : |Real.sin (((n:ℝ)+1/2)*u)|≤1 := abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  have hb := (mul_le_mul_of_nonneg_right hs' (abs_nonneg (dirichletKernel n u))).trans (hh ▸ hle)
  rw [div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos,one_mul] at hb
  exact (le_div_iff₀ hu).mpr (by linarith)

theorem dirichlet_half_integral (n : ℕ) :
    vpKernelL1 n (fun _ => 1)=(∫ u in (0:ℝ)..Real.pi,|dirichletKernel n u|)/Real.pi := by
  unfold vpKernelL1
  change (∫ u in -Real.pi..Real.pi, |dirichletKernel n u|)/(2*Real.pi)=_
  have hk : Continuous (dirichletKernel n) := vp_kernel_continuous n (fun _ => 1)
  have ha : (∫ u in -Real.pi..(0:ℝ), |dirichletKernel n u|) =
      ∫ u in (0:ℝ)..Real.pi, |dirichletKernel n u| := by
    have he := intervalIntegral.integral_comp_neg (a:=0) (b:=Real.pi) (fun t => |dirichletKernel n t|)
    simp only [dirichletKernel,vp_kernel_even,neg_zero] at he
    exact he.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hk.abs.intervalIntegrable _ _)
    (hk.abs.intervalIntegrable _ _),ha]
  ring

theorem dirichlet_log_upper (n : ℕ) :
    ‖vpFilterLinear n (fun _ => 1)‖≤2/Real.pi+Real.log (Real.pi*((n:ℝ)+1)) := by
  rw [vp_filter_operator_exact,dirichlet_half_integral]
  let δ : ℝ := 1/((n:ℝ)+1)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδπ : δ≤Real.pi := by
    have h : δ≤1 := (div_le_iff₀ (by positivity)).mpr (by simp)
    linarith [Real.pi_gt_three]
  have hk : Continuous (dirichletKernel n) := vp_kernel_continuous n (fun _ => 1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hk.abs.intervalIntegrable 0 δ)
    (hk.abs.intervalIntegrable δ Real.pi)]
  have hsmall : (∫ u in (0:ℝ)..δ,|dirichletKernel n u|)≤2 := by
    calc
      _ ≤ ∫ _ in (0:ℝ)..δ, (2*(n:ℝ)+1) :=
        intervalIntegral.integral_mono_on hδ.le (hk.abs.intervalIntegrable _ _) intervalIntegrable_const
          (fun t _ => dirichlet_kernel_trig_bound n t)
      _ ≤ 2 := by
        rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
        dsimp [δ]
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by positivity)).mpr
        linarith
  have hlarge : (∫ u in δ..Real.pi,|dirichletKernel n u|)≤Real.pi*Real.log (Real.pi/δ) := by
    calc
      _ ≤ ∫ u in δ..Real.pi,Real.pi*u⁻¹ := by
        apply intervalIntegral.integral_mono_on hδπ (hk.abs.intervalIntegrable _ _)
        · apply IntervalIntegrable.const_mul
          exact (continuousOn_inv₀.mono (fun x hx => by
            rw [Set.uIcc_of_le hδπ] at hx
            exact (hδ.trans_le hx.1).ne')).intervalIntegrable
        · intro t ht
          simpa [div_eq_mul_inv] using dirichlet_kernel_inverse_bound n t (hδ.trans_le ht.1) ht.2
      _ = _ := by rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hδ Real.pi_pos]
  apply (div_le_iff₀ Real.pi_pos).mpr
  have he : Real.pi/δ=Real.pi*((n:ℝ)+1) := by dsimp [δ]; field_simp
  rw [he] at hlarge
  calc
    _ ≤ 2+Real.pi*Real.log (Real.pi*((n:ℝ)+1)) := add_le_add hsmall hlarge
    _ = _ := by field_simp

private theorem vp_abs_sin_halfwave (j : ℕ) :
    (∫ t in (j:ℝ)*Real.pi..(j+1:ℝ)*Real.pi,|Real.sin t|)=2 := by
  have hh := intervalIntegral.integral_comp_add_right (a:=0) (b:=Real.pi)
    (fun t => |Real.sin t|) ((j:ℝ)*Real.pi)
  have hpoint (t : ℝ) : |Real.sin (t+(j:ℝ)*Real.pi)|=|Real.sin t| := by
    rw [Real.sin_add_nat_mul_pi,abs_mul,abs_pow]
    norm_num
  simp_rw [hpoint] at hh
  rw [zero_add,show Real.pi+(j:ℝ)*Real.pi=(j+1:ℝ)*Real.pi by ring] at hh
  rw [← hh]
  have h := intervalIntegral.integral_congr (μ:=volume) (a:=0) (b:=Real.pi) (f:=fun t => |Real.sin t|) (g:=Real.sin)
    (fun t ht => by
      rw [uIcc_of_le Real.pi_pos.le] at ht
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2))
  rw [h,integral_sin,Real.cos_zero,Real.cos_pi]
  norm_num

theorem dirichlet_log_lower (n : ℕ) :
    (4/Real.pi^2)*(harmonic n : ℝ)≤‖vpFilterLinear n (fun _ => 1)‖ := by
  rw [vp_filter_operator_exact,dirichlet_half_integral]
  let A : ℝ := (n:ℝ)+1/2
  have hA : 0<A := by dsimp [A]; positivity
  let b (j : ℕ) := (j:ℝ)*Real.pi/A
  have hb0 : b 0=0 := by simp [b]
  have hbmono (j : ℕ) : b j≤b (j+1) := by
    dsimp [b]
    gcongr
    exact Nat.le_succ j
  have hbπ : b n≤Real.pi := by
    dsimp [b]
    apply (div_le_iff₀ hA).mpr
    dsimp [A]
    nlinarith [Real.pi_pos]
  have hk : Continuous (dirichletKernel n) := vp_kernel_continuous n (fun _ => 1)
  have hlocal (j : ℕ) (hj : j<n) :
      4/(((j:ℝ)+1)*Real.pi) ≤ ∫ u in b j..b (j+1), |dirichletKernel n u| := by
    have hpos : 0<((j:ℝ)+1)*Real.pi := by positivity
    have hsine : (∫ u in b j..b (j+1),|Real.sin (A*u)|)=2/A := by
      rw [intervalIntegral.integral_comp_mul_left (fun t : ℝ => |Real.sin t|) hA.ne']
      have h1 : A*b j=(j:ℝ)*Real.pi := by dsimp [b]; field_simp
      have h2 : A*b (j+1)=(j+1:ℝ)*Real.pi := by dsimp [b]; push_cast; field_simp
      rw [h1,h2,vp_abs_sin_halfwave,smul_eq_mul]
      ring
    calc
      _ = (2*A/(((j:ℝ)+1)*Real.pi))*(∫ u in b j..b (j+1),|Real.sin (A*u)|) := by rw [hsine]; field_simp; norm_num
      _ = ∫ u in b j..b (j+1),(2*A/(((j:ℝ)+1)*Real.pi))*|Real.sin (A*u)| := by rw [intervalIntegral.integral_const_mul]
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on (hbmono j) (by apply Continuous.intervalIntegrable; fun_prop)
          (hk.abs.intervalIntegrable _ _)
        intro u hu
        have hu0 : 0≤u := le_trans (by dsimp [b]; positivity) hu.1
        have huπ : u≤Real.pi := hu.2.trans (by
          have h : b (j+1)≤b n := by dsimp [b]; gcongr; omega
          exact h.trans hbπ)
        have hsin : 0≤Real.sin (u/2) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
        have ht := congrArg abs (dirichlet_kernel_sin n u)
        rw [abs_mul,abs_of_nonneg hsin] at ht
        change Real.sin (u/2)*|dirichletKernel n u|=|Real.sin (A*u)| at ht
        rw [← ht]
        have h1 : Real.sin (u/2)≤((j:ℝ)+1)*Real.pi/(2*A) := by
          have hsin' := Real.sin_le (show 0≤u/2 by positivity)
          have h2 : u/2≤((j:ℝ)+1)*Real.pi/(2*A) := by
            have hh := hu.2
            dsimp [b] at hh
            push_cast at hh
            have hH := div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ)≤2)
            convert hH using 1
            ring_nf
          exact hsin'.trans h2
        have he : (2*A/(((j:ℝ)+1)*Real.pi))*(((j:ℝ)+1)*Real.pi/(2*A))=1 := by field_simp
        rw [← mul_assoc]
        calc
          _ ≤ ((2*A/(((j:ℝ)+1)*Real.pi))*(((j:ℝ)+1)*Real.pi/(2*A)))*|dirichletKernel n u| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (abs_nonneg _)
          _ = _ := by rw [he,one_mul]
  have hsum := Finset.sum_le_sum (fun j hj => hlocal j (Finset.mem_range.mp hj))
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hk.abs.intervalIntegrable _ _),hb0] at hsum
  have hle : (∫ u in (0:ℝ)..b n,|dirichletKernel n u|)≤∫ u in (0:ℝ)..Real.pi,|dirichletKernel n u| := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hk.abs.intervalIntegrable 0 (b n))
      (hk.abs.intervalIntegrable (b n) Real.pi)]
    have hpos := intervalIntegral.integral_nonneg (μ:=volume) hbπ (fun t _ => abs_nonneg (dirichletKernel n t))
    linarith
  have he : (∑ j ∈ Finset.range n,4/(((j:ℝ)+1)*Real.pi)) = (4/Real.pi)*(harmonic n : ℝ) := by
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Nat.cast_add,Nat.cast_one]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    field_simp
  rw [he] at hsum
  apply (le_div_iff₀ Real.pi_pos).mpr
  calc
    _ = (4/Real.pi)*(harmonic n:ℝ) := by field_simp
    _ ≤ _ := hsum.trans hle

/-- Math Workspace anchor: h-3c3824043114bc9c
真实偶 Fourier 尖截断是有限 Chebyshev 算子，其精确一致范数为归一 Dirichlet 核绝对积分且为 Θ(log(n+1))，含精确调和和下界。 -/
theorem dirichlet_log_order :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ n : ℕ, 1≤n →
      c*Real.log ((n:ℝ)+1)≤‖vpFilterLinear n (fun _ => 1)‖ ∧
      ‖vpFilterLinear n (fun _ => 1)‖≤C*Real.log ((n:ℝ)+1) := by
  let c := 4/Real.pi^2
  let C := 1+(2/Real.pi+Real.log Real.pi)/Real.log 2
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0<Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  refine ⟨c,C,by dsimp [c]; positivity,by dsimp [C]; positivity,?_⟩
  intro n hn
  constructor
  · have h := log_add_one_le_harmonic n
    push_cast at h
    exact (mul_le_mul_of_nonneg_left h (by dsimp [c]; positivity)).trans (dirichlet_log_lower n)
  · have h := dirichlet_log_upper n
    have hN : (2:ℝ)≤(n:ℝ)+1 := by exact_mod_cast (show 2≤n+1 by omega)
    have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2) hN
    rw [Real.log_mul Real.pi_ne_zero (by positivity : (n:ℝ)+1≠0)] at h
    have hmult := mul_le_mul_of_nonneg_left hlog (show 0≤(2/Real.pi+Real.log Real.pi)/Real.log 2 by positivity)
    dsimp [C]
    have he : (2/Real.pi+Real.log Real.pi)/Real.log 2*Real.log 2=2/Real.pi+Real.log Real.pi := by field_simp
    rw [he] at hmult
    nlinarith

theorem vallee_minimal_kernel (u : ℝ) :
    vpKernel 1 (valleeWeight 1 2) u=1+2*Real.cos u := by
  unfold vpKernel
  norm_num [vallee_weight_formula 1 2 _ (by norm_num) (by norm_num)]

theorem vallee_minimal_negative :
    vpKernel 1 (valleeWeight 1 2) Real.pi= -1 := by
  rw [vallee_minimal_kernel,Real.cos_pi]
  norm_num

/-- Math Workspace anchor: h-5fa5ee662f1f4ba0
V_(1,2) 实际核 1+2cos u，u=π 为−1，实际偶函数一致算子精确范数1/3+2√3/π，严格介于1与3。 -/
theorem vallee_minimal_operator :
    ‖vpFilterLinear 1 (valleeWeight 1 2)‖=1/3+2*Real.sqrt 3/Real.pi := by
  rw [vp_filter_operator_exact]
  unfold vpKernelL1
  simp_rw [vallee_minimal_kernel]
  let b := 2*Real.pi/3
  have hb0 : 0≤b := by dsimp [b]; positivity
  have hbπ : b≤Real.pi := by dsimp [b]; linarith [Real.pi_pos]
  have hc : Real.cos b= -1/2 := by
    dsimp [b]
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
    ring
  have hs : Real.sin b=Real.sqrt 3/2 := by
    dsimp [b]
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,Real.sin_pi_sub,Real.sin_pi_div_three]
  let K (u : ℝ) := 1+2*Real.cos u
  have hK : Continuous K := by unfold K; fun_prop
  have hhalf : (∫ u in -Real.pi..(0:ℝ),|K u|) = ∫ u in (0:ℝ)..Real.pi,|K u| := by
    have hh := intervalIntegral.integral_comp_neg (a:=0) (b:=Real.pi) (fun u => |K u|)
    simp only [K,Real.cos_neg,neg_zero] at hh
    exact hh.symm
  have hpos (u : ℝ) (hu : u∈Icc 0 b) : 0≤K u := by
    have hh := Real.antitoneOn_cos (show u∈Icc 0 Real.pi from ⟨hu.1,hu.2.trans hbπ⟩)
      (show b∈Icc 0 Real.pi from ⟨hb0,hbπ⟩) hu.2
    rw [hc] at hh
    dsimp [K]
    linarith
  have hneg (u : ℝ) (hu : u∈Icc b Real.pi) : K u≤0 := by
    have hh := Real.antitoneOn_cos (show b∈Icc 0 Real.pi from ⟨hb0,hbπ⟩)
      (show u∈Icc 0 Real.pi from ⟨hb0.trans hu.1,hu.2⟩) hu.1
    rw [hc] at hh
    dsimp [K]
    linarith
  have hI1 : (∫ u in (0:ℝ)..b,|K u|)=b+Real.sqrt 3 := by
    rw [intervalIntegral.integral_congr (g:=K) (fun u hu => by
      rw [uIcc_of_le hb0] at hu
      exact abs_of_nonneg (hpos u hu))]
    unfold K
    rw [intervalIntegral.integral_add intervalIntegrable_const (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_cos,Real.sin_zero,sub_zero,hs]
    norm_num
    ring
  have hI2 : (∫ u in b..Real.pi,|K u|)=Real.sqrt 3-Real.pi/3 := by
    rw [intervalIntegral.integral_congr (g:=fun u => -K u) (fun u hu => by
      rw [uIcc_of_le hbπ] at hu
      exact abs_of_nonpos (hneg u hu)),intervalIntegral.integral_neg]
    unfold K
    rw [intervalIntegral.integral_add intervalIntegrable_const (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_cos,Real.sin_pi,hs]
    simp only [smul_eq_mul,mul_one]
    dsimp [b]
    ring
  change (∫ u in -Real.pi..Real.pi,|K u|)/(2*Real.pi)=_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hK.abs.intervalIntegrable (-Real.pi) 0) (hK.abs.intervalIntegrable 0 Real.pi),
    hhalf,← intervalIntegral.integral_add_adjacent_intervals (hK.abs.intervalIntegrable 0 b) (hK.abs.intervalIntegrable b Real.pi),
    hI1,hI2]
  dsimp [b]
  field_simp
  ring

theorem vallee_minimal_operator_bounds :
    1<‖vpFilterLinear 1 (valleeWeight 1 2)‖ ∧ ‖vpFilterLinear 1 (valleeWeight 1 2)‖<3 := by
  rw [vallee_minimal_operator]
  have h1 : 4/3<Real.sqrt 3 := by
    have hh := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    nlinarith [Real.sqrt_nonneg (3:ℝ)]
  have h2 : Real.sqrt 3<2 := by
    have hh := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    nlinarith [Real.sqrt_nonneg (3:ℝ)]
  constructor
  · have hh : 2/3 < 2*Real.sqrt 3/Real.pi :=
      (lt_div_iff₀ Real.pi_pos).mpr (by nlinarith [Real.pi_lt_four])
    linarith
  · have hh : 2*Real.sqrt 3/Real.pi<8/3 :=
      (div_lt_iff₀ Real.pi_pos).mpr (by nlinarith [Real.pi_gt_three])
    linarith

abbrev VPCircle := AddCircle (2*Real.pi)

instance vpPeriodPositive : Fact (0<2*Real.pi) := ⟨by positivity⟩

private theorem vp_complex_periodic (f : VPContinuous) :
    Function.Periodic (fun t : ℝ => (jacksonLift f t:ℂ)) (2*Real.pi) :=
  fun t => congrArg Complex.ofReal (vp_lift_periodic f t)

def vpCircleLift (f : VPContinuous) : C(VPCircle,ℂ) :=
  ⟨(vp_complex_periodic f).lift,by
    apply continuous_quot_lift
    exact Complex.continuous_ofReal.comp (vp_lift_continuous f)⟩

theorem vp_circle_lift_apply (f : VPContinuous) (t : ℝ) :
    vpCircleLift f (t:VPCircle)=(jacksonLift f t:ℂ) :=
  (vp_complex_periodic f).lift_coe t

theorem vp_circle_mode (k : ℤ) (t : ℝ) :
    fourier (T:=2*Real.pi) k (t:VPCircle)=Complex.exp (((k:ℝ)*t:ℝ)*Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have h : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

private theorem vp_cos_natAbs (k : ℤ) (t : ℝ) :
    Real.cos ((k:ℝ)*t)=Real.cos ((k.natAbs:ℝ)*t) := by
  cases k with
  | ofNat k => rfl
  | negSucc k =>
    simp only [Int.cast_negSucc,Int.natAbs_negSucc,Nat.cast_succ]
    rw [neg_mul,Real.cos_neg]

private theorem vp_sine_int_zero (f : VPContinuous) (k : ℤ) :
    (∫ t in -Real.pi..Real.pi,jacksonLift f t*Real.sin ((k:ℝ)*t))=0 := by
  cases k with
  | ofNat k => exact vp_sine_integral f k
  | negSucc k =>
    have h := vp_sine_integral f (k+1)
    simp only [Int.cast_negSucc]
    simp_rw [neg_mul,Real.sin_neg,mul_neg,intervalIntegral.integral_neg]
    simpa using congrArg Neg.neg h

/-- Math Workspace anchor: h-0e35db3ddf471cbf
实际 C[-1,1] 经余弦变换为实偶周期函数并保一致范数，实际 Chebyshev 对应与归一 Fourier 系数及卷积。 -/
theorem vp_fourier_coefficient (f : VPContinuous) (k : ℤ) :
    fourierCoeff (vpCircleLift f) k=(vpCoefficient f k.natAbs:ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ _ (-Real.pi),
    show -Real.pi+2*Real.pi=Real.pi by ring]
  simp_rw [vp_circle_mode,vp_circle_lift_apply]
  have hc : Continuous (fun t : ℝ => Complex.exp ((((-k:ℤ):ℝ)*t:ℝ)*Complex.I) • (jacksonLift f t:ℂ)) := by
    have hh := vp_lift_continuous f
    fun_prop
  have hr (t : ℝ) :
      (Complex.exp ((((-k:ℤ):ℝ)*t:ℝ)*Complex.I) • (jacksonLift f t:ℂ)).re =
        jacksonLift f t*Real.cos ((k.natAbs:ℝ)*t) := by
    rw [smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.exp_ofReal_mul_I_re,Int.cast_neg,neg_mul,Real.cos_neg,vp_cos_natAbs]
    ring
  have hi (t : ℝ) :
      (Complex.exp ((((-k:ℤ):ℝ)*t:ℝ)*Complex.I) • (jacksonLift f t:ℂ)).im =
        jacksonLift f t*Real.sin (((-k:ℤ):ℝ)*t) := by
    rw [smul_eq_mul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,
      Complex.exp_ofReal_mul_I_im]
    ring
  apply Complex.ext
  · change Complex.reCLM ((1/(2*Real.pi):ℝ) • (∫ t in -Real.pi..Real.pi,
      Complex.exp ((((-k:ℤ):ℝ)*t:ℝ)*Complex.I) • (jacksonLift f t:ℂ)))=_
    rw [map_smul,← Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
    change 1/(2*Real.pi)*(∫ t in -Real.pi..Real.pi,
      (Complex.exp ((((-k:ℤ):ℝ)*t:ℝ)*Complex.I) • (jacksonLift f t:ℂ)).re) = _
    simp_rw [hr]
    rw [Complex.ofReal_re]
    unfold vpCoefficient
    ring
  · change Complex.imCLM ((1/(2*Real.pi):ℝ) • (∫ t in -Real.pi..Real.pi,
      Complex.exp ((((-k:ℤ):ℝ)*t:ℝ)*Complex.I) • (jacksonLift f t:ℂ)))=0
    rw [map_smul,← Complex.imCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
    change 1/(2*Real.pi)*(∫ t in -Real.pi..Real.pi,
      (Complex.exp ((((-k:ℤ):ℝ)*t:ℝ)*Complex.I) • (jacksonLift f t:ℂ)).im)=0
    simp_rw [hi]
    rw [vp_sine_int_zero,mul_zero]

theorem vp_coefficient_filter (N : ℕ) (w : ℕ→ℝ) (f : VPContinuous) (k : ℕ) :
    vpCoefficient (vpFilter N w f) k=(if k≤N then w k else 0)*vpCoefficient f k := by
  let L : VPContinuous →ₗ[ℝ] ℝ :=
    { toFun := fun g => vpCoefficient g k
      map_add' := fun g h => vp_coefficient_add g h k
      map_smul' := fun r g => vp_coefficient_smul r g k }
  change L (vpFilter N w f)=_
  rw [vp_filter_sum,map_add,map_sum]
  simp only [map_smul]
  change (w 0*vpCoefficient f 0)*vpCoefficient (vpCheb 0) k+
    ∑ j ∈ Finset.range N,(2*w (j+1)*vpCoefficient f (j+1))*vpCoefficient (vpCheb (j+1)) k = _
  simp_rw [vp_coefficient_cheb]
  by_cases hk : k=0
  · subst k
    simp
  · simp only [if_neg (Ne.symm hk),mul_zero,zero_add]
    have he (j : ℕ) : (2*w (j+1)*vpCoefficient f (j+1))*(if j+1=k then (if j+1=0 then 1 else 1/2) else 0) =
        if j=k-1 then w k*vpCoefficient f k else 0 := by
      by_cases hj : j=k-1
      · have h : j+1=k := by omega
        rw [h]
        simp [hk,hj]
        ring
      · have h : j+1≠k := by omega
        simp [h,hj]
    simp_rw [he]
    rw [Finset.sum_ite_eq']
    by_cases h : k≤N
    · simp [h,show k-1<N by omega]
    · simp [h,show ¬k-1<N by omega]

theorem vp_fourier_multiplier (N : ℕ) (w : ℕ→ℝ) (f : VPContinuous) (k : ℤ) :
    fourierCoeff (vpCircleLift (vpFilter N w f)) k =
      ((if k.natAbs≤N then w k.natAbs else 0):ℂ)*fourierCoeff (vpCircleLift f) k := by
  rw [vp_fourier_coefficient,vp_fourier_coefficient,vp_coefficient_filter]
  split_ifs <;> push_cast <;> rfl

/-- Math Workspace anchor: h-e3c653586c424935
真实 Fejér 核 F_m=|Σ exp(iju)|²/m 非负、归一积分为1、一致算子范数≤1、全部整数频率的三角乘数及有界次数 m−1，非零频率严格衰减。 -/
theorem fejer_fourier_multiplier (m : ℕ) (hm : 0<m) (f : VPContinuous) (k : ℤ) :
    fourierCoeff (vpCircleLift (fejerFilter m f)) k =
      (fejerWeight m k.natAbs:ℂ)*fourierCoeff (vpCircleLift f) k := by
  rw [fejerFilter,vp_fourier_multiplier]
  by_cases hk : k.natAbs≤m-1
  · rw [if_pos hk]
  · rw [if_neg hk,fejer_weight_outside m _ hm (by omega)]
    simp

theorem vallee_fourier_multiplier (n m : ℕ) (hn : 0<n) (hm : n<m) (f : VPContinuous) (k : ℤ) :
    fourierCoeff (vpCircleLift (valleeFilter n m f)) k =
      (valleeWeight n m k.natAbs:ℂ)*fourierCoeff (vpCircleLift f) k := by
  rw [valleeFilter,vp_fourier_multiplier]
  by_cases hk : k.natAbs≤m-1
  · rw [if_pos hk]
  · rw [if_neg hk,vallee_weight_formula n m _ hn hm,if_neg (by omega),if_neg (by omega)]
    simp

theorem vp_fourier_norm_eq (f : VPContinuous) (k : ℤ) :
    ‖fourierCoeff (vpCircleLift f) k‖=|vpCoefficient f k.natAbs| := by
  rw [vp_fourier_coefficient]
  simp [Real.norm_eq_abs]

theorem vp_fourier_summable_geometric (f : VPContinuous) (C r : ℝ) (_hC : 0≤C) (hr0 : 0≤r) (hr1 : r<1)
    (h : ∀ k : ℤ, ‖fourierCoeff (vpCircleLift f) k‖≤C*r^k.natAbs) :
    Summable (fourierCoeff (vpCircleLift f)) := by
  have hs : Summable (fun j : ℕ => C*r^j) := (summable_geometric_of_lt_one hr0 hr1).mul_left C
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hs.of_norm_bounded ?_,hs.of_norm_bounded ?_⟩
  · intro n
    simpa using h (n:ℤ)
  · intro n
    simpa using h (-(n:ℤ))

theorem vp_fourier_sup_bound (f : VPContinuous) (hs : Summable (fourierCoeff (vpCircleLift f))) :
    ‖f‖ ≤ ∑' k : ℤ, ‖fourierCoeff (vpCircleLift f) k‖ := by
  have hnon : 0≤∑' k : ℤ, ‖fourierCoeff (vpCircleLift f) k‖ :=
    tsum_nonneg (fun _ => norm_nonneg _)
  apply (vp_norm_lift_iff _ _ hnon).mpr
  intro t
  let a (k : ℤ) := fourierCoeff (vpCircleLift f) k * fourier (T:=2*Real.pi) k (t:VPCircle)
  have he (k : ℤ) : ‖a k‖=‖fourierCoeff (vpCircleLift f) k‖ := by
    unfold a
    rw [norm_mul,vp_circle_mode]
    rw [Complex.norm_exp_ofReal_mul_I,mul_one]
  have hsum : Summable (fun k => ‖a k‖) := hs.norm.congr (fun k => (he k).symm)
  have hpoint := has_pointwise_sum_fourier_series_of_summable hs (t:VPCircle)
  have hsum_eq : (∑' k : ℤ, a k)=vpCircleLift f (t:VPCircle) := by
    exact hpoint.tsum_eq
  have hh := norm_tsum_le_tsum_norm hsum
  rw [hsum_eq,vp_circle_lift_apply] at hh
  simp_rw [he] at hh
  simpa [Real.norm_eq_abs] using hh

/-- Math Workspace anchor: h-cb47e5851a6b60d5
任意实际 Fourier 系数指数衰减 Cρ^−|k| 的连续实偶提升，V_(n,2n) 的实际一致误差≤2C/(ρ−1)ρ^−n。 -/
theorem vallee_geometric_error (f : VPContinuous) (n : ℕ) (hn : 0<n) (C ρ : ℝ)
    (hC : 0≤C) (hρ : 1<ρ)
    (h : ∀ k : ℤ, ‖fourierCoeff (vpCircleLift f) k‖ ≤ C*(ρ⁻¹)^k.natAbs) :
    ‖f-valleeFilter n (2*n) f‖≤(2*C/(ρ-1))*(ρ⁻¹)^n := by
  let g := f-valleeFilter n (2*n) f
  let r := ρ⁻¹
  have hr0 : 0<r := by dsimp [r]; positivity
  have hr1 : r<1 := by
    dsimp [r]
    exact inv_lt_one_of_one_lt₀ hρ
  have hm : n<2*n := by omega
  have he (k : ℤ) : ‖fourierCoeff (vpCircleLift g) k‖ =
      |1-valleeWeight n (2*n) k.natAbs| * ‖fourierCoeff (vpCircleLift f) k‖ := by
    rw [vp_fourier_norm_eq,vp_fourier_norm_eq]
    have hd : vpCoefficient g k.natAbs =
        (1-valleeWeight n (2*n) k.natAbs)*vpCoefficient f k.natAbs := by
      have hg : g=f+(-1:ℝ) • valleeFilter n (2*n) f := by dsimp [g]; simp [sub_eq_add_neg]
      rw [hg,vp_coefficient_add,vp_coefficient_smul]
      unfold valleeFilter
      rw [vp_coefficient_filter]
      by_cases hk : k.natAbs≤2*n-1
      · rw [if_pos hk]
        ring
      · rw [if_neg hk,vallee_weight_formula n (2*n) _ hn hm,if_neg (by omega),if_neg (by omega)]
        ring
    rw [hd,abs_mul]
  have hzero (k : ℤ) (hk : k.natAbs≤n) : ‖fourierCoeff (vpCircleLift g) k‖=0 := by
    rw [he,vallee_weight_formula n (2*n) _ hn hm,if_pos hk,sub_self,abs_zero,zero_mul]
  have hbound (k : ℤ) : ‖fourierCoeff (vpCircleLift g) k‖≤C*r^k.natAbs := by
    rw [he]
    have hw := vallee_weight_bounds n (2*n) k.natAbs hn hm
    have hh : |1-valleeWeight n (2*n) k.natAbs|≤1 := by
      rw [abs_of_nonneg (by linarith [hw.2])]
      linarith [hw.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans (h k)
  have hsum := vp_fourier_summable_geometric g C r hC hr0.le hr1 hbound
  have hsup := vp_fourier_sup_bound g hsum
  let a (k : ℤ) := ‖fourierCoeff (vpCircleLift g) k‖
  have haEven : Function.Even a := by
    intro k
    unfold a
    rw [vp_fourier_norm_eq,vp_fourier_norm_eq,Int.natAbs_neg]
  have hsumA : Summable a := hsum.norm
  have hsumNat : Summable (fun j : ℕ => a ((j:ℤ)+1)) := by
    apply hsumA.comp_injective (i:=fun j : ℕ => (j:ℤ)+1)
    intro i j hij
    change (i:ℤ)+1=(j:ℤ)+1 at hij
    omega
  have hsplit : (∑' k : ℤ, a k)=2*(∑' j : ℕ, a ((j:ℤ)+(n:ℤ)+1)) := by
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat haEven hsumA]
    have hz : a 0=0 := hzero 0 (by simp)
    rw [hz,zero_add,two_smul,← mul_two,mul_comm _ 2]
    congr 1
    have hh := hsumNat.sum_add_tsum_nat_add n
    have hfinite : (∑ j ∈ Finset.range n,a ((j:ℤ)+1))=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      apply hzero
      have h : j+1≤n := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      simpa only [← Nat.cast_add,Int.natAbs_natCast,Nat.cast_one] using h
    rw [hfinite,zero_add] at hh
    have hpn : (∑' j : ℕ+, a (j:ℕ))=(∑' j : ℕ, a ((j:ℤ)+1)) := by
      exact tsum_pnat_eq_tsum_succ (f:=fun j : ℕ => a j)
    rw [hpn,← hh]
    congr 1
  have htail : (∑' j : ℕ, a ((j:ℤ)+(n:ℤ)+1))≤C*r^(n+1)/(1-r) := by
    have hs1 : Summable (fun j : ℕ => a ((j:ℤ)+(n:ℤ)+1)) := by
      apply hsumA.comp_injective (i:=fun j : ℕ => (j:ℤ)+(n:ℤ)+1)
      intro i j hij
      change (i:ℤ)+(n:ℤ)+1=(j:ℤ)+(n:ℤ)+1 at hij
      omega
    have hs2 : Summable (fun j : ℕ => (C*r^(n+1))*r^j) :=
      (summable_geometric_of_lt_one hr0.le hr1).mul_left _
    calc
      _ ≤ ∑' j : ℕ, (C*r^(n+1))*r^j := by
        apply Summable.tsum_le_tsum _ hs1 hs2
        intro j
        have hb := hbound ((j:ℤ)+(n:ℤ)+1)
        have hnabs : ((j:ℤ)+(n:ℤ)+1).natAbs = j+n+1 := by omega
        rw [hnabs] at hb
        unfold a
        convert hb using 1
        rw [show j+n+1=n+1+j by omega,pow_add]
        ring
      _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hr0.le hr1,div_eq_mul_inv]
  change ‖g‖≤_
  apply hsup.trans
  change (∑' k : ℤ, a k)≤_
  rw [hsplit]
  calc
    _ ≤ 2*(C*r^(n+1)/(1-r)) := mul_le_mul_of_nonneg_left htail (by norm_num)
    _ = _ := by
      have hne : ρ≠0 := by linarith
      have hne' : ρ-1≠0 := by linarith
      rw [pow_succ]
      dsimp [r]
      field_simp

theorem vp_exp_pair (u : ℝ) :
    Complex.exp ((u:ℂ)*Complex.I)+Complex.exp ((-u:ℝ)*Complex.I)=(2*Real.cos u:ℝ) := by
  apply Complex.ext
  · rw [Complex.add_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_re,Real.cos_neg,Complex.ofReal_re]
    ring
  · rw [Complex.add_im,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_im,Real.sin_neg,Complex.ofReal_im]
    ring

theorem dirichlet_exponential_sum (n : ℕ) (u : ℝ) :
    (dirichletKernel n u:ℂ)=
      ∑ k ∈ Finset.Icc (-(n:ℤ)) (n:ℤ), Complex.exp (((k:ℝ)*u:ℝ)*Complex.I) := by
  induction n with
  | zero => norm_num [dirichletKernel,vpKernel]
  | succ n ih =>
    have he : Finset.Icc (-((n+1:ℕ):ℤ)) ((n+1:ℕ):ℤ) =
      insert (-((n+1:ℕ):ℤ)) (insert ((n+1:ℕ):ℤ) (Finset.Icc (-(n:ℤ)) (n:ℤ))) := by
      ext k
      simp only [Finset.mem_Icc,Finset.mem_insert,Nat.cast_succ]
      omega
    have hnot : (-((n+1:ℕ):ℤ)) ∉ insert ((n+1:ℕ):ℤ) (Finset.Icc (-(n:ℤ)) (n:ℤ)) := by simp; omega
    have hnot' : ((n+1:ℕ):ℤ) ∉ Finset.Icc (-(n:ℤ)) (n:ℤ) := by simp
    rw [dirichlet_kernel_succ,he,Finset.sum_insert hnot,Finset.sum_insert hnot',← ih]
    push_cast
    have hp := vp_exp_pair (((n:ℝ)+1)*u)
    push_cast at hp
    have hneg : -(↑n+1:ℂ)*(u:ℂ)=-((↑n+1)*(u:ℂ)) := by ring
    rw [hneg]
    -- group the two newly inserted modes
    rw [← add_assoc,add_comm (Complex.exp (-((↑n+1)*(u:ℂ))*Complex.I)) (Complex.exp ((↑n+1)*(u:ℂ)*Complex.I)),hp]
    ring

theorem fejer_low_frequency_strict (m k : ℕ) (hm : 0<m) (hk : 0<k) :
    fejerWeight m k<1 := by
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  unfold fejerWeight
  exact max_lt (by norm_num) (by linarith [div_pos hk' hm'])

/-- Math Workspace anchor: h-eac6f1027520cccc
n=3,m=6 通带0至3完整再现、4和5分别2/3、1/3，更高频完全丢弃；实际一致范数不超过3。 -/
theorem vallee_small_passband :
    (∀ k≤3, valleeWeight 3 6 k=1) ∧ valleeWeight 3 6 4=2/3 ∧
    valleeWeight 3 6 5=1/3 ∧ (∀ k≥6,valleeWeight 3 6 k=0) ∧
    ‖vpFilterLinear 5 (valleeWeight 3 6)‖≤3 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro k hk
    rw [vallee_weight_formula 3 6 k (by norm_num) (by norm_num),if_pos hk]
  · norm_num [vallee_weight_formula 3 6 4 (by norm_num) (by norm_num)]
  · norm_num [vallee_weight_formula 3 6 5 (by norm_num) (by norm_num)]
  · intro k hk
    rw [vallee_weight_formula 3 6 k (by norm_num) (by norm_num),if_neg (by omega),if_neg (by omega)]
  · exact (vallee_doubled 3 (by norm_num) 0).1

theorem sharp_fourier_multiplier (n : ℕ) (f : VPContinuous) (k : ℤ) :
    fourierCoeff (vpCircleLift (sharpFilter n f)) k =
      if k.natAbs≤n then fourierCoeff (vpCircleLift f) k else 0 := by
  rw [sharpFilter,vp_fourier_multiplier]
  split_ifs <;> simp

end
end MathLibrary.ApproximationTheory
