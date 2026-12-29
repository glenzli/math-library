import MathLibrary.OpticalCoherence.CountableBernoulliTailAndSkewness
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
def complexBernoulliDen (l:ℝ) (z:ℂ) : ℂ := 1+(l:ℂ)*(Complex.exp z-1)
/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
def complexBernoulliQ (l:ℝ) (z:ℂ) : ℂ := (l:ℂ)*Complex.exp z/complexBernoulliDen l z
/-- Math Workspace anchor: h-641b3ef1c30aa414。真实复Bernoulli累积函数统一四阶余项。 -/
def complexBernoulliCumulant (l:ℝ) (z:ℂ) : ℂ := Complex.log (complexBernoulliDen l z)-(l:ℂ)*z
/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
def complexBernoulliFirst (l:ℝ) (z:ℂ) : ℂ := complexBernoulliQ l z-(l:ℂ)
/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
def complexBernoulliSecond (l:ℝ) (z:ℂ) : ℂ :=
    complexBernoulliQ l z*(1-complexBernoulliQ l z)
/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
def complexBernoulliThird (l:ℝ) (z:ℂ) : ℂ :=
    complexBernoulliSecond l z*(1-2*complexBernoulliQ l z)
/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
def complexBernoulliFourth (l:ℝ) (z:ℂ) : ℂ :=
    complexBernoulliSecond l z*(1-6*complexBernoulliQ l z+6*(complexBernoulliQ l z)^2)

/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_exp_difference_bound (z:ℂ) (hz:‖z‖≤1/4) :
    ‖Complex.exp z-1‖≤1/2 := by
  exact (Complex.norm_exp_sub_one_le (show ‖z‖≤1 by linarith)).trans (by linarith)

/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_den_difference_bound (l:ℝ) (z:ℂ) (hl:0≤l) (hu:l≤1) (hz:‖z‖≤1/4) :
    ‖(l:ℂ)*(Complex.exp z-1)‖≤1/2 := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hl]
  exact (mul_le_mul_of_nonneg_left (complex_bernoulli_exp_difference_bound z hz) hl).trans (by linarith)

/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_den_slitPlane (l:ℝ) (z:ℂ) (hl:0≤l) (hu:l≤1) (hz:‖z‖≤1/4) :
    complexBernoulliDen l z∈Complex.slitPlane := by
  unfold complexBernoulliDen
  apply Complex.mem_slitPlane_of_norm_lt_one
  linarith [complex_bernoulli_den_difference_bound l z hl hu hz]

/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_den_norm_lower (l:ℝ) (z:ℂ) (hl:0≤l) (hu:l≤1) (hz:‖z‖≤1/4) :
    1/2≤‖complexBernoulliDen l z‖ := by
  have hh:=norm_sub_le (complexBernoulliDen l z) ((l:ℂ)*(Complex.exp z-1))
  unfold complexBernoulliDen at hh
  rw [add_sub_cancel_right,norm_one] at hh
  change 1≤‖complexBernoulliDen l z‖+‖(l:ℂ)*(Complex.exp z-1)‖ at hh
  exact le_of_not_gt fun hlt=>by linarith [complex_bernoulli_den_difference_bound l z hl hu hz]

/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_den_ne_zero (l:ℝ) (z:ℂ) (hl:0≤l) (hu:l≤1) (hz:‖z‖≤1/4) :
    complexBernoulliDen l z≠0 := by
  exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num: (0:ℝ)<1/2) (complex_bernoulli_den_norm_lower l z hl hu hz))

/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_den_deriv (l:ℝ) (z:ℂ) :
    HasDerivAt (complexBernoulliDen l) ((l:ℂ)*Complex.exp z) z := by
  unfold complexBernoulliDen
  simpa using (((Complex.hasDerivAt_exp z).sub_const 1).const_mul (l:ℂ)).const_add 1

/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_q_deriv (l:ℝ) (z:ℂ) (hl:0≤l) (hu:l≤1) (hz:‖z‖≤1/4) :
    HasDerivAt (complexBernoulliQ l) (complexBernoulliSecond l z) z := by
  have hd:=complex_bernoulli_den_ne_zero l z hl hu hz
  unfold complexBernoulliSecond complexBernoulliQ
  convert ((Complex.hasDerivAt_exp z).const_mul (l:ℂ)).div (complex_bernoulli_den_deriv l z) hd using 1
  field_simp

/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_cumulant_deriv (l:ℝ) (z:ℂ) (hl:0≤l) (hu:l≤1) (hz:‖z‖≤1/4) :
    HasDerivAt (complexBernoulliCumulant l) (complexBernoulliFirst l z) z := by
  have hlog:= (Complex.hasDerivAt_log (complex_bernoulli_den_slitPlane l z hl hu hz)).comp z (complex_bernoulli_den_deriv l z)
  unfold complexBernoulliCumulant complexBernoulliFirst complexBernoulliQ
  convert hlog.sub ((hasDerivAt_id z).const_mul (l:ℂ)) using 1
  ring_nf

/-- Math Workspace anchor: h-641b3ef1c30aa414。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_cumulant_analytic (l:ℝ) (hl:0≤l) (hu:l≤1) :
    AnalyticOnNhd ℂ (complexBernoulliCumulant l) (Metric.ball 0 (1/4)) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro z hz
  have hz':‖z‖<1/4:=by simpa only [Metric.mem_ball,dist_zero_right] using hz
  exact (complex_bernoulli_cumulant_deriv l z hl hu hz'.le).differentiableAt.differentiableWithinAt

/-- Math Workspace anchor: h-641b3ef1c30aa414。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_cumulant_exp (l:ℝ) (z:ℂ) (hl:0≤l) (hu:l≤1) (hz:‖z‖≤1/4) :
    Complex.exp (complexBernoulliCumulant l z)=Complex.exp (-(l:ℂ)*z)*complexBernoulliDen l z := by
  unfold complexBernoulliCumulant
  rw [Complex.exp_sub,Complex.exp_log (complex_bernoulli_den_ne_zero l z hl hu hz),neg_mul,Complex.exp_neg,
    div_eq_mul_inv,mul_comm]

/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_first_deriv (l:ℝ) (z:ℂ) (hl:0≤l) (hu:l≤1) (hz:‖z‖≤1/4) :
    HasDerivAt (complexBernoulliFirst l) (complexBernoulliSecond l z) z :=
  (complex_bernoulli_q_deriv l z hl hu hz).sub_const _

/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_second_deriv (l:ℝ) (z:ℂ) (hl:0≤l) (hu:l≤1) (hz:‖z‖≤1/4) :
    HasDerivAt (complexBernoulliSecond l) (complexBernoulliThird l z) z := by
  have hq:=complex_bernoulli_q_deriv l z hl hu hz
  unfold complexBernoulliThird complexBernoulliSecond
  convert hq.mul (hq.const_sub 1) using 1
  unfold complexBernoulliSecond
  ring_nf

/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_third_deriv (l:ℝ) (z:ℂ) (hl:0≤l) (hu:l≤1) (hz:‖z‖≤1/4) :
    HasDerivAt (complexBernoulliThird l) (complexBernoulliFourth l z) z := by
  have hq:=complex_bernoulli_q_deriv l z hl hu hz
  have h2:=complex_bernoulli_second_deriv l z hl hu hz
  unfold complexBernoulliThird
  convert h2.mul ((hq.const_mul 2).const_sub 1) using 1
  unfold complexBernoulliFourth complexBernoulliThird complexBernoulliSecond
  ring_nf

/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_second_identity (l:ℝ) (z:ℂ) (hl:0≤l) (hu:l≤1) (hz:‖z‖≤1/4) :
    complexBernoulliSecond l z=((l*(1-l):ℝ):ℂ)*Complex.exp z/(complexBernoulliDen l z)^2 := by
  have hd:=complex_bernoulli_den_ne_zero l z hl hu hz
  unfold complexBernoulliSecond complexBernoulliQ
  field_simp
  unfold complexBernoulliDen
  push_cast
  ring_nf

/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_exp_norm_bound (z:ℂ) (hz:‖z‖≤1/4) :
    ‖Complex.exp z‖≤3/2 := by
  have he:Complex.exp z=(Complex.exp z-1)+1:=by ring_nf
  rw [he]
  exact (norm_add_le _ _).trans (by rw [norm_one];linarith [complex_bernoulli_exp_difference_bound z hz])

/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_q_norm_bound (l:ℝ) (z:ℂ) (hl:0≤l) (hu:l≤1) (hz:‖z‖≤1/4) :
    ‖complexBernoulliQ l z‖≤3 := by
  unfold complexBernoulliQ
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hl]
  have hd:0<‖complexBernoulliDen l z‖:=norm_pos_iff.mpr (complex_bernoulli_den_ne_zero l z hl hu hz)
  apply (div_le_iff₀ hd).mpr
  have h1:=mul_le_mul_of_nonneg_left (complex_bernoulli_exp_norm_bound z hz) hl
  linarith [complex_bernoulli_den_norm_lower l z hl hu hz]

/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_second_norm_bound (l:ℝ) (z:ℂ) (hl:0≤l) (hu:l≤1) (hz:‖z‖≤1/4) :
    ‖complexBernoulliSecond l z‖≤6*(l*(1-l)) := by
  have hv:0≤l*(1-l):=mul_nonneg hl (sub_nonneg.mpr hu)
  rw [complex_bernoulli_second_identity l z hl hu hz,norm_div,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg hv]
  have hd:0<‖complexBernoulliDen l z‖^2:=sq_pos_of_pos
    (norm_pos_iff.mpr (complex_bernoulli_den_ne_zero l z hl hu hz))
  have hd2:(1/2:ℝ)^2≤‖complexBernoulliDen l z‖^2:=
    pow_le_pow_left₀ (by norm_num) (complex_bernoulli_den_norm_lower l z hl hu hz) 2
  apply (div_le_iff₀ hd).mpr
  have h1:=mul_le_mul_of_nonneg_left (complex_bernoulli_exp_norm_bound z hz) hv
  have h2:=mul_le_mul_of_nonneg_left hd2 (mul_nonneg (by norm_num: (0:ℝ)≤6) hv)
  nlinarith

/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_fourth_norm_bound (l:ℝ) (z:ℂ) (hl:0≤l) (hu:l≤1) (hz:‖z‖≤1/4) :
    ‖complexBernoulliFourth l z‖≤500*(l*(1-l)) := by
  let q:=complexBernoulliQ l z
  have hq:‖q‖≤3:=complex_bernoulli_q_norm_bound l z hl hu hz
  have hq2:‖q‖^2≤9:=by nlinarith [mul_nonneg (norm_nonneg q) (sub_nonneg.mpr hq)]
  have hpoly:‖1-6*q+6*q^2‖≤73:=by
    calc
      _≤‖1-6*q‖+‖6*q^2‖:=norm_add_le _ _
      _≤‖(1:ℂ)‖+‖6*q‖+‖6*q^2‖:=add_le_add (norm_sub_le _ _) le_rfl
      _≤_:=by
        rw [norm_one,norm_mul,norm_mul,norm_pow]
        norm_num
        linarith
  unfold complexBernoulliFourth
  change ‖complexBernoulliSecond l z*(1-6*q+6*q^2)‖≤_
  rw [norm_mul]
  apply (mul_le_mul (complex_bernoulli_second_norm_bound l z hl hu hz) hpoly (norm_nonneg _)
    (mul_nonneg (by norm_num) (mul_nonneg hl (sub_nonneg.mpr hu)))).trans
  nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)]

/-- Math Workspace anchor: h-641b3ef1c30aa414。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_vanishing_derivative_power_bound (F F1:ℂ→ℂ) (r B:ℝ) (n:ℕ)
    (hB:0≤B) (hF:∀ w,‖w‖≤r→HasDerivAt F (F1 w) w) (hz:F 0=0)
    (hb:∀ w,‖w‖≤r→‖F1 w‖≤B*‖w‖^n) (z:ℂ) (hZ:‖z‖≤r) :
    ‖F z‖≤B*‖z‖^(n+1) := by
  let S:=Metric.closedBall (0:ℂ) ‖z‖
  have hnorm:∀ w∈S,‖w‖≤‖z‖:=by intro w hw; simpa only [S,Metric.mem_closedBall,dist_zero_right] using hw
  have hder:∀ w∈S,DifferentiableAt ℂ F w:=fun w hw=>(hF w ((hnorm w hw).trans hZ)).differentiableAt
  have hbd:∀ w∈S,‖deriv F w‖≤B*‖z‖^n:=by
    intro w hw
    have hwr:‖w‖≤r:=(hnorm w hw).trans hZ
    rw [(hF w hwr).deriv]
    exact (hb w hwr).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnorm w hw) n) hB)
  have h0:(0:ℂ)∈S:=Metric.mem_closedBall_self (norm_nonneg z)
  have h1:z∈S:=by simp [S,Metric.mem_closedBall,dist_zero_right]
  have hc:=Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℂ) hder hbd (convex_closedBall (0:ℂ) ‖z‖) h0 h1
  rw [hz,sub_zero,sub_zero] at hc
  rw [pow_succ,←mul_assoc]
  exact hc

/-- Math Workspace anchor: h-641b3ef1c30aa414。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_values_at_zero (l:ℝ) :
    complexBernoulliCumulant l 0=0 ∧ complexBernoulliFirst l 0=0 ∧
      complexBernoulliSecond l 0=((l*(1-l):ℝ):ℂ) ∧
      complexBernoulliThird l 0=((l*(1-l)*(1-2*l):ℝ):ℂ) := by
  simp [complexBernoulliCumulant,complexBernoulliFirst,complexBernoulliSecond,complexBernoulliThird,
    complexBernoulliDen,complexBernoulliQ]

/-- Math Workspace anchor: h-641b3ef1c30aa414。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_fourth_taylor_bound (l:ℝ) (z:ℂ) (hl:0≤l) (hu:l≤1) (hz:‖z‖≤1/4) :
    ‖complexBernoulliCumulant l z-((l*(1-l):ℝ):ℂ)*z^2/2-
      ((l*(1-l)*(1-2*l):ℝ):ℂ)*z^3/6‖≤500*(l*(1-l))*‖z‖^4 := by
  let v:ℂ:=((l*(1-l):ℝ):ℂ)
  let k:ℂ:=((l*(1-l)*(1-2*l):ℝ):ℂ)
  let B:ℝ:=500*(l*(1-l))
  let R0:ℂ→ℂ:=fun w=>complexBernoulliCumulant l w-v*w^2/2-k*w^3/6
  let R1:ℂ→ℂ:=fun w=>complexBernoulliFirst l w-v*w-k*w^2/2
  let R2:ℂ→ℂ:=fun w=>complexBernoulliSecond l w-v-k*w
  let R3:ℂ→ℂ:=fun w=>complexBernoulliThird l w-k
  have hB:0≤B:=mul_nonneg (by norm_num) (mul_nonneg hl (sub_nonneg.mpr hu))
  obtain ⟨h0,h1,h2,h3⟩:=complex_bernoulli_values_at_zero l
  have hr0:R0 0=0:=by simp [R0,h0]
  have hr1:R1 0=0:=by simp [R1,h1]
  have hr2:R2 0=0:=by simp [R2,h2,v]
  have hr3:R3 0=0:=by simp [R3,h3,k]
  have hd3(w:ℂ)(hw:‖w‖≤1/4):HasDerivAt R3 (complexBernoulliFourth l w) w:=
    (complex_bernoulli_third_deriv l w hl hu hw).sub_const _
  have hd2(w:ℂ)(hw:‖w‖≤1/4):HasDerivAt R2 (R3 w) w:=by
    unfold R2 R3
    convert ((complex_bernoulli_second_deriv l w hl hu hw).sub_const v).sub ((hasDerivAt_id w).const_mul k) using 1
    ring_nf
  have hd1(w:ℂ)(hw:‖w‖≤1/4):HasDerivAt R1 (R2 w) w:=by
    unfold R1 R2
    convert ((complex_bernoulli_first_deriv l w hl hu hw).sub ((hasDerivAt_id w).const_mul v)).sub
      (((hasDerivAt_id w).pow 2).const_mul k |>.div_const 2) using 1
    simp only [id_eq]
    ring_nf
  have hd0(w:ℂ)(hw:‖w‖≤1/4):HasDerivAt R0 (R1 w) w:=by
    unfold R0 R1
    convert ((complex_bernoulli_cumulant_deriv l w hl hu hw).sub
      (((hasDerivAt_id w).pow 2).const_mul v |>.div_const 2)).sub
      (((hasDerivAt_id w).pow 3).const_mul k |>.div_const 6) using 1
    simp only [id_eq]
    ring_nf
  have hB3:∀ w,‖w‖≤1/4→‖R3 w‖≤B*‖w‖^1:=by
    intro w hw
    exact complex_vanishing_derivative_power_bound R3 (complexBernoulliFourth l) (1/4) B 0 hB hd3 hr3
      (fun y hy=>by simpa only [pow_zero,mul_one] using complex_bernoulli_fourth_norm_bound l y hl hu hy) w hw
  have hB2:∀ w,‖w‖≤1/4→‖R2 w‖≤B*‖w‖^2:=
    complex_vanishing_derivative_power_bound R2 R3 (1/4) B 1 hB hd2 hr2 hB3
  have hB1:∀ w,‖w‖≤1/4→‖R1 w‖≤B*‖w‖^3:=
    complex_vanishing_derivative_power_bound R1 R2 (1/4) B 2 hB hd1 hr1 hB2
  exact complex_vanishing_derivative_power_bound R0 R1 (1/4) B 3 hB hd0 hr0 hB1 z hz

/-- Math Workspace anchor: h-641b3ef1c30aa414。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_cumulant_endpoints (z:ℂ) (hz:‖z‖≤1/4) :
    complexBernoulliCumulant 0 z=0 ∧ complexBernoulliCumulant 1 z=0 := by
  constructor
  · have h:=complex_bernoulli_fourth_taylor_bound 0 z (by norm_num) (by norm_num) hz
    norm_num at h
    exact h
  · have h:=complex_bernoulli_fourth_taylor_bound 1 z (by norm_num) (by norm_num) hz
    norm_num at h
    exact h

/-- Math Workspace anchor: h-641b3ef1c30aa414。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_source_lemma351 :
    ∃ η C:ℝ,0<η ∧ 0<C ∧ ∀ l:ℝ,0≤l→l≤1→∀ z:ℂ,‖z‖≤η→
      ‖complexBernoulliCumulant l z-((l*(1-l):ℝ):ℂ)*z^2/2-
        ((l*(1-l)*(1-2*l):ℝ):ℂ)*z^3/6‖≤C*(l*(1-l))*‖z‖^4 :=
    ⟨1/4,500,by norm_num,by norm_num,fun l hl hu z hz=>complex_bernoulli_fourth_taylor_bound l z hl hu hz⟩

/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_fourth_formula_pair (l:ℝ) (z:ℂ) :
    complexBernoulliFourth l z =
      complexBernoulliQ l z*(1-complexBernoulliQ l z)*(1-2*complexBernoulliQ l z)^2
      -2*(complexBernoulliQ l z)^2*(1-complexBernoulliQ l z)^2 := by
  unfold complexBernoulliFourth complexBernoulliSecond
  ring_nf

/-- Math Workspace anchor: h-9675c7655b5f7010。真实复Bernoulli累积函数统一四阶余项。 -/
theorem complex_bernoulli_source_ex352 (l:ℝ) (z:ℂ) (hl:0≤l) (hu:l≤1) (hz:‖z‖≤1/4) :
    HasDerivAt (complexBernoulliQ l) (complexBernoulliSecond l z) z ∧
    HasDerivAt (complexBernoulliCumulant l) (complexBernoulliFirst l z) z ∧
    HasDerivAt (complexBernoulliFirst l) (complexBernoulliSecond l z) z ∧
    HasDerivAt (complexBernoulliSecond l) (complexBernoulliThird l z) z ∧
    HasDerivAt (complexBernoulliThird l) (complexBernoulliFourth l z) z ∧
    1/2≤‖complexBernoulliDen l z‖ ∧ ‖complexBernoulliQ l z‖≤3 ∧
    complexBernoulliSecond l z=((l*(1-l):ℝ):ℂ)*Complex.exp z/(complexBernoulliDen l z)^2 ∧
    ‖complexBernoulliFourth l z‖≤500*(l*(1-l)) ∧
    ‖complexBernoulliCumulant l z-((l*(1-l):ℝ):ℂ)*z^2/2-
      ((l*(1-l)*(1-2*l):ℝ):ℂ)*z^3/6‖≤500*(l*(1-l))*‖z‖^4 :=
  ⟨complex_bernoulli_q_deriv l z hl hu hz,complex_bernoulli_cumulant_deriv l z hl hu hz,
    complex_bernoulli_first_deriv l z hl hu hz,complex_bernoulli_second_deriv l z hl hu hz,
    complex_bernoulli_third_deriv l z hl hu hz,complex_bernoulli_den_norm_lower l z hl hu hz,
    complex_bernoulli_q_norm_bound l z hl hu hz,complex_bernoulli_second_identity l z hl hu hz,
    complex_bernoulli_fourth_norm_bound l z hl hu hz,complex_bernoulli_fourth_taylor_bound l z hl hu hz⟩

end MathLibrary.OpticalCoherence
