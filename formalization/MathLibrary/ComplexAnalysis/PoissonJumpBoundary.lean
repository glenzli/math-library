import MathLibrary.ComplexAnalysis.PoissonIntegralHarmonicity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Data.Real.Sign
import Mathlib.Analysis.Real.Pi.Bounds

namespace MathLibrary.ComplexAnalysis

open Complex Metric Set Filter Function MeasureTheory
open scoped Topology Interval

noncomputable section

/-- Math Workspace anchor: h-2ade7c9db1c15ca3 -/
def poissonJumpData (t : ℝ) : ℝ := Real.sign (Real.sin t)

/-- Math Workspace anchor: h-2ade7c9db1c15ca3 -/
def poissonJumpIntegral (z : ℂ) : ℝ := poissonAngleIntegral poissonJumpData z

private def jumpExp (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*I)

private theorem jumpExp_norm (t : ℝ) : ‖jumpExp t‖=1 := Complex.norm_exp_ofReal_mul_I t

private theorem jumpExp_add (s t : ℝ) : jumpExp (s+t)=jumpExp s*jumpExp t := by
  unfold jumpExp
  push_cast
  rw [add_mul,Complex.exp_add]

private theorem jumpExp_periodic : Periodic jumpExp (2*Real.pi) := by
  intro t
  simpa [jumpExp,circleMap_zero] using periodic_circleMap (0:ℂ) (1:ℝ) t

/-- Math Workspace anchor: h-2ade7c9db1c15ca3 -/
theorem poissonJumpData_periodic : Periodic poissonJumpData (2*Real.pi) := by
  intro t
  simp [poissonJumpData,Real.sin_add,Real.sin_two_pi,Real.cos_two_pi]

private theorem poissonJumpData_odd (t : ℝ) : poissonJumpData (-t) = -poissonJumpData t := by
  rw [poissonJumpData,Real.sin_neg,Real.sign_neg,poissonJumpData]

private theorem poissonJumpData_abs (t : ℝ) : |poissonJumpData t|≤1 := by
  rcases Real.sign_apply_eq (Real.sin t) with h|h|h <;> simp [poissonJumpData,h]

private theorem poissonJumpData_measurable : Measurable poissonJumpData := by
  unfold poissonJumpData Real.sign
  apply Measurable.ite (measurableSet_lt Real.continuous_sin.measurable measurable_const) measurable_const
  exact Measurable.ite (measurableSet_lt measurable_const Real.continuous_sin.measurable)
    measurable_const measurable_const

private theorem poissonJumpData_shift_integrable (θ a b : ℝ) :
    IntervalIntegrable (fun s => poissonJumpData (θ+s)) volume a b := by
  have h : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume a b := continuous_const.intervalIntegrable _ _
  apply h.mono_fun'
  · exact (poissonJumpData_measurable.comp (by fun_prop : Measurable (fun s : ℝ => θ+s))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun s => by change ‖poissonJumpData (θ+s)‖ ≤ 1; rw [Real.norm_eq_abs]; exact poissonJumpData_abs _

/-- Math Workspace anchor: h-2ade7c9db1c15ca3 -/
theorem poissonJumpData_positive_arc {t : ℝ} (ht : 0<t) (hπ : t<Real.pi) : poissonJumpData t=1 :=
  Real.sign_of_pos (Real.sin_pos_of_pos_of_lt_pi ht hπ)

/-- Math Workspace anchor: h-2ade7c9db1c15ca3 -/
theorem poissonJumpData_negative_arc {t : ℝ} (ht : -Real.pi<t) (h0 : t<0) : poissonJumpData t = -1 :=
  Real.sign_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt h0 ht)

private def radialJumpKernel (r s : ℝ) : ℝ := poissonAngleKernel (r:ℂ) s

private theorem radialJumpKernel_formula (r s : ℝ) :
    radialJumpKernel r s=(1-r^2)/((1-r)^2+4*r*Real.sin (s/2)^2) := by
  unfold radialJumpKernel poissonAngleKernel
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have he : ‖jumpExp s-(r:ℂ)‖^2=(1-r)^2+4*r*Real.sin (s/2)^2 := by
    rw [Complex.sq_norm,normSq_apply]
    simp only [sub_re,sub_im,ofReal_re,ofReal_im,sub_zero,jumpExp,
      Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    have h1 := Real.sin_sq_add_cos_sq s
    have hc : Real.cos s=1-2*Real.sin (s/2)^2 := by
      conv_lhs => rw [show s=2*(s/2) by ring]
      exact Real.cos_two_mul_eq_one_sub _
    calc
      _ = 1-2*r*Real.cos s+r^2 := by nlinarith
      _ = _ := by rw [hc]; ring
  change (1-r^2)/‖jumpExp s-(r:ℂ)‖^2=_
  rw [he]

private theorem radialJumpKernel_even (r s : ℝ) : radialJumpKernel r (-s)=radialJumpKernel r s := by
  rw [radialJumpKernel_formula,radialJumpKernel_formula,neg_div,Real.sin_neg,neg_sq]

private theorem radialJumpKernel_continuous {r : ℝ} (hr : 0 ≤ r) (hr1 : r<1) :
    Continuous (radialJumpKernel r) := by
  unfold radialJumpKernel poissonAngleKernel
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro s
  apply pow_ne_zero
  apply norm_ne_zero_iff.mpr
  intro he
  have h := congrArg norm (sub_eq_zero.mp he)
  rw [Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] at h
  linarith

private theorem radialJumpKernel_pos {r : ℝ} (hr : 0 ≤ r) (hr1 : r<1) (s : ℝ) :
    0 ≤ radialJumpKernel r s := by
  have hz : (r:ℂ) ∈ ball (0:ℂ) 1 := by
    apply mem_ball_zero_iff.mpr
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] using hr1
  exact (poissonAngleKernel_positive hz s).le

private theorem radialJumpKernel_mass {r : ℝ} (hr : 0 ≤ r) (hr1 : r<1) :
    (2*Real.pi)⁻¹*(∫ s in -Real.pi..Real.pi, radialJumpKernel r s)=1 := by
  have hz : (r:ℂ) ∈ ball (0:ℂ) 1 := by
    apply mem_ball_zero_iff.mpr
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] using hr1
  exact poissonAngleKernel_mass hz

private theorem poissonAngleKernel_shift (r θ s : ℝ) :
    poissonAngleKernel ((r:ℂ)*jumpExp θ) (θ+s)=radialJumpKernel r s := by
  unfold poissonAngleKernel radialJumpKernel
  rw [norm_mul,jumpExp_norm,mul_one]
  change (1-‖(r:ℂ)‖^2)/‖jumpExp (θ+s)-(r:ℂ)*jumpExp θ‖^2 =
    (1-‖(r:ℂ)‖^2)/‖jumpExp s-(r:ℂ)‖^2
  rw [jumpExp_add]
  have he : jumpExp θ*jumpExp s-(r:ℂ)*jumpExp θ = jumpExp θ*(jumpExp s-(r:ℂ)) := by ring
  rw [he,norm_mul,jumpExp_norm,one_mul]

private theorem poissonKernel_periodic (z : ℂ) : Periodic (poissonAngleKernel z) (2*Real.pi) := by
  intro t
  unfold poissonAngleKernel
  change (1-‖z‖^2)/‖jumpExp (t+2*Real.pi)-z‖^2=_
  rw [jumpExp_periodic t]; rfl

private theorem poissonJump_convolution (r θ : ℝ) :
    poissonJumpIntegral ((r:ℂ)*jumpExp θ)=
      (2*Real.pi)⁻¹*(∫ s in -Real.pi..Real.pi, radialJumpKernel r s*poissonJumpData (θ+s)) := by
  let f := fun t => poissonAngleKernel ((r:ℂ)*jumpExp θ) t * poissonJumpData t
  have hper : Periodic f (2*Real.pi) :=
    (poissonKernel_periodic _).mul poissonJumpData_periodic
  have hshift : ∫ s in -Real.pi..Real.pi, f s =
      ∫ s in -Real.pi..Real.pi, f (s+θ) := by
    rw [intervalIntegral.integral_comp_add_right f θ]
    have he := hper.intervalIntegral_add_eq (-Real.pi) (-Real.pi+θ)
    rw [show (-Real.pi)+2*Real.pi=Real.pi by ring,show (-Real.pi+θ)+2*Real.pi=Real.pi+θ by ring] at he
    exact he
  unfold poissonJumpIntegral poissonAngleIntegral
  change (2*Real.pi)⁻¹*(∫ s in -Real.pi..Real.pi, f s)=_
  rw [hshift]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  change poissonAngleKernel ((r:ℂ)*jumpExp θ) (s+θ)*poissonJumpData (s+θ)=_
  rw [add_comm s θ,poissonAngleKernel_shift]

private theorem poissonJump_symmetry (r θ : ℝ) :
    poissonJumpIntegral ((r:ℂ)*jumpExp (-θ)) = -poissonJumpIntegral ((r:ℂ)*jumpExp θ) := by
  rw [poissonJump_convolution,poissonJump_convolution]
  have h : (∫ s in -Real.pi..Real.pi, radialJumpKernel r s*poissonJumpData (-θ+s)) =
      -(∫ s in -Real.pi..Real.pi, radialJumpKernel r s*poissonJumpData (θ+s)) := by
    let f := fun s => radialJumpKernel r s*poissonJumpData (-θ+s)
    have hneg := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi) f
    rw [neg_neg] at hneg
    rw [← hneg,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s _
    change radialJumpKernel r (-s)*poissonJumpData (-θ+(-s)) =
      -(radialJumpKernel r s*poissonJumpData (θ+s))
    rw [radialJumpKernel_even,← neg_add,poissonJumpData_odd,mul_neg]
  rw [h,mul_neg]

/-- Math Workspace anchor: h-2ade7c9db1c15ca3 -/
theorem poissonJump_real_radius (r : ℝ) : poissonJumpIntegral (r:ℂ)=0 := by
  have h := poissonJump_symmetry r 0
  simp [jumpExp] at h
  linarith

private theorem radialJumpKernel_tail_bound {r s : ℝ} (hr : 1/2≤r) (hr1 : r<1)
    (hs : 0 < |s|) (hπ : |s|≤Real.pi) :
    radialJumpKernel r s≤Real.pi^2*(1-r)/s^2 := by
  have h1 : |s/2|=|s|/2 := by rw [abs_div]; norm_num
  have hsin : |s|/Real.pi≤|Real.sin (s/2)| := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [h1]; linarith [Real.pi_pos]),h1]
    have h := Real.mul_le_sin (x := |s|/2) (by positivity) (by linarith)
    calc
      _ = 2/Real.pi*(|s|/2) := by ring
      _ ≤ _ := h
  have hsq := (sq_le_sq₀ (div_nonneg (abs_nonneg _) Real.pi_pos.le) (abs_nonneg _)).mpr hsin
  rw [div_pow,sq_abs,sq_abs] at hsq
  have hden : 2*(s^2/Real.pi^2) ≤ (1-r)^2+4*r*Real.sin (s/2)^2 := by
    have hm := mul_le_mul_of_nonneg_right (show (2:ℝ)≤4*r by linarith) (sq_nonneg (Real.sin (s/2)))
    nlinarith [sq_nonneg (1-r)]
  have hsp : 0<s^2 := sq_pos_of_ne_zero (abs_pos.mp hs)
  have hp : 0 < 2*(s^2/Real.pi^2) := by positivity
  have hnum : 0 ≤ 1-r^2 := by nlinarith
  rw [radialJumpKernel_formula]
  calc
    _ ≤ (1-r^2)/(2*(s^2/Real.pi^2)) := div_le_div_of_nonneg_left hnum hp hden
    _ ≤ (2*(1-r))/(2*(s^2/Real.pi^2)) := (div_le_div_iff_of_pos_right hp).mpr (by nlinarith [sq_nonneg (1-r)])
    _ = _ := by field_simp [hsp.ne',Real.pi_pos.ne']

private def jumpEnvelopeBase (δ t : ℝ) : ℝ := 1/(δ+|t|)^2

private theorem jumpEnvelopeBase_continuous {δ : ℝ} (hd : 0<δ) : Continuous (jumpEnvelopeBase δ) := by
  unfold jumpEnvelopeBase
  exact continuous_const.div (by fun_prop) (fun t => pow_ne_zero _ (by positivity))

private theorem jumpEnvelopeBase_integral_bound {δ : ℝ} (hd : 0<δ) :
    (∫ t in -Real.pi..Real.pi, jumpEnvelopeBase δ t)≤2/δ := by
  have hc := jumpEnvelopeBase_continuous hd
  have hi1 : IntervalIntegrable (jumpEnvelopeBase δ) volume (-Real.pi) 0 := hc.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (jumpEnvelopeBase δ) volume 0 Real.pi := hc.intervalIntegrable _ _
  have he : ∫ t in -Real.pi..0, jumpEnvelopeBase δ t =
      ∫ t in 0..Real.pi, jumpEnvelopeBase δ t := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) (jumpEnvelopeBase δ)
    rw [neg_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro t _
    simp [jumpEnvelopeBase]
  have hpos : (∫ t in 0..Real.pi, jumpEnvelopeBase δ t)≤1/δ := by
    have hEq : ∫ t in 0..Real.pi, jumpEnvelopeBase δ t =
        ∫ t in δ..Real.pi+δ, t^(-2:ℤ) := by
      have hshift := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := Real.pi) (fun t : ℝ => t^(-2:ℤ)) δ
      rw [zero_add] at hshift
      rw [← hshift]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le Real.pi_pos.le] at ht
      have ht0 : 0≤t := ht.1
      simp [jumpEnvelopeBase,abs_of_nonneg ht0,zpow_neg,one_div,add_comm]; rfl
    rw [hEq,integral_zpow (Or.inr ⟨by norm_num,notMem_uIcc_of_lt hd (by positivity)⟩)]
    norm_num
    have hh : 0≤(Real.pi+δ)⁻¹ := by positivity
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,he]
  change (∫ t in 0..Real.pi, jumpEnvelopeBase δ t) + (∫ t in 0..Real.pi, jumpEnvelopeBase δ t) ≤ 2/δ
  calc
    _ ≤ 1/δ + 1/δ := add_le_add hpos hpos
    _ = _ := by ring

private theorem jump_plus_error_bound {r : ℝ} (hr : 1/2≤r) (hr1 : r<1) :
    |poissonJumpIntegral ((r:ℂ)*jumpExp (Real.sqrt (1-r)))-1|≤8*Real.pi*Real.sqrt (1-r) := by
  let h : ℝ := 1-r
  let δ : ℝ := Real.sqrt h
  have hp : 0<h := sub_pos.mpr hr1
  have hd : 0<δ := Real.sqrt_pos.2 hp
  have hd2 : δ^2=h := Real.sq_sqrt hp.le
  have hd1 : δ≤1 := (sq_le_sq₀ hd.le zero_le_one).mp (by rw [hd2]; dsimp [h]; linarith)
  have h2d : 2*δ<Real.pi := by linarith [Real.pi_gt_three]
  have hr0 : 0≤r := by linarith
  let p := radialJumpKernel r
  let f : ℝ → ℝ := fun s => p s*(poissonJumpData (δ+s)-1)
  let E : ℝ → ℝ := fun s => (8*Real.pi^2*h)*jumpEnvelopeBase δ s
  have hc := radialJumpKernel_continuous hr0 hr1
  have hi : IntervalIntegrable p volume (-Real.pi) Real.pi := hc.intervalIntegrable _ _
  have hgi : IntervalIntegrable (fun s => poissonJumpData (δ+s)) volume (-Real.pi) Real.pi :=
    poissonJumpData_shift_integrable δ _ _
  have hfi : IntervalIntegrable f volume (-Real.pi) Real.pi :=
    (hgi.sub (continuous_const.intervalIntegrable _ _)).continuousOn_mul hc.continuousOn
  have hEi : IntervalIntegrable E volume (-Real.pi) Real.pi :=
    ((jumpEnvelopeBase_continuous hd).intervalIntegrable _ _).const_mul _
  have hpoint : ∀ s ∈ Icc (-Real.pi) Real.pi, |f s|≤E s := by
    intro s hs
    have hps := radialJumpKernel_pos hr0 hr1 s
    have hE : 0≤E s := by
      dsimp [E,jumpEnvelopeBase]; positivity
    by_cases hn : |s|<δ
    · have habs := abs_lt.mp hn
      have hg := poissonJumpData_positive_arc (t := δ+s) (by linarith) (by linarith)
      change |p s*(poissonJumpData (δ+s)-1)|≤E s
      rw [hg,sub_self,mul_zero,abs_zero]
      exact hE
    · have hfar : δ≤|s| := le_of_not_gt hn
      have hs0 : 0 < |s| := hd.trans_le hfar
      have htail := radialJumpKernel_tail_bound hr hr1 hs0 (abs_le.mpr hs)
      have hG : |poissonJumpData (δ+s)-1|≤2 := by
        have hh := norm_sub_le (poissonJumpData (δ+s)) (1:ℝ)
        rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_one] at hh
        linarith [poissonJumpData_abs (δ+s)]
      have hsp : 0<s^2 := sq_pos_of_ne_zero (abs_pos.mp hs0)
      have hsq : (δ+|s|)^2≤4*s^2 := by
        have hh := (sq_le_sq₀ (show 0≤δ+|s| by positivity) (show 0≤2*|s| by positivity)).mpr (by linarith)
        simpa [mul_pow,sq_abs,show (2:ℝ)^2=4 by norm_num] using hh
      change |p s*(poissonJumpData (δ+s)-1)|≤E s
      rw [abs_mul,abs_of_nonneg hps]
      calc
        _ ≤ p s*2 := mul_le_mul_of_nonneg_left hG hps
        _ ≤ (Real.pi^2*h/s^2)*2 := mul_le_mul_of_nonneg_right htail (by norm_num)
        _ = (8*Real.pi^2*h)/(4*s^2) := by field_simp [hsp.ne']; ring
        _ ≤ E s := by
          change (8*Real.pi^2*h)/(4*s^2) ≤ (8*Real.pi^2*h)*(1/(δ+|s|)^2)
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (by positivity)) hsq
  have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hfi.abs hEi hpoint
  have habs : |∫ s in -Real.pi..Real.pi, f s| ≤ ∫ s in -Real.pi..Real.pi, |f s| := intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])
  have hbound : |∫ s in -Real.pi..Real.pi, f s| ≤ (8*Real.pi^2*h)*(2/δ) := by
    refine habs.trans (hmono.trans ?_)
    change (∫ s in -Real.pi..Real.pi, (8*Real.pi^2*h)*jumpEnvelopeBase δ s)≤_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (jumpEnvelopeBase_integral_bound hd) (by positivity)
  have hdiff : poissonJumpIntegral ((r:ℂ)*jumpExp δ)-1 =
      (2*Real.pi)⁻¹*(∫ s in -Real.pi..Real.pi, f s) := by
    rw [poissonJump_convolution,← radialJumpKernel_mass hr0 hr1,← mul_sub]
    congr 1
    have hprod := hgi.continuousOn_mul hc.continuousOn
    rw [← intervalIntegral.integral_sub hprod hi]
    apply intervalIntegral.integral_congr
    intro s _
    change p s*poissonJumpData (δ+s)-p s=f s
    dsimp [f]; ring
  change |poissonJumpIntegral ((r:ℂ)*jumpExp δ)-1|≤8*Real.pi*δ
  rw [hdiff,abs_mul,abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  calc
    _ ≤ (2*Real.pi)⁻¹*((8*Real.pi^2*h)*(2/δ)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by rw [← hd2]; field_simp [hd.ne',Real.pi_pos.ne']

/-- Math Workspace anchor: h-2ade7c9db1c15ca3 -/
def poissonJumpPathPlus (r : ℝ) : ℂ := (r:ℂ)*jumpExp (Real.sqrt (1-r))

/-- Math Workspace anchor: h-2ade7c9db1c15ca3 -/
def poissonJumpPathMinus (r : ℝ) : ℂ := (r:ℂ)*jumpExp (-Real.sqrt (1-r))

/-- Math Workspace anchor: h-2ade7c9db1c15ca3 -/
theorem poissonJump_plus_limit :
    Tendsto (poissonJumpIntegral ∘ poissonJumpPathPlus) (𝓝[<] (1:ℝ)) (𝓝 1) := by
  have hcont : ContinuousAt (fun r : ℝ => 8*Real.pi*Real.sqrt (1-r)) 1 := by fun_prop
  have hlim : Tendsto (fun r : ℝ => 8*Real.pi*Real.sqrt (1-r)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hz : Tendsto (fun r : ℝ => poissonJumpIntegral (poissonJumpPathPlus r)-1)
      (𝓝[<] (1:ℝ)) (𝓝 0) := squeeze_zero_norm' (by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1/2:ℝ)<1)] with r hr
    rw [Real.norm_eq_abs]
    simpa [poissonJumpPathPlus] using jump_plus_error_bound hr.1.le hr.2) hlim
  simpa [Function.comp_def] using hz.add (tendsto_const_nhds (x := (1:ℝ)))

/-- Math Workspace anchor: h-2ade7c9db1c15ca3 -/
theorem poissonJump_minus_limit :
    Tendsto (poissonJumpIntegral ∘ poissonJumpPathMinus) (𝓝[<] (1:ℝ)) (𝓝 (-1)) := by
  have h := poissonJump_plus_limit.neg
  apply h.congr'
  exact Filter.Eventually.of_forall fun r => (poissonJump_symmetry r (Real.sqrt (1-r))).symm

/-- Math Workspace anchor: h-2ade7c9db1c15ca3 -/
theorem poissonJump_paths_limit :
    Tendsto poissonJumpPathPlus (𝓝[<] (1:ℝ)) (𝓝 1) ∧
      Tendsto poissonJumpPathMinus (𝓝[<] (1:ℝ)) (𝓝 1) ∧
      Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[<] (1:ℝ)) (𝓝 1) := by
  have hp : ContinuousAt poissonJumpPathPlus 1 := by unfold poissonJumpPathPlus jumpExp; fun_prop
  have hm : ContinuousAt poissonJumpPathMinus 1 := by unfold poissonJumpPathMinus jumpExp; fun_prop
  refine ⟨?_,?_,?_⟩
  · simpa [poissonJumpPathPlus,jumpExp] using hp.tendsto.mono_left nhdsWithin_le_nhds
  · simpa [poissonJumpPathMinus,jumpExp] using hm.tendsto.mono_left nhdsWithin_le_nhds
  · simpa using Complex.continuous_ofReal.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds :
      𝓝[<] (1:ℝ) ≤ 𝓝 (1:ℝ))

/-- Math Workspace anchor: h-2ade7c9db1c15ca3 -/
theorem poissonJump_paths_inside {r : ℝ} (hr : 0 ≤ r) (hr1 : r<1) :
    poissonJumpPathPlus r ∈ ball (0:ℂ) 1 ∧ poissonJumpPathMinus r ∈ ball (0:ℂ) 1 := by
  constructor
  · apply mem_ball_zero_iff.mpr
    unfold poissonJumpPathPlus
    rw [norm_mul,jumpExp_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    exact hr1
  · apply mem_ball_zero_iff.mpr
    unfold poissonJumpPathMinus
    rw [norm_mul,jumpExp_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    exact hr1

/-- Math Workspace anchor: h-2ade7c9db1c15ca3 -/
theorem poissonJump_no_boundary_limit : ¬∃ L : ℝ,
    Tendsto poissonJumpIntegral (𝓝[ball (0:ℂ) 1] (1:ℂ)) (𝓝 L) := by
  rintro ⟨L,hL⟩
  have hp : Tendsto poissonJumpPathPlus (𝓝[<] (1:ℝ)) (𝓝[ball (0:ℂ) 1] (1:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨poissonJump_paths_limit.1,?_⟩
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with r hr
    exact (poissonJump_paths_inside hr.1.le hr.2).1
  have hm : Tendsto poissonJumpPathMinus (𝓝[<] (1:ℝ)) (𝓝[ball (0:ℂ) 1] (1:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨poissonJump_paths_limit.2.1,?_⟩
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1)] with r hr
    exact (poissonJump_paths_inside hr.1.le hr.2).2
  have he := tendsto_nhds_unique (hL.comp hp) poissonJump_plus_limit
  have he' := tendsto_nhds_unique (hL.comp hm) poissonJump_minus_limit
  linarith

end
end MathLibrary.ComplexAnalysis
