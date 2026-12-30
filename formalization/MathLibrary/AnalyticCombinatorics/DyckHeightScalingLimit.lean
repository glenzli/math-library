import MathLibrary.AnalyticCombinatorics.DyckHeightScalingCore
import MathLibrary.AnalyticCombinatorics.DyckThetaFirstTermExercise
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Group.Tannery

namespace MathLibrary.AnalyticCombinatorics
open Filter
open scoped Topology
noncomputable section

/-- Math Workspace anchor: h-c095b8d4e1d1e3b6 -/
theorem dyckHeightRoof_atTop (x : ℝ) (hx : 0<x) :
    Tendsto (fun n:ℕ=>dyckHeightRoof n x) atTop atTop := by
  have hs : Tendsto (fun n:ℕ=>Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_nat_floor_atTop.comp (hs.const_mul_atTop hx)

/-- Math Workspace anchor: h-c095b8d4e1d1e3b6 -/
def dyckHeightAngleSeq (n : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  dyckHeightModeAngle (dyckHeightRoof n x) j

/-- Math Workspace anchor: h-c095b8d4e1d1e3b6 -/
theorem dyckHeightAngleSeq_pos (n : ℕ) (x : ℝ) (j : ℕ) :
    0<dyckHeightAngleSeq n x j := by
  unfold dyckHeightAngleSeq dyckHeightModeAngle
  positivity

/-- Math Workspace anchor: h-c095b8d4e1d1e3b6 -/
theorem dyckHeightAngleSeq_tendsto_zero (x : ℝ) (hx : 0<x) (j : ℕ) :
    Tendsto (fun n:ℕ=>dyckHeightAngleSeq n x j) atTop (𝓝 0) := by
  have h : Tendsto (fun n:ℕ=>(dyckHeightRoof n x:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp (dyckHeightRoof_atTop x hx))
  simpa [dyckHeightAngleSeq,dyckHeightModeAngle,div_eq_mul_inv] using
    (tendsto_inv_atTop_zero.comp h).const_mul (Real.pi*((j:ℝ)+1))

/-- Math Workspace anchor: h-c095b8d4e1d1e3b6 -/
theorem dyckHeightRoofScale_pos (n : ℕ) (x : ℝ) (hn : 0<n) :
    0<dyckRoofScale n x := by
  unfold dyckRoofScale
  have h : 0<(n:ℝ):=by exact_mod_cast hn
  positivity

/-- Math Workspace anchor: h-c095b8d4e1d1e3b6 -/
theorem dyckHeightAngleSeq_scale (n : ℕ) (x : ℝ) (j : ℕ) (hn : 0<n) :
    Real.sqrt (n:ℝ)*dyckHeightAngleSeq n x j =
      Real.pi*((j:ℝ)+1)/dyckRoofScale n x := by
  have hM : (dyckHeightRoof n x:ℝ)+2≠0:=by positivity
  have hs : Real.sqrt (n:ℝ)≠0:=by
    have h : 0<(n:ℝ):=by exact_mod_cast hn
    positivity
  unfold dyckHeightAngleSeq dyckHeightModeAngle dyckRoofScale
  field_simp

/-- A true fixed-mode sine limit, justified by continuity of sinc at
zero rather than an unquantified Taylor approximation. Math Workspace anchor: h-c095b8d4e1d1e3b6 -/
theorem dyckHeightSineScale_tendsto (x : ℝ) (hx:0<x) (j : ℕ) :
    Tendsto (fun n:ℕ=>Real.sqrt (n:ℝ)*Real.sin (dyckHeightAngleSeq n x j)) atTop
      (𝓝 (Real.pi*((j:ℝ)+1)/x)) := by
  have hs : Tendsto (fun n:ℕ=>Real.sinc (dyckHeightAngleSeq n x j)) atTop (𝓝 1):=by
    simpa only [Real.sinc_zero] using
      Real.continuous_sinc.continuousAt.tendsto.comp (dyckHeightAngleSeq_tendsto_zero x hx j)
  have hr : Tendsto (fun n:ℕ=>Real.pi*((j:ℝ)+1)/dyckRoofScale n x) atTop
      (𝓝 (Real.pi*((j:ℝ)+1)/x)):=
    tendsto_const_nhds.div (dyckRoofScale_tendsto x hx) hx.ne'
  have h:=hr.mul hs
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [←dyckHeightAngleSeq_scale n x j hn,Real.sinc_of_ne_zero (dyckHeightAngleSeq_pos n x j).ne']
  field_simp [(dyckHeightAngleSeq_pos n x j).ne']

/-- Math Workspace anchor: h-c095b8d4e1d1e3b6 -/
theorem dyckHeightScaledSineSq_tendsto (x : ℝ) (hx:0<x) (j : ℕ) :
    Tendsto (fun n:ℕ=>(n:ℝ)*Real.sin (dyckHeightAngleSeq n x j)^2) atTop
      (𝓝 ((Real.pi*((j:ℝ)+1)/x)^2)) := by
  refine (dyckHeightSineScale_tendsto x hx j).pow 2 |>.congr ?_
  intro n
  rw [mul_pow,Real.sq_sqrt (by positivity : 0≤(n:ℝ))]

/-- Math Workspace anchor: h-c095b8d4e1d1e3b6 -/
theorem dyckHeightCosinePower_tendsto (x : ℝ) (hx:0<x) (j : ℕ) :
    Tendsto (fun n:ℕ=>(Real.cos (dyckHeightAngleSeq n x j)^2)^n) atTop
      (𝓝 (Real.exp (-(Real.pi*((j:ℝ)+1)/x)^2))) := by
  have hs := (dyckHeightScaledSineSq_tendsto x hx j).neg
  have hs' : Tendsto (fun n:ℕ=>(n:ℝ)*(-Real.sin (dyckHeightAngleSeq n x j)^2)) atTop
      (𝓝 (-(Real.pi*((j:ℝ)+1)/x)^2)):=by
    simpa only [mul_neg] using hs
  refine (Real.tendsto_one_add_pow_exp_of_tendsto hs').congr ?_
  intro n
  congr 1
  nlinarith [Real.sin_sq_add_cos_sq (dyckHeightAngleSeq n x j)]

/-- Math Workspace anchor: h-c095b8d4e1d1e3b6 -/
theorem dyckHeightNormalizedMode_tendsto (x : ℝ) (hx:0<x) (j : ℕ) :
    Tendsto (fun n:ℕ=>dyckHeightNormalizedMode n x j) atTop
      (𝓝 ((Real.pi^2/x^2)*dyckThetaGaussianTerm (Real.pi^2/x^2) j)) := by
  have h := (dyckHeightScaledSineSq_tendsto x hx j).mul (dyckHeightCosinePower_tendsto x hx j)
  have hlim : (Real.pi*((j:ℝ)+1)/x)^2*Real.exp (-(Real.pi*((j:ℝ)+1)/x)^2)=
      (Real.pi^2/x^2)*dyckThetaGaussianTerm (Real.pi^2/x^2) j:=by
    unfold dyckThetaGaussianTerm
    rw [show (Real.pi*((j:ℝ)+1)/x)^2=(Real.pi^2/x^2)*((j:ℝ)+1)^2 by ring]
    rw [show -(Real.pi^2/x^2*((j:ℝ)+1)^2)= -(Real.pi^2/x^2)*((j:ℝ)+1)^2 by ring]
    ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_atTop.1 (dyckHeightRoof_atTop x hx)) (2*(j+1))] with n hn
  have hj : 2*(j+1)<dyckHeightRoof n x+2:=by omega
  unfold dyckHeightNormalizedMode dyckHeightHalfMode
  rw [if_pos hj]
  unfold dyckHeightFullMode dyckHeightAngleSeq
  ring

/-- Every retained low-angle mode lies strictly below π/2. Math Workspace anchor: h-c095b8d4e1d1e3b6 -/
theorem dyckHeightAngleSeq_lt_half_pi (n : ℕ) (x : ℝ) (j : ℕ)
    (hj : 2*(j+1)<dyckHeightRoof n x+2) :
    dyckHeightAngleSeq n x j<Real.pi/2 := by
  have hjR : 2*((j:ℝ)+1)<(dyckHeightRoof n x:ℝ)+2:=by exact_mod_cast hj
  unfold dyckHeightAngleSeq dyckHeightModeAngle
  apply (div_lt_iff₀ (by positivity : 0<(dyckHeightRoof n x:ℝ)+2)).2
  nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hjR)]

/-- Actual common Gaussian majorant for the normalized modes when
the already proved scale lies between x/2 and 2x. The sin chord bound
is a slightly weaker but still summable Gaussian bound than the one
in the textbook proof. Math Workspace anchor: h-c095b8d4e1d1e3b6 -/
theorem dyckHeightNormalizedMode_bound (n : ℕ) (x : ℝ) (j : ℕ) (hn:0<n) (hx:0<x)
    (hlo : x/2≤dyckRoofScale n x) (hhi : dyckRoofScale n x≤2*x) :
    ‖dyckHeightNormalizedMode n x j‖≤
      (4*Real.pi^2/x^2)*dyckThetaGaussianTerm (1/x^2) j := by
  let θ := dyckHeightAngleSeq n x j
  let a := (j:ℝ)+1
  let s := dyckRoofScale n x
  have ha : 0<a:=by unfold a; positivity
  have hs : 0<s:=dyckHeightRoofScale_pos n x hn
  change x/2≤s at hlo
  change s≤2*x at hhi
  have hsqrt : 0≤Real.sqrt (n:ℝ):=Real.sqrt_nonneg _
  have hp : Real.pi≠0:=Real.pi_ne_zero
  have hθ : 0<θ:=dyckHeightAngleSeq_pos n x j
  have hscale : Real.sqrt (n:ℝ)*θ=Real.pi*a/s:=dyckHeightAngleSeq_scale n x j hn
  by_cases hj : 2*(j+1)<dyckHeightRoof n x+2
  · have hθh : θ<Real.pi/2:=dyckHeightAngleSeq_lt_half_pi n x j hj
    have hsin : 0≤Real.sin θ:= (Real.sin_pos_of_pos_of_lt_pi hθ
      (hθh.trans (half_lt_self Real.pi_pos))).le
    have hsinhi : Real.sin θ≤θ:=by
      have h:=Real.abs_sin_le_abs (x:=θ)
      rwa [abs_of_nonneg hsin,abs_of_pos hθ] at h
    have hsinlo : 2/Real.pi*θ≤Real.sin θ:=Real.mul_le_sin hθ.le hθh.le
    have hbhi : Real.sqrt (n:ℝ)*Real.sin θ≤2*Real.pi*a/x:=by
      calc
        _ ≤ Real.sqrt (n:ℝ)*θ:=mul_le_mul_of_nonneg_left hsinhi hsqrt
        _ = Real.pi*a/s:=hscale
        _ ≤ Real.pi*a/(x/2):=by gcongr
        _ = _:=by ring
    have hblo : a/x≤Real.sqrt (n:ℝ)*Real.sin θ:=by
      calc
        _ = 2*a/(2*x):=by ring
        _ ≤ 2*a/s:=by gcongr
        _ = (2/Real.pi)*(Real.pi*a/s):=by field_simp
        _ = Real.sqrt (n:ℝ)*(2/Real.pi*θ):=by rw [←hscale]; ring
        _ ≤ _ :=mul_le_mul_of_nonneg_left hsinlo hsqrt
    have hnSq : (Real.sqrt (n:ℝ)*Real.sin θ)^2=(n:ℝ)*Real.sin θ^2:=by
      rw [mul_pow,Real.sq_sqrt (by positivity : 0≤(n:ℝ))]
    have hNhi : (n:ℝ)*Real.sin θ^2≤(2*Real.pi*a/x)^2:=by
      rw [←hnSq]
      exact pow_le_pow_left₀ (mul_nonneg hsqrt hsin) hbhi _
    have hNlo : (a/x)^2≤(n:ℝ)*Real.sin θ^2:=by
      rw [←hnSq]
      exact pow_le_pow_left₀ (by positivity) hblo _
    have hcos : Real.cos θ^2≤Real.exp (-(Real.sin θ)^2):=by
      have h:=Real.add_one_le_exp (-(Real.sin θ)^2)
      linarith [Real.sin_sq_add_cos_sq θ]
    have hcosn : (Real.cos θ^2)^n≤Real.exp (-(a/x)^2):=by
      calc
        _ ≤ (Real.exp (-(Real.sin θ)^2))^n:=pow_le_pow_left₀ (sq_nonneg _) hcos _
        _ = Real.exp (-(n:ℝ)*Real.sin θ^2):=by rw [←Real.exp_nat_mul]; congr 1; ring
        _ ≤ _:=Real.exp_le_exp.mpr (by linarith)
    have hvalue : dyckHeightNormalizedMode n x j =
        ((n:ℝ)*Real.sin θ^2)*(Real.cos θ^2)^n:=by
      unfold dyckHeightNormalizedMode dyckHeightHalfMode
      rw [if_pos hj]
      unfold dyckHeightFullMode θ dyckHeightAngleSeq
      ring
    rw [hvalue,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc
      _ ≤ (2*Real.pi*a/x)^2*Real.exp (-(a/x)^2):=
        mul_le_mul hNhi hcosn (by positivity) (sq_nonneg _)
      _ = _:=by
        unfold dyckThetaGaussianTerm a
        rw [show -(((j:ℝ)+1)/x)^2= -(1/x^2)*((j:ℝ)+1)^2 by ring]
        ring
  · simp only [dyckHeightNormalizedMode,dyckHeightHalfMode,if_neg hj,mul_zero,norm_zero]
    unfold dyckThetaGaussianTerm
    positivity

/-- Math Workspace anchor: h-c095b8d4e1d1e3b6 -/
theorem dyckHeightNormalizedMode_eventual_bound (x : ℝ) (hx:0<x) :
    ∀ᶠ n:ℕ in atTop, ∀ j:ℕ, ‖dyckHeightNormalizedMode n x j‖≤
      (4*Real.pi^2/x^2)*dyckThetaGaussianTerm (1/x^2) j := by
  have hs:=dyckRoofScale_tendsto x hx
  filter_upwards [eventually_gt_atTop 0,hs.eventually_const_le (show x/2<x by linarith),
    hs.eventually_le_const (show x<2*x by linarith)] with n hn hlo hhi
  exact fun j=>dyckHeightNormalizedMode_bound n x j hn hx hlo hhi

/-- Full modal dominated convergence, now for the actual finite
support modes of the finite Dyck count. Math Workspace anchor: h-c095b8d4e1d1e3b6 -/
theorem dyckHeightNormalizedModes_tsum_tendsto (x : ℝ) (hx:0<x) :
    Tendsto (fun n:ℕ=>∑' j,dyckHeightNormalizedMode n x j) atTop
      (𝓝 ((Real.pi^2/x^2)*(∑' j,dyckThetaGaussianTerm (Real.pi^2/x^2) j))) := by
  have hbound : Summable (fun j:ℕ=>(4*Real.pi^2/x^2)*dyckThetaGaussianTerm (1/x^2) j):=
    (dyckThetaGaussianTerm_summable _ (by positivity)).mul_left _
  have h:=tendsto_tsum_of_dominated_convergence hbound
    (dyckHeightNormalizedMode_tendsto x hx) (dyckHeightNormalizedMode_eventual_bound x hx)
  rw [tsum_mul_left] at h
  exact h

/-- The actual uniform normalized-height probability converges to
the exact positive Gaussian theta series in (27.1). Math Workspace anchor: h-c095b8d4e1d1e3b6 -/
theorem dyckHeightFiniteCDF_tendsto (x : ℝ) (hx:0<x) :
    Tendsto (fun n:ℕ=>dyckHeightFiniteCDF n x) atTop
      (𝓝 (dyckThetaHeightSeries x)) := by
  have h := (dyckHeightCDFPrefactor_tendsto x hx).mul
    (dyckHeightNormalizedModes_tsum_tendsto x hx)
  have hpow : Real.pi^(5/2:ℝ)=Real.pi^2*Real.sqrt Real.pi:=by
    rw [show (5/2:ℝ)=2+1/2 by norm_num,Real.rpow_add Real.pi_pos,
      Real.rpow_two,←Real.sqrt_eq_rpow]
  have hl : (4*Real.sqrt Real.pi/x)*((Real.pi^2/x^2)*
      (∑' j,dyckThetaGaussianTerm (Real.pi^2/x^2) j))=
      dyckThetaHeightSeries x := by
    unfold dyckThetaHeightSeries
    rw [if_pos hx,hpow]
    ring
  rw [hl] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (dyckHeightFiniteCDF_paired n x hn).symm

/-- The statement also holds literally for the event on Dyck words
rather than only its count representation. Math Workspace anchor: h-c095b8d4e1d1e3b6 -/
theorem dyckHeightActualEvent_tendsto (x : ℝ) (hx:0<x) :
    Tendsto (fun n:ℕ=>(Nat.card (DyckHeightScaledEvent n x):ℝ)/
      (Nat.card {p : DyckWord // p.semilength=n}:ℝ)) atTop
      (𝓝 (dyckThetaHeightSeries x)) := by
  refine (dyckHeightFiniteCDF_tendsto x hx).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact dyckHeightFiniteCDF_actual_event n x hn hx

/-- The book's second normalization is by total step count 2n,
rather than half-length n. Math Workspace anchor: h-c095b8d4e1d1e3b6 -/
def DyckHeightTotalEvent (n : ℕ) (x : ℝ) :=
  {p : DyckWord // p.semilength=n ∧
    ∀ i : ℕ,(boundedDyckHeight p i:ℝ)/Real.sqrt (2*(n:ℝ))≤x}

/-- Math Workspace anchor: h-c095b8d4e1d1e3b6 -/
def dyckHeightTotalEventEquiv (n : ℕ) (x : ℝ) (hn:0<n) :
    DyckHeightTotalEvent n x ≃ DyckHeightScaledEvent n (Real.sqrt 2*x) := by
  have hs : 0<Real.sqrt (n:ℝ):=by
    have h : 0<(n:ℝ):=by exact_mod_cast hn
    positivity
  have hS : 0<Real.sqrt 2*Real.sqrt (n:ℝ):=by positivity
  have he (p:DyckWord) : (∀ i:ℕ,(boundedDyckHeight p i:ℝ)/Real.sqrt (2*(n:ℝ))≤x) ↔
      (∀ i:ℕ,(boundedDyckHeight p i:ℝ)/Real.sqrt (n:ℝ)≤Real.sqrt 2*x) := by
    rw [Real.sqrt_mul (by norm_num : 0≤(2:ℝ))]
    simp_rw [div_le_iff₀ hS,div_le_iff₀ hs]
    constructor <;> intro h i <;> have hi:=h i <;> nlinarith
  exact
    { toFun:=fun p=>⟨p.val,p.prop.1,(he p.val).1 p.prop.2⟩
      invFun:=fun p=>⟨p.val,p.prop.1,(he p.val).2 p.prop.2⟩
      left_inv:=fun p=>Subtype.ext rfl
      right_inv:=fun p=>Subtype.ext rfl }

/-- Math Workspace anchor: h-c095b8d4e1d1e3b6 -/
theorem dyckHeightTotalActualEvent_tendsto (x : ℝ) (hx:0<x) :
    Tendsto (fun n:ℕ=>(Nat.card (DyckHeightTotalEvent n x):ℝ)/
      (Nat.card {p : DyckWord // p.semilength=n}:ℝ)) atTop
      (𝓝 (dyckThetaHeightSeries (Real.sqrt 2*x))) := by
  refine (dyckHeightActualEvent_tendsto (Real.sqrt 2*x) (by positivity)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Nat.card_congr (dyckHeightTotalEventEquiv n x hn)]

end
end MathLibrary.AnalyticCombinatorics
