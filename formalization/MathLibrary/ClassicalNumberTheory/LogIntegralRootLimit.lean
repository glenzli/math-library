import MathLibrary.ClassicalNumberTheory.LogSmallIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace MathLibrary.ClassicalNumberTheory

open Set MeasureTheory Filter
open scoped Topology

/-- The actual root bound M from the chapter.
Math Workspace anchor: h-29db8033531a077c -/
noncomputable def logIntegralMax (a b : ℝ) : ℝ := (Real.sqrt b-Real.sqrt a)^2

private noncomputable def logIntegralKernel (a b x : ℝ) : ℝ := (x-a)*(b-x)/x

private theorem logIntegralKernel_nonneg {a b x : ℝ} (ha : 0<a) (hx : x ∈ Icc a b) :
    0 ≤ logIntegralKernel a b x := by
  unfold logIntegralKernel
  have hx0 := ha.trans_le hx.1
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)) hx0.le

private theorem logIntegralMax_eq (a b : ℝ) (ha : 0<a) (hab : a<b) :
    logIntegralMax a b = a+b-2*Real.sqrt (a*b) := by
  unfold logIntegralMax
  rw [Real.sqrt_mul ha.le]
  nlinarith [Real.sq_sqrt ha.le,Real.sq_sqrt (ha.trans hab).le]

/-- The actual maximum on the interval, attained at its interior geometric mean.
Math Workspace anchor: h-29db8033531a077c -/
theorem logIntegralKernel_maximum (a b : ℝ) (ha : 0<a) (hab : a<b) :
    0 < logIntegralMax a b ∧
    Real.sqrt (a*b) ∈ Ioo a b ∧
    logIntegralKernel a b (Real.sqrt (a*b)) = logIntegralMax a b ∧
    ∀ x ∈ Icc a b, logIntegralKernel a b x ≤ logIntegralMax a b := by
  have hb := ha.trans hab
  have hc0 := Real.sqrt_pos.2 (mul_pos ha hb)
  have hc2 := Real.sq_sqrt (mul_nonneg ha.le hb.le)
  have hca : a<Real.sqrt (a*b) := by
    calc
      a = Real.sqrt (a^2) := (Real.sqrt_sq ha.le).symm
      _ < Real.sqrt (a*b) := Real.sqrt_lt_sqrt (sq_nonneg a) (by nlinarith [mul_pos ha (sub_pos.mpr hab)])
  have hcb : Real.sqrt (a*b)<b := by
    calc
      Real.sqrt (a*b) < Real.sqrt (b^2) := Real.sqrt_lt_sqrt (mul_nonneg ha.le hb.le) (by nlinarith [mul_pos hb (sub_pos.mpr hab)])
      _ = b := Real.sqrt_sq hb.le
  have hM : 0<logIntegralMax a b := by
    unfold logIntegralMax
    exact sq_pos_of_pos (sub_pos.mpr (Real.sqrt_lt_sqrt ha.le hab))
  have hid : ∀ x : ℝ, x≠0 → logIntegralKernel a b x = logIntegralMax a b - (x-Real.sqrt (a*b))^2/x := by
    intro x hx
    unfold logIntegralKernel
    rw [logIntegralMax_eq a b ha hab]
    field_simp
    nlinarith [hc2]
  refine ⟨hM,⟨hca,hcb⟩,?_,?_⟩
  · rw [hid _ hc0.ne',sub_self,zero_pow (by decide : (2:ℕ)≠0),zero_div,sub_zero]
  · intro x hx
    rw [hid _ (ha.trans_le hx.1).ne']
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (ha.trans_le hx.1).le)

private theorem logIntegralInvIntegrable {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    IntervalIntegrable (fun x : ℝ => x⁻¹) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  exact continuousOn_id.inv₀ fun x hx => (ha.trans_le hx.1).ne'

/-- Exact upper estimate and positivity for the original weighted integral.
Math Workspace anchor: h-29db8033531a077c -/
theorem logIntegral_upper (a b : ℝ) (ha : 0<a) (hab : a<b) (n : ℕ) :
    logSmallIntegral a b n ≤ Real.log (b/a)*(logIntegralMax a b)^n := by
  have hmax := (logIntegralKernel_maximum a b ha hab).2.2.2
  have hi := logSmallIntegrand_integrable a b n ha hab.le
  have hg := (logIntegralInvIntegrable ha hab.le).const_mul ((logIntegralMax a b)^n)
  have hm := intervalIntegral.integral_mono_on hab.le hi hg (fun x hx => by
    have h := pow_le_pow_left₀ (logIntegralKernel_nonneg ha hx) (hmax x hx) n
    have hp := (ha.trans_le hx.1).le
    unfold logSmallIntegrand
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hp))
  unfold logSmallIntegral
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos ha (ha.trans hab)] at hm
  exact hm.trans_eq (mul_comm _ _)

/-- A genuine positive-mass interval near the interior maximizer gives the
lower estimate for every n and each positive gap below the maximum.
Math Workspace anchor: h-29db8033531a077c -/
theorem logIntegral_lower (a b : ℝ) (ha : 0<a) (hab : a<b)
    (t : ℝ) (ht : 0<t) (htM : t<logIntegralMax a b) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, C*t^n ≤ logSmallIntegral a b n := by
  let c := Real.sqrt (a*b)
  obtain ⟨hM,hc,he,hmax⟩ := logIntegralKernel_maximum a b ha hab
  have hc0 : 0<c := ha.trans hc.1
  have hcont : ContinuousAt (logIntegralKernel a b) c := by
    unfold logIntegralKernel
    exact ((continuousAt_id.sub continuousAt_const).mul (continuousAt_const.sub continuousAt_id)).div continuousAt_id hc0.ne'
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp hcont (logIntegralMax a b-t) (sub_pos.mpr htM)
  let d : ℝ := min (δ/2) ((b-c)/2)
  have hd : 0<d := lt_min (by positivity) (by linarith [hc.2])
  have hdb : c+d≤b := by have := min_le_right (δ/2) ((b-c)/2); dsimp [d]; linarith
  have hcd : c<c+d := by linarith
  have htK : ∀ x∈ Icc c (c+d), t≤logIntegralKernel a b x := by
    intro x hx
    have hx' : dist x c < δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
      have hd' := min_le_left (δ/2) ((b-c)/2)
      dsimp [d] at hx ⊢
      linarith [hx.2]
    have hh := hclose hx'
    rw [Real.dist_eq,he] at hh
    exact (by linarith [(abs_lt.mp hh).1])
  let C := Real.log ((c+d)/c)
  have hC : 0<C := Real.log_pos ((lt_div_iff₀ hc0).mpr (by linarith))
  refine ⟨C,hC,?_⟩
  intro n
  have hs : IntervalIntegrable (logSmallIntegrand a b n) volume c (c+d) :=
    (logSmallIntegrand_integrable a b n ha hab.le).mono_set (by
      rw [uIcc_of_le hab.le,uIcc_of_le hcd.le]
      exact Icc_subset_Icc hc.1.le hdb)
  have hg := (logIntegralInvIntegrable hc0 hcd.le).const_mul (t^n)
  have hm := intervalIntegral.integral_mono_on hcd.le hg hs (fun x hx => by
    have h := pow_le_pow_left₀ ht.le (htK x hx) n
    unfold logSmallIntegrand
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (hc0.trans_le hx.1).le))
  have hall := intervalIntegral.integral_mono_interval hc.1.le hcd.le hdb
    (f := logSmallIntegrand a b n) (μ := volume)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hx' : x∈Icc a b := ⟨hx.1.le,hx.2⟩
        unfold logSmallIntegrand
        exact div_nonneg (pow_nonneg (logIntegralKernel_nonneg ha hx') _) (ha.trans_le hx'.1).le)
    (logSmallIntegrand_integrable a b n ha hab.le)
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hc0 (hc0.trans hcd)] at hm
  unfold logSmallIntegral
  exact (le_trans (by simpa [C,mul_comm] using hm) hall)

private theorem const_root_mul_tendsto (C t : ℝ) (hC : 0<C) :
    Tendsto (fun n : ℕ => C^((n:ℝ)⁻¹)*t) atTop (𝓝 t) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht := (tendsto_const_nhds (x := C)).rpow h (Or.inl hC.ne')
  simpa using ht.mul_const t

/-- Exact nth-root limit of the original I_n (not of D_n I_n).
Math Workspace anchor: h-29db8033531a077c -/
theorem logIntegral_nth_root_tendsto (a b : ℝ) (ha : 0<a) (hab : a<b) :
    Tendsto (fun n : ℕ => (logSmallIntegral a b n)^((n:ℝ)⁻¹)) atTop (𝓝 (logIntegralMax a b)) := by
  have hM := (logIntegralKernel_maximum a b ha hab).1
  have hL : 0<Real.log (b/a) := Real.log_pos ((lt_div_iff₀ ha).mpr (by linarith))
  refine tendsto_order.2 ⟨fun l hl => ?_,fun u hu => ?_⟩
  · let t := (max l 0 + logIntegralMax a b)/2
    have ht : 0<t := by dsimp [t]; linarith [le_max_right l 0]
    have htM : t<logIntegralMax a b := by dsimp [t]; have := max_lt hl hM; linarith
    have hlt : l<t := by dsimp [t]; linarith [le_max_left l 0]
    obtain ⟨C,hC,hbound⟩ := logIntegral_lower a b ha hab t ht htM
    have he := (const_root_mul_tendsto C t hC).eventually (lt_mem_nhds hlt)
    filter_upwards [he,eventually_gt_atTop (0:ℕ)] with n hn hn0
    have hr := Real.rpow_le_rpow (mul_nonneg hC.le (pow_nonneg ht.le _)) (hbound n)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [Real.mul_rpow hC.le (pow_nonneg ht.le _),Real.pow_rpow_inv_natCast ht.le hn0.ne'] at hr
    exact hn.trans_le hr
  · have he := (const_root_mul_tendsto (Real.log (b/a)) (logIntegralMax a b) hL).eventually (gt_mem_nhds hu)
    filter_upwards [he,eventually_gt_atTop (0:ℕ)] with n hn hn0
    have hr := Real.rpow_le_rpow (logSmallIntegral_pos a b n ha hab).le
      (logIntegral_upper a b ha hab n) (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [Real.mul_rpow hL.le (pow_nonneg hM.le _),Real.pow_rpow_inv_natCast hM.le hn0.ne'] at hr
    exact hr.trans_lt hn

end MathLibrary.ClassicalNumberTheory
