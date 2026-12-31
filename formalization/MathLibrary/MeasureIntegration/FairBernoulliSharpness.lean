import MathLibrary.InformationTheory.BernoulliDivergenceCalculus
import MathLibrary.MeasureIntegration.TotalVariation
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Sharp local comparison of Bernoulli relative entropy and total variation -/

open Asymptotics Filter MeasureTheory Set
open MathLibrary.InformationTheory
open scoped ENNReal NNReal Topology

namespace MathLibrary.MeasureIntegration

noncomputable section

private theorem half_reference_interior : (1 / 2 : ℝ) ∈ Ioo 0 1 := by
  constructor <;> norm_num

private theorem half_shift_interior {h : ℝ} (hh : h ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    (1 : ℝ) / 2 + h ∈ Ioo 0 1 := by
  exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

private def half_shift_weight (h : ℝ) : ℝ≥0 := min 1 (Real.toNNReal (1 / 2 + h))

private theorem half_shift_weight_le_one (h : ℝ) : half_shift_weight h ≤ 1 :=
  min_le_left _ _

private theorem half_shift_weight_coe {h : ℝ} (hh : h ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    (half_shift_weight h : ℝ) = 1 / 2 + h := by
  have hi := half_shift_interior hh
  have hupper : Real.toNNReal (1 / 2 + h) ≤ 1 := by
    apply NNReal.coe_le_one.mp
    rw [Real.coe_toNNReal (1 / 2 + h) hi.1.le]
    exact hi.2.le
  rw [half_shift_weight, min_eq_right hupper, Real.coe_toNNReal (1 / 2 + h) hi.1.le]

private theorem half_nnreal_lt_one : (1 / 2 : ℝ≥0) < 1 := by
  change ((1 / 2 : ℝ≥0) : ℝ) < ((1 : ℝ≥0) : ℝ)
  norm_num [NNReal.coe_div, NNReal.coe_ofNat]

private theorem half_nnreal_pos : 0 < (1 / 2 : ℝ≥0) := by
  positivity

private theorem half_nnreal_coe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by
  norm_num [NNReal.coe_div, NNReal.coe_ofNat]

/-- The Bernoulli law with parameter `1/2 + h` on the interior perturbation interval.
The weight is clipped to `[0,1]` outside the interval so limits can use total functions. -/
def fair_bernoulli_perturbation (h : ℝ) : Measure Bool :=
  (PMF.bernoulli (half_shift_weight h) (half_shift_weight_le_one h)).toMeasure

/-- The Bernoulli reference measure assigning mass one half to each atom. -/
def fair_bernoulli_reference : Measure Bool :=
  (PMF.bernoulli (1 / 2) half_nnreal_lt_one.le).toMeasure

/-- The interior Bernoulli log-ratio expression at a perturbation of the fair reference. -/
def fair_bernoulli_log_ratio (h : ℝ) : ℝ :=
  bernoulliLogRatio (1 / 2 + h) (1 / 2)

/-- Math Workspace anchor: h-44d38aeca64bb04a
For interior perturbations, normalized event total variation is the displacement
and Mathlib's finite relative entropy equals the two-term logarithmic expression. -/
theorem fair_bernoulli_tv_and_kl (h : ℝ) (hh : h ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    let P := fair_bernoulli_perturbation h
    let Q := fair_bernoulli_reference
    event_tv_distance P Q = |h| ∧ _root_.InformationTheory.klDiv P Q ≠ ∞ ∧
      (_root_.InformationTheory.klDiv P Q).toReal = fair_bernoulli_log_ratio h := by
  let p := half_shift_weight h
  have hp : p ≤ 1 := half_shift_weight_le_one h
  have hpReal : (p : ℝ) = 1 / 2 + h := half_shift_weight_coe hh
  have hFinite := bernoulliRelativeEntropy_finite_of_interior p (1 / 2) hp
    half_nnreal_lt_one half_nnreal_pos
  have hReal := bernoulliRelativeEntropy_toReal p (1 / 2) hp half_nnreal_lt_one.le hFinite
  rw [hpReal, half_nnreal_coe] at hReal
  have hTV := (bernoulli_event_total_variation p (1 / 2) hp half_nnreal_lt_one.le).1
  rw [hpReal, half_nnreal_coe, show (1 / 2 : ℝ) + h - 1 / 2 = h by ring] at hTV
  exact ⟨hTV, hFinite, hReal⟩

private theorem fair_bernoulli_log_ratio_even : Function.Even fair_bernoulli_log_ratio := by
  intro h
  unfold fair_bernoulli_log_ratio bernoulliLogRatio
  rw [show (1 / 2 : ℝ) + -h = 1 - (1 / 2 + h) by ring, sub_sub_cancel,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  exact add_comm _ _

private theorem fair_bernoulli_log_ratio_smooth :
    ContDiffOn ℝ ⊤ fair_bernoulli_log_ratio (Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
  let s := Ioo (-(1 / 2 : ℝ)) (1 / 2)
  have ha : ContDiffOn ℝ ⊤ (fun x : ℝ => 1 / 2 + x) s :=
    (contDiff_const.add contDiff_id).contDiffOn
  have hb : ContDiffOn ℝ ⊤ (fun x : ℝ => 1 - ((1 : ℝ) / 2 + x)) s :=
    contDiffOn_const.sub ha
  have haLog := (ha.div_const (1 / 2 : ℝ)).log fun x hx =>
    div_ne_zero (half_shift_interior hx).1.ne' (by norm_num)
  have hbLog := (hb.div_const (1 - 1 / 2 : ℝ)).log fun x hx =>
    div_ne_zero (sub_pos.mpr (half_shift_interior hx).2).ne' (by norm_num)
  exact (ha.mul haLog).add (hb.mul hbLog)

private theorem half_shift_hasDerivAt (h : ℝ) :
    HasDerivAt (fun x : ℝ => 1 / 2 + x) 1 h :=
  (hasDerivAt_id h).const_add (1 / 2)

private theorem fair_bernoulli_log_ratio_hasDerivAt {h : ℝ}
    (hh : h ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    HasDerivAt fair_bernoulli_log_ratio (bernoulliLogRatioSlope (1 / 2 + h) (1 / 2)) h := by
  simpa only [fair_bernoulli_log_ratio, Function.comp_def, mul_one] using
    (bernoulliLogRatio_hasDerivAt (half_shift_interior hh) half_reference_interior).comp h
      (half_shift_hasDerivAt h)

private theorem fair_bernoulli_log_ratio_second_deriv {h : ℝ}
    (hh : h ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    deriv (deriv fair_bernoulli_log_ratio) h = 1 / ((1 / 2 + h) * (1 - (1 / 2 + h))) := by
  have he : deriv fair_bernoulli_log_ratio =ᶠ[𝓝 h]
      fun x => bernoulliLogRatioSlope (1 / 2 + x) (1 / 2) := by
    filter_upwards [Ioo_mem_nhds hh.1 hh.2] with x hx
    exact (fair_bernoulli_log_ratio_hasDerivAt hx).deriv
  have hSlope := (bernoulliLogRatioSlope_hasDerivAt (half_shift_interior hh)
    half_reference_interior).comp h (half_shift_hasDerivAt h)
  have hDeriv : HasDerivAt (fun x => bernoulliLogRatioSlope (1 / 2 + x) (1 / 2))
      (1 / ((1 / 2 + h) * (1 - (1 / 2 + h)))) h := by
    simpa only [Function.comp_def, mul_one] using hSlope
  exact (hDeriv.congr_of_eventuallyEq he).deriv

private theorem zero_mem_fair_bernoulli_interval : (0 : ℝ) ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
  constructor <;> norm_num

/-- Math Workspace anchor: h-44d38aeca64bb04a
The centered log ratio is even and smooth. Its value and first derivative vanish
at zero, and its second derivative there equals four. -/
theorem fair_bernoulli_log_ratio_data :
    Function.Even fair_bernoulli_log_ratio ∧
      ContDiffOn ℝ ⊤ fair_bernoulli_log_ratio (Ioo (-(1 / 2 : ℝ)) (1 / 2)) ∧
      fair_bernoulli_log_ratio 0 = 0 ∧ deriv fair_bernoulli_log_ratio 0 = 0 ∧
      deriv (deriv fair_bernoulli_log_ratio) 0 = 4 := by
  refine ⟨fair_bernoulli_log_ratio_even, fair_bernoulli_log_ratio_smooth, ?_, ?_, ?_⟩
  · unfold fair_bernoulli_log_ratio bernoulliLogRatio
    norm_num [Real.log_one]
  · rw [(fair_bernoulli_log_ratio_hasDerivAt zero_mem_fair_bernoulli_interval).deriv,
      bernoulliLogRatioSlope]
    norm_num [Real.log_one]
  · rw [fair_bernoulli_log_ratio_second_deriv zero_mem_fair_bernoulli_interval]
    norm_num

private theorem fair_bernoulli_log_ratio_remainder :
    (fun h : ℝ => fair_bernoulli_log_ratio h - 2 * h ^ 2) =O[𝓝 0] (fun h : ℝ => h ^ 4) := by
  let f := fair_bernoulli_log_ratio
  let s := Ioo (-(1 / 2 : ℝ)) (1 / 2)
  have hOpen : IsOpen s := isOpen_Ioo
  have hZero : (0 : ℝ) ∈ s := zero_mem_fair_bernoulli_interval
  obtain ⟨hEven, hSmooth, hValue, hFirst, hSecond⟩ := fair_bernoulli_log_ratio_data
  have hSmoothFour : ContDiffOn ℝ 4 f s := hSmooth.of_le le_top
  have hFirstIter : iteratedDeriv 1 f 0 = 0 := by
    rw [iteratedDeriv_one]
    exact hFirst
  have hSecondIter : iteratedDeriv 2 f 0 = 4 := by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    exact hSecond
  have hThird : iteratedDeriv 3 f 0 = 0 := by
    have hFlip : (fun x : ℝ => f (-x)) = f := funext hEven
    have hParity := iteratedDeriv_comp_neg 3 f (0 : ℝ)
    have hSign : (-1 : ℝ) ^ 3 = -1 := by norm_num
    rw [hFlip, neg_zero, hSign, neg_one_smul] at hParity
    linarith only [hParity]
  have hWithin (k : ℕ) : iteratedDerivWithin k f s 0 = iteratedDeriv k f 0 :=
    (iteratedDerivWithin_of_isOpen (n := k) (f := f) hOpen) hZero
  let c : ℝ := (Nat.factorial 4 : ℝ)⁻¹ * iteratedDeriv 4 f 0
  have hValueAtZero : f 0 = 0 := hValue
  have hTaylorPolynomial (x : ℝ) : taylorWithinEval f 4 s 0 x = 2 * x ^ 2 + c * x ^ 4 := by
    rw [taylor_within_apply]
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, smul_eq_mul, hWithin,
      iteratedDeriv_zero, hValueAtZero, hFirstIter, hSecondIter, hThird, c, Nat.factorial_succ]
    ring
  have hTaylor := taylor_isLittleO (n := 4) (convex_Ioo (-(1 / 2 : ℝ)) (1 / 2)) hZero hSmoothFour
  rw [hOpen.nhdsWithin_eq hZero] at hTaylor
  have hRemainder :
      (fun x : ℝ => f x - taylorWithinEval f 4 s 0 x) =o[𝓝 0] (fun x : ℝ => x ^ 4) := by
    simpa only [sub_zero] using hTaylor
  have hFourth := isBigO_const_mul_self c (fun x : ℝ => x ^ 4) (𝓝 0)
  refine (hRemainder.isBigO.add hFourth).congr_left ?_
  intro x
  change (f x - taylorWithinEval f 4 s 0 x) + c * x ^ 4 = f x - 2 * x ^ 2
  rw [hTaylorPolynomial]
  ring

private theorem fair_bernoulli_interval_mem_nhds :
    Ioo (-(1 / 2 : ℝ)) (1 / 2) ∈ 𝓝 (0 : ℝ) :=
  Ioo_mem_nhds zero_mem_fair_bernoulli_interval.1 zero_mem_fair_bernoulli_interval.2

/-- Math Workspace anchor: h-44d38aeca64bb04a
In the two-sided neighborhood of zero the real value of the actual Mathlib
relative entropy is `2 * h ^ 2 + O(h ^ 4)`. -/
theorem fair_bernoulli_kl_fourth_order_remainder :
    (fun h : ℝ => (_root_.InformationTheory.klDiv (fair_bernoulli_perturbation h)
      fair_bernoulli_reference).toReal - 2 * h ^ 2) =O[𝓝 0] (fun h : ℝ => h ^ 4) := by
  refine fair_bernoulli_log_ratio_remainder.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [fair_bernoulli_interval_mem_nhds] with h hh
  exact congrArg (fun d : ℝ => d - 2 * h ^ 2) (fair_bernoulli_tv_and_kl h hh).2.2.symm

/-- Math Workspace anchor: h-44d38aeca64bb04a
The ratio of relative entropy to squared normalized total variation tends to two
along nonzero perturbations from either side. -/
theorem fair_bernoulli_kl_div_tv_sq_limit :
    Tendsto (fun h : ℝ => (_root_.InformationTheory.klDiv (fair_bernoulli_perturbation h)
      fair_bernoulli_reference).toReal /
        event_tv_distance (fair_bernoulli_perturbation h) fair_bernoulli_reference ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 2) := by
  have hSmall := fair_bernoulli_kl_fourth_order_remainder.trans_isLittleO
    (isLittleO_pow_pow (𝕜 := ℝ) (m := 2) (n := 4) (by decide))
  have hReduced := hSmall.tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have hShift : Tendsto (fun h : ℝ => 2 +
      ((_root_.InformationTheory.klDiv (fair_bernoulli_perturbation h)
        fair_bernoulli_reference).toReal - 2 * h ^ 2) / h ^ 2) (𝓝[≠] 0) (𝓝 2) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (2 : ℝ))).add hReduced
  have hInside : Ioo (-(1 / 2 : ℝ)) (1 / 2) ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds fair_bernoulli_interval_mem_nhds
  have hNonzero : ({0}ᶜ : Set ℝ) ∈ 𝓝[≠] (0 : ℝ) := self_mem_nhdsWithin
  refine hShift.congr' ?_
  filter_upwards [hInside, hNonzero] with h hh hn
  have hnz : h ≠ 0 := hn
  rw [(fair_bernoulli_tv_and_kl h hh).1, sq_abs]
  field_simp [pow_ne_zero 2 hnz]
  ring

/-- Math Workspace anchor: h-44d38aeca64bb04a
Every larger proposed coefficient is violated by the actual extended relative entropy
for all sufficiently small nonzero perturbations of the fair Bernoulli law. -/
theorem fair_bernoulli_larger_constant_counterexamples (c : ℝ) (hc : 2 < c) :
    ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      h ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) ∧
        _root_.InformationTheory.klDiv (fair_bernoulli_perturbation h) fair_bernoulli_reference <
          ENNReal.ofReal (c * event_tv_distance (fair_bernoulli_perturbation h) fair_bernoulli_reference ^ 2) := by
  have hRatio := Filter.Tendsto.eventually_lt_const hc fair_bernoulli_kl_div_tv_sq_limit
  have hInside : Ioo (-(1 / 2 : ℝ)) (1 / 2) ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds fair_bernoulli_interval_mem_nhds
  have hNonzero : ({0}ᶜ : Set ℝ) ∈ 𝓝[≠] (0 : ℝ) := self_mem_nhdsWithin
  filter_upwards [hInside, hNonzero, hRatio] with h hh hn hSmall
  have hnz : h ≠ 0 := hn
  obtain ⟨hTV, hFinite, _⟩ := fair_bernoulli_tv_and_kl h hh
  have hTVpos : 0 < event_tv_distance (fair_bernoulli_perturbation h) fair_bernoulli_reference := by
    rw [hTV]
    exact abs_pos.mpr hnz
  have hSq := pow_pos hTVpos 2
  refine ⟨hh, (ENNReal.toReal_lt_toReal hFinite ENNReal.ofReal_ne_top).1 ?_⟩
  rw [ENNReal.toReal_ofReal (mul_nonneg (lt_trans zero_lt_two hc).le hSq.le)]
  exact (div_lt_iff₀ hSq).1 hSmall

end

end MathLibrary.MeasureIntegration
