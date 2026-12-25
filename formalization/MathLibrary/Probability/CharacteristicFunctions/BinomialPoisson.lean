import MathLibrary.Probability.CharacteristicFunctions.CharacteristicLaws
import MathLibrary.Probability.WeakLaw.BernoulliExamples
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Complex Filter Set
open scoped BigOperators ENNReal NNReal Real Topology

namespace MathLibrary.Probability.CharacteristicFunctions

open MathLibrary.Probability.DiscreteDistributions
open MathLibrary.Probability.WeakLaw

/-- The real-valued readout of a Bernoulli bit. -/
def bernoulliReadout (b : Bool) : ℝ := cond b 1 0

/-- The exact characteristic function of a Bernoulli readout, including deterministic parameters. -/
theorem bernoulli_readout_charFun {p : ℝ≥0} (hp : p ≤ 1) (t : ℝ) :
    charFun ((PMF.bernoulli p hp).toMeasure.map bernoulliReadout) t =
      1 - (p : ℝ) + (p : ℝ) * Complex.exp (t * I) := by
  rw [charFun_finite_readout,Fintype.sum_bool]
  have hpE : (p : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_coe.mpr hp
  have hSub : (1 - (p : ℝ≥0∞)).toReal = 1 - (p : ℝ) := by
    rw [ENNReal.toReal_sub_of_le hpE ENNReal.coe_ne_top,ENNReal.toReal_one,ENNReal.coe_toReal]
  simp [PMF.bernoulli_apply,bernoulliReadout,hSub,add_comm]

/-- The characteristic function on the actual independent record space of the Bernoulli trials. -/
theorem tossHeads_charFun {p : ℝ≥0} (hp : p ≤ 1) (n : ℕ) (t : ℝ) :
    charFun ((tossRecordLaw hp n).map tossHeads) t =
      (1 - (p : ℝ) + (p : ℝ) * Complex.exp (t * I)) ^ n := by
  let pBit := (PMF.bernoulli p hp).toMeasure
  let X (i : Fin n) (w : Fin n → Bool) := bernoulliReadout (w i)
  have hX (i : Fin n) : Measurable (X i) := Measurable.of_discrete
  have hIndep : iIndepFun X (tossRecordLaw hp n) :=
    iIndepFun_pi (μ := fun _ : Fin n ↦ pBit) (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hCount : tossHeads = fun w : Fin n → Bool ↦ ∑ i, X i w := by
    funext w
    change ((Finset.univ.filter fun i ↦ w i = true).card : ℝ) = _
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    cases hb : w i <;> simp [X,bernoulliReadout,hb]
  have hMarg (i : Fin n) : (tossRecordLaw hp n).map (X i) = pBit.map bernoulliReadout := by
    change (Measure.pi (fun _ : Fin n ↦ pBit)).map (bernoulliReadout ∘ fun w ↦ w i) = _
    have hEval : Measurable (fun w : Fin n → Bool ↦ w i) := measurable_pi_apply i
    have hRead : Measurable bernoulliReadout := Measurable.of_discrete
    rw [← Measure.map_map hRead hEval,(measurePreserving_eval (fun _ : Fin n ↦ pBit) i).map_eq]
  rw [hCount,hIndep.charFun_map_fun_sum_eq_prod (fun i ↦ (hX i).aemeasurable)]
  simp only [hMarg,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Pi.pow_apply]
  rw [bernoulli_readout_charFun hp]

/-- At frequency pi the real characteristic function is the even fraction minus the odd fraction. -/
theorem tossHeads_charFun_pi {p : ℝ≥0} (hp : p ≤ 1) (n : ℕ) :
    let law := tossRecordLaw hp n
    let ev := {w : Fin n → Bool | Even (successCount w : ℕ)}
    (charFun (law.map tossHeads) π).re = law.real ev - law.real evᶜ := by
  let law := tossRecordLaw hp n
  let ev := {w : Fin n → Bool | Even (successCount w : ℕ)}
  have hE : MeasurableSet ev := MeasurableSet.of_discrete
  have hPhase (w : Fin n → Bool) :
      Complex.exp ((↑(π * tossHeads w) : ℂ) * I) = if w ∈ ev then 1 else -1 := by
    have he : ((↑(π * tossHeads w) : ℂ) * I) = (successCount w : ℕ) * (π * I) := by
      simp only [tossHeads,Complex.ofReal_mul,Complex.ofReal_natCast]
      ring
    rw [he,Complex.exp_nat_mul,Complex.exp_pi_mul_I,neg_one_pow_eq_ite]
    rfl
  have hCos : (fun w : Fin n → Bool ↦ Real.cos (π * tossHeads w)) =
      (fun w ↦ ev.indicator (fun _ ↦ (1 : ℝ)) w - evᶜ.indicator (fun _ ↦ (1 : ℝ)) w) := by
    funext w
    rw [← Complex.exp_ofReal_mul_I_re,hPhase]
    by_cases hw : w ∈ ev
    · have hn : w ∉ evᶜ := by simpa using hw
      simp [hw,hn]
    · have hc : w ∈ evᶜ := hw
      simp [hw,hc]
  change (charFun (law.map tossHeads) π).re = _
  rw [(charFun_map_components Measurable.of_discrete.aemeasurable π).1,hCos,
    integral_sub ((integrable_const _).indicator hE) ((integrable_const _).indicator hE.compl),
    integral_indicator_const _ hE,integral_indicator_const _ hE.compl]
  simp only [smul_eq_mul,mul_one]
  rfl

/-- A positive number of fair trials leaves each parity with probability one half. -/
theorem fair_tossHeads_parity {n : ℕ} (hn : 0 < n) :
    let law := tossRecordLaw (p := 1/2) (by norm_num) n
    let ev := {w : Fin n → Bool | Even (successCount w : ℕ)}
    law.real ev = 1/2 ∧ law.real evᶜ = 1/2 := by
  let law := tossRecordLaw (p := 1/2) (by norm_num) n
  let ev := {w : Fin n → Bool | Even (successCount w : ℕ)}
  have hz : charFun (law.map tossHeads) π = 0 := by
    change charFun ((tossRecordLaw (p := 1/2) (by norm_num) n).map tossHeads) π = _
    rw [tossHeads_charFun,Complex.exp_pi_mul_I]
    norm_num [zero_pow hn.ne']
  have he := tossHeads_charFun_pi (p := 1/2) (by norm_num) n
  change (charFun (law.map tossHeads) π).re = law.real ev - law.real evᶜ at he
  rw [hz,Complex.zero_re] at he
  have hAll : law.real evᶜ = 1 - law.real ev := by
    rw [measureReal_compl MeasurableSet.of_discrete,probReal_univ]
  exact ⟨by linarith,by linarith⟩

/-- Copying one fair bit makes the product formula fail at frequency pi. -/
theorem copiedCoin_charFun_failure :
    let X := copiedCoin 0
    charFun (copiedCoinLaw.map X) π * charFun (copiedCoinLaw.map X) π = 0 ∧
      charFun (copiedCoinLaw.map (fun b ↦ X b + X b)) π = 1 := by
  have h (t : ℝ) : charFun (copiedCoinLaw.map (copiedCoin 0)) t =
      1 - ((1/2 : ℝ≥0) : ℝ) + ((1/2 : ℝ≥0) : ℝ) * Complex.exp (t * I) :=
    bernoulli_readout_charFun (by norm_num) t
  have hPi : charFun (copiedCoinLaw.map (copiedCoin 0)) π = 0 := by
    rw [h,Complex.exp_pi_mul_I]
    norm_num
  have hTwoPi : charFun (copiedCoinLaw.map (copiedCoin 0)) (2 * π) = 1 := by
    rw [h]
    push_cast
    rw [Complex.exp_two_pi_mul_I]
    norm_num
  refine ⟨by rw [hPi,mul_zero],?_⟩
  have he : (fun b ↦ copiedCoin 0 b + copiedCoin 0 b) = fun b ↦ (2:ℝ) * copiedCoin 0 b := by
    ext b
    ring
  change charFun (copiedCoinLaw.map (fun b ↦ copiedCoin 0 b + copiedCoin 0 b)) π = _
  rwa [he,charFun_map_mul_comp Measurable.of_discrete.aemeasurable]

/-- The natural-valued Poisson PMF, read on the real line, has the claimed characteristic function. -/
theorem poisson_charFun (r : ℝ≥0) (t : ℝ) :
    charFun ((poissonMeasure r).map (fun k : ℕ ↦ (k : ℝ))) t =
      Complex.exp ((r : ℝ) * (Complex.exp (t * I) - 1)) := by
  rw [poissonMeasure,charFun_pmf_readout _ Measurable.of_discrete.aemeasurable]
  have hTerm (k : ℕ) :
      (((poissonPMF r k).toReal : ℝ) : ℂ) * Complex.exp ((↑(t * (k : ℝ)) : ℂ) * I) =
        Complex.exp (-(r : ℝ)) * (((r : ℝ) * Complex.exp (t * I)) ^ k / (k.factorial : ℂ)) := by
    rw [← poissonPMFReal_ofReal_eq_poissonPMF, ENNReal.toReal_ofReal poissonPMFReal_nonneg,
      poissonPMFReal]
    push_cast
    rw [show (t : ℂ) * (k : ℂ) * I = (k : ℂ) * (t * I) by ring,
      Complex.exp_nat_mul, mul_pow]
    ring
  simp_rw [hTerm]
  rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq,
    ← Complex.exp_eq_exp_ℂ, ← Complex.exp_add]
  congr 1
  ring

/-- A rate-zero Poisson readout is concentrated at zero. -/
theorem poisson_zero_singleton : (poissonMeasure 0).real {0} = 1 := by
  rw [poissonMeasure,measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ← poissonPMFReal_ofReal_eq_poissonPMF,ENNReal.toReal_ofReal poissonPMFReal_nonneg]
  norm_num [poissonPMFReal]

/-- The law is defined at every index by capping the Bernoulli parameter at one. For n > r
the cap is inactive and the experiment is the n independent trials with parameter r/n. -/
noncomputable def rareCountLaw (r : ℝ≥0) (n : ℕ) : Measure ℝ :=
  (tossRecordLaw (p := min 1 (r / (n : ℝ≥0))) (min_le_left _ _) n).map tossHeads

theorem rareCountLaw_charFun {r : ℝ≥0} {n : ℕ} (hn : (r : ℝ) < n) (t : ℝ) :
    charFun (rareCountLaw r n) t = (1 + ((r : ℝ) * (Complex.exp (t * I) - 1)) / (n : ℂ)) ^ n := by
  have hnR : 0 < (n : ℝ) := r.coe_nonneg.trans_lt hn
  have hCap : r / (n : ℝ≥0) ≤ 1 := by
    exact_mod_cast (div_le_one hnR).mpr hn.le
  rw [rareCountLaw,tossHeads_charFun,min_eq_right hCap,NNReal.coe_div]
  push_cast
  congr 1
  ring

/-- The Poisson limit here is an equality of the pointwise characteristic-function limit. -/
theorem rareCountLaw_charFun_tendsto (r : ℝ≥0) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun (rareCountLaw r n) t) atTop
      (𝓝 (charFun ((poissonMeasure r).map (fun k : ℕ ↦ (k : ℝ))) t)) := by
  rw [poisson_charFun]
  refine (Complex.tendsto_one_add_div_pow_exp ((r : ℝ) * (Complex.exp (t * I) - 1))).congr' ?_
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (r : ℝ))]
    with n hn
  exact (rareCountLaw_charFun hn t).symm

end MathLibrary.Probability.CharacteristicFunctions
