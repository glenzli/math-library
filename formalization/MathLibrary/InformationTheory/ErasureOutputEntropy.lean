import MathLibrary.InformationTheory.FiniteErasureChannel

/-! Recover the two entropy terms directly from the erasure indicator and the chain rule. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal Classical

noncomputable section

variable {α : Type*} [Fintype α]

omit [Fintype α] in
private theorem visibleLaw_mass (p : PMF α) (x : α) : (p.map some) (some x) = p x := by
  rw [PMF.map_apply, tsum_eq_single x]
  · simp
  · intro a ha
    simp [Ne.symm ha]

omit [Fintype α] in
private theorem erasureIndicator_marginal (e : ℝ≥0) (he : e ≤ 1) (p : PMF α) :
    ((channelJoint p (erasureChannel e he)).map Prod.snd).map Option.isNone = PMF.bernoulli e he := by
  rw [channelJoint_snd, PMF.map_bind, ← PMF.bind_const p (PMF.bernoulli e he)]
  congr 1
  funext x
  rw [erasureChannel, PMF.map_comp]
  trans (PMF.bernoulli e he).map id
  · congr 1
    funext b
    cases b <;> rfl
  · exact PMF.map_id _

/-- For the actual deterministic indicator of the erased symbol, the indicator's first row
retains the prior on visible symbols, and its other row contains only the erased symbol.
The two entropies follow from the chain rule and the original channel rows. -/
theorem erasureChannel_output_entropies (e : ℝ≥0) (he : e ≤ 1) (p : PMF α) :
    let J := channelJoint p (erasureChannel e he)
    entropy (J.map Prod.snd) = Real.binEntropy e / Real.log 2 + (1 - (e : ℝ)) * entropy p ∧
      conditionalEntropy J = Real.binEntropy e / Real.log 2 := by
  let J := channelJoint p (erasureChannel e he)
  let q := J.map Prod.snd
  let graph := channelJoint q (fun y => PMF.pure (Option.isNone y))
  let K := graph.map Prod.swap
  have hm : K.map Prod.fst = PMF.bernoulli e he := by
    change (graph.map Prod.swap).map Prod.fst = _
    rw [PMF.map_comp]
    change graph.map Prod.snd = _
    rw [channelJoint_snd]
    change q.bind (PMF.pure ∘ Option.isNone) = _
    rw [PMF.bind_pure_comp]
    exact erasureIndicator_marginal e he p
  have hmass (b : Bool) (y : Option α) : K (b, y) = q y * if b = y.isNone then 1 else 0 := by
    change (graph.map Prod.swap) (b, y) = _
    rw [channelJoint_swap_mass, PMF.pure_apply]
    by_cases h : b = y.isNone <;> simp [h]
  have hon : ∀ h : K.map Prod.fst true ≠ 0, conditionalRow K true h = PMF.pure none := by
    intro h
    have he₀ : (e : ℝ≥0∞) ≠ 0 := by
      simpa only [hm, PMF.bernoulli_apply, cond_true] using h
    apply PMF.ext
    intro y
    rw [conditionalRow_mass, hmass, hm, PMF.bernoulli_apply]
    cases y with
    | none =>
        rw [show q none = e from erasureChannel_output_none e he p, PMF.pure_apply_self]
        simpa only [Option.isNone_none, if_true, mul_one, cond_true] using
          ENNReal.div_self he₀ ENNReal.coe_ne_top
    | some x => simp [Option.isNone]
  have hoff : ∀ h : K.map Prod.fst false ≠ 0, conditionalRow K false h = p.map some := by
    intro h
    have hv₀ : ((1 - e : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
      simpa only [hm, PMF.bernoulli_apply, cond_false] using h
    apply PMF.ext
    intro y
    rw [conditionalRow_mass, hmass, hm, PMF.bernoulli_apply]
    cases y with
    | none => simp [Option.isNone, PMF.map_apply]
    | some x =>
        rw [show q (some x) = _ from erasureChannel_output_some e he p x, visibleLaw_mass]
        simpa only [Option.isNone_some, if_true, mul_one, cond_false] using
          ENNReal.mul_div_cancel_right (a := p x) hv₀ ENNReal.coe_ne_top
  have hc : conditionalEntropy K = (1 - (e : ℝ)) * entropy p := by
    have ht : (if h : K.map Prod.fst true ≠ 0 then
        (K.map Prod.fst true).toReal * entropy (conditionalRow K true h) else 0) = 0 := by
      split
      · have hz : entropy (PMF.pure (none : Option α)) = 0 :=
          (entropy_eq_zero_iff _).2 ⟨none, PMF.pure_apply_self _⟩
        rw [hon, hz, mul_zero]
      · rfl
    have hf : (if h : K.map Prod.fst false ≠ 0 then
        (K.map Prod.fst false).toReal * entropy (conditionalRow K false h) else 0) =
          (1 - (e : ℝ)) * entropy p := by
      split
      · rw [hoff, (entropy_map_le_and_eq_iff p some).2.2 (fun _ _ _ _ h => Option.some.inj h),
            hm, PMF.bernoulli_apply, cond_false, ENNReal.coe_toReal, NNReal.coe_sub he, NNReal.coe_one]
      · rename_i hf
        have hh : (1 - e : ℝ≥0) = 0 := by
          simpa only [hm, PMF.bernoulli_apply, cond_false, ENNReal.coe_eq_zero] using not_ne_iff.mp hf
        have hv : 1 - (e : ℝ) = 0 := by
          simpa only [NNReal.coe_sub he, NNReal.coe_one, NNReal.coe_zero] using
            congrArg ((↑) : ℝ≥0 → ℝ) hh
        simp [hv]
    rw [conditionalEntropy, Fintype.sum_bool, ht, hf]
    simp
  have hg : entropy graph = entropy q := by
    have hrow (y : Option α) : entropy (PMF.pure (Option.isNone y)) = 0 :=
      (entropy_eq_zero_iff _).2 ⟨y.isNone, PMF.pure_apply_self _⟩
    change entropy (channelJoint q (fun y => PMF.pure (Option.isNone y))) = entropy q
    rw [entropy_pair_chain, channelJoint_fst, channel_conditionalEntropy]
    simp [hrow]
  have hs : entropy graph = entropy (PMF.bernoulli e he) + conditionalEntropy K := by
    have heq : graph.map Prod.snd = K.map Prod.fst := (PMF.map_comp Prod.swap graph Prod.fst).symm
    rw [entropy_pair_chain_swap, heq, hm]
  refine ⟨?_, ?_⟩
  · rw [show J.map Prod.snd = q from rfl, ← hg, hs, hc, entropy_bernoulli]
  · change conditionalEntropy (channelJoint p (erasureChannel e he)) = _
    have hrow (x : α) : entropy (erasureChannel e he x) = entropy (PMF.bernoulli e he) := by
      unfold erasureChannel
      apply (entropy_map_le_and_eq_iff _ _).2.2
      intro a _ b _ h
      cases a <;> cases b <;> simp_all
    rw [channel_conditionalEntropy]
    simp only [hrow, ← Finset.sum_mul, sum_mass_toReal, one_mul, entropy_bernoulli]

private theorem third_for_output_le_one : (1 / 3 : ℝ≥0) ≤ 1 := by
  change (1 / 3 : ℝ) ≤ 1
  norm_num

/-- The erasure output can have more entropy than one bit while transmitting only two thirds
of a bit about the input. -/
theorem erasureThirds_fair_output_entropy :
    let J := channelJoint fairCoin (erasureChannel (1 / 3) third_for_output_le_one)
    (∀ y : Option Bool, (J.map Prod.snd) y = (1 / 3 : ℝ≥0∞)) ∧
      entropy (J.map Prod.snd) = Real.logb 2 3 ∧ 1 < entropy (J.map Prod.snd) ∧
      mutualInformation J = 2 / 3 ∧ mutualInformation J < 1 := by
  let J := channelJoint fairCoin (erasureChannel (1 / 3) third_for_output_le_one)
  have hh : (1 - (1 / 3 : ℝ≥0)) = 2 / 3 := by
    apply NNReal.eq
    rw [NNReal.coe_sub third_for_output_le_one]
    norm_num
  have hm (y : Option Bool) : (J.map Prod.snd) y = (1 / 3 : ℝ≥0∞) := by
    change (channelJoint fairCoin (erasureChannel (1 / 3) third_for_output_le_one)).map Prod.snd y = _
    cases y with
    | none => rw [erasureChannel_output_none]; norm_num
    | some y =>
        rw [erasureChannel_output_some, fairCoin_mass, hh]
        have hc : ((↑(1 / 3 : ℝ≥0)) : ℝ≥0∞) = 1 / 3 := by norm_num
        rw [← hc]
        exact_mod_cast (show (1 / 2 : ℝ≥0) * (2 / 3) = 1 / 3 by norm_num)
  have hcard : Fintype.card (Option Bool) = 3 := by simp
  have hu : J.map Prod.snd = PMF.uniformOfFintype (Option Bool) := by
    apply PMF.ext
    intro y
    rw [hm, PMF.uniformOfFintype_apply, hcard]
    norm_num
  have hH : entropy (J.map Prod.snd) = Real.logb 2 3 := by
    have hU : entropy (J.map Prod.snd) = Real.logb 2 (Fintype.card (Option Bool)) :=
      (entropy_eq_log_alphabet_card_iff _).2 fun y => by rw [hu, PMF.uniformOfFintype_apply]
    simpa only [hcard, Nat.cast_ofNat] using hU
  have hH_gt : 1 < entropy (J.map Prod.snd) := by
    have hbase : 1 < (2 : ℝ) := by norm_num
    rw [hH, ← Real.logb_self_eq_one hbase]
    exact Real.logb_lt_logb hbase (by norm_num) (by norm_num)
  have hI : mutualInformation J = 2 / 3 := by
    change mutualInformation (channelJoint fairCoin (erasureChannel (1 / 3) third_for_output_le_one)) = _
    rw [(erasureChannel_information _ _ _).2, fairCoin_entropy]
    norm_num
  exact ⟨hm, hH, hH_gt, hI, hI ▸ (by norm_num)⟩

end

end MathLibrary.InformationTheory
