import MathLibrary.InformationTheory.FiniteErasureChannel

/-! An erased symbol can convey information when erasure probabilities depend on the input. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal Classical

noncomputable section

/-- Erasure rates for false and true inputs are respectively `a` and `b`. -/
def inputErasureRate (a b : ℝ≥0) (x : Bool) : ℝ≥0 := if x then b else a

/-- The input-dependent erasure channel otherwise outputs the input label unchanged. -/
def inputDependentErasure (a b : ℝ≥0) (ha : a ≤ 1) (hb : b ≤ 1) (x : Bool) : PMF (Option Bool) :=
  erasureChannel (inputErasureRate a b x) (by cases x; exact ha; exact hb) x

/-- The erasure probability for a Bernoulli prior sums the two weighted rates. -/
def averageErasureRate (θ a b : ℝ≥0) : ℝ≥0 := (1 - θ) * a + θ * b

/-- The total erasure marginal and the joint weight of an erased true input. -/
theorem inputDependentErasure_erased_mass (θ a b : ℝ≥0) (hθ : θ ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1) :
    let J := channelJoint (PMF.bernoulli θ hθ) (inputDependentErasure a b ha hb)
    J.map Prod.snd none = (averageErasureRate θ a b : ℝ≥0∞) ∧ J (true, none) = ((θ * b : ℝ≥0) : ℝ≥0∞) := by
  dsimp only
  constructor
  · rw [channelOutput_mass, Fintype.sum_bool]
    simp only [inputDependentErasure, erasureChannel_none_mass, inputErasureRate, Bool.false_eq_true,
      if_false, if_true, PMF.bernoulli_apply, Bool.cond_false, Bool.cond_true,
      averageErasureRate, ENNReal.coe_add, ENNReal.coe_mul]
    rw [add_comm]
  · rw [channelJoint_mass, inputDependentErasure, erasureChannel_none_mass]
    simp [inputErasureRate, ENNReal.coe_mul]

private theorem inputDependentErasure_visible (p : PMF Bool) (a b : ℝ≥0) (ha : a ≤ 1) (hb : b ≤ 1)
    (y : Bool) :
    let J := channelJoint p (inputDependentErasure a b ha hb)
    let R := J.map Prod.swap
    ∀ h : R.map Prod.fst (some y) ≠ 0, conditionalRow R (some y) h = PMF.pure y := by
  let W := inputDependentErasure a b ha hb
  let J := channelJoint p W
  let R := J.map Prod.swap
  have hfar (x : Bool) (hx : x ≠ y) : W x (some y) = 0 := by
    change inputDependentErasure a b ha hb x (some y) = _
    rw [inputDependentErasure, erasureChannel_some_mass, if_neg hx.symm]
  have hm : R.map Prod.fst (some y) = p y * W y (some y) := by
    change (J.map Prod.swap).map Prod.fst (some y) = _
    rw [PMF.map_comp]
    change (channelJoint p W).map Prod.snd (some y) = _
    rw [channelOutput_mass, Finset.sum_eq_single y]
    · intro x _ hx
      rw [hfar x hx, mul_zero]
    · simp
  change ∀ h : R.map Prod.fst (some y) ≠ 0, conditionalRow R (some y) h = PMF.pure y
  intro h
  apply PMF.ext
  intro x
  rw [conditionalRow_mass, PMF.pure_apply]
  change (J.map Prod.swap) (some y, x) / _ = _
  rw [channelJoint_swap_mass, hm]
  by_cases hx : x = y
  · subst x
    rw [if_pos rfl]
    exact ENNReal.div_self (hm ▸ h) (ENNReal.mul_ne_top (p.apply_ne_top y) ((W y).apply_ne_top (some y)))
  · rw [if_neg hx, hfar x hx, mul_zero, ENNReal.zero_div]

private theorem bool_prior_of_true_mass (p : PMF Bool) (s : ℝ≥0) (hs : s ≤ 1)
    (hp : p true = s) : p = PMF.bernoulli s hs := by
  have hsum : p false + p true = 1 := by
    rw [add_comm]
    simpa only [tsum_fintype, Fintype.sum_bool] using p.tsum_coe
  have hcomp : p false = 1 - p true := by rw [← hsum, ENNReal.add_sub_cancel_right (p.apply_ne_top true)]
  apply PMF.ext
  intro x
  cases x
  · rw [hcomp, hp, PMF.bernoulli_apply, Bool.cond_false, ENNReal.coe_sub, ENNReal.coe_one]
  · rw [hp, PMF.bernoulli_apply, Bool.cond_true]

/-- With positive total erase probability `t`, the erased posterior puts mass `θb/t` on true.
The resulting parameter belongs to the unit interval. -/
theorem inputDependentErasure_posterior (θ a b : ℝ≥0) (hθ : θ ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1)
    (ht : 0 < averageErasureRate θ a b) :
    let J := channelJoint (PMF.bernoulli θ hθ) (inputDependentErasure a b ha hb)
    let R := J.map Prod.swap
    let s := θ * b / averageErasureRate θ a b
    ∃ (h : R.map Prod.fst none ≠ 0) (hs : s ≤ 1), conditionalRow R none h = PMF.bernoulli s hs := by
  let J := channelJoint (PMF.bernoulli θ hθ) (inputDependentErasure a b ha hb)
  let R := J.map Prod.swap
  let t := averageErasureRate θ a b
  let s := θ * b / t
  have hm : R.map Prod.fst none = (t : ℝ≥0∞) := by
    change (J.map Prod.swap).map Prod.fst none = _
    rw [PMF.map_comp]
    exact (inputDependentErasure_erased_mass θ a b hθ ha hb).1
  have hn : R.map Prod.fst none ≠ 0 := by
    rw [hm]
    exact ENNReal.coe_ne_zero.mpr ht.ne'
  have hp : conditionalRow R none hn true = (s : ℝ≥0∞) := by
    rw [conditionalRow_mass, hm]
    change (J.map Prod.swap) (none, true) / (t : ℝ≥0∞) = (s : ℝ≥0∞)
    rw [channelJoint_swap_mass, inputDependentErasure, erasureChannel_none_mass]
    simp only [inputErasureRate, if_true, PMF.bernoulli_apply, Bool.cond_true, ← ENNReal.coe_mul]
    exact (ENNReal.coe_div ht.ne').symm
  have hs : s ≤ 1 := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_one, ← hp]
    exact (conditionalRow R none hn).coe_le_one true
  exact ⟨hn, hs, bool_prior_of_true_mass _ _ _ hp⟩

/-- The visible rows contribute zero. The remaining erasure row is included only when it has
positive mass, giving the distinct zero and positive cases in the information formula. -/
theorem inputDependentErasure_information (θ a b : ℝ≥0) (hθ : θ ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1) :
    let J := channelJoint (PMF.bernoulli θ hθ) (inputDependentErasure a b ha hb)
    let t := averageErasureRate θ a b
    let s := θ * b / t
    conditionalEntropy (J.map Prod.swap) = (if t = 0 then 0 else (t : ℝ) * (Real.binEntropy s / Real.log 2)) ∧
      mutualInformation J = Real.binEntropy θ / Real.log 2 -
        (if t = 0 then 0 else (t : ℝ) * (Real.binEntropy s / Real.log 2)) := by
  let p := PMF.bernoulli θ hθ
  let J := channelJoint p (inputDependentErasure a b ha hb)
  let R := J.map Prod.swap
  let t := averageErasureRate θ a b
  let s := θ * b / t
  have hm : R.map Prod.fst none = (t : ℝ≥0∞) := by
    change (J.map Prod.swap).map Prod.fst none = _
    rw [PMF.map_comp]
    exact (inputDependentErasure_erased_mass θ a b hθ ha hb).1
  have hzero : (∑ y : Bool, if h : R.map Prod.fst (some y) ≠ 0 then
      (R.map Prod.fst (some y)).toReal * entropy (conditionalRow R (some y) h) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro y _
    split
    · rename_i h
      have hr := inputDependentErasure_visible p a b ha hb y h
      have he : entropy (PMF.pure y) = 0 := (entropy_eq_zero_iff _).2 ⟨y, PMF.pure_apply_self _⟩
      rw [hr, he, mul_zero]
    · rfl
  have hc : conditionalEntropy R = (if t = 0 then 0 else (t : ℝ) * (Real.binEntropy s / Real.log 2)) := by
    rw [conditionalEntropy, Fintype.sum_option, hzero, add_zero]
    by_cases ht : t = 0
    · have hn : R.map Prod.fst none = 0 := by rw [hm, ht, ENNReal.coe_zero]
      rw [dif_neg (not_not_intro hn), if_pos ht]
    · obtain ⟨h, hs, hr⟩ := inputDependentErasure_posterior θ a b hθ ha hb (pos_of_ne_zero ht)
      rw [dif_pos h, if_neg ht, hr, hm, ENNReal.coe_toReal, entropy_bernoulli]
  refine ⟨hc, ?_⟩
  change mutualInformation J = _
  rw [(mutualInformation_conditional_entropy J).1, channelJoint_fst, entropy_bernoulli, hc]

/-- A positive-mass erasure retains an interior prior exactly when the two erasure rates agree. -/
theorem inputDependentErasure_preserves_prior_iff (θ a b : ℝ≥0) (hθ : θ ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (ht : 0 < averageErasureRate θ a b) :
    let p := PMF.bernoulli θ hθ
    let J := channelJoint p (inputDependentErasure a b ha hb)
    let R := J.map Prod.swap
    ∀ h : R.map Prod.fst none ≠ 0, conditionalRow R none h = p ↔ a = b := by
  let p := PMF.bernoulli θ hθ
  let J := channelJoint p (inputDependentErasure a b ha hb)
  let R := J.map Prod.swap
  let t := averageErasureRate θ a b
  let s := θ * b / t
  obtain ⟨h, hs, hr⟩ := inputDependentErasure_posterior θ a b hθ ha hb ht
  change ∀ hn : R.map Prod.fst none ≠ 0, conditionalRow R none hn = p ↔ a = b
  intro hn
  have hparameters : PMF.bernoulli s hs = p ↔ s = θ := by
    constructor
    · intro he
      have hh := congrArg (fun q : PMF Bool => q true) he
      change PMF.bernoulli s hs true = PMF.bernoulli θ hθ true at hh
      simpa only [PMF.bernoulli_apply, Bool.cond_true, ENNReal.coe_inj] using hh
    · intro he
      apply PMF.ext
      intro x
      simp [p, PMF.bernoulli_apply, he]
  have heq : ((s : ℝ) = θ) ↔ ((a : ℝ) = b) := by
    have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
    have hθ₀' : (0 : ℝ) < θ := by exact_mod_cast hθ₀
    have hθ₁' : (θ : ℝ) < 1 := by exact_mod_cast hθ₁
    change (θ : ℝ) * b / t = θ ↔ _
    rw [div_eq_iff ht'.ne', mul_right_inj' hθ₀'.ne']
    have hh : (b : ℝ) - t = (1 - (θ : ℝ)) * (b - a) := by
      dsimp [t, averageErasureRate]
      rw [NNReal.coe_sub hθ, NNReal.coe_one]
      ring
    rw [← sub_eq_zero, hh, mul_eq_zero, or_iff_right (sub_pos.mpr hθ₁').ne', sub_eq_zero, eq_comm]
  change conditionalRow R none hn = p ↔ _
  rw [hr, hparameters, ← NNReal.coe_inj, heq, NNReal.coe_inj]

private theorem quarter_for_comparison_le_one : (1 / 4 : ℝ≥0) ≤ 1 := by
  change (1 / 4 : ℝ) ≤ 1
  norm_num

private theorem half_for_comparison_le_one : (1 / 2 : ℝ≥0) ≤ 1 := by
  change (1 / 2 : ℝ) ≤ 1
  norm_num

private theorem two_thirds_for_comparison_le_one : (2 / 3 : ℝ≥0) ≤ 1 := by
  change (2 / 3 : ℝ) ≤ 1
  norm_num

private theorem third_for_comparison_le_one : (1 / 3 : ℝ≥0) ≤ 1 := by
  change (1 / 3 : ℝ) ≤ 1
  norm_num

/-- Two input-dependent channels at the same average erasure rate have information values on
opposite sides of the corresponding input-independent erasure channel. -/
theorem inputDependentErasure_same_average_examples :
    let θ : ℝ≥0 := 1 / 4
    let p := PMF.bernoulli θ quarter_for_comparison_le_one
    let H := Real.binEntropy (θ : ℝ) / Real.log 2
    let U := channelJoint p (erasureChannel (1 / 2) half_for_comparison_le_one)
    let A := channelJoint p (inputDependentErasure (2 / 3) 0 two_thirds_for_comparison_le_one zero_le_one)
    let B := channelJoint p (inputDependentErasure (1 / 3) 1 third_for_comparison_le_one le_rfl)
    averageErasureRate θ (2 / 3) 0 = 1 / 2 ∧ averageErasureRate θ (1 / 3) 1 = 1 / 2 ∧
      θ * 0 / averageErasureRate θ (2 / 3) 0 = 0 ∧ θ * 1 / averageErasureRate θ (1 / 3) 1 = 1 / 2 ∧
      mutualInformation U = H / 2 ∧ mutualInformation A = H ∧ mutualInformation B = H - 1 / 2 ∧
      mutualInformation B < mutualInformation U ∧ mutualInformation U < mutualInformation A := by
  let θ : ℝ≥0 := 1 / 4
  let p := PMF.bernoulli θ quarter_for_comparison_le_one
  let H := Real.binEntropy (θ : ℝ) / Real.log 2
  let U := channelJoint p (erasureChannel (1 / 2) half_for_comparison_le_one)
  let A := channelJoint p (inputDependentErasure (2 / 3) 0 two_thirds_for_comparison_le_one zero_le_one)
  let B := channelJoint p (inputDependentErasure (1 / 3) 1 third_for_comparison_le_one le_rfl)
  have hsub : 1 - θ = (3 / 4 : ℝ≥0) := by
    apply NNReal.eq
    rw [NNReal.coe_sub quarter_for_comparison_le_one]
    norm_num [θ]
  have htA : averageErasureRate θ (2 / 3) 0 = 1 / 2 := by
    rw [averageErasureRate, hsub]
    norm_num
  have htB : averageErasureRate θ (1 / 3) 1 = 1 / 2 := by
    rw [averageErasureRate, hsub]
    norm_num [θ]
  have hsA : θ * 0 / averageErasureRate θ (2 / 3) 0 = 0 := by simp
  have hsB : θ * 1 / averageErasureRate θ (1 / 3) 1 = 1 / 2 := by rw [htB]; norm_num [θ]
  have hU : mutualInformation U = H / 2 := by
    change mutualInformation (channelJoint (PMF.bernoulli θ quarter_for_comparison_le_one)
      (erasureChannel (1 / 2) half_for_comparison_le_one)) = _
    rw [(binaryErasureChannel_information _ _ _ _).2]
    change (1 - (1 / 2 : ℝ)) * H = _
    ring
  have hA := (inputDependentErasure_information θ (2 / 3) 0
    quarter_for_comparison_le_one two_thirds_for_comparison_le_one zero_le_one).2
  have hB := (inputDependentErasure_information θ (1 / 3) 1
    quarter_for_comparison_le_one third_for_comparison_le_one le_rfl).2
  have hA' : mutualInformation A = H := by
    change mutualInformation A = H - (if averageErasureRate θ (2 / 3) 0 = 0 then 0 else
      (averageErasureRate θ (2 / 3) 0 : ℝ) * (Real.binEntropy (θ * 0 / averageErasureRate θ (2 / 3) 0 : ℝ≥0) / Real.log 2)) at hA
    rw [hsA, htA] at hA
    simpa using hA
  have hB' : mutualInformation B = H - 1 / 2 := by
    change mutualInformation B = H - (if averageErasureRate θ (1 / 3) 1 = 0 then 0 else
      (averageErasureRate θ (1 / 3) 1 : ℝ) * (Real.binEntropy (θ * 1 / averageErasureRate θ (1 / 3) 1 : ℝ≥0) / Real.log 2)) at hB
    rw [hsB, htB] at hB
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hhalf : ((↑(1 / 2 : ℝ≥0)) : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    simpa [hhalf, hlog, one_div] using hB
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < H := div_pos (Real.binEntropy_pos (by norm_num [θ]) (by norm_num [θ])) hlog
  have hlt : H < 1 := (div_lt_one hlog).2 (Real.binEntropy_lt_log_two.2 (by norm_num [θ]))
  refine ⟨htA, htB, hsA, hsB, hU, hA', hB', ?_, ?_⟩
  · change mutualInformation B < mutualInformation U
    rw [hB', hU]
    linarith
  · change mutualInformation U < mutualInformation A
    rw [hU, hA']
    linarith

end

end MathLibrary.InformationTheory
