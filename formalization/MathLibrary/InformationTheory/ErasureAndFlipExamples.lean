import MathLibrary.InformationTheory.ObservedKernel
import MathLibrary.InformationTheory.BinarySymmetricInformation

/-! The classroom erasure routes and two successive independent noisy flips. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal

noncomputable section

/-- An independent Bernoulli mask replaces the fair bit by an empty observation. -/
def erasureRecord (e : ℝ≥0) (he : e ≤ 1) : PMF (Option Bool × Bool) :=
  (productLaw (PMF.bernoulli e he) fairCoin).map (fun a => (if a.1 then none else some a.2, a.2))

theorem erasureRecord_mass (e : ℝ≥0) (he : e ≤ 1) (y : Option Bool) (x : Bool) :
    erasureRecord e he (y, x) = match y with
      | none => (e : ℝ≥0∞) * fairCoin x
      | some y => if y = x then ((1 - e : ℝ≥0) : ℝ≥0∞) * fairCoin x else 0 := by
  rw [erasureRecord, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rcases y with _ | y
  · cases x <;> simp [productLaw_mass, PMF.bernoulli_apply]
  · cases y <;> cases x <;> simp [productLaw_mass, PMF.bernoulli_apply]

private theorem erasureRecord_snd (e : ℝ≥0) (he : e ≤ 1) :
    (erasureRecord e he).map Prod.snd = fairCoin := by
  rw [erasureRecord, PMF.map_comp]
  exact productLaw_snd (PMF.bernoulli e he) fairCoin

/-- For either original bit, the conditional probability of seeing an erasure is `e`. -/
theorem erasureRecord_mask_probability (e : ℝ≥0) (he : e ≤ 1) (x : Bool) :
    erasureRecord e he (none, x) / (erasureRecord e he).map Prod.snd x = (e : ℝ≥0∞) := by
  rw [erasureRecord_mass, erasureRecord_snd]
  refine ENNReal.mul_div_cancel_right ?_ (fairCoin.apply_ne_top x)
  rw [fairCoin_mass]
  norm_num

private theorem erasureRecord_none_mass (e : ℝ≥0) (he : e ≤ 1) :
    (erasureRecord e he).map Prod.fst none = e := by
  rw [fst_mass]
  simp only [erasureRecord_mass, ← Finset.mul_sum]
  have hs := fairCoin.tsum_coe
  rw [tsum_fintype] at hs
  rw [hs, mul_one]

private theorem erasureRecord_some_mass (e : ℝ≥0) (he : e ≤ 1) (y : Bool) :
    (erasureRecord e he).map Prod.fst (some y) = ((1 - e : ℝ≥0) : ℝ≥0∞) * fairCoin y := by
  rw [fst_mass, Finset.sum_eq_single y]
  · simp [erasureRecord_mass]
  · intro x _ hxy
    simp [erasureRecord_mass, Ne.symm hxy]
  · simp

/-- Given an erasure, the original bit keeps its fair law. -/
theorem erasureRecord_none_row (e : ℝ≥0) (he : e ≤ 1)
    (h : (erasureRecord e he).map Prod.fst none ≠ 0) :
    conditionalRow (erasureRecord e he) none h = fairCoin := by
  have hp : (e : ℝ≥0∞) ≠ 0 := (erasureRecord_none_mass e he) ▸ h
  ext x
  rw [conditionalRow_mass, erasureRecord_mass, erasureRecord_none_mass, mul_comm]
  exact ENNReal.mul_div_cancel_right hp ENNReal.coe_ne_top

/-- A visible bit determines the original bit. -/
theorem erasureRecord_some_row (e : ℝ≥0) (he : e ≤ 1) (y : Bool)
    (h : (erasureRecord e he).map Prod.fst (some y) ≠ 0) :
    conditionalRow (erasureRecord e he) (some y) h = PMF.pure y := by
  have hp : ((1 - e : ℝ≥0) : ℝ≥0∞) * fairCoin y ≠ 0 := (erasureRecord_some_mass e he y) ▸ h
  ext x
  rw [conditionalRow_mass, erasureRecord_mass, erasureRecord_some_mass, PMF.pure_apply]
  by_cases hxy : x = y
  · subst x
    simp only [if_true]
    exact ENNReal.div_self hp (ENNReal.mul_ne_top ENNReal.coe_ne_top (fairCoin.apply_ne_top y))
  · simp [hxy, Ne.symm hxy]

/-- Only the erased rows contribute to average entropies, even if the mask is constant. -/
theorem erasureRecord_information (e : ℝ≥0) (he : e ≤ 1) :
    conditionalEntropy (erasureRecord e he) = (e : ℝ) ∧
      mutualInformation (erasureRecord e he) = 1 - (e : ℝ) := by
  classical
  let p := erasureRecord e he
  have hh : conditionalEntropy p = (e : ℝ) := by
    unfold conditionalEntropy
    rw [Fintype.sum_option]
    have Hvis : (∑ y : Bool, if h : p.map Prod.fst (some y) ≠ 0 then
        (p.map Prod.fst (some y)).toReal * entropy (conditionalRow p (some y) h) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      split
      · rw [erasureRecord_some_row]
        have hzero : entropy (PMF.pure y) = 0 :=
          (entropy_eq_zero_iff _).2 ⟨y, by simp⟩
        rw [hzero, mul_zero]
      · rfl
    rw [Hvis, add_zero]
    split
    · rw [erasureRecord_none_row, fairCoin_entropy, mul_one, erasureRecord_none_mass, ENNReal.coe_toReal]
    · rename_i h
      have hz : p.map Prod.fst none = 0 := not_ne_iff.mp h
      change (erasureRecord e he).map Prod.fst none = 0 at hz
      rw [erasureRecord_none_mass] at hz
      simpa only [ENNReal.toReal_zero, ENNReal.coe_toReal] using congrArg ENNReal.toReal hz.symm
  refine ⟨hh, ?_⟩
  rw [(mutualInformation_conditional_entropy p).2, erasureRecord_snd, fairCoin_entropy, hh]

private def visibleLabelSwap : Option Bool ≃ Option Bool where
  toFun := Option.map Bool.not
  invFun := Option.map Bool.not
  left_inv := by
    intro a
    cases a <;> simp
  right_inv := by
    intro a
    cases a <;> simp

/-- Route A swaps two visible labels and leaves an erasure in place. -/
def relabelErasureRoute : PMF (Option Bool × (Bool × Option Bool)) :=
  appendObservedKernel (erasureRecord (1 / 2) (by norm_num)) (fun y => PMF.pure (visibleLabelSwap y))

private def remask (y : Option Bool) : PMF (Option Bool) :=
  fairCoin.map fun m => if m then none else y

/-- Route B applies another independent fair mask to the result of the first. -/
def remaskErasureRoute : PMF (Option Bool × (Bool × Option Bool)) :=
  appendObservedKernel (erasureRecord (1 / 2) (by norm_num)) remask

private theorem remask_mass (y z : Option Bool) :
    remask y z = if y = none then (if z = none then 1 else 0)
      else if z = none ∨ z = y then (1 / 2 : ℝ≥0∞) else 0 := by
  rw [remask, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  rcases y with _ | y <;> rcases z with _ | z
  · simpa only [tsum_fintype, Fintype.sum_bool, if_pos rfl, Bool.false_eq_true, if_false]
      using fairCoin.tsum_coe
  · simp
  · simp [fairCoin_mass]
  · cases y <;> cases z <;> simp [fairCoin_mass]

private theorem relabelErasureRoute_output :
    relabelErasureRoute.map (fun a => (a.2.2, a.2.1)) =
      (erasureRecord (1 / 2) (by norm_num)).map (fun yx => (visibleLabelSwap yx.1, yx.2)) := by
  unfold relabelErasureRoute appendObservedKernel
  rw [PMF.map_bind]
  simp only [PMF.pure_map]
  rfl

private theorem mutualInformation_relabel_first {θ α β : Type*}
    [Fintype θ] [Fintype α] [Fintype β] (p : PMF (θ × α)) (f : θ ≃ β) :
    mutualInformation (p.map fun yx => (f yx.1, yx.2)) = mutualInformation p := by
  let q := p.map fun yx => (f yx.1, yx.2)
  have ho : q.map Prod.fst = (p.map Prod.fst).map f := by simp only [q, PMF.map_comp, Function.comp_def]
  have hs : q.map Prod.snd = p.map Prod.snd := PMF.map_comp _ _ _
  have hj : entropy q = entropy p := entropy_map_equiv (Equiv.prodCongr f (Equiv.refl α)) p
  change mutualInformation q = mutualInformation p
  rw [mutualInformation_entropy_identity q, mutualInformation_entropy_identity p, ho, hs, hj,
    entropy_map_equiv]

private theorem three_quarters_le_one : (3 / 4 : ℝ≥0) ≤ 1 := by
  change (3 / 4 : ℝ) ≤ 1
  norm_num

private theorem one_sub_half : (1 - 1 / 2 : ℝ≥0) = 1 / 2 := by
  apply NNReal.coe_injective
  norm_num [NNReal.coe_sub (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)]

/-- Either earlier erasure or an additional erasure produces a total mask probability of `3/4`. -/
theorem remaskErasureRoute_output :
    remaskErasureRoute.map (fun a => (a.2.2, a.2.1)) = erasureRecord (3 / 4) three_quarters_le_one := by
  ext zx
  rcases zx with ⟨z, x⟩
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  have htop (y : Option Bool) :
      erasureRecord (1 / 2) (by norm_num) (y, x) * remask y z ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [remaskErasureRoute, appendObservedKernel_output_source_mass, Fintype.sum_option,
    Fintype.sum_bool, ENNReal.toReal_add (htop none) (ENNReal.add_ne_top.mpr ⟨htop _, htop _⟩),
    ENNReal.toReal_add (htop (some true)) (htop (some false))]
  have hquarter : (1 - 3 / 4 : ℝ≥0) = 1 / 4 := by
    apply NNReal.coe_injective
    norm_num [NNReal.coe_sub three_quarters_le_one]
  simp only [erasureRecord_mass, remask_mass, fairCoin_mass, one_sub_half, hquarter, ENNReal.toReal_mul]
  rcases z with _ | z
  · cases x <;> simp <;> norm_num
  · cases x <;> cases z <;> simp <;> norm_num

/-- Even when route B outputs an erasure, a visible zero in the middle record fixes the original
bit. The corresponding event has positive probability. -/
theorem remaskErasureRoute_star_witness :
    (remaskErasureRoute (some false, (false, none))).toReal = 1 / 8 ∧
      remaskErasureRoute (some false, (true, none)) = 0 := by
  constructor
  · rw [remaskErasureRoute, appendObservedKernel_mass, erasureRecord_mass, remask_mass]
    simp [fairCoin_mass, ENNReal.toReal_mul]
    norm_num
  · rw [remaskErasureRoute, appendObservedKernel_mass]
    simp [erasureRecord_mass]

/-- Both routes are Markov. Moving labels preserves one half bit, while remasking leaves a
quarter bit. The order within each pair uses the observed coordinate first. -/
theorem erasure_route_information :
    FiniteMarkov relabelErasureRoute ∧ FiniteMarkov remaskErasureRoute ∧
      mutualInformation (erasureRecord (1 / 2) (by norm_num)) = 1 / 2 ∧
      mutualInformation (relabelErasureRoute.map fun a => (a.2.2, a.2.1)) = 1 / 2 ∧
      mutualInformation (remaskErasureRoute.map fun a => (a.2.2, a.2.1)) = 1 / 4 := by
  have hmid : mutualInformation (erasureRecord (1 / 2) (by norm_num)) = 1 / 2 := by
    rw [(erasureRecord_information _ _).2]
    norm_num
  refine ⟨appendObservedKernel_markov _ _, appendObservedKernel_markov _ _, hmid, ?_, ?_⟩
  · rw [relabelErasureRoute_output, mutualInformation_relabel_first, hmid]
  · rw [remaskErasureRoute_output, (erasureRecord_information _ _).2]
    norm_num

private theorem quarter_le_one : (1 / 4 : ℝ≥0) ≤ 1 := by
  change (1 / 4 : ℝ) ≤ 1
  norm_num

private theorem three_eighths_le_half : (3 / 8 : ℝ≥0) ≤ 1 / 2 := by
  change (3 / 8 : ℝ) ≤ 1 / 2
  norm_num

private theorem five_sixteenths_le_half : (5 / 16 : ℝ≥0) ≤ 1 / 2 := by
  change (5 / 16 : ℝ) ≤ 1 / 2
  norm_num

private def quarterNoise : PMF Bool := PMF.bernoulli (1 / 4) quarter_le_one

private def quarterFlip (y : Bool) : PMF Bool :=
  quarterNoise.map fun n => Bool.xor y n

private theorem quarterFlip_mass_real (y z : Bool) :
    (quarterFlip y z).toReal = if z = y then 3 / 4 else 1 / 4 := by
  rw [quarterFlip, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases y <;> cases z <;> norm_num [quarterNoise, PMF.bernoulli_apply, Bool.xor]

private def firstFlip : PMF (Bool × Bool) :=
  (productLaw quarterNoise fairCoin).map (fun nx => (Bool.xor nx.2 nx.1, nx.2))

private theorem firstFlip_symmetric : firstFlip = symmetricBits (3 / 8) three_eighths_le_half := by
  ext yx
  rcases yx with ⟨y, x⟩
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [symmetricBits_mass_real, firstFlip, PMF.map_apply _ _ _, tsum_fintype, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  cases y <;> cases x <;> norm_num [productLaw_mass, quarterNoise, PMF.bernoulli_apply, fairCoin_mass,
    Bool.xor, ENNReal.toReal_mul]

/-- A fair source with two successive independent flips of probability one quarter. The
coordinates have the order `(Y,(X,Z))`. -/
def twoQuarterFlips : PMF (Bool × (Bool × Bool)) := appendObservedKernel firstFlip quarterFlip

private theorem twoQuarterFlips_first_pair :
    (twoQuarterFlips.map fun a => (a.2.1, a.1)) = symmetricBits (3 / 8) three_eighths_le_half := by
  have h₁ : (twoQuarterFlips.map fun a => (a.1, a.2.1)) = firstFlip := appendObservedKernel_pair _ _
  calc
    _ = ((twoQuarterFlips.map fun a => (a.1, a.2.1)).map Prod.swap) :=
      (PMF.map_comp (fun a => (a.1, a.2.1)) twoQuarterFlips Prod.swap).symm
    _ = _ := by rw [h₁, firstFlip_symmetric, symmetricBits_swap]

/-- The endpoint pair has crossover probability three eighths. -/
theorem twoQuarterFlips_output_pair :
    twoQuarterFlips.map Prod.snd = symmetricBits (5 / 16) five_sixteenths_le_half := by
  ext xz
  rcases xz with ⟨x, z⟩
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  have h (y : Bool) : firstFlip (y, x) * quarterFlip y z ≠ ⊤ :=
    ENNReal.mul_ne_top (firstFlip.apply_ne_top _) ((quarterFlip y).apply_ne_top _)
  rw [twoQuarterFlips, appendObservedKernel_source_output_mass, Fintype.sum_bool,
    ENNReal.toReal_add (h true) (h false)]
  simp only [ENNReal.toReal_mul, firstFlip_symmetric, symmetricBits_mass_real, quarterFlip_mass_real]
  cases x <;> cases z <;> norm_num

/-- Reorder the triple to test the equality condition by fixing the terminal bit. -/
def twoQuarterFlipsReverse : PMF (Bool × (Bool × Bool)) :=
  twoQuarterFlips.map (fun a => (a.2.2, (a.2.1, a.1)))

private theorem twoQuarterFlipsReverse_mass (z x y : Bool) :
    twoQuarterFlipsReverse (z, (x, y)) = twoQuarterFlips (y, (x, z)) := by
  rw [twoQuarterFlipsReverse, PMF.map_apply, tsum_eq_single (y, (x, z))]
  · simp
  · intro a ha
    have h : (z, (x, y)) ≠ (a.2.2, (a.2.1, a.1)) :=
      fun e => ha (congrArg (fun b : Bool × (Bool × Bool) => (b.2.2, (b.2.1, b.1))) e).symm
    simp [h]

private theorem twoQuarterFlipsReverse_fst : twoQuarterFlipsReverse.map Prod.fst = fairCoin := by
  calc
    _ = (twoQuarterFlips.map Prod.snd).map Prod.snd := by
      simp only [twoQuarterFlipsReverse, PMF.map_comp, Function.comp_def]
    _ = _ := by rw [twoQuarterFlips_output_pair, (symmetricBits_marginals _ _).2]

private theorem twoQuarterFlips_z0 : twoQuarterFlipsReverse.map Prod.fst false ≠ 0 := by
  rw [twoQuarterFlipsReverse_fst, fairCoin_mass]
  norm_num

private def outputZeroRow : PMF (Bool × Bool) :=
  conditionalRow twoQuarterFlipsReverse false twoQuarterFlips_z0

private theorem outputZeroRow_mass (x y : Bool) :
    (outputZeroRow (x, y)).toReal =
      (if y = x then 3 / 8 else 1 / 8) * (if y = false then 3 / 4 else 1 / 4) / (1 / 2) := by
  rw [outputZeroRow, conditionalRow_mass, twoQuarterFlipsReverse_mass, twoQuarterFlips,
    appendObservedKernel_mass, twoQuarterFlipsReverse_fst, fairCoin_mass,
    ENNReal.toReal_div, ENNReal.toReal_mul, firstFlip_symmetric, symmetricBits_mass_real,
    quarterFlip_mass_real]
  cases x <;> cases y <;> norm_num

private theorem outputZeroRow_weights : (outputZeroRow (false, false)).toReal = 9 / 16 ∧
    (outputZeroRow.map Prod.fst false).toReal = 5 / 8 ∧
    (outputZeroRow.map Prod.snd false).toReal = 3 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [outputZeroRow_mass]
  · rw [fst_mass, Fintype.sum_bool,
      ENNReal.toReal_add (outputZeroRow.apply_ne_top _) (outputZeroRow.apply_ne_top _)]
    norm_num [outputZeroRow_mass]
  · rw [snd_mass, Fintype.sum_bool,
      ENNReal.toReal_add (outputZeroRow.apply_ne_top _) (outputZeroRow.apply_ne_top _)]
    norm_num [outputZeroRow_mass]

/-- The event on which the extra observation is made has probability `3/8`. -/
theorem twoQuarterFlips_middle_output_zero :
    ((twoQuarterFlips.map fun a => (a.2.2, a.1)) (false, false)).toReal = 3 / 8 := by
  let q := twoQuarterFlipsReverse.map (fun a => (a.1, a.2.2))
  have hm : q.map Prod.fst = twoQuarterFlipsReverse.map Prod.fst := PMF.map_comp _ _ _
  have hq : q = twoQuarterFlips.map (fun a => (a.2.2, a.1)) := PMF.map_comp _ _ _
  have hr := conditionalRow_map_second twoQuarterFlipsReverse Prod.snd false twoQuarterFlips_z0
  have hrow : (q (false, false)).toReal / (1 / 2 : ℝ) = 3 / 4 := by
    have hh := congrArg (fun p : PMF Bool => (p false).toReal) hr
    change (conditionalRow q false (hm.symm ▸ twoQuarterFlips_z0) false).toReal =
      (outputZeroRow.map Prod.snd false).toReal at hh
    rw [conditionalRow_mass, hm, twoQuarterFlipsReverse_fst, fairCoin_mass, ENNReal.toReal_div,
      outputZeroRow_weights.2.2] at hh
    simpa only [ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast] using hh
  rw [← hq]
  linarith

/-- Conditional on `Z = 0`, the probability of `X = 0` is `5/8`. Dividing the joint `X = Y = 0`
mass by the positive `Y = 0` mass increases it to `3/4`. -/
theorem twoQuarterFlips_reverse_posteriors :
    ∃ hz : twoQuarterFlipsReverse.map Prod.fst false ≠ 0,
      let r := conditionalRow twoQuarterFlipsReverse false hz
      r.map Prod.snd false ≠ 0 ∧ (r.map Prod.fst false).toReal = 5 / 8 ∧
        (r (false, false) / r.map Prod.snd false).toReal = 3 / 4 := by
  obtain ⟨h₀, hx, hy⟩ := outputZeroRow_weights
  refine ⟨twoQuarterFlips_z0, ?_, hx, ?_⟩
  · change outputZeroRow.map Prod.snd false ≠ 0
    intro h
    rw [h, ENNReal.toReal_zero] at hy
    norm_num at hy
  · change (outputZeroRow (false, false) / outputZeroRow.map Prod.snd false).toReal = 3 / 4
    rw [ENNReal.toReal_div, h₀, hy]
    norm_num

private theorem symmetric_information_by_entropy (t : ℝ≥0) (ht : t ≤ 1 / 2) :
    mutualInformation (symmetricBits t ht) = 1 - Real.binEntropy (2 * (t : ℝ)) / Real.log 2 := by
  rw [(mutualInformation_conditional_entropy _).2, (symmetricBits_marginals t ht).2,
    fairCoin_entropy, symmetricBits_conditional_entropy]

/-- The two noisy transitions form a Markov chain. Exact conditional probabilities rule out
equality in data processing, with no estimate of the logarithms. -/
theorem twoQuarterFlips_information :
    FiniteMarkov twoQuarterFlips ∧
      mutualInformation (twoQuarterFlips.map fun a => (a.2.1, a.1)) =
        1 - Real.binEntropy (1 / 4) / Real.log 2 ∧
      mutualInformation (twoQuarterFlips.map Prod.snd) = 1 - Real.binEntropy (3 / 8) / Real.log 2 ∧
      mutualInformation (twoQuarterFlips.map Prod.snd) <
        mutualInformation (twoQuarterFlips.map fun a => (a.2.1, a.1)) := by
  have hM : FiniteMarkov twoQuarterFlips := appendObservedKernel_markov firstFlip quarterFlip
  refine ⟨hM, ?_, ?_, ?_⟩
  · rw [twoQuarterFlips_first_pair, symmetric_information_by_entropy]
    norm_num
    rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, Real.binEntropy_one_sub]
  · rw [twoQuarterFlips_output_pair, symmetric_information_by_entropy]
    norm_num
    rw [show (5 / 8 : ℝ) = 1 - 3 / 8 by norm_num, Real.binEntropy_one_sub]
  · have dpi := finite_markov_data_processing twoQuarterFlips hM
    refine lt_of_le_of_ne dpi.1 (fun he => ?_)
    have hr : FiniteMarkov twoQuarterFlipsReverse := dpi.2.mp he
    have hc := congrArg ENNReal.toReal (hr false twoQuarterFlips_z0 false false)
    change (outputZeroRow (false, false)).toReal =
      (outputZeroRow.map Prod.fst false * outputZeroRow.map Prod.snd false).toReal at hc
    obtain ⟨h₀, hx, hy⟩ := outputZeroRow_weights
    rw [ENNReal.toReal_mul, h₀, hx, hy] at hc
    norm_num at hc

end

end MathLibrary.InformationTheory
