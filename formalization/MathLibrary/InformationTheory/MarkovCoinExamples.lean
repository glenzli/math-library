import MathLibrary.InformationTheory.FiniteMarkov
import MathLibrary.InformationTheory.FiniteEntropyTables

/-! Copied fair records and the parity counterexamples. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal

noncomputable section

variable {α β : Type*}

private theorem entropy_graph_conditional [Fintype α] [Fintype β] (p : PMF α) (f : α → β) :
    conditionalEntropy (p.map (fun a => (a, f a))) = 0 := by
  apply (conditionalEntropy_eq_zero_iff_function _).mpr
  refine ⟨f, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr ?_⟩
  rw [PMF.support_map]
  rintro _ ⟨a, _, rfl⟩
  rfl

private theorem mutualInformation_productLaw_zero [Fintype α] [Fintype β] (p : PMF α) (q : PMF β) :
    mutualInformation (productLaw p q) = 0 := by
  apply (mutualInformation_eq_zero_iff _).mpr
  intro a b
  rw [productLaw_fst, productLaw_snd, productLaw_mass]

/-- The triple obtained by copying a single fair bit and recording its complement. -/
def copyAndComplement : PMF ((Bool × Bool) × Bool) :=
  fairCoin.map fun b => ((b, b), !b)

/-- The only positive triples have mass one half. -/
theorem copyAndComplement_mass (x y z : Bool) :
    copyAndComplement ((x, y), z) = if y = x ∧ z = !x then (1 / 2 : ℝ≥0∞) else 0 := by
  classical
  rw [copyAndComplement, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases x <;> cases y <;> cases z <;> simp [fairCoin_mass]

/-- One bit remains after either copy or inversion. Both conditional increments vanish. -/
theorem copyAndComplement_entropies :
    entropy copyAndComplement = 1 ∧
      entropy ((copyAndComplement.map Prod.fst).map Prod.fst) = 1 ∧
      entropy ((copyAndComplement.map Prod.fst).map Prod.snd) = 1 ∧
      entropy (copyAndComplement.map Prod.snd) = 1 ∧
      conditionalEntropy (copyAndComplement.map Prod.fst) = 0 ∧
      conditionalEntropy copyAndComplement = 0 := by
  have hpair : copyAndComplement.map Prod.fst = fairCoin.map (fun b => (b, b)) := PMF.map_comp _ _ _
  have hswap : copyAndComplement.map Prod.snd = fairCoin.map Bool.not := PMF.map_comp _ _ _
  have hcopy : entropy copyAndComplement = entropy fairCoin :=
    ((entropy_map_le_and_eq_iff _ _).2).mpr (fun _ _ _ _ h => congrArg (fun abc => abc.1.1) h)
  have hnot : entropy (fairCoin.map Bool.not) = entropy fairCoin :=
    ((entropy_map_le_and_eq_iff _ _).2).mpr (by
      intro a _ b _ h
      cases a <;> cases b <;> simp_all)
  refine ⟨hcopy.trans fairCoin_entropy, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpair, copied_fair_coin_marginals.1, fairCoin_entropy]
  · rw [hpair, copied_fair_coin_marginals.2, fairCoin_entropy]
  · rw [hswap, hnot, fairCoin_entropy]
  · rw [hpair]
    exact entropy_graph_conditional fairCoin id
  · have h : copyAndComplement = (fairCoin.map fun b => (b, b)).map (fun ab => (ab, !ab.1)) := by
      rw [copyAndComplement, PMF.map_comp]
      rfl
    rw [h]
    exact entropy_graph_conditional _ _

/-- An independent fair observing bit, with the last coordinate copied from the first signal. -/
def copyingCounterexample : PMF (Bool × (Bool × Bool)) :=
  (productLaw fairCoin fairCoin).map fun yx => (yx.1, (yx.2, yx.2))

private theorem copyingCounterexample_first :
    copyingCounterexample.map Prod.fst = fairCoin := by
  rw [copyingCounterexample, PMF.map_comp]
  exact productLaw_fst fairCoin fairCoin

theorem copyingCounterexample_row (y : Bool) (hy : copyingCounterexample.map Prod.fst y ≠ 0) :
    conditionalRow copyingCounterexample y hy = fairCoin.map fun x => (x, x) := by
  have hy' : (productLaw fairCoin fairCoin).map Prod.fst y ≠ 0 := by
    rwa [productLaw_fst, ← copyingCounterexample_first]
  have hprod : conditionalRow (productLaw fairCoin fairCoin) y hy' = fairCoin := by
    have hpos : fairCoin y ≠ 0 := by rwa [productLaw_fst] at hy'
    ext b
    rw [conditionalRow_mass, productLaw_fst, productLaw_mass, mul_comm]
    exact ENNReal.mul_div_cancel_right hpos (fairCoin.apply_ne_top y)
  have hrow := conditionalRow_map_second (productLaw fairCoin fairCoin) (fun x => (x, x)) y hy'
  change conditionalRow copyingCounterexample y hy = _ at hrow
  rwa [hprod] at hrow

/-- Both consecutive pairs are independent, while the two outer coordinates have information one
bit and fail the conditional product condition in every observed group. -/
theorem copying_counterexample_values :
    mutualInformation (copyingCounterexample.map fun z => (z.2.1, z.2.2)) = 1 ∧
    mutualInformation (copyingCounterexample.map fun z => (z.1, z.2.1)) = 0 ∧
    mutualInformation (copyingCounterexample.map fun z => (z.1, z.2.2)) = 0 ∧
    ¬ FiniteMarkov copyingCounterexample := by
  have hYX : (copyingCounterexample.map fun z => (z.1, z.2.1)) = productLaw fairCoin fairCoin := by
    rw [copyingCounterexample, PMF.map_comp]
    exact PMF.map_id _
  have hYZ : (copyingCounterexample.map fun z => (z.1, z.2.2)) = productLaw fairCoin fairCoin := by
    rw [copyingCounterexample, PMF.map_comp]
    exact PMF.map_id _
  have hXZ : (copyingCounterexample.map fun z => (z.2.1, z.2.2)) = fairCoin.map fun x => (x, x) := by
    have h := PMF.map_comp Prod.snd (productLaw fairCoin fairCoin) (fun x => (x, x))
    rw [productLaw_snd] at h
    rw [copyingCounterexample, PMF.map_comp]
    exact h.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hXZ, mutualInformation_entropy_identity, copied_fair_coin_marginals.1,
      copied_fair_coin_marginals.2, independent_and_copied_coin_entropies.2.1, fairCoin_entropy]
    norm_num
  · rw [hYX, mutualInformation_productLaw_zero]
  · rw [hYZ, mutualInformation_productLaw_zero]
  · intro h
    have hy : copyingCounterexample.map Prod.fst false ≠ 0 := by
      rw [copyingCounterexample_first, fairCoin_mass]
      norm_num
    have hf := h false hy false false
    rw [copyingCounterexample_row, copied_fair_coin_joint_masses, if_pos rfl,
      copied_fair_coin_marginals.1, copied_fair_coin_marginals.2, fairCoin_mass] at hf
    have hr := congrArg ENNReal.toReal hf
    norm_num [ENNReal.toReal_mul] at hr

/-- The parity of two independent fair bits records their sum modulo two. -/
def parityObservation : PMF (Bool × (Bool × Bool)) :=
  (productLaw fairCoin fairCoin).map fun z => (Bool.xor z.1 z.2, z)

private theorem parityObservation_yx :
    (parityObservation.map fun z => (z.1, z.2.1)) = productLaw fairCoin fairCoin := by
  classical
  ext ab
  rcases ab with ⟨a, b⟩
  rw [parityObservation, PMF.map_comp, PMF.map_apply _ _ _, tsum_fintype, Fintype.sum_prod_type]
  cases a <;> cases b <;> simp [productLaw_mass, fairCoin_mass, Bool.xor]

/-- The parity example has zero unconditional mutual informations and one bit of conditional
mutual information. It obeys the numerical inequality without satisfying the Markov condition. -/
theorem parity_counterexample_values :
    mutualInformation (parityObservation.map fun z => (z.2.1, z.2.2)) = 0 ∧
    mutualInformation (parityObservation.map fun z => (z.2.1, z.1)) = 0 ∧
    conditionalMutualInformation parityObservation = 1 ∧
    mutualInformation (parityObservation.map fun z => (z.2.1, z.2.2)) ≤
      mutualInformation (parityObservation.map fun z => (z.2.1, z.1)) ∧
    ¬ FiniteMarkov parityObservation := by
  have hxz : (parityObservation.map fun z => (z.2.1, z.2.2)) = productLaw fairCoin fairCoin := by
    rw [parityObservation, PMF.map_comp]
    exact PMF.map_id _
  have hXY : parityObservation.map (fun z => (z.2.1, z.1)) =
      (parityObservation.map fun z => (z.1, z.2.1)).map Prod.swap :=
    (PMF.map_comp (fun z => (z.1, z.2.1)) parityObservation Prod.swap).symm
  have h1 : mutualInformation (parityObservation.map fun z => (z.2.1, z.2.2)) = 0 := by
    rw [hxz, mutualInformation_productLaw_zero]
  have h2 : mutualInformation (parityObservation.map fun z => (z.2.1, z.1)) = 0 := by
    rw [hXY, mutualInformation_swap, parityObservation_yx, mutualInformation_productLaw_zero]
  have hRecover : conditionalEntropy (parityObservation.map fun z => ((z.1, z.2.2), z.2.1)) = 0 := by
    apply (conditionalEntropy_eq_zero_iff_function _).mpr
    refine ⟨fun yz => Bool.xor yz.1 yz.2, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr ?_⟩
    rw [parityObservation, PMF.map_comp, PMF.support_map]
    rintro _ ⟨⟨a, b⟩, _, rfl⟩
    cases a <;> cases b <;> decide
  have hc : conditionalMutualInformation parityObservation = 1 := by
    rw [conditionalMutualInformation_eq_entropy_sub, parityObservation_yx, conditionalEntropy_productLaw,
      fairCoin_entropy, hRecover, sub_zero]
  refine ⟨h1, h2, hc, by rw [h1, h2], ?_⟩
  intro h
  have h0 := (conditionalMutualInformation_eq_zero_iff_markov _).mpr h
  linarith

end

end MathLibrary.InformationTheory
