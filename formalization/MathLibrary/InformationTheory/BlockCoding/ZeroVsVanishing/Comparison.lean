import MathLibrary.InformationTheory.BlockCoding.RandomCoding.Achievability
import MathLibrary.InformationTheory.BlockCoding.Examples.Templates

/-!
# Zero distortion at a fixed length and distortion tending to zero
-/

open scoped BigOperators ENNReal NNReal
open Filter Topology

namespace MathLibrary.InformationTheory.BlockCoding

open PrefixCoding.ArithmeticCoding RateDistortion

noncomputable section

private theorem quarter_parameter_le_one : (1 / 4 : ℝ≥0) ≤ 1 := by
  exact_mod_cast (show (1 / 4 : ℝ) ≤ 1 by norm_num)

/-- An independent binary source with true-letter probability one quarter. -/
def quarterSource : PMF Bool := PMF.bernoulli (1 / 4 : ℝ≥0) quarter_parameter_le_one

private theorem quarterSource_true : (quarterSource true).toReal = 1 / 4 := by
  simpa only [quarterSource, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
    bernoulli_true_mass (1 / 4 : ℝ≥0) quarter_parameter_le_one

theorem quarterSource_word_pos (n : ℕ) (x : Fin n → Bool) : 0 < (iidLaw quarterSource n x).toReal := by
  rw [iidLaw_mass_real]
  refine Finset.prod_pos fun i _ => ?_
  cases x i
  · rw [bool_false_mass, quarterSource_true]
    norm_num
  · norm_num [quarterSource_true]

private theorem hamming_nonneg (x y : Bool) : 0 ≤ hamming x y := by
  unfold hamming
  split <;> norm_num

private theorem word_hamming_nonneg {n : ℕ} (x y : Fin n → Bool) : 0 ≤ wordDistortion hamming x y :=
  div_nonneg (Finset.sum_nonneg (fun i _ => hamming_nonneg (x i) (y i))) (Nat.cast_nonneg n)

theorem quarter_distortion_nonneg {n M : ℕ} (C : Code Bool Bool n M) :
    0 ≤ C.expectedDistortion quarterSource hamming :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (word_hamming_nonneg _ _))

theorem quarterSource_zero_forces_exact {n M : ℕ} (hn : 0 < n) (C : Code Bool Bool n M)
    (hzero : C.expectedDistortion quarterSource hamming = 0) :
    ∀ x, C.reconstruct x = x := by
  intro x
  have hterm : (iidLaw quarterSource n x).toReal * wordDistortion hamming x (C.reconstruct x) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => mul_nonneg ENNReal.toReal_nonneg
      (word_hamming_nonneg w (C.reconstruct w)))).mp hzero x (Finset.mem_univ x)
  have hword : wordDistortion hamming x (C.reconstruct x) = 0 :=
    (mul_eq_zero.mp hterm).resolve_left (quarterSource_word_pos n x).ne'
  have hsum : (∑ i, hamming (x i) (C.reconstruct x i)) = 0 :=
    (div_eq_zero_iff.mp hword).resolve_right (Nat.cast_ne_zero.mpr hn.ne')
  funext i
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hamming_nonneg (x j)
    (C.reconstruct x j))).mp hsum i (Finset.mem_univ i)
  by_contra hne
  norm_num [hamming, Ne.symm hne] at hz

theorem quarterSource_zero_minimum (n : ℕ) (hn : 0 < n) :
    (∃ C : Code Bool Bool n (2 ^ n), C.expectedDistortion quarterSource hamming = 0) ∧
      ∀ (M : ℕ) (C : Code Bool Bool n M), C.expectedDistortion quarterSource hamming = 0 → 2 ^ n ≤ M := by
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  constructor
  · let e := Fintype.equivFinOfCardEq hcard
    let C : Code Bool Bool n (2 ^ n) := ⟨e, e.symm⟩
    have hC (x : Fin n → Bool) : C.reconstruct x = x := e.symm_apply_apply x
    exact ⟨C, by simp [Code.expectedDistortion, hC, wordDistortion, hamming]⟩
  · intro M C hzero
    have hinj : Function.Injective C.encode := by
      intro x y hxy
      have hdecode := congrArg C.decode hxy
      change C.reconstruct x = C.reconstruct y at hdecode
      simpa only [quarterSource_zero_forces_exact hn C hzero] using hdecode
    simpa only [hcard, Fintype.card_fin] using Fintype.card_le_of_injective C.encode hinj

private theorem entropy_bits_continuous : Continuous binaryEntropyBits :=
  Real.binEntropy_continuous.div_const (Real.log 2)

private theorem quarterRate_small_loss {n M : ℕ} (hn : 0 < n) (C : Code Bool Bool n M)
    (hsmall : C.expectedDistortion quarterSource hamming ≤ 1 / 4) :
    binaryEntropyBits (1 / 4) - binaryEntropyBits (C.expectedDistortion quarterSource hamming) ≤
      indexRate n M := by
  have hloss := quarter_distortion_nonneg C
  have hfilter := (finite_block_converse_budget C quarterSource hamming hn le_rfl).2
  have hq := quarter_parameter_le_one
  change (binaryRateDistortion (1 / 4 : ℝ≥0) hq (C.expectedDistortion quarterSource hamming)).toReal ≤ _ at hfilter
  have hD : C.expectedDistortion quarterSource hamming ≤ binaryThreshold ((1 / 4 : ℝ≥0) : ℝ) := by
    norm_num [binaryThreshold]
    exact hsmall
  have he := (binary_hamming_rate_distortion (1 / 4 : ℝ≥0) hq hloss).2.2
  rw [he, if_pos hD] at hfilter
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hfilter

private theorem lower_envelope_at_zero (loss : ℕ → ℝ) (hLoss : Tendsto loss atTop (𝓝 0)) :
    Tendsto (fun k => binaryEntropyBits (1 / 4) - binaryEntropyBits (loss k)) atTop
      (𝓝 (binaryEntropyBits (1 / 4))) := by
  have hzero : binaryEntropyBits 0 = 0 := by simp [binaryEntropyBits]
  simpa only [hzero, sub_zero] using
    (entropy_bits_continuous.continuousAt.tendsto.comp hLoss).const_sub (binaryEntropyBits (1 / 4))

theorem quarterSource_vanishing_converse (L M : ℕ → ℕ) (C : ∀ k, Code Bool Bool (L k) (M k))
    (hL : ∀ k, 0 < L k) (hLoss : Tendsto (fun k => (C k).expectedDistortion quarterSource hamming) atTop (𝓝 0))
    (r : ℝ) (hRate : Tendsto (fun k => indexRate (L k) (M k)) atTop (𝓝 r)) :
    binaryEntropyBits (1 / 4) ≤ r := by
  refine le_of_tendsto_of_tendsto (lower_envelope_at_zero _ hLoss) hRate ?_
  filter_upwards [hLoss.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))] with k hk
  exact quarterRate_small_loss (hL k) (C k) hk.le

private theorem quarter_identity_test_channel :
    channelDistortion quarterSource hamming (fun x => PMF.pure x) = 0 ∧
      mutualInformation (channelJoint quarterSource (fun x => PMF.pure x)) = binaryEntropyBits (1 / 4) := by
  constructor
  · rw [channelDistortion_deterministic quarterSource hamming (fun x => x)]
    simp [hamming]
  · rw [channel_mutualInformation_rows]
    have hout : quarterSource.bind (fun x => PMF.pure x) = quarterSource := PMF.bind_pure quarterSource
    have hrow (x : Bool) : entropy (PMF.pure x) = 0 :=
      (entropy_eq_zero_iff _).2 ⟨x, PMF.pure_apply_self x⟩
    have hEnt : entropy quarterSource = binaryEntropyBits (1 / 4) := by
      rw [entropy_bool_true_mass, quarterSource_true]
    simp [hout, hrow, hEnt]

theorem quarterSource_vanishing_attains :
    ∃ (L M : ℕ → ℕ) (C : ∀ k, Code Bool Bool (L k) (M k)),
      (∀ k, k + 1 ≤ L k) ∧
      Tendsto (fun k => (C k).expectedDistortion quarterSource hamming) atTop (𝓝 0) ∧
      Tendsto (fun k => indexRate (L k) (M k)) atTop (𝓝 (binaryEntropyBits (1 / 4))) := by
  let slack (k : ℕ) : ℝ := 1 / (k + 1 : ℕ)
  have hs (k : ℕ) : 0 < slack k := by
    dsimp [slack]
    positivity
  have hSlack : Tendsto slack atTop (𝓝 0) := by
    exact (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hIdentity := quarter_identity_test_channel
  have hcodes (k : ℕ) : ∃ (n m : ℕ) (C : Code Bool Bool n m), k + 1 ≤ n ∧
      indexRate n m ≤ binaryEntropyBits (1 / 4) + slack k ∧
      C.expectedDistortion quarterSource hamming ≤ slack k := by
    obtain ⟨N,hN⟩ := lossy_block_achievability quarterSource hamming (fun x => PMF.pure x)
      hamming_nonneg (slack k) (hs k)
    let n := max N (k + 1)
    obtain ⟨_,m,C,_,hr,hD⟩ := hN n (le_max_left _ _)
    exact ⟨n,m,C,le_max_right _ _, by simpa only [hIdentity.2] using hr,
      by simpa only [hIdentity.1, zero_add] using hD⟩
  choose L M C hL hUpper hDist using hcodes
  have hLoss : Tendsto (fun k => (C k).expectedDistortion quarterSource hamming) atTop (𝓝 0) :=
    squeeze_zero (fun k => quarter_distortion_nonneg (C k)) hDist hSlack
  refine ⟨L,M,C,hL,hLoss, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro a ha
    have hLower := lower_envelope_at_zero _ hLoss
    filter_upwards [hLower.eventually (lt_mem_nhds ha),
      hLoss.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))] with k hk hkD
    exact hk.trans_le (quarterRate_small_loss ((Nat.zero_lt_succ k).trans_le (hL k)) (C k) hkD.le)
  · intro b hb
    have hC : Tendsto (fun k => binaryEntropyBits (1 / 4) + slack k) atTop
        (𝓝 (binaryEntropyBits (1 / 4))) := by simpa only [add_zero] using hSlack.const_add _
    filter_upwards [hC.eventually (gt_mem_nhds hb)] with k hk
    exact (hUpper k).trans_lt hk

theorem quarterEntropy_rounds :
    (81125 / 100000 : ℝ) < binaryEntropyBits (1 / 4) ∧
      binaryEntropyBits (1 / 4) < (81135 / 100000 : ℝ) := by
  have hlo := fair_quarter_rate_rounds.1
  have hhi := fair_quarter_rate_rounds.2
  rw [fair_quarter_rate_exact] at hlo hhi
  constructor <;> linarith

/-- Math Workspace anchor: #h-9c21ef727e28a3db

The exact-zero minimum and both sides of the limiting-rate claim are stated
for the same quarter Bernoulli source and Hamming distortion.
-/
theorem quarterSource_zero_vs_vanishing_exercise :
    (∀ n : ℕ, 0 < n →
      (∃ C : Code Bool Bool n (2 ^ n), C.expectedDistortion quarterSource hamming = 0) ∧
        ∀ (M : ℕ) (C : Code Bool Bool n M), C.expectedDistortion quarterSource hamming = 0 → 2 ^ n ≤ M) ∧
    (∀ (L M : ℕ → ℕ) (C : ∀ k, Code Bool Bool (L k) (M k)), (∀ k, 0 < L k) →
      Tendsto (fun k => (C k).expectedDistortion quarterSource hamming) atTop (𝓝 0) →
      ∀ r : ℝ, Tendsto (fun k => indexRate (L k) (M k)) atTop (𝓝 r) → binaryEntropyBits (1 / 4) ≤ r) ∧
    (∃ (L M : ℕ → ℕ) (C : ∀ k, Code Bool Bool (L k) (M k)),
      (∀ k, k + 1 ≤ L k) ∧
      Tendsto (fun k => (C k).expectedDistortion quarterSource hamming) atTop (𝓝 0) ∧
      Tendsto (fun k => indexRate (L k) (M k)) atTop (𝓝 (binaryEntropyBits (1 / 4)))) ∧
    ((81125 / 100000 : ℝ) < binaryEntropyBits (1 / 4) ∧
      binaryEntropyBits (1 / 4) < (81135 / 100000 : ℝ)) :=
  ⟨quarterSource_zero_minimum, quarterSource_vanishing_converse, quarterSource_vanishing_attains,
    quarterEntropy_rounds⟩

end

end MathLibrary.InformationTheory.BlockCoding
