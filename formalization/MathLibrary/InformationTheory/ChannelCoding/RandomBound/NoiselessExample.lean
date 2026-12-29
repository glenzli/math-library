import MathLibrary.InformationTheory.ChannelCoding.RandomBound.RandomTable
import MathLibrary.InformationTheory.FiniteEntropyTables

/-!
# All distinct binary words and the random bound at unit rate
-/

open scoped BigOperators ENNReal NNReal
open Classical

namespace MathLibrary.InformationTheory.ChannelCoding

open BlockCoding PrefixCoding.ArithmeticCoding

noncomputable section

private def binaryWordIndex (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])

def fullBinaryCode (n : ℕ) : ChannelCode Bool Bool n (2 ^ n) :=
  ⟨(binaryWordIndex n).symm, binaryWordIndex n⟩

private theorem blockRows_identity {α : Type*} [Fintype α] {n : ℕ} (x : Fin n → α) :
    blockRows (fun v => PMF.pure v) x = PMF.pure x := by
  apply PMF.ext
  intro y
  by_cases h : y = x
  · subst y
    simp [blockRows_mass]
  · rw [PMF.pure_apply_of_ne _ _ h, blockRows_mass]
    have hne : ∃ i, y i ≠ x i := by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨i, hi⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    exact PMF.pure_apply_of_ne _ _ hi

private theorem fullBinaryCode_decodes (n : ℕ) (m : Fin (2 ^ n)) :
    (fullBinaryCode n).decode ((fullBinaryCode n).encode m) = m :=
  (binaryWordIndex n).apply_symm_apply m

theorem fullBinaryCode_zero_averageError (n : ℕ) :
    (fullBinaryCode n).averageError (fun b => PMF.pure b) = 0 := by
  rw [ChannelCode.averageError_eq_mean]
  have hzero (m : Fin (2 ^ n)) : (fullBinaryCode n).messageError (fun b => PMF.pure b) m = 0 := by
    rw [ChannelCode.messageError, ChannelCode.outputLaw, blockRows_identity,
      eventProb, PMF.toOuterMeasure_pure_apply]
    simp [fullBinaryCode_decodes]
  simp only [hzero, Finset.sum_const_zero, zero_div]

private theorem noiseless_fairDensity_one (b : Bool) :
    bitDensity fairCoin (fun v => PMF.pure v) b b = ((1 : ℝ) : WithBot ℝ) := by
  have hbind : fairCoin.bind (fun b => PMF.pure b) = fairCoin := PMF.bind_pure fairCoin
  rw [bitDensity, likelihoodRatio, hbind, PMF.pure_apply_self, ENNReal.toReal_one, fairCoin_mass]
  have hmass : (1 : ℝ) / (((1/2 : ℝ≥0) : ℝ≥0∞).toReal) = 2 := by norm_num
  rw [hmass, logLikelihood_pos _ (by norm_num), Real.logb_self_eq_one (by norm_num)]

private theorem noiseless_fairDensity_word (n : ℕ) (x : Fin n → Bool) :
    wordBitDensity fairCoin (fun v => PMF.pure v) x x = ((n : ℝ) : WithBot ℝ) := by
  simp only [wordBitDensity, noiseless_fairDensity_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← WithBot.coe_nsmul, nsmul_eq_mul, mul_one]

theorem noiseless_trueWordMiss (n : ℕ) (a : ℝ) :
    trueWordMiss fairCoin (fun b => PMF.pure b) n a = if (n : ℝ) ≤ a then 1 else 0 := by
  let A (x : Fin n → Bool) := {y | wordBitDensity fairCoin (fun b => PMF.pure b) x y ≤ (a : WithBot ℝ)}
  have hrow (x : Fin n → Bool) :
      eventProb (blockRows (fun b : Bool => PMF.pure b) x) (A x) = if (n : ℝ) ≤ a then 1 else 0 := by
    rw [blockRows_identity, eventProb, PMF.toOuterMeasure_pure_apply]
    simp only [A, Set.mem_setOf_eq, noiseless_fairDensity_word, WithBot.coe_le_coe]
    split <;> simp
  change eventProb (channelJoint (iidLaw fairCoin n) (blockRows (fun b : Bool => PMF.pure b)))
    {z | z.2 ∈ A z.1} = _
  rw [joint_event_probability_rows _ _ A]
  simp only [hrow, ← Finset.sum_mul, sum_mass_toReal, one_mul]

theorem iid_fair_binary_table_all_same_possible {n : ℕ} (Tword : Fin n → Bool) (M : ℕ) :
    0 < (iidLaw (iidLaw fairCoin n) M (fun _ => Tword)).toReal := by
  rw [iidLaw_mass_real]
  refine Finset.prod_pos fun i _ => ?_
  rw [iidLaw_mass_real]
  refine Finset.prod_pos fun j _ => ?_
  norm_num [fairCoin_mass]

/-- Math Workspace anchor: #h-2bdbbcf673b026a6

A bijective deterministic table has zero error even at the full binary
rate. At that rate the random-construction upper bound cannot approach zero.
-/
theorem noiseless_full_rate_exercise (n : ℕ) (hn : 0 < n) :
    (fullBinaryCode n).averageError (fun b => PMF.pure b) = 0 ∧
    ∀ a : ℝ,
      ((n : ℝ) ≤ a → 1 ≤ trueWordMiss fairCoin (fun b => PMF.pure b) n a +
        (((2 ^ n : ℕ) : ℝ) - 1) * (2 : ℝ) ^ (-a)) ∧
      (a < n → 1 - (2 : ℝ) ^ (-(n : ℝ)) < (((2 ^ n : ℕ) : ℝ) - 1) * (2 : ℝ) ^ (-a)) := by
  refine ⟨fullBinaryCode_zero_averageError n, fun a => ⟨?_, ?_⟩⟩
  · intro ha
    rw [noiseless_trueWordMiss, if_pos ha]
    have hp : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hp)) (by positivity))
  · intro ha
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hp : (1 : ℝ) < 2 ^ (n : ℝ) := Real.one_lt_rpow (by norm_num) hnR
    have hor : (2 : ℝ) ^ (-(n : ℝ)) < 2 ^ (-a) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg ha)
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    calc
      _ = ((2 : ℝ) ^ (n : ℝ) - 1) * 2 ^ (-(n : ℝ)) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        have hpos := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (n : ℝ)
        field_simp
      _ < _ := mul_lt_mul_of_pos_left hor (sub_pos.mpr hp)

end

end MathLibrary.InformationTheory.ChannelCoding
