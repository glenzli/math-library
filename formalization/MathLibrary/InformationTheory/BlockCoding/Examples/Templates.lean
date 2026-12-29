import MathLibrary.InformationTheory.BlockCoding.Examples.IndexBudget

/-!
# A constant template and two nearest-neighbor templates
-/

open scoped BigOperators ENNReal NNReal

namespace MathLibrary.InformationTheory.BlockCoding

open PrefixCoding.ArithmeticCoding RateDistortion

noncomputable section

/-- The only available reproduction is the all-zero word. -/
def zeroTemplate (n : ℕ) : Code Bool Bool n 1 := ⟨fun _ => 0, fun _ _ => false⟩

def tenthSource : PMF Bool :=
  PMF.bernoulli (1 / 10 : ℝ≥0) (by rw [← NNReal.coe_le_one]; norm_num)

private theorem tenth_true : (tenthSource true).toReal = 1 / 10 := by
  norm_num [tenthSource, bernoulli_true_mass]

theorem zero_template_word_distortion {n : ℕ} (x : Fin n → Bool) :
    wordDistortion hamming x ((zeroTemplate n).reconstruct x) =
      (∑ i, if x i then (1 : ℝ) else 0) / n := by
  unfold wordDistortion
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> simp [zeroTemplate, Code.reconstruct, hamming]

theorem zero_template_expected_distortion (p : PMF Bool) {n : ℕ} (hn : 0 < n) :
    (zeroTemplate n).expectedDistortion p hamming = (p true).toReal := by
  have hpoint (i : Fin n) :
      jointDistortion hamming (coordinateJoint ((zeroTemplate n).joint p) i) = (p true).toReal := by
    rw [Code.coordinateDistortion_eq]
    change (∑ x, (iidLaw p n x).toReal * hamming (x i) false) = _
    have h := expect_map (iidLaw p n) (fun w => w i) (fun b => hamming b false)
    rw [iidLaw_map_eval] at h
    rw [← h, Fintype.sum_bool]
    simp [hamming]
  rw [Code.expectedDistortion_coordinates]
  simp only [hpoint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')

theorem zero_template_word_le_one {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    wordDistortion hamming x ((zeroTemplate n).reconstruct x) ≤ 1 := by
  rw [zero_template_word_distortion]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
  have h : (∑ i : Fin n, if x i then (1 : ℝ) else 0) ≤ ∑ _i : Fin n, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => by split <;> norm_num
  simpa using h

theorem zero_template_worst_iff {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    wordDistortion hamming x ((zeroTemplate n).reconstruct x) = 1 ↔ x = fun _ => true := by
  rw [zero_template_word_distortion]
  constructor
  · intro h
    funext i
    cases hi : x i
    · exfalso
      have hlt : (∑ j : Fin n, if x j then (1 : ℝ) else 0) < ∑ _j : Fin n, (1 : ℝ) := by
        refine Finset.sum_lt_sum (fun j _ => by split <;> norm_num) ⟨i, Finset.mem_univ _, ?_⟩
        simp [hi]
      have hb : (∑ j : Fin n, if x j then (1 : ℝ) else 0) < 1 * (n : ℝ) := by simpa using hlt
      exact ((div_lt_iff₀ (Nat.cast_pos.mpr hn)).mpr hb).ne h
    · rfl
  · intro hx
    rw [hx]
    simp [Nat.cast_ne_zero.mpr hn.ne']

theorem tenth_zero_template_worst_probability {n : ℕ} (hn : 0 < n) :
    (∑ x : Fin n → Bool,
      if wordDistortion hamming x ((zeroTemplate n).reconstruct x) = 1
      then (iidLaw tenthSource n x).toReal else 0) = (1 / 10 : ℝ) ^ n := by
  classical
  simp only [zero_template_worst_iff hn, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [iidLaw_mass_real]
  simp [tenth_true]

/-- Math Workspace anchor: #h-1d79c4f7907a5c3c

The constant reproducer has zero rate and mean distortion 1/10.
The all-ones word nevertheless has distortion one and positive mass.
-/
theorem tenth_zero_template_example {n : ℕ} (hn : 0 < n) :
    indexRate n 1 = 0 ∧ (zeroTemplate n).expectedDistortion tenthSource hamming = 1 / 10 ∧
      wordDistortion hamming (fun _ => true) ((zeroTemplate n).reconstruct (fun _ => true)) = 1 ∧
      0 < (iidLaw tenthSource n (fun _ => true)).toReal := by
  refine ⟨by simp [indexRate], (zero_template_expected_distortion tenthSource hn).trans tenth_true,
    (zero_template_worst_iff hn _).mpr rfl, ?_⟩
  rw [iidLaw_mass_real]
  exact Finset.prod_pos (fun _ _ => by rw [tenth_true]; norm_num)

/-- Math Workspace anchor: #h-3419e9051202c790

The maximum is attained precisely by the all-ones word, of probability
(1/10)^n. So the code does not meet a per-block strict half bound.
-/
theorem tenth_zero_template_exercise {n : ℕ} (hn : 0 < n) :
    (zeroTemplate n).expectedDistortion tenthSource hamming = 1 / 10 ∧
      (∀ x : Fin n → Bool, wordDistortion hamming x ((zeroTemplate n).reconstruct x) ≤ 1) ∧
      wordDistortion hamming (fun _ => true) ((zeroTemplate n).reconstruct (fun _ => true)) = 1 ∧
      (∑ x : Fin n → Bool,
        if wordDistortion hamming x ((zeroTemplate n).reconstruct x) = 1
        then (iidLaw tenthSource n x).toReal else 0) = (1 / 10 : ℝ) ^ n ∧
      0 < (1 / 10 : ℝ) ^ n ∧
      ¬(∀ x : Fin n → Bool, wordDistortion hamming x ((zeroTemplate n).reconstruct x) < 1 / 2) := by
  have h := tenth_zero_template_example hn
  refine ⟨h.2.1, zero_template_word_le_one hn, h.2.2.1,
    tenth_zero_template_worst_probability hn, by positivity, ?_⟩
  intro hall
  have hh := hall (fun _ => true)
  rw [h.2.2.1] at hh
  norm_num at hh

/-- The templates are 00 and 11. A tie is decided by the first input bit. -/
def pairTemplates : Code Bool Bool 2 2 :=
  ⟨fun x => if x 0 then 1 else 0, fun m _ => decide (m = 1)⟩

theorem pairTemplate_reconstruct (x : Fin 2 → Bool) : pairTemplates.reconstruct x = fun _ => x 0 := by
  funext i
  cases h : x 0 <;> simp [Code.reconstruct, pairTemplates, h]

theorem pairTemplate_loss (x : Fin 2 → Bool) :
    wordDistortion hamming x (pairTemplates.reconstruct x) = if x 0 = x 1 then 0 else 1 / 2 := by
  rw [pairTemplate_reconstruct, wordDistortion, Fin.sum_univ_two]
  cases hx : x 0 <;> cases hy : x 1 <;> norm_num [hamming, hx, hy]

theorem pairTemplate_nearest (x : Fin 2 → Bool) (m : Fin 2) :
    wordDistortion hamming x (pairTemplates.reconstruct x) ≤ wordDistortion hamming x (pairTemplates.decode m) := by
  rw [pairTemplate_loss, wordDistortion, Fin.sum_univ_two]
  fin_cases m <;> cases hx : x 0 <;> cases hy : x 1 <;> norm_num [hamming, pairTemplates, hx, hy]

theorem pairTemplate_expected_distortion :
    pairTemplates.expectedDistortion fairCoin hamming = 1 / 4 := by
  have hp (x : Fin 2 → Bool) : (iidLaw fairCoin 2 x).toReal = 1 / 4 := by
    rw [iidLaw_mass_real, Fin.prod_univ_two, fairCoin_mass, fairCoin_mass]
    norm_num [ENNReal.coe_toReal]
  simp only [Code.expectedDistortion, hp, pairTemplate_loss]
  have h := Fintype.sum_equiv (finTwoArrowEquiv Bool)
    (fun x : Fin 2 → Bool => (1 / 4 : ℝ) * if x 0 = x 1 then 0 else 1 / 2)
    (fun z : Bool × Bool => (1 / 4 : ℝ) * if z.1 = z.2 then 0 else 1 / 2) (fun _ => rfl)
  rw [h, Fintype.sum_prod_type]
  norm_num [Fintype.sum_bool]

theorem fair_quarter_rate_exact : fairHammingRate (1 / 4) = 1 - binaryEntropyBits (1 / 4) :=
  fairHammingRate_formula (by norm_num) (by norm_num)

set_option exponentiation.threshold 1550 in
/-- The rounding certificate uses bounds on log₂ 3 from integer powers. -/
theorem pairTemplate_gap_rounds :
    (311275 / 1000000 : ℝ) < indexRate 2 2 - fairHammingRate (1 / 4) ∧
      indexRate 2 2 - fairHammingRate (1 / 4) < (311285 / 1000000 : ℝ) := by
  have h₀ : (2 : ℝ) ^ 569 < 3 ^ 359 := by
    exact_mod_cast (show (2 : ℕ) ^ 569 < 3 ^ 359 by decide)
  have h₁ : (3 : ℝ) ^ 971 < 2 ^ 1539 := by
    exact_mod_cast (show (3 : ℕ) ^ 971 < 2 ^ 1539 by decide)
  have hlog₂ : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hl := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h₀
  have hr := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h₁
  simp only [Real.logb_pow, hlog₂, mul_one] at hl hr
  norm_num at hl hr
  have hEntropy : binaryEntropyBits (1 / 4) = entropy biasedCoin := by
    rw [biasedCoin, entropy_bernoulli]
    change binaryEntropyBits (1 / 4) = binaryEntropyBits (((3 / 4 : ℝ≥0) : ℝ))
    rw [show (1 / 4 : ℝ) = 1 - (((3 / 4 : ℝ≥0) : ℝ)) by norm_num,
      binaryEntropyBits, Real.binEntropy_one_sub]
    rfl
  have hIndex : indexRate 2 2 = 1 / 2 := by norm_num [indexRate, hlog₂]
  rw [hIndex, fair_quarter_rate_exact, hEntropy, binary_coin_entropies.2.1]
  norm_num
  constructor <;> linarith

theorem fair_quarter_rate_rounds :
    (188715 / 1000000 : ℝ) < fairHammingRate (1 / 4) ∧ fairHammingRate (1 / 4) < (188725 / 1000000 : ℝ) := by
  have h := pairTemplate_gap_rounds
  have hlog₂ : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hIndex : indexRate 2 2 = 1 / 2 := by norm_num [indexRate, hlog₂]
  rw [hIndex] at h
  constructor <;> linarith [h.1, h.2]

/-- Math Workspace anchor: #h-ff541c6b955ab853

Both templates are realized, the encoder is nearest neighbor, and the
rate and mean distortion are respectively one half and one quarter.
-/
theorem two_templates_exercise :
    (∀ x m, wordDistortion hamming x (pairTemplates.reconstruct x) ≤
      wordDistortion hamming x (pairTemplates.decode m)) ∧
    indexRate 2 2 = 1 / 2 ∧ pairTemplates.expectedDistortion fairCoin hamming = 1 / 4 ∧
    fairHammingRate (1 / 4) = 1 - binaryEntropyBits (1 / 4) ∧
    (311275 / 1000000 : ℝ) < indexRate 2 2 - fairHammingRate (1 / 4) ∧
    indexRate 2 2 - fairHammingRate (1 / 4) < (311285 / 1000000 : ℝ) := by
  have hlog₂ : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  exact ⟨pairTemplate_nearest, by norm_num [indexRate, hlog₂],
    pairTemplate_expected_distortion, fair_quarter_rate_exact, pairTemplate_gap_rounds⟩

end

end MathLibrary.InformationTheory.BlockCoding
