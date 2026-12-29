import MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding.Mismatch.Expectation
import Mathlib.Topology.Algebra.Order.Field

/-!
# Mismatched arithmetic coding on independent blocks
-/

open scoped BigOperators NNReal
open Filter Topology

namespace MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding

noncomputable section

variable {α : Type*} [Fintype α]

/-- The fixed-length independent product of a finite symbol distribution. -/
def iidLaw (p : PMF α) (n : ℕ) : PMF (Fin n → α) :=
  PMF.ofFintype (fun w => ∏ i, p (w i)) (by
    have hp : ∑ a, p a = 1 := by simpa only [tsum_fintype] using p.tsum_coe
    rw [← Fintype.sum_pow, hp, one_pow])

@[simp] theorem iidLaw_mass (p : PMF α) (n : ℕ) (w : Fin n → α) :
    iidLaw p n w = ∏ i, p (w i) := rfl

theorem iidLaw_mass_real (p : PMF α) (n : ℕ) (w : Fin n → α) :
    (iidLaw p n w).toReal = ∏ i, (p (w i)).toReal := by
  rw [iidLaw_mass, ENNReal.toReal_prod]

theorem iidLaw_support_mono (p q : PMF α) (h : p.support ⊆ q.support) (n : ℕ) :
    (iidLaw p n).support ⊆ (iidLaw q n).support := by
  intro w hw
  have hp := ((iidLaw p n).mem_support_iff w).mp hw
  apply ((iidLaw q n).mem_support_iff w).mpr
  rw [iidLaw_mass, Finset.prod_ne_zero_iff] at hp ⊢
  exact fun i hi => (q.mem_support_iff (w i)).mp (h ((p.mem_support_iff _).mpr (hp i hi)))

private theorem sum_product_with_one_coordinate (p : PMF α) (n : ℕ) (i : Fin n) (g : α → ℝ) :
    (∑ w : Fin n → α, (∏ j, (p (w j)).toReal) * g (w i)) =
      ∑ a, (p a).toReal * g a := by
  calc
    _ = ∑ w : Fin n → α, ∏ j, ((p (w j)).toReal * if j = i then g (w j) else 1) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
    _ = ∏ j : Fin n, ∑ a, ((p a).toReal * if j = i then g a else 1) :=
      (Fintype.prod_sum (κ := fun _ : Fin n => α)
        (fun j a => (p a).toReal * if j = i then g a else 1)).symm
    _ = ∏ j : Fin n, (if j = i then ∑ a, (p a).toReal * g a else 1) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · simp [hji]
      · simp [hji, sum_mass_toReal]
    _ = _ := Fintype.prod_ite_eq' _ _

/-- Independent products multiply the cross entropy per symbol by the block length. -/
theorem crossEntropyBits_iid (p q : PMF α) (hs : p.support ⊆ q.support) (n : ℕ) :
    crossEntropyBits (iidLaw p n) (iidLaw q n) = (n : ℝ) * crossEntropyBits p q := by
  simp only [crossEntropyBits_eq_logb_sum, iidLaw_mass_real]
  calc
    _ = ∑ w : Fin n → α, (∏ i, (p (w i)).toReal) * (∑ i, -Real.logb 2 (q (w i)).toReal) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hzero : (∏ i, (p (w i)).toReal) = 0
      · simp [hzero]
      · have hq (i : Fin n) (_ : i ∈ Finset.univ) : (q (w i)).toReal ≠ 0 := by
          have hp := (Finset.prod_ne_zero_iff.mp hzero) i (Finset.mem_univ _)
          have hps : p (w i) ≠ 0 := fun hh => hp (by simp [hh])
          have hqs := (q.mem_support_iff _).mp (hs ((p.mem_support_iff _).mpr hps))
          exact (ENNReal.toReal_pos hqs (q.apply_ne_top _)).ne'
        rw [Real.logb_prod Finset.univ _ hq, Finset.sum_neg_distrib]
    _ = ∑ i : Fin n, ∑ w : Fin n → α, (∏ j, (p (w j)).toReal) * (-Real.logb 2 (q (w i)).toReal) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ _ : Fin n, ∑ a, (p a).toReal * (-Real.logb 2 (q a).toReal) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact sum_product_with_one_coordinate p n i (fun a => -Real.logb 2 (q a).toReal)
    _ = _ := by simp [nsmul_eq_mul]

section Length

variable [Nonempty α] [LinearOrder α]

/-- Mean arithmetic bit length per source symbol for blocks of length n. -/
def iidMeanLength (p q : PMF α) (n : ℕ) : ℝ :=
  expectedBlockLength (iidLaw p n) (iidLaw q n) / n

/-- Math Workspace anchor: #h-53e5fa581aee4553

After dividing an independent block's mean length by its positive length,
the excess over one-symbol cross entropy is in [0,2/n).
-/
theorem iid_mean_length_bounds (p q : PMF α) (hs : p.support ⊆ q.support) {n : ℕ}
    (hn : 0 < n) :
    crossEntropyBits p q ≤ iidMeanLength p q n ∧
      iidMeanLength p q n < crossEntropyBits p q + 2 / (n : ℝ) := by
  have hb := expectedBlockLength_crossEntropy (iidLaw p n) (iidLaw q n)
    (iidLaw_support_mono p q hs n)
  rw [crossEntropyBits_iid p q hs n] at hb
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold iidMeanLength
  constructor
  · exact (le_div_iff₀ hpos).mpr (by simpa [mul_comm] using hb.1)
  · refine (div_lt_iff₀ hpos).mpr (hb.2.trans_eq ?_)
    field_simp

theorem iid_mean_length_entropy_add_kl (p q : PMF α) (hs : p.support ⊆ q.support) {n : ℕ}
    (hn : 0 < n) :
    entropy p + (klDivergence p q).toReal ≤ iidMeanLength p q n ∧
      iidMeanLength p q n < entropy p + (klDivergence p q).toReal + 2 / (n : ℝ) := by
  simpa only [crossEntropyBits_eq_entropy_add_kl p q hs] using iid_mean_length_bounds p q hs hn

theorem iid_mean_length_tendsto (p q : PMF α) (hs : p.support ⊆ q.support) :
    Tendsto (iidMeanLength p q) atTop (𝓝 (crossEntropyBits p q)) := by
  have hzero : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun n : ℕ => crossEntropyBits p q + 2 / (n : ℝ)) atTop
      (𝓝 (crossEntropyBits p q)) :=
    by simpa only [add_zero] using tendsto_const_nhds.add hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (iid_mean_length_bounds p q hs hn).1
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (iid_mean_length_bounds p q hs hn).2.le

end Length

/-- The fair binary source. -/
def fairBitLaw : PMF Bool := PMF.bernoulli (1 / 2 : ℝ≥0) (by
  rw [← NNReal.coe_le_one]
  norm_num)

/-- The model assigning probability 3/4 to zero and 1/4 to one. -/
def biasedBitLaw : PMF Bool := PMF.bernoulli (1 / 4 : ℝ≥0) (by
  rw [← NNReal.coe_le_one]
  norm_num)

private theorem fairBitMass (b : Bool) : (fairBitLaw b).toReal = 1 / 2 := by
  cases b <;> norm_num [fairBitLaw, PMF.bernoulli_apply, ENNReal.coe_toReal, NNReal.coe_sub_def]

private theorem biasedBitMassFalse : (biasedBitLaw false).toReal = 3 / 4 := by
  norm_num [biasedBitLaw, PMF.bernoulli_apply, ENNReal.coe_toReal, NNReal.coe_sub_def]

private theorem biasedBitMassTrue : (biasedBitLaw true).toReal = 1 / 4 := by
  norm_num [biasedBitLaw, PMF.bernoulli_apply, ENNReal.coe_toReal]

private theorem fair_support_le_biased : fairBitLaw.support ⊆ biasedBitLaw.support := by
  intro b _
  apply (biasedBitLaw.mem_support_iff b).mpr
  intro hz
  cases b
  · have hm := biasedBitMassFalse
    rw [hz, ENNReal.toReal_zero] at hm
    norm_num at hm
  · have hm := biasedBitMassTrue
    rw [hz, ENNReal.toReal_zero] at hm
    norm_num at hm

private theorem logb_two : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)

private theorem logb_four : Real.logb 2 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, logb_two]
  norm_num

private theorem logb_half : Real.logb 2 (1 / 2) = -1 := by
  rw [one_div, Real.logb_inv, logb_two]

private theorem crossEntropy_fair_biased :
    crossEntropyBits fairBitLaw biasedBitLaw = 2 - Real.logb 2 3 / 2 := by
  have h34 : Real.logb 2 (3 / 4) = Real.logb 2 3 - 2 := by
    rw [Real.logb_div (by norm_num) (by norm_num), logb_four]
  have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [crossEntropyBits_eq_logb_sum, hu]
  simp [fairBitMass, biasedBitMassFalse, biasedBitMassTrue, h34, logb_four]
  ring

private theorem crossEntropy_fair_fair : crossEntropyBits fairBitLaw fairBitLaw = 1 := by
  have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [crossEntropyBits_eq_logb_sum, hu]
  norm_num [fairBitMass, logb_half]

/-- Math Workspace anchor: #h-35f5ae446b48b186

The fair source encoded using the biased model has mean-rate limit
2 − (log₂ 3)/2. The remaining length error is in [0,2/n), and the
limiting excess over the properly matched model is exactly the KL divergence.
-/
theorem fair_biased_arithmetic :
    (∀ n : ℕ, 0 < n →
      2 - Real.logb 2 3 / 2 ≤ iidMeanLength fairBitLaw biasedBitLaw n ∧
      iidMeanLength fairBitLaw biasedBitLaw n < 2 - Real.logb 2 3 / 2 + 2 / (n : ℝ)) ∧
    Tendsto (iidMeanLength fairBitLaw biasedBitLaw) atTop (𝓝 (2 - Real.logb 2 3 / 2)) ∧
    Tendsto (iidMeanLength fairBitLaw fairBitLaw) atTop (𝓝 1) ∧
    (klDivergence fairBitLaw biasedBitLaw).toReal = 1 - Real.logb 2 3 / 2 := by
  have hself : fairBitLaw.support ⊆ fairBitLaw.support := fun _ h => h
  have hent : entropy fairBitLaw = 1 := by
    have hident := crossEntropyBits_eq_entropy_add_kl fairBitLaw fairBitLaw hself
    rw [crossEntropy_fair_fair, (klDivergence_eq_zero_iff _ _).mpr rfl, ENNReal.toReal_zero, add_zero]
      at hident
    exact hident.symm
  have hkl := crossEntropyBits_eq_entropy_add_kl fairBitLaw biasedBitLaw fair_support_le_biased
  rw [crossEntropy_fair_biased, hent] at hkl
  refine ⟨fun n hn => ?_, ?_, ?_, by linarith⟩
  · simpa only [crossEntropy_fair_biased] using
      iid_mean_length_bounds fairBitLaw biasedBitLaw fair_support_le_biased hn
  · simpa only [crossEntropy_fair_biased] using
      iid_mean_length_tendsto fairBitLaw biasedBitLaw fair_support_le_biased
  · simpa only [crossEntropy_fair_fair] using iid_mean_length_tendsto fairBitLaw fairBitLaw hself

set_option exponentiation.threshold 400 in
/-- Exact rational bounds certifying the four-decimal approximation 0.2075 bits. -/
theorem fair_biased_increment_rounds :
    (20745 / 100000 : ℝ) < 1 - Real.logb 2 3 / 2 ∧
      1 - Real.logb 2 3 / 2 < (20755 / 100000 : ℝ) := by
  have hA : (2 : ℝ) ^ 84 < (3 : ℝ) ^ 53 := by
    exact_mod_cast (show (2 : ℕ) ^ 84 < (3 : ℕ) ^ 53 by decide)
  have hB : (3 : ℝ) ^ 200 < (2 : ℝ) ^ 317 := by
    exact_mod_cast (show (3 : ℕ) ^ 200 < (2 : ℕ) ^ 317 by decide)
  have hlogA := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hA
  have hlogB := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hB
  simp only [Real.logb_pow, logb_two, mul_one] at hlogA hlogB
  norm_num at hlogA hlogB
  constructor <;> linarith

end

end MathLibrary.InformationTheory.PrefixCoding.ArithmeticCoding
