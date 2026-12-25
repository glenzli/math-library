import MathLibrary.InformationTheory.BernoulliChernoff
import Mathlib.Probability.ProbabilityMassFunction.Binomial
import Mathlib.Data.Finset.Powerset

/-! Count the success patterns of an independent Bernoulli record. -/

namespace MathLibrary.InformationTheory

open Set
open scoped BigOperators ENNReal NNReal

noncomputable section

private def successIndices {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = true)

private theorem bernoulliSuccesses_card_indices {n : ℕ} (x : Fin n → Bool) :
    bernoulliSuccesses x = (successIndices x).card := by
  rw [bernoulliSuccesses, successIndices, Finset.sum_boole]
  rfl

private theorem bernoulliSuccesses_le_count {n : ℕ} (x : Fin n → Bool) : bernoulliSuccesses x ≤ n := by
  rw [bernoulliSuccesses_card_indices]
  simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (successIndices x)

/-- A threshold lying above the preceding integer and at or below `k` gives exactly the integer
success-count event at `k`. -/
theorem bernoulliFrequency_integer_threshold (n : ℕ) (hn : 0 < n) (q : ℝ) (k : ℕ) (hk : 0 < k)
    (hlo : (k : ℝ) - 1 < (n : ℝ) * q) (hhi : (n : ℝ) * q ≤ (k : ℝ)) (x : Fin n → Bool) :
    q ≤ bernoulliFrequency x ↔ k ≤ bernoulliSuccesses x := by
  rw [bernoulliFrequency, Fintype.card_fin, le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm q]
  constructor
  · intro he
    by_contra hn'
    have hc : bernoulliSuccesses x ≤ k - 1 := by omega
    have hc' : (bernoulliSuccesses x : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hc
    rw [Nat.cast_sub (Nat.succ_le_of_lt hk), Nat.cast_one] at hc'
    exact (not_lt_of_ge (he.trans hc')) hlo
  · intro he
    exact hhi.trans (by exact_mod_cast he)

/-- The number of Boolean records with exactly `k` successes is `n.choose k`. -/
theorem bernoulliSuccesses_fiber_card (n k : ℕ) :
    (Finset.univ.filter (fun x : Fin n → Bool => bernoulliSuccesses x = k)).card = n.choose k := by
  classical
  have hc : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card = n.choose k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hc]
  refine Finset.card_bij (fun x _ => successIndices x) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (bernoulliSuccesses_card_indices x).symm.trans (Finset.mem_filter.mp hx).2⟩
  · intro x _ y _ he
    change successIndices x = successIndices y at he
    funext i
    have h : x i = true ↔ y i = true := by
      calc
        _ ↔ i ∈ successIndices x := by simp [successIndices]
        _ ↔ i ∈ successIndices y := by rw [he]
        _ ↔ _ := by simp [successIndices]
    cases hx : x i <;> cases hy : y i <;> simp_all
  · intro A hA
    let x : Fin n → Bool := fun i => decide (i ∈ A)
    have hx : successIndices x = A := by
      ext i
      simp [successIndices, x]
    have hk : bernoulliSuccesses x = k := (bernoulliSuccesses_card_indices x).trans
      (hx ▸ (Finset.mem_powersetCard.mp hA).2)
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, hx⟩

/-- A pattern's mass depends only on its success count. -/
theorem independentBernoulliLaw_mass_by_count (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (x : Fin n → Bool) :
    independentBernoulliLaw n p hp x =
      (p : ℝ≥0∞) ^ bernoulliSuccesses x * ((1 - p : ℝ≥0) : ℝ≥0∞) ^ (n - bernoulliSuccesses x) := by
  classical
  rw [independentBernoulliLaw_mass, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => x i = true)]
  let yes := Finset.univ.filter (fun i => x i = true)
  let no := Finset.univ.filter (fun i => x i ≠ true)
  have hy : (∏ i ∈ yes, PMF.bernoulli p hp (x i)) = (p : ℝ≥0∞) ^ yes.card := by
    refine Finset.prod_eq_pow_card fun i hi => ?_
    have h : x i = true := (Finset.mem_filter.mp hi).2
    simp [h]
  have hn : (∏ i ∈ no, PMF.bernoulli p hp (x i)) = ((1 - p : ℝ≥0) : ℝ≥0∞) ^ no.card := by
    refine Finset.prod_eq_pow_card fun i hi => ?_
    have h : x i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
    simp [h]
  have hcard : yes.card + no.card = n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) fun i => x i = true
  change (∏ i ∈ yes, PMF.bernoulli p hp (x i)) * (∏ i ∈ no, PMF.bernoulli p hp (x i)) = _
  have hyes : yes.card = bernoulliSuccesses x := (bernoulliSuccesses_card_indices x).symm
  have hno : no.card = n - bernoulliSuccesses x := by omega
  rw [hy, hn, hyes, hno]

private def countIndex (n : ℕ) (x : Fin n → Bool) : Fin (n + 1) :=
  ⟨bernoulliSuccesses x, Nat.lt_succ_of_le (bernoulliSuccesses_le_count x)⟩

/-- The success count pushforward is Mathlib's binomial PMF. -/
theorem independentBernoulliLaw_count_binomial (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    (independentBernoulliLaw n p hp).map (countIndex n) = PMF.binomial p hp n := by
  classical
  apply PMF.ext
  intro k
  have he (x : Fin n → Bool) : k = countIndex n x ↔ bernoulliSuccesses x = k.val := by
    rw [Fin.ext_iff]
    exact eq_comm
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [he, ← Finset.sum_filter]
  rw [PMF.binomial_apply, Fin.val_last]
  calc
    _ = ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => bernoulliSuccesses x = k.val),
      (p : ℝ≥0∞) ^ k.val * ((1 - p : ℝ≥0) : ℝ≥0∞) ^ (n - k.val) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [independentBernoulliLaw_mass_by_count, (Finset.mem_filter.mp hx).2]
    _ = _ := by simp [Finset.sum_const, bernoulliSuccesses_fiber_card, nsmul_eq_mul, mul_comm, mul_left_comm]

/-- An integer upper tail is the finite binomial sum of its success-count cells. -/
theorem independentBernoulliLaw_integer_tail (n k : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    ((independentBernoulliLaw n p hp).toOuterMeasure {x | k ≤ bernoulliSuccesses x}).toReal =
      ∑ i : Fin (n + 1), if k ≤ i.val then (p : ℝ) ^ i.val * (1 - (p : ℝ)) ^ (n - i.val) *
        (n.choose i.val : ℝ) else 0 := by
  have hm : ((independentBernoulliLaw n p hp).map (countIndex n)).toOuterMeasure
      {i | k ≤ i.val} = (independentBernoulliLaw n p hp).toOuterMeasure {x | k ≤ bernoulliSuccesses x} := by
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [← hm, independentBernoulliLaw_count_binomial, PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : k ≤ i.val
    · have hcomp : (1 - (p : ℝ≥0∞)).toReal = 1 - (p : ℝ) := by
        rw [← ENNReal.coe_one, ← ENNReal.coe_sub, ENNReal.coe_toReal, NNReal.coe_sub hp, NNReal.coe_one]
      rw [Set.indicator_of_mem (show i ∈ {i | k ≤ i.val} from h), if_pos h, PMF.binomial_apply,
        Fin.val_last, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.coe_toReal, hcomp, ENNReal.toReal_natCast]
    · simp only [Set.indicator_of_notMem (show i ∉ {i | k ≤ i.val} from h), if_neg h, ENNReal.toReal_zero]
  · intro i _
    by_cases hi : i ∈ {i : Fin (n + 1) | k ≤ i.val}
    · rw [Set.indicator_of_mem hi]
      exact (PMF.binomial p hp n).apply_ne_top i
    · rw [Set.indicator_of_notMem hi]
      exact ENNReal.zero_ne_top

end

end MathLibrary.InformationTheory
