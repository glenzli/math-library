import MathLibrary.Probability.SufficientStatistics.FiniteCriterion
import MathLibrary.Probability.BernoulliTailBounds

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace MathLibrary.Probability.SufficientStatistics

open MathLibrary.Probability.DiscreteDistributions

noncomputable section

/-- The parameter includes the two deterministic boundary trials. -/
abbrev BernoulliParameter := {p : ℝ≥0 // p ≤ 1}

/-- The PMF is obtained from the actual ordered product of the Bernoulli trial laws. -/
def bernoulliRecord (n : ℕ) (p : BernoulliParameter) : PMF (Fin n → Bool) :=
  (tossRecordLaw p.property n).toPMF

@[simp] theorem bernoulliRecord_toMeasure (n : ℕ) (p : BernoulliParameter) :
    (bernoulliRecord n p).toMeasure = tossRecordLaw p.property n := Measure.toPMF_toMeasure _

theorem bernoulliRecord_mass {n : ℕ} (p : BernoulliParameter) (w : Fin n → Bool) :
    mass (bernoulliRecord n p) w =
      (p.val : ℝ) ^ (successCount w : ℕ) * (1 - (p.val : ℝ)) ^ (n - (successCount w : ℕ)) := by
  change (tossRecordLaw p.property n).real {w} = _
  rw [tossRecordLaw_atom, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hCard : (Finset.univ.filter fun i ↦ w i = true).card +
      (Finset.univ.filter fun i ↦ w i ≠ true).card = n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i ↦ w i = true))
  have hFail : (Finset.univ.filter fun i ↦ w i ≠ true).card = n - (successCount w : ℕ) := by
    change _ = n - (Finset.univ.filter fun i ↦ w i = true).card
    omega
  rw [hFail]
  rfl

/-- A fixed record carries the same likelihood as every record with the same count. -/
theorem bernoulli_successCount_sufficient (n : ℕ) :
    Sufficient (bernoulliRecord n) (successCount (n := n)) := by
  apply (sufficient_iff_factorizes _ _).mpr
  refine ⟨fun _ ↦ 1, fun p s ↦ (p.val : ℝ) ^ (s : ℕ) * (1 - (p.val : ℝ)) ^ (n - (s : ℕ)),
    fun _ ↦ zero_le_one, ?_, ?_⟩
  · intro p s
    have hp : (p.val : ℝ) ≤ 1 := by exact_mod_cast p.property
    exact mul_nonneg (pow_nonneg p.val.coe_nonneg _) (pow_nonneg (sub_nonneg.mpr hp) _)
  · intro p w
    rw [mul_one, bernoulliRecord_mass]

theorem bernoulliRecord_map_count (n : ℕ) (p : BernoulliParameter) :
    (bernoulliRecord n p).map successCount = PMF.binomial p.val p.property n := by
  apply PMF.toMeasure_injective
  rw [← PMF.toMeasure_map _ _ Measurable.of_discrete, bernoulliRecord_toMeasure]
  exact bernoulli_product_map_successCount p.property n

/-- Exact binomial probabilities hold on the actual product experiment, including the endpoints. -/
theorem bernoulli_fiber_mass {n : ℕ} (p : BernoulliParameter) (s : Fin (n+1)) :
    fiberMass (bernoulliRecord n p) successCount s =
      (n.choose s : ℝ) * ((p.val : ℝ) ^ (s : ℕ) * (1 - (p.val : ℝ)) ^ (n - (s : ℕ))) := by
  have hp : (p.val : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_coe.mpr p.property
  rw [fiberMass_eq_map, bernoulliRecord_map_count, PMF.binomial_apply, Fin.val_last,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le hp ENNReal.coe_ne_top]
  simp only [ENNReal.coe_toReal, ENNReal.toReal_one, ENNReal.toReal_natCast]
  ring

theorem bernoulli_fiber_mass_pos {n : ℕ} (p : BernoulliParameter) (hp : 0 < p.val)
    (hq : p.val < 1) (s : Fin (n+1)) : 0 < fiberMass (bernoulliRecord n p) successCount s := by
  rw [bernoulli_fiber_mass]
  have hb : 0 < n.choose (s : ℕ) := Nat.choose_pos (Nat.lt_succ_iff.mp s.isLt)
  have hpr : 0 < (p.val : ℝ) := by exact_mod_cast hp
  have hqr : (p.val : ℝ) < 1 := by exact_mod_cast hq
  exact mul_pos (Nat.cast_pos.mpr hb) (mul_pos (pow_pos hpr _) (pow_pos (sub_pos.mpr hqr) _))

/-- The number of actual ordered Boolean records at count `s` is `n.choose s`. -/
theorem bernoulli_fiber_card {n : ℕ} (s : Fin (n+1)) :
    (fiber (successCount (n := n)) s).card = n.choose (s : ℕ) := by
  let p : BernoulliParameter := ⟨(1/2 : ℝ≥0),by norm_num⟩
  let w : ℝ := (p.val : ℝ)^(s : ℕ) * (1-(p.val : ℝ))^(n-(s : ℕ))
  have hMass := bernoulli_fiber_mass p s
  change fiberMass (bernoulliRecord n p) successCount s = (n.choose (s : ℕ) : ℝ) * w at hMass
  have hSum : fiberMass (bernoulliRecord n p) successCount s =
      ((fiber (successCount (n := n)) s).card : ℝ) * w := by
    rw [fiberMass]
    calc
      _ = ∑ _x ∈ fiber (successCount (n := n)) s, w := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [bernoulliRecord_mass, (mem_fiber _ _ _).mp hx]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hPos := bernoulli_fiber_mass_pos p (by norm_num [p]) (by norm_num [p]) s
  rw [hMass] at hPos
  have hEq := mul_right_cancel₀ (right_ne_zero_of_mul hPos.ne') (hSum.symm.trans hMass)
  exact_mod_cast hEq

/-- Each record in a possible count group has the same conditional probability.
At a deterministic parameter the only possible group has binomial multiplicity one. -/
theorem bernoulli_conditional_record {n : ℕ} (p : BernoulliParameter) (w : Fin n → Bool)
    (hw : 0 < fiberMass (bernoulliRecord n p) successCount (successCount w)) :
    (ProbabilityTheory.cond (bernoulliRecord n p).toMeasure
      {y | successCount y = successCount w}).real {w} = 1 / (n.choose (successCount w) : ℝ) := by
  rw [conditional_fiber_singleton _ _ rfl, bernoulliRecord_mass, bernoulli_fiber_mass]
  have hc : (n.choose (successCount w) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.mp (successCount w).isLt)).ne'
  rw [bernoulli_fiber_mass] at hw
  have hpq : ((p.val : ℝ) ^ (successCount w : ℕ) *
      (1 - (p.val : ℝ)) ^ (n - (successCount w : ℕ))) ≠ 0 := right_ne_zero_of_mul hw.ne'
  field_simp
  exact div_self hpq

end
end MathLibrary.Probability.SufficientStatistics
