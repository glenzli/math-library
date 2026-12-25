import MathLibrary.InformationTheory.FiniteBernoulliSample

/-! Relative-entropy form of the exact finite Bernoulli Chernoff bound. -/

namespace MathLibrary.InformationTheory

open ProbabilityTheory Set
open scoped ENNReal NNReal

noncomputable section

local instance bernoulliChernoffDiscreteSpace (α : Type*) : MeasurableSpace α := ⊤

/-- The natural exponential Chernoff bound, assigning zero when the divergence is infinite. -/
def bernoulliChernoffBound (n : ℕ) (q p : ℝ≥0) (hq : q ≤ 1) (hp : p ≤ 1) : ℝ :=
  let d := bernoulliRelativeEntropy q p hq hp
  if d = ∞ then 0 else Real.exp (-(n : ℝ) * d.toReal)

/-- The all-success threshold has exponentiated bound exactly `p^n`, including both boundary
references. -/
theorem bernoulliChernoffBound_at_one (n : ℕ) (hn : 0 < n) (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliChernoffBound n 1 p le_rfl hp = (p : ℝ) ^ n := by
  by_cases h₀ : p = 0
  · subst p
    have hd := bernoulliRelativeEntropy_zero_reference 1 le_rfl (by norm_num)
    simp [bernoulliChernoffBound, hd, (ne_of_gt hn)]
  by_cases h₁ : p = 1
  · subst p
    have hd := (bernoulliRelativeEntropy_eq_zero_iff 1 1 le_rfl le_rfl).mpr rfl
    simp [bernoulliChernoffBound, hd]
  have hp' : p < 1 := lt_of_le_of_ne hp h₁
  have hp₀ : 0 < p := pos_iff_ne_zero.mpr h₀
  have hpos : 0 < (p : ℝ) := by exact_mod_cast hp₀
  have hf := bernoulliRelativeEntropy_finite_of_interior 1 p le_rfl hp' hp₀
  unfold bernoulliChernoffBound
  rw [if_neg hf, (bernoulliRelativeEntropy_boundary_targets p hp' hp₀).2,
    Real.log_div one_ne_zero hpos.ne', Real.log_one, zero_sub, mul_neg, neg_mul, neg_neg,
    Real.exp_nat_mul, Real.exp_log hpos]

/-- For the product sample, the upper tail is bounded by the Bernoulli relative entropy. This
version covers equal thresholds, impossible positive successes, and the all-success boundary. -/
theorem independentBernoulliLaw_chernoff_upper (n : ℕ) (hn : 0 < n) (p q : ℝ≥0)
    (hp : p ≤ 1) (hq : q ≤ 1) (hpq : p ≤ q) :
    ((independentBernoulliLaw n p hp).toOuterMeasure {x | (q : ℝ) ≤ bernoulliFrequency x}).toReal ≤
      bernoulliChernoffBound n q p hq hp := by
  rcases hpq.eq_or_lt with he | hlt
  · subst q
    have hd := (bernoulliRelativeEntropy_eq_zero_iff p p hp hp).2 rfl
    simpa [bernoulliChernoffBound, hd, bernoulliTailExponent, bernoulliMoment] using
      independentBernoulliLaw_exponential_bound n hn p hp (p : ℝ) 0 (by norm_num)
  by_cases hp₀ : p = 0
  · subst p
    have hq₀ : 0 < (q : ℝ) := by exact_mod_cast hlt
    rw [independentBernoulliLaw_zero_reference n hq₀]
    simp [bernoulliChernoffBound, bernoulliRelativeEntropy_zero_reference q hq hlt]
  by_cases hq₁ : q = 1
  · subst q
    rw [NNReal.coe_one, bernoulliChernoffBound_at_one n hn]
    exact (independentBernoulliLaw_frequency_one n hn p hp).le
  have hp₀' : 0 < p := pos_iff_ne_zero.mpr hp₀
  have hp₁' : p < 1 := hlt.trans_le hq
  have hq₁' : q < 1 := lt_of_le_of_ne hq hq₁
  have hpi : (p : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by exact_mod_cast hp₀', by exact_mod_cast hp₁'⟩
  have hqi : (q : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by exact_mod_cast hp₀'.trans hlt, by exact_mod_cast hq₁'⟩
  have hpq' : (p : ℝ) < (q : ℝ) := by exact_mod_cast hlt
  have ht := (bernoulliTailExponent_unique_minimum hpi hqi hpq').1
  have hb := independentBernoulliLaw_exponential_bound n hn p hp (q : ℝ) _ ht.le
  rw [bernoulliTailExponent_optimal_value hpi hqi] at hb
  have hf := bernoulliRelativeEntropy_finite_of_interior q p hq hp₁' hp₀'
  unfold bernoulliChernoffBound
  rw [if_neg hf, bernoulliRelativeEntropy_toReal _ _ _ _ hf]
  simpa only [mul_neg, neg_mul] using hb

/-- Chernoff's finite-law assertion for an arbitrary probability space of jointly independent
Bernoulli variables. The `PMF` here represents the outcome law of the underlying experiment. -/
theorem bernoulli_chernoff_upper {Ω : Type*} (n : ℕ) (hn : 0 < n) (p q : ℝ≥0)
    (hp : p ≤ 1) (hq : q ≤ 1) (hpq : p ≤ q) (μ : PMF Ω) (X : Fin n → Ω → Bool)
    (hi : iIndepFun X μ.toMeasure) (hX : ∀ i, μ.map (X i) = PMF.bernoulli p hp) :
    (μ.toOuterMeasure {ω | (q : ℝ) ≤ bernoulliFrequency (fun i => X i ω)}).toReal ≤
      bernoulliChernoffBound n q p hq hp := by
  have hb := independentBernoulliLaw_chernoff_upper n hn p q hp hq hpq
  rw [← map_independentBernoulliLaw n p hp μ X hi hX, PMF.toOuterMeasure_map_apply] at hb
  exact hb

/-- In the original probability space the probability of frequency one and its bound both
equal `p^n`. -/
theorem bernoulli_chernoff_frequency_one {Ω : Type*} (n : ℕ) (hn : 0 < n) (p : ℝ≥0) (hp : p ≤ 1)
    (μ : PMF Ω) (X : Fin n → Ω → Bool) (hi : iIndepFun X μ.toMeasure)
    (hX : ∀ i, μ.map (X i) = PMF.bernoulli p hp) :
    (μ.toOuterMeasure {ω | 1 ≤ bernoulliFrequency (fun i => X i ω)}).toReal = (p : ℝ) ^ n ∧
      bernoulliChernoffBound n 1 p le_rfl hp = (p : ℝ) ^ n := by
  have h := independentBernoulliLaw_frequency_one n hn p hp
  rw [← map_independentBernoulliLaw n p hp μ X hi hX, PMF.toOuterMeasure_map_apply] at h
  exact ⟨h, bernoulliChernoffBound_at_one n hn p hp⟩

/-- For an interior threshold above the mean, the exponentiated bound in (4.1) has the sole
minimizer `log(q(1-p)/(p(1-q)))`, which is admissible for an upper tail. -/
theorem bernoulli_chernoff_unique_parameter {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hpq : p < q) (n : ℕ) (hn : 0 < n) :
    let t := bernoulliLogRatioSlope q p
    0 < t ∧ ∀ s : ℝ, s ≠ t →
      Real.exp ((n : ℝ) * bernoulliTailExponent p q t) <
        Real.exp ((n : ℝ) * bernoulliTailExponent p q s) := by
  let t := bernoulliLogRatioSlope q p
  obtain ⟨ht, h⟩ := bernoulliTailExponent_unique_minimum hp hq hpq
  refine ⟨ht, fun s hne => Real.exp_lt_exp.mpr ?_⟩
  exact mul_lt_mul_of_pos_left (h s hne) (Nat.cast_pos.mpr hn)

end

end MathLibrary.InformationTheory
