import MathLibrary.InformationTheory.NaturalRelativeEntropy

/-! Bernoulli relative entropy and the empirical frequency of a finite Boolean record. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal NNReal

noncomputable section

local instance : MeasurableSpace Bool := ⊤
local instance : MeasurableSingletonClass Bool := ⟨fun _ => trivial⟩

/-- Natural-unit relative entropy between the two Bernoulli laws, including infinite cases. -/
def bernoulliRelativeEntropy (q p : ℝ≥0) (hq : q ≤ 1) (hp : p ≤ 1) : ℝ≥0∞ :=
  _root_.InformationTheory.klDiv (PMF.bernoulli q hq).toMeasure (PMF.bernoulli p hp).toMeasure

/-- The two real logarithmic terms. This is the real value of Bernoulli relative entropy when
the corresponding extended divergence is finite. -/
def bernoulliLogRatio (q p : ℝ) : ℝ :=
  q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p))

/-- The two reference atoms must have positive mass whenever the target uses them. -/
theorem bernoulliRelativeEntropy_ne_top_iff (q p : ℝ≥0) (hq : q ≤ 1) (hp : p ≤ 1) :
    bernoulliRelativeEntropy q p hq hp ≠ ∞ ↔ (q ≠ 0 → p ≠ 0) ∧ (q ≠ 1 → p ≠ 1) := by
  rw [bernoulliRelativeEntropy, klDiv_nats_ne_top_iff_support]
  constructor
  · intro hs
    have ht := hs (a := true)
    have hf := hs (a := false)
    simpa only [PMF.mem_support_bernoulli_iff, Bool.cond_true, Bool.cond_false] using And.intro ht hf
  · intro h a
    cases a
    · simpa only [PMF.mem_support_bernoulli_iff, Bool.cond_false] using h.2
    · simpa only [PMF.mem_support_bernoulli_iff, Bool.cond_true] using h.1

/-- On the finite part, the two Bernoulli masses give the textbook natural-log formula. -/
theorem bernoulliRelativeEntropy_toReal (q p : ℝ≥0) (hq : q ≤ 1) (hp : p ≤ 1)
    (h : bernoulliRelativeEntropy q p hq hp ≠ ∞) :
    (bernoulliRelativeEntropy q p hq hp).toReal = bernoulliLogRatio q p := by
  have hs : (PMF.bernoulli q hq).support ⊆ (PMF.bernoulli p hp).support :=
    (klDiv_nats_ne_top_iff_support _ _).1 h
  rw [bernoulliRelativeEntropy, klDiv_nats_toReal_sum _ _ hs, Fintype.sum_bool]
  simp only [PMF.bernoulli_apply, Bool.cond_true, Bool.cond_false, ENNReal.coe_toReal, NNReal.coe_sub hq,
    NNReal.coe_sub hp, NNReal.coe_one, bernoulliLogRatio]

/-- A strictly interior reference gives finite divergence even at either target boundary. -/
theorem bernoulliRelativeEntropy_finite_of_interior (q p : ℝ≥0) (hq : q ≤ 1) (hp : p < 1)
    (h₀ : 0 < p) : bernoulliRelativeEntropy q p hq hp.le ≠ ∞ :=
  (bernoulliRelativeEntropy_ne_top_iff _ _ _ _).2 ⟨fun _ => h₀.ne', fun _ => hp.ne⟩

/-- Equality of Bernoulli laws is equality of their success parameters. -/
theorem bernoulliRelativeEntropy_eq_zero_iff (q p : ℝ≥0) (hq : q ≤ 1) (hp : p ≤ 1) :
    bernoulliRelativeEntropy q p hq hp = 0 ↔ q = p := by
  rw [bernoulliRelativeEntropy, _root_.InformationTheory.klDiv_eq_zero_iff, PMF.toMeasure_inj]
  constructor
  · intro h
    have ht := congrArg (fun r : PMF Bool => r true) h
    simpa only [PMF.bernoulli_apply, Bool.cond_true, ENNReal.coe_inj] using ht
  · rintro rfl
    rfl

/-- An impossible reference success gives infinite divergence for any positive target rate. -/
theorem bernoulliRelativeEntropy_zero_reference (q : ℝ≥0) (hq : q ≤ 1) (h : 0 < q) :
    bernoulliRelativeEntropy q 0 hq (by norm_num) = ∞ := by
  by_contra hf
  exact ((bernoulliRelativeEntropy_ne_top_iff _ _ _ _).1 hf).1 h.ne' rfl

/-- An impossible reference failure gives infinite divergence for any target rate below one. -/
theorem bernoulliRelativeEntropy_one_reference (q : ℝ≥0) (hq : q < 1) :
    bernoulliRelativeEntropy q 1 hq.le le_rfl = ∞ := by
  by_contra hf
  exact ((bernoulliRelativeEntropy_ne_top_iff _ _ _ _).1 hf).2 hq.ne rfl

/-- The all-failure and all-success target laws each have one finite logarithmic term. -/
theorem bernoulliRelativeEntropy_boundary_targets (p : ℝ≥0) (hp : p < 1) (h₀ : 0 < p) :
    (bernoulliRelativeEntropy 0 p (by norm_num) hp.le).toReal = Real.log (1 / (1 - (p : ℝ))) ∧
      (bernoulliRelativeEntropy 1 p le_rfl hp.le).toReal = Real.log (1 / (p : ℝ)) := by
  constructor
  · rw [bernoulliRelativeEntropy_toReal _ _ _ _ (bernoulliRelativeEntropy_finite_of_interior _ _ _ hp h₀)]
    simp [bernoulliLogRatio]
  · rw [bernoulliRelativeEntropy_toReal _ _ _ _ (bernoulliRelativeEntropy_finite_of_interior _ _ _ hp h₀)]
    simp [bernoulliLogRatio]

/-- The integer number of successes in a finite indexed record. -/
def bernoulliSuccesses {ι : Type*} [Fintype ι] (x : ι → Bool) : ℕ :=
  ∑ i, if x i then 1 else 0

/-- The success count divided by the sample size, for nonempty records in the tail statements. -/
def bernoulliFrequency {ι : Type*} [Fintype ι] (x : ι → Bool) : ℝ :=
  (bernoulliSuccesses x : ℝ) / (Fintype.card ι : ℝ)

end

end MathLibrary.InformationTheory
