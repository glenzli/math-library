import MathLibrary.InformationTheory.BlockCoding.Converse.Model

/-!
# Independent finite random templates
-/

open scoped BigOperators ENNReal

namespace MathLibrary.InformationTheory.BlockCoding

open Classical PrefixCoding.ArithmeticCoding

noncomputable section

variable {α β : Type*}

/-- The real probability of a subset of a finite alphabet. -/
def eventProb (p : PMF α) (s : Set α) : ℝ :=
  (p.toOuterMeasure s).toReal

theorem outerMeasure_univ (p : PMF α) : p.toOuterMeasure Set.univ = 1 :=
  (p.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)

theorem eventProb_univ (p : PMF α) : eventProb p Set.univ = 1 := by
  rw [eventProb, outerMeasure_univ, ENNReal.toReal_one]

theorem eventProb_nonneg (p : PMF α) (s : Set α) : 0 ≤ eventProb p s :=
  ENNReal.toReal_nonneg

theorem eventProb_le_one (p : PMF α) (s : Set α) : eventProb p s ≤ 1 := by
  rw [← eventProb_univ p]
  exact ENNReal.toReal_mono (by rw [outerMeasure_univ]; exact ENNReal.one_ne_top)
    (p.toOuterMeasure.mono (Set.subset_univ s))

variable [Fintype α] [Fintype β]

theorem eventProb_sum (p : PMF α) (s : Set α) :
    eventProb p s = ∑ x, if x ∈ s then (p x).toReal else 0 := by
  rw [eventProb, PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ s <;> simp [hx]
  · intro x _
    by_cases hx : x ∈ s
    · simpa [hx] using p.apply_ne_top x
    · simp [hx]

theorem eventProb_compl (p : PMF α) (s : Set α) : eventProb p sᶜ = 1 - eventProb p s := by
  classical
  rw [← eventProb_univ p, eventProb_sum p sᶜ, eventProb_sum p Set.univ, eventProb_sum p s,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ s <;> simp [hx]

theorem eventProb_iid_coordinates (p : PMF α) (n : ℕ) (s : Fin n → Set α) :
    eventProb (iidLaw p n) {w | ∀ i, w i ∈ s i} = ∏ i, eventProb p (s i) := by
  classical
  simp_rw [eventProb_sum]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : ∀ i, w i ∈ s i
  · simp only [Set.mem_setOf_eq, if_pos hw, iidLaw_mass_real]
    exact Finset.prod_congr rfl fun i _ => (if_pos (hw i)).symm
  · simp only [Set.mem_setOf_eq, if_neg hw]
    rw [not_forall] at hw
    obtain ⟨i, hi⟩ := hw
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem iid_miss_probability (p : PMF α) (s : Set α) (M : ℕ) :
    eventProb (iidLaw p M) {T | ∀ j, T j ∉ s} = (1 - eventProb p s) ^ M := by
  change eventProb (iidLaw p M) {T | ∀ j, T j ∈ sᶜ} = _
  rw [eventProb_iid_coordinates (s := fun _ => sᶜ)]
  simp [eventProb_compl]

theorem iid_miss_probability_le (p : PMF α) (s : Set α) (M : ℕ) :
    eventProb (iidLaw p M) {T | ∀ j, T j ∉ s} ≤ Real.exp (-(M : ℝ) * eventProb p s) := by
  rw [iid_miss_probability]
  rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (sub_nonneg.mpr (eventProb_le_one p s)) _ M
  simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-eventProb p s)

/-- The number of templates sampled by the random covering argument. -/
def randomTemplateCount (n : ℕ) (I η : ℝ) : ℕ :=
  ⌈(2 : ℝ) ^ ((n : ℝ) * (I + 2 * η))⌉₊

theorem randomTemplateCount_pos (n : ℕ) (I η : ℝ) : 0 < randomTemplateCount n I η :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)

theorem iid_miss_exponential_bound (p : PMF α) (s : Set α) (n : ℕ) (I η : ℝ)
    (hs : (2 : ℝ) ^ (-(n : ℝ) * (I + η)) / 2 ≤ eventProb p s) :
    eventProb (iidLaw p (randomTemplateCount n I η)) {T | ∀ j, T j ∉ s} ≤
      Real.exp (-(2 : ℝ) ^ ((n : ℝ) * η) / 2) := by
  refine (iid_miss_probability_le p s _).trans (Real.exp_le_exp.mpr ?_)
  have hcount : (2 : ℝ) ^ ((n : ℝ) * (I + 2 * η)) ≤ (randomTemplateCount n I η : ℝ) :=
    Nat.le_ceil _
  have hmass := mul_le_mul hcount hs (by positivity) (Nat.cast_nonneg _)
  have hpower : (2 : ℝ) ^ ((n : ℝ) * (I + 2 * η)) * ((2 : ℝ) ^ (-(n : ℝ) * (I + η)) / 2)
      = (2 : ℝ) ^ ((n : ℝ) * η) / 2 := by
    rw [← mul_div_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 2
    ring
  rw [hpower] at hmass
  linarith

theorem iid_miss_empty (p : PMF α) (M : ℕ) :
    eventProb (iidLaw p M) {T | ∀ j, T j ∉ (∅ : Set α)} = 1 := by
  rw [iid_miss_probability]
  simp [eventProb_sum]

/-- Math Workspace anchor: #h-91fc2cb49a4277d6

The miss estimate applies to good inputs. Under the actual input law the
total failure is bounded by the probability of bad inputs plus that estimate.
On a row with an empty good set the miss probability is one.
-/
theorem random_template_covering_exercise
    (input : PMF α) (template : PMF β) (good : α → Set β) (bad : Set α)
    (n : ℕ) (I η : ℝ)
    (hgood : ∀ x ∉ bad, (2 : ℝ) ^ (-(n : ℝ) * (I + η)) / 2 ≤ eventProb template (good x)) :
    (∑ x, (input x).toReal *
      eventProb (iidLaw template (randomTemplateCount n I η)) {T | ∀ j, T j ∉ good x}) ≤
        eventProb input bad + Real.exp (-(2 : ℝ) ^ ((n : ℝ) * η) / 2) := by
  classical
  let failure := Real.exp (-(2 : ℝ) ^ ((n : ℝ) * η) / 2)
  calc
    _ ≤ ∑ x, ((if x ∈ bad then (input x).toReal else 0) + (input x).toReal * failure) := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : x ∈ bad
      · rw [if_pos hx]
        calc
          _ ≤ (input x).toReal * 1 :=
            mul_le_mul_of_nonneg_left (eventProb_le_one _ _) ENNReal.toReal_nonneg
          _ ≤ _ := by
            rw [mul_one]
            exact le_add_of_nonneg_right (by positivity)
      · rw [if_neg hx, zero_add]
        exact mul_le_mul_of_nonneg_left
          (iid_miss_exponential_bound template (good x) n I η (hgood x hx)) ENNReal.toReal_nonneg
    _ = _ := by
      rw [Finset.sum_add_distrib, ← eventProb_sum, ← Finset.sum_mul]
      have hsum : ∑ x, (input x).toReal = 1 := by
        simpa only [eventProb_sum, Set.mem_univ, if_true] using eventProb_univ input
      rw [hsum, one_mul]

end

end MathLibrary.InformationTheory.BlockCoding
