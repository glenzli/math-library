import MathLibrary.InformationTheory.ChannelCoding.InformationRadius.Optimum
import MathLibrary.InformationTheory.ChannelCoding.FiniteModel.InformationDensity

/-!
# Finite decoding bounds against one common output law
-/

open scoped BigOperators ENNReal
open Classical Set

namespace MathLibrary.InformationTheory.ChannelCoding

open BlockCoding PrefixCoding.ArithmeticCoding

noncomputable section

variable {α β : Type*} {n M : ℕ}

/-- Letter log ratio in bits, realized as a real random variable on its positive support. -/
def referenceBits (v q : PMF β) (y : β) : ℝ :=
  Real.logb 2 ((v y).toReal / (q y).toReal)

/-- Conditional zeros have extended information density equal to negative infinity. -/
def referenceDensity (v q : PMF β) (y : β) : WithBot ℝ :=
  logLikelihood ((v y).toReal / (q y).toReal)

theorem referenceDensity_of_supported (v q : PMF β) (y : β) (hv : y ∈ v.support)
    (hq : v.support ⊆ q.support) :
    referenceDensity v q y = (referenceBits v q y : WithBot ℝ) :=
  logLikelihood_pos _
    (div_pos (ENNReal.toReal_pos ((PMF.mem_support_iff v y).1 hv) (v.apply_ne_top y))
      (ENNReal.toReal_pos ((PMF.mem_support_iff q y).1 (hq hv)) (q.apply_ne_top y)))

def referenceWordDensity (W : α → PMF β) (q : PMF β)
    (x : Fin n → α) (y : Fin n → β) : WithBot ℝ :=
  ∑ i, referenceDensity (W (x i)) q (y i)

variable [Fintype β]

theorem referenceWordDensity_eq_ratio (W : α → PMF β) (q : PMF β)
    (x : Fin n → α) (y : Fin n → β) :
    referenceWordDensity W q x y =
      logLikelihood ((blockRows W x y).toReal / (iidLaw q n y).toReal) := by
  rw [blockRows_mass_real, iidLaw_mass_real, ← Finset.prod_div_distrib,
    logLikelihood_prod _ _ (fun i => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  rfl

theorem threshold_lt_referenceWordDensity (W : α → PMF β) (q : PMF β)
    (x : Fin n → α) (y : Fin n → β) (a : ℝ) :
    (a : WithBot ℝ) < referenceWordDensity W q x y ↔
      (2:ℝ)^a < (blockRows W x y).toReal / (iidLaw q n y).toReal := by
  rw [referenceWordDensity_eq_ratio, threshold_lt_logLikelihood a _
    (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]

theorem blockRows_supported_iff (W : α → PMF β) (x : Fin n → α) (y : Fin n → β) :
    y ∈ (blockRows W x).support ↔ ∀ i, y i ∈ (W (x i)).support := by
  simp only [PMF.mem_support_iff, blockRows_mass, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies]

theorem blockRows_support_of_cover (W : α → PMF β) (q : PMF β) (h : CoversChannelOutput W q)
    (x : Fin n → α) : (blockRows W x).support ⊆ (iidLaw q n).support := by
  intro y hy
  simp only [PMF.mem_support_iff, iidLaw_mass, Finset.prod_ne_zero_iff]
  exact fun i _ => (PMF.mem_support_iff _ _).1 (h (x i) ((blockRows_supported_iff W x y).1 hy i))

theorem reference_word_event_bound (W : α → PMF β) (q : PMF β) (h : CoversChannelOutput W q)
    (x : Fin n → α) (s : Set (Fin n → β)) (a : ℝ) :
    eventProb (blockRows W x) s ≤
      eventProb (blockRows W x) {y | (a : WithBot ℝ) < referenceWordDensity W q x y} +
        (2:ℝ)^a * eventProb (iidLaw q n) s := by
  simp_rw [eventProb_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  simp only [Set.mem_setOf_eq]
  by_cases hy : y ∈ s
  · rw [if_pos hy, if_pos hy]
    by_cases high : (a : WithBot ℝ) < referenceWordDensity W q x y
    · rw [if_pos high]
      exact le_add_of_nonneg_right (by positivity)
    · rw [if_neg high, zero_add]
      by_cases hq : iidLaw q n y = 0
      · have hz : blockRows W x y = 0 := by
          by_contra hne
          exact ((PMF.mem_support_iff _ _).1 (blockRows_support_of_cover W q h x
            ((PMF.mem_support_iff _ _).2 hne))) hq
        simp [hz, hq]
      · have hqpos := ENNReal.toReal_pos hq ((iidLaw q n).apply_ne_top y)
        rw [threshold_lt_referenceWordDensity] at high
        exact (div_le_iff₀ hqpos).1 (le_of_not_gt high)
  · rw [if_neg hy, if_neg hy, mul_zero, add_zero]
    split <;> positivity

omit [Fintype β] in
/-- The outputs decoded as the specified message. -/
def ChannelCode.decisionRegion (C : ChannelCode α β n M) (m : Fin M) : Set (Fin n → β) :=
  {y | C.decode y = m}

omit [Fintype β] in
theorem ChannelCode.decisionRegion_disjoint (C : ChannelCode α β n M) (i j : Fin M) (h : i ≠ j) :
    Disjoint (C.decisionRegion i) (C.decisionRegion j) := by
  refine Set.disjoint_left.2 fun y hi hj => ?_
  exact h (Eq.trans (Eq.symm hi) hj)

theorem ChannelCode.reference_decision_sum (C : ChannelCode α β n M) (Q : PMF (Fin n → β)) :
    ∑ m, eventProb Q (C.decisionRegion m) = 1 := by
  simp_rw [eventProb_sum, ChannelCode.decisionRegion, Set.mem_setOf_eq]
  rw [Finset.sum_comm, ← sum_mass_toReal Q]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (C.decode y)]
  · simp
  · intro m _ hm
    exact if_neg (Ne.symm hm)
  · simp

variable [NeZero M]

/-- Average probability of decoding the transmitted message correctly. -/
def ChannelCode.successProbability (C : ChannelCode α β n M) (W : α → PMF β) : ℝ :=
  eventProb (C.messageOutput W) {z | C.decode z.2 = z.1}

theorem ChannelCode.success_eq_one_sub_error (C : ChannelCode α β n M) (W : α → PMF β) :
    C.successProbability W = 1 - C.averageError W := by
  rw [ChannelCode.successProbability, ChannelCode.averageError,
    show {z : Fin M × (Fin n → β) | C.decode z.2 = z.1} =
      {z | C.decode z.2 ≠ z.1}ᶜ from by ext z; simp]
  exact eventProb_compl _ _

theorem ChannelCode.successProbability_eq_mean (C : ChannelCode α β n M) (W : α → PMF β) :
    C.successProbability W = (∑ m, eventProb (C.outputLaw W m) (C.decisionRegion m)) / M := by
  calc
    _ = ∑ m, (uniformMessages M m).toReal * eventProb (C.outputLaw W m) (C.decisionRegion m) :=
      joint_event_probability_rows (uniformMessages M) (C.outputLaw W) C.decisionRegion
    _ = _ := by simp only [uniformMessages_mass_real, ← Finset.mul_sum, div_eq_inv_mul]

/-- Math Workspace anchor: #h-faff8b1b1bcd06e3

Every deterministic code shares one reference probability budget among
its disjoint decoding regions. -/
theorem ChannelCode.reference_success_bound (C : ChannelCode α β n M) (W : α → PMF β)
    (q : PMF β) (h : CoversChannelOutput W q) (a : ℝ) :
    C.successProbability W ≤
      (∑ m, eventProb (C.outputLaw W m) {y | (a : WithBot ℝ) < referenceWordDensity W q (C.encode m) y}) / M +
        (2:ℝ)^a / M := by
  rw [C.successProbability_eq_mean, ← add_div]
  have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M)))
    (fun m _ => reference_word_event_bound W q h (C.encode m) (C.decisionRegion m) a)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, C.reference_decision_sum, mul_one] at hSum
  exact div_le_div_of_nonneg_right hSum (Nat.cast_nonneg M)

end

end MathLibrary.InformationTheory.ChannelCoding
