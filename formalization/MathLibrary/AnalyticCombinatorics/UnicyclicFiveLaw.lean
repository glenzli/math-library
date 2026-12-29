import MathLibrary.AnalyticCombinatorics.UnicyclicLengthMean

namespace MathLibrary.AnalyticCombinatorics
open Finset ProbabilityTheory
open scoped Classical ENNReal NNReal
noncomputable section

/-- Math Workspace anchor: h-710455e487d93a6c -/
theorem unicyclicFive_count_three : unicyclicCount 5 3=150 := by
  have h := unicyclicCount_formula 5 3 (by decide) (by decide)
  norm_num at h
  exact_mod_cast h

/-- Math Workspace anchor: h-710455e487d93a6c -/
theorem unicyclicFive_count_four : unicyclicCount 5 4=60 := by
  have h := unicyclicCount_formula 5 4 (by decide) (by decide)
  norm_num at h
  exact_mod_cast h

/-- Math Workspace anchor: h-710455e487d93a6c -/
theorem unicyclicFive_count_five : unicyclicCount 5 5=12 := by
  have h := unicyclicCount_formula 5 5 (by decide) (by decide)
  norm_num at h
  exact_mod_cast h

/-- Actual total number of finite simple connected five-edge graphs on
five labels, summing the genuine three possible cycle lengths. Math Workspace anchor: h-710455e487d93a6c -/
theorem unicyclicFive_total : Nat.card (UnicyclicGraph (Fin 5))=222 := by
  rw [unicyclicLength_partition]
  norm_num [Finset.sum_range_succ,unicyclicCount_small 5 0 (by decide),
    unicyclicCount_small 5 1 (by decide),unicyclicCount_small 5 2 (by decide),
    unicyclicFive_count_three,unicyclicFive_count_four,unicyclicFive_count_five]

/-- Complete proposed probability mass, including all impossible outcomes. Math Workspace anchor: h-710455e487d93a6c -/
def unicyclicFiveLaw : ℕ→ℝ
  | 0 => 2/37
  | 1 => 10/37
  | 2 => 25/37
  | _+3 => 0

/-- Math Workspace anchor: h-710455e487d93a6c -/
theorem unicyclicFiveLaw_nonneg (m : ℕ) : 0≤unicyclicFiveLaw m := by
  rcases m with _|m
  · norm_num [unicyclicFiveLaw]
  rcases m with _|m
  · norm_num [unicyclicFiveLaw]
  rcases m with _|m
  · norm_num [unicyclicFiveLaw]
  · norm_num [unicyclicFiveLaw]

/-- Math Workspace anchor: h-710455e487d93a6c -/
theorem unicyclicFiveLaw_total :
    unicyclicFiveLaw 0+unicyclicFiveLaw 1+unicyclicFiveLaw 2=1 := by
  norm_num [unicyclicFiveLaw]

/-- First computation: use the actual graph event cardinality over the
actual total graph count 222. This does not use the conditional Poisson
formula or an artificial unnormalised law. Math Workspace anchor: h-710455e487d93a6c -/
theorem unicyclicFiveLaw_graph (m : ℕ) :
    (unicyclicRemainderPMF 5 (by decide) m).toReal=unicyclicFiveLaw m := by
  rw [unicyclicRemainderPMF_real,unicyclicFive_total]
  rcases m with _|m
  · rw [unicyclicRemainderFiber_card 5 0 (by decide)]
    norm_num [unicyclicFive_count_five,unicyclicFiveLaw]
  rcases m with _|m
  · rw [unicyclicRemainderFiber_card 5 1 (by decide)]
    norm_num [unicyclicFive_count_four,unicyclicFiveLaw]
  rcases m with _|m
  · rw [unicyclicRemainderFiber_card 5 2 (by decide)]
    norm_num [unicyclicFive_count_three,unicyclicFiveLaw]
  · rw [unicyclicRemainderFiber_card_large 5 (m+1+1+1) (by omega)]
    norm_num [unicyclicFiveLaw]

/-- The second method uses the original Poisson(n) point masses with a
single factor e^(−5), leaving the three actual relative weights. Math Workspace anchor: h-710455e487d93a6c -/
theorem unicyclicFive_poisson_relative_weights :
    (poissonPMF (5:ℝ≥0) 0).toReal=Real.exp (-5) ∧
    (poissonPMF (5:ℝ≥0) 1).toReal=Real.exp (-5)*5 ∧
    (poissonPMF (5:ℝ≥0) 2).toReal=Real.exp (-5)*(25/2) := by
  have h₀ := unicyclicPoisson_real 5 0
  have h₁ := unicyclicPoisson_real 5 1
  have h₂ := unicyclicPoisson_real 5 2
  norm_num at h₀ h₁ h₂
  exact ⟨h₀,h₁,h₂⟩

/-- Math Workspace anchor: h-710455e487d93a6c -/
theorem unicyclicFive_poisson_normalizer :
    unicyclicRemainderNormalizer 5=37/2 := by
  norm_num [unicyclicRemainderNormalizer,Finset.sum_range_succ]

/-- Second computation: the genuine Mathlib Poisson(5), restricted to
0,1,2 and normalised by its truncated total 37/2 after cancelling e^(−5). Math Workspace anchor: h-710455e487d93a6c -/
theorem unicyclicFiveLaw_conditioned_poisson (m : ℕ) :
    (unicyclicConditionedPoisson 5 (by decide) m).toReal=unicyclicFiveLaw m := by
  rw [unicyclicConditionedPoisson_formula,unicyclicFive_poisson_normalizer]
  rcases m with _|m
  · norm_num [unicyclicFiveLaw]
  rcases m with _|m
  · norm_num [unicyclicFiveLaw]
  rcases m with _|m
  · norm_num [unicyclicFiveLaw]
  · rw [if_neg (by omega)]
    rfl

/-- Confirm the entire real law and both probability distributions themselves,
all exact masses including all outcomes outside 0,1,2. Math Workspace anchor: h-710455e487d93a6c -/
theorem unicyclicFiveLaw_both (m : ℕ) :
    unicyclicRemainderPMF 5 (by decide) m=ENNReal.ofReal (unicyclicFiveLaw m) ∧
      unicyclicConditionedPoisson 5 (by decide) m=ENNReal.ofReal (unicyclicFiveLaw m) := by
  constructor
  · apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (unicyclicFiveLaw_nonneg m),unicyclicFiveLaw_graph]
  · apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (unicyclicFiveLaw_nonneg m),unicyclicFiveLaw_conditioned_poisson]

/-- Math Workspace anchor: h-710455e487d93a6c -/
theorem unicyclicFiveLaw_support :
    Function.support (unicyclicRemainderPMF 5 (by decide))={0,1,2} := by
  ext m
  simp only [Function.mem_support, (unicyclicFiveLaw_both m).1,
    ENNReal.ofReal_ne_zero_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
  rcases m with _|m
  · norm_num [unicyclicFiveLaw]
  rcases m with _|m
  · norm_num [unicyclicFiveLaw]
  rcases m with _|m
  · norm_num [unicyclicFiveLaw]
  · simp [unicyclicFiveLaw]

end
end MathLibrary.AnalyticCombinatorics
