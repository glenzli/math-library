import MathLibrary.AnalyticCombinatorics.MappingPermutationThreeLaw
import Mathlib.Probability.ProbabilityMassFunction.Constructions

namespace MathLibrary.AnalyticCombinatorics
open Finset Equiv
open scoped Classical
noncomputable section

/-- Genuine total Ewens weight over all permutations, with cycle count
as the actual permutation statistic.
Math Workspace anchor: h-86df6e630cc8a4c9 -/
def ewensTotalWeight (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), θ^(permutationComponentCount n σ)

/-- The actual normalization constant is positive.
Math Workspace anchor: h-86df6e630cc8a4c9 -/
theorem ewensTotalWeight_pos (n : ℕ) (θ : ℝ) (hθ : 0<θ) :
    0<ewensTotalWeight n θ := by
  unfold ewensTotalWeight
  exact sum_pos (fun σ _ => pow_pos hθ _) ⟨Equiv.refl _,mem_univ _⟩

/-- Native probability mass function on actual permutations, normalized
from the Ewens weight, for every positive real parameter.
Math Workspace anchor: h-86df6e630cc8a4c9 -/
def ewensPermutationPMF (n : ℕ) (θ : ℝ) (hθ : 0<θ) : PMF (Equiv.Perm (Fin n)) :=
  PMF.ofFintype (fun σ => ENNReal.ofReal (θ^(permutationComponentCount n σ)/ewensTotalWeight n θ)) (by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun σ _ => div_nonneg (pow_nonneg hθ.le _) (ewensTotalWeight_pos n θ hθ).le),
      ←sum_div,←ewensTotalWeight,div_self (ewensTotalWeight_pos n θ hθ).ne',ENNReal.ofReal_one])

/-- Actual real mass of one permutation.
Math Workspace anchor: h-86df6e630cc8a4c9 -/
theorem ewensPermutationPMF_real (n : ℕ) (θ : ℝ) (hθ : 0<θ) (σ : Equiv.Perm (Fin n)) :
    (ewensPermutationPMF n θ hθ σ).toReal=θ^(permutationComponentCount n σ)/ewensTotalWeight n θ := by
  rw [ewensPermutationPMF,PMF.ofFintype_apply,ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hθ.le _) (ewensTotalWeight_pos n θ hθ).le)]

/-- Genuine event probability from the actual weighted sample.
Math Workspace anchor: h-86df6e630cc8a4c9 -/
def ewensCycleProbability (n k : ℕ) (θ : ℝ) (hθ : 0<θ) : ℝ :=
  ∑ σ : {σ : Equiv.Perm (Fin n) // permutationComponentCount n σ=k},
    (ewensPermutationPMF n θ hθ σ.val).toReal

/-- Exact relationship between actual uniform event probability and
actual weighted event probability; no combinatorial counts are invented.
Math Workspace anchor: h-86df6e630cc8a4c9 -/
theorem ewensCycleProbability_weighted (n k : ℕ) (θ : ℝ) (hθ : 0<θ) :
    ewensCycleProbability n k θ hθ =
      permutationComponentProbability n k * (n.factorial:ℝ) * θ^k/ewensTotalWeight n θ := by
  unfold ewensCycleProbability
  simp_rw [ewensPermutationPMF_real]
  have h : ∀ σ : {σ : Equiv.Perm (Fin n) // permutationComponentCount n σ=k}, permutationComponentCount n σ.val=k :=
    fun σ => σ.property
  simp_rw [h,sum_const,nsmul_eq_mul,card_univ]
  rw [permutationComponentProbability,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  have hn : (n.factorial:ℝ)≠0 := by positivity
  field_simp

/-- Exact actual total weight on three labels, obtained from verified
uniform permutation count polynomial.
Math Workspace anchor: h-86df6e630cc8a4c9 -/
theorem ewensThreeTotalWeight (θ : ℝ) :
    ewensTotalWeight 3 θ=θ*(θ+1)*(θ+2) := by
  have h := (mappingPermutationThree_pgf θ).1
  rw [mappingPermutationPGF] at h
  norm_num [Nat.factorial] at h
  unfold ewensTotalWeight
  simp_rw [permutationComponentCount_total]
  linarith

/-- The exact three probabilities in the paired answer, for all θ>0.
Math Workspace anchor: h-86df6e630cc8a4c9 -/
theorem ewensThreeProbabilities (θ : ℝ) (hθ : 0<θ) :
    ewensCycleProbability 3 1 θ hθ=2/((θ+1)*(θ+2)) ∧
    ewensCycleProbability 3 2 θ hθ=3*θ/((θ+1)*(θ+2)) ∧
    ewensCycleProbability 3 3 θ hθ=θ^2/((θ+1)*(θ+2)) := by
  have h0 : θ≠0 := hθ.ne'
  have h1 : θ+1≠0 := by positivity
  have h2 : θ+2≠0 := by positivity
  simp_rw [ewensCycleProbability_weighted,ewensThreeTotalWeight,
    mappingPermutationThree_probabilities.1,mappingPermutationThree_probabilities.2.1,
    mappingPermutationThree_probabilities.2.2]
  norm_num [Nat.factorial]
  constructor
  · field_simp
  · constructor <;> field_simp

/-- Every other actual cycle-count event has zero mass.
Math Workspace anchor: h-86df6e630cc8a4c9 -/
theorem ewensThreeProbability_other (θ : ℝ) (hθ : 0<θ) (k : ℕ)
    (hk1 : k≠1) (hk2 : k≠2) (hk3 : k≠3) :
    ewensCycleProbability 3 k θ hθ=0 := by
  rw [ewensCycleProbability_weighted,mappingPermutationThree_probability_other k hk1 hk2 hk3]
  simp

/-- All three actual masses add to one, exactly as the paired solution.
Math Workspace anchor: h-86df6e630cc8a4c9 -/
theorem ewensThreeNormalization (θ : ℝ) (hθ : 0<θ) :
    ewensCycleProbability 3 1 θ hθ+ewensCycleProbability 3 2 θ hθ+
      ewensCycleProbability 3 3 θ hθ=1 := by
  rw [(ewensThreeProbabilities θ hθ).1,(ewensThreeProbabilities θ hθ).2.1,(ewensThreeProbabilities θ hθ).2.2]
  have h1 : θ+1≠0 := by positivity
  have h2 : θ+2≠0 := by positivity
  field_simp
  ring
end
end MathLibrary.AnalyticCombinatorics
