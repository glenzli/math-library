import MathLibrary.AnalyticCombinatorics.MappingComponentMoments
import MathLibrary.AnalyticCombinatorics.CycleProbabilityExercises

namespace MathLibrary.AnalyticCombinatorics
open Finset Equiv
open scoped Classical
noncomputable section

/-- The actual graph-component probability is the coefficient of the
genuine uniform cycle-count polynomial, using the verified count bridge.
Math Workspace anchor: h-892d8331db2bcb4c -/
theorem permutationComponentProbability_coeff (n k : ℕ) :
    permutationComponentProbability n k = ((totalCyclePGF n).coeff k:ℝ) := by
  rw [←totalCycleProbability_coeff,permutationComponentProbability,totalCycleProbability,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  push_cast
  rw [Fintype.card_subtype]
  simp_rw [permutationComponentCount_total]

/-- Exact complete rational polynomial (not just three evaluations).
Math Workspace anchor: h-892d8331db2bcb4c -/
theorem mappingPermutationThree_polynomial :
    totalCyclePGF 3 =
      Polynomial.C (1/3:ℚ)*Polynomial.X +
      Polynomial.C (1/2:ℚ)*Polynomial.X^2 +
      Polynomial.C (1/6:ℚ)*Polynomial.X^3 := by
  have ha : Polynomial.C (1/3:ℚ) = 2*Polynomial.C (1/6:ℚ) := by
    rw [←map_ofNat (Polynomial.C : ℚ →+* Polynomial ℚ) 2,←map_mul]
    norm_num
  have hb : Polynomial.C (1/2:ℚ) = 3*Polynomial.C (1/6:ℚ) := by
    rw [←map_ofNat (Polynomial.C : ℚ →+* Polynomial ℚ) 3,←map_mul]
    norm_num
  rw [totalCyclePGF_rising_factorial,ha,hb]
  norm_num [prod_range_succ,Nat.factorial]
  ring

/-- Real generating function at every real scalar.
Math Workspace anchor: h-892d8331db2bcb4c -/
theorem mappingPermutationThree_pgf (s : ℝ) :
    mappingPermutationPGF 3 s=s*(s+1)*(s+2)/6 ∧
      mappingPermutationPGF 3 s=(s^3+3*s^2+2*s)/6 := by
  rw [mappingPermutationPGF_rising]
  norm_num [prod_range_succ]
  ring

/-- The actual three uniform permutation cycle masses.
Math Workspace anchor: h-892d8331db2bcb4c -/
theorem mappingPermutationThree_probabilities :
    permutationComponentProbability 3 1=1/3 ∧
    permutationComponentProbability 3 2=1/2 ∧
    permutationComponentProbability 3 3=1/6 := by
  simp_rw [permutationComponentProbability_coeff,mappingPermutationThree_polynomial]
  norm_num [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X]

/-- Math Workspace anchor: h-892d8331db2bcb4c -/
theorem mappingPermutationThree_probability_other (k : ℕ) (hk1 : k≠1) (hk2 : k≠2) (hk3 : k≠3) :
    permutationComponentProbability 3 k=0 := by
  rw [permutationComponentProbability_coeff,mappingPermutationThree_polynomial]
  simp [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,hk2,hk3,Ne.symm hk1]

/-- Exact harmonic quantities entering the conditional law.
Math Workspace anchor: h-892d8331db2bcb4c -/
theorem mappingPermutationThree_harmonics :
    cycleHarmonic 3=11/6 ∧ cycleHarmonicSquare 3=49/36 := by
  rw [cycleHarmonic,cycleHarmonicSquare,←cycleHarmonic_shift 3 (fun j => (j:ℚ)⁻¹),
    ←cycleHarmonic_shift 3 (fun j => ((j:ℚ)⁻¹)^2)]
  norm_num [sum_range_succ]

/-- Actual uniform permutation count moments, with real count statistic.
Math Workspace anchor: h-892d8331db2bcb4c -/
theorem mappingPermutationThree_moments :
    (∑ σ : Equiv.Perm (Fin 3), (permutationComponentCount 3 σ:ℝ))/6=11/6 ∧
    (∑ σ : Equiv.Perm (Fin 3), (permutationComponentCount 3 σ:ℝ)^2)/6=23/6 ∧
    ((∑ σ : Equiv.Perm (Fin 3), (permutationComponentCount 3 σ:ℝ)^2)/6 -
      ((∑ σ : Equiv.Perm (Fin 3), (permutationComponentCount 3 σ:ℝ))/6)^2)=17/36 := by
  simp_rw [permutationComponentCount_total]
  have hm := totalCycleMean_eq 3
  rw [mappingPermutationThree_harmonics.1,totalCycleMean] at hm
  have hv := totalCycleVariance_eq 3
  rw [mappingPermutationThree_harmonics.1,mappingPermutationThree_harmonics.2,
    totalCycleVariance,totalCycleMean] at hv
  have hmr := congrArg (fun q : ℚ => (q:ℝ)) hm
  have hvr := congrArg (fun q : ℚ => (q:ℝ)) hv
  push_cast at hmr hvr
  norm_num [Nat.factorial] at hmr hvr
  rw [hmr] at hvr
  norm_num at hvr
  refine ⟨by linarith [hmr],by linarith [hvr],?_⟩
  rw [hmr]
  norm_num
  linarith [hvr]

/-- Exact conditional probabilities and first two moments for any original
mapping size n≥3, conditional on precisely three genuine cyclic points.
Math Workspace anchor: h-892d8331db2bcb4c -/
theorem mappingPermutationThree_conditional (n : ℕ) (hn : 3≤n) :
    mappingConditionalComponentProbability n 3 1=1/3 ∧
    mappingConditionalComponentProbability n 3 2=1/2 ∧
    mappingConditionalComponentProbability n 3 3=1/6 ∧
    mappingComponentConditionalAverage n 3 (fun k => (k:ℝ))=11/6 ∧
    mappingComponentConditionalAverage n 3 (fun k => (k:ℝ)^2)=23/6 ∧
    mappingComponentConditionalVariance n 3=17/36 := by
  simp_rw [mappingConditionalComponent_law n 3 _ (by omega) hn]
  refine ⟨mappingPermutationThree_probabilities.1,mappingPermutationThree_probabilities.2.1,
    mappingPermutationThree_probabilities.2.2,?_,?_,?_⟩
  · rw [mappingComponentConditionalMean n 3 (by omega) hn,mappingPermutationThree_harmonics.1]
    norm_num
  · rw [mappingComponentConditionalAverage_eq n 3 (by omega) hn]
    simpa [permutationComponentCount_total,Nat.factorial] using mappingPermutationThree_moments.2.1
  · rw [mappingComponentConditionalVar n 3 (by omega) hn,
      mappingPermutationThree_harmonics.1,mappingPermutationThree_harmonics.2]
    norm_num

end
end MathLibrary.AnalyticCombinatorics
