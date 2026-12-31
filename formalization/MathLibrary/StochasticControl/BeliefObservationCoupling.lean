import MathLibrary.StochasticControl.PositiveBeliefWindow

/-! A finite coupling that pairs common observation mass before pairing residuals. -/

open scoped BigOperators

namespace MathLibrary.StochasticControl.PartialObservation

open StochasticProcesses (commonMass commonMass_eq_one_sub_tvDistance tvDistance tvDistance_nonneg)

noncomputable section

variable {O : Type*} [Fintype O]

private def commonObservationWeight (p q : Distribution O) (o : O) : ℝ :=
  min (p.weight o) (q.weight o)

private def observationResidual (p q : Distribution O) (o : O) : ℝ :=
  p.weight o - commonObservationWeight p q o

private theorem observationResidual_nonneg (p q : Distribution O) (o : O) :
    0 ≤ observationResidual p q o := sub_nonneg.mpr (min_le_left _ _)

private theorem observationResidual_sum (p q : Distribution O) :
    ∑ o, observationResidual p q o = tvDistance p.weight q.weight := by
  have he := commonMass_eq_one_sub_tvDistance ⟨p.nonneg, p.sum_eq_one⟩ ⟨q.nonneg, q.sum_eq_one⟩
  simp only [observationResidual, Finset.sum_sub_distrib, p.sum_eq_one]
  change 1 - commonMass p.weight q.weight = _
  rw [he]
  ring

private theorem reverseObservationResidual_sum (p q : Distribution O) :
    ∑ o, observationResidual q p o = tvDistance p.weight q.weight :=
  (observationResidual_sum q p).trans (StochasticProcesses.tvDistance_symm _ _)

private def observationCouplingWeight (p q : Distribution O) (i j : O) : ℝ := by
  classical
  exact (if i = j then commonObservationWeight p q i else 0) +
    observationResidual p q i * observationResidual q p j * (tvDistance p.weight q.weight)⁻¹

private theorem observationCouplingWeight_nonneg (p q : Distribution O) (i j : O) :
    0 ≤ observationCouplingWeight p q i j := by
  classical
  unfold observationCouplingWeight
  exact add_nonneg (by split <;> simp [commonObservationWeight, p.nonneg, q.nonneg])
    (mul_nonneg (mul_nonneg (observationResidual_nonneg p q i) (observationResidual_nonneg q p j))
      (inv_nonneg.mpr (tvDistance_nonneg _ _)))

private theorem observationCouplingWeight_left (p q : Distribution O) (i : O) :
    ∑ j, observationCouplingWeight p q i j = p.weight i := by
  classical
  have he (x : ℝ) : observationResidual p q i * x * (tvDistance p.weight q.weight)⁻¹ =
    observationResidual p q i * (x * (tvDistance p.weight q.weight)⁻¹) := mul_assoc _ _ _
  simp_rw [observationCouplingWeight, he, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [reverseObservationResidual_sum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases h : tvDistance p.weight q.weight = 0
  · have hz : observationResidual p q i = 0 := by
      have hle := Finset.single_le_sum
        (f := observationResidual p q) (fun o _ => observationResidual_nonneg p q o) (Finset.mem_univ i)
      rw [observationResidual_sum, h] at hle
      exact le_antisymm hle (observationResidual_nonneg p q i)
    simp only [h, zero_mul, mul_zero, add_zero]
    exact sub_eq_zero.mp hz |>.symm
  · rw [mul_inv_cancel₀ h, mul_one]
    unfold observationResidual
    ring

private theorem observationCouplingWeight_right (p q : Distribution O) (j : O) :
    ∑ i, observationCouplingWeight p q i j = q.weight j := by
  classical
  have hs (i : O) : observationCouplingWeight p q i j = observationCouplingWeight q p j i := by
    unfold observationCouplingWeight
    rw [StochasticProcesses.tvDistance_symm p.weight q.weight]
    by_cases h : i = j
    · subst i
      simp only [↓reduceIte, commonObservationWeight]
      rw [min_comm, mul_comm (observationResidual p q j)]
    · simp only [h, Ne.symm h, ↓reduceIte, zero_add]
      rw [mul_comm (observationResidual p q i)]
  simp_rw [hs]
  exact observationCouplingWeight_left q p j

/-- Math Workspace anchor: h-4dc8943032a85aae

A finite probability coupling pairs the lower of the two observation masses on each diagonal entry. -/
def maximalObservationCoupling (p q : Distribution O) : Distribution (O × O) where
  weight ij := observationCouplingWeight p q ij.1 ij.2
  nonneg ij := observationCouplingWeight_nonneg p q ij.1 ij.2
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp only [observationCouplingWeight_left, p.sum_eq_one]

/-- Math Workspace anchor: h-4dc8943032a85aae

The actual coupling has the first observation law as its left marginal. -/
theorem maximalObservationCoupling_left (p q : Distribution O) (i : O) :
    (∑ j, (maximalObservationCoupling p q).weight (i, j)) = p.weight i :=
  observationCouplingWeight_left p q i

/-- Math Workspace anchor: h-4dc8943032a85aae

The actual coupling has the second observation law as its right marginal. -/
theorem maximalObservationCoupling_right (p q : Distribution O) (j : O) :
    (∑ i, (maximalObservationCoupling p q).weight (i, j)) = q.weight j :=
  observationCouplingWeight_right p q j

/-- Math Workspace anchor: h-4dc8943032a85aae

The diagonal probability at each observation is exactly the common mass. -/
theorem maximalObservationCoupling_diagonal (p q : Distribution O) (i : O) :
    (maximalObservationCoupling p q).weight (i, i) = min (p.weight i) (q.weight i) := by
  classical
  change observationCouplingWeight p q i i = _
  unfold observationCouplingWeight observationResidual commonObservationWeight
  by_cases h : p.weight i ≤ q.weight i
  · simp [min_eq_left h, min_eq_right h]
  · have h' := le_of_not_ge h
    simp [min_eq_left h', min_eq_right h']

def observationDisagreement (ij : O × O) : ℝ := by
  classical
  exact if ij.1 = ij.2 then 0 else 1

/-- Math Workspace anchor: h-4dc8943032a85aae

The disagreement event has exactly the total variation probability. -/
theorem maximalObservationCoupling_offDiagonal (p q : Distribution O) :
    (maximalObservationCoupling p q).mean observationDisagreement = tvDistance p.weight q.weight := by
  classical
  let c := maximalObservationCoupling p q
  have hdiag : c.mean (fun ij => if ij.1 = ij.2 then 1 else 0) = commonMass p.weight q.weight := by
    unfold Distribution.mean
    rw [Fintype.sum_prod_type]
    change (∑ i, ∑ j, c.weight (i, j) * (if i = j then (1 : ℝ) else 0)) = _
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, c,
      maximalObservationCoupling_diagonal, commonMass]
  have hmass := commonMass_eq_one_sub_tvDistance ⟨p.nonneg, p.sum_eq_one⟩ ⟨q.nonneg, q.sum_eq_one⟩
  have hs : c.mean observationDisagreement + c.mean (fun ij => if ij.1 = ij.2 then 1 else 0) = 1 := by
    simp only [Distribution.mean, observationDisagreement, ← Finset.sum_add_distrib, ← mul_add]
    calc
      _ = ∑ ij, c.weight ij := Finset.sum_congr rfl fun ij _ => by split <;> simp_all
      _ = 1 := c.sum_eq_one
  rw [hdiag, hmass] at hs
  change c.mean observationDisagreement = _
  linarith only [hs]

/-- Math Workspace anchor: h-4dc8943032a85aae

Integrating over the coupling gives the two actual marginal expectations. -/
theorem maximalObservationCoupling_marginal_means (p q : Distribution O) (f g : O → ℝ) :
    (maximalObservationCoupling p q).mean (fun ij => f ij.1) = p.mean f ∧
      (maximalObservationCoupling p q).mean (fun ij => g ij.2) = q.mean g := by
  constructor
  · unfold Distribution.mean
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ i, (∑ j, (maximalObservationCoupling p q).weight (i, j)) * f i := by simp_rw [Finset.sum_mul]
      _ = _ := by simp only [maximalObservationCoupling_left]
  · unfold Distribution.mean
    rw [Fintype.sum_prod_type_right]
    calc
      _ = ∑ j, (∑ i, (maximalObservationCoupling p q).weight (i, j)) * g j := by simp_rw [Finset.sum_mul]
      _ = _ := by simp only [maximalObservationCoupling_right]

end

end MathLibrary.StochasticControl.PartialObservation
