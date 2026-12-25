import MathLibrary.InformationTheory.FiniteMutualInformation

/-! Mutual information as the mean KL divergence from conditional laws to a marginal. -/

namespace MathLibrary.InformationTheory

open scoped BigOperators ENNReal

noncomputable section

variable {α β : Type*}

/-- Every supported conditional label occurs in the unconditioned second marginal. -/
theorem conditionalRow_support_subset_snd [Fintype α] [Fintype β] (p : PMF (α × β)) (a : α)
    (ha : p.map Prod.fst a ≠ 0) : (conditionalRow p a ha).support ⊆ (p.map Prod.snd).support := by
  intro b hb
  rw [conditionalRow, PMF.mem_support_normalize_iff] at hb
  exact (PMF.mem_support_map_iff Prod.snd p b).mpr ⟨(a, b), (p.mem_support_iff _).mpr hb, rfl⟩

/-- Average KL divergence of the conditional second-coordinate laws against the second marginal.
The zero-weight branch does not define a conditional distribution. -/
def conditionalKLAverage [Fintype α] [Fintype β] (p : PMF (α × β)) : ℝ := by
  classical
  exact ∑ a, if ha : p.map Prod.fst a ≠ 0 then
    (p.map Prod.fst a).toReal * (klDivergence (conditionalRow p a ha) (p.map Prod.snd)).toReal else 0

private theorem row_kl_contribution [Fintype α] [Fintype β] (p : PMF (α × β)) (a : α) :
    (∑ b, (p (a, b)).toReal *
      Real.log ((p (a, b)).toReal / (p.map Prod.fst a * p.map Prod.snd b).toReal)) / Real.log 2 =
      (if ha : p.map Prod.fst a ≠ 0 then
        (p.map Prod.fst a).toReal * (klDivergence (conditionalRow p a ha) (p.map Prod.snd)).toReal else 0) := by
  classical
  by_cases ha : p.map Prod.fst a = 0
  · have hz (b) : p (a, b) = 0 := le_antisymm (ha ▸ cell_le_fst p a b) (zero_le _)
    simp only [dif_neg (not_not_intro ha), hz, ENNReal.toReal_zero, zero_mul, Finset.sum_const_zero, zero_div]
  · have hm := ENNReal.toReal_pos ha ((p.map Prod.fst).apply_ne_top a)
    rw [dif_pos ha, klDivergence_toReal _ _ (conditionalRow_support_subset_snd p a ha),
      ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hz : p (a, b) = 0
    · rw [conditionalRow_mass, ENNReal.toReal_div, hz]
      simp
    · simp only [conditionalRow_mass, ENNReal.toReal_div, ENNReal.toReal_mul]
      rw [div_div, ← mul_assoc,
        mul_comm (p.map Prod.fst a).toReal ((p (a, b)).toReal / (p.map Prod.fst a).toReal),
        div_mul_cancel₀ _ hm.ne']

/-- With the observed coordinate first, the row-weighted KL identity holds for any finite joint
law. Mutual information is symmetric, so the same identity can be used with the coordinates swapped. -/
theorem mutualInformation_eq_conditionalKLAverage [Fintype α] [Fintype β] (p : PMF (α × β)) :
    mutualInformation p = conditionalKLAverage p := by
  classical
  rw [mutualInformation, klDivergence_toReal _ _ (support_joint_subset_product p)]
  simp only [productLaw_mass]
  calc
    _ = ∑ a, (∑ b, (p (a, b)).toReal * Real.log
        ((p (a, b)).toReal / (p.map Prod.fst a * p.map Prod.snd b).toReal)) / Real.log 2 := by
      rw [Fintype.sum_prod_type]
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ = conditionalKLAverage p := Finset.sum_congr rfl (fun a _ => row_kl_contribution p a)

/-- Each positive-mass observation leaves the second marginal unchanged exactly when the mutual
information vanishes. The implication uses the nonnegative row-average formula. -/
theorem mutualInformation_eq_zero_iff_conditionalRows [Fintype α] [Fintype β] (p : PMF (α × β)) :
    mutualInformation p = 0 ↔
      ∀ a (ha : p.map Prod.fst a ≠ 0), conditionalRow p a ha = p.map Prod.snd := by
  classical
  let term (a : α) := if ha : p.map Prod.fst a ≠ 0 then
    (p.map Prod.fst a).toReal * (klDivergence (conditionalRow p a ha) (p.map Prod.snd)).toReal else 0
  have hnonnegative (a : α) : 0 ≤ term a := by
    unfold term
    split
    · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    · exact le_rfl
  have zero_row (a : α) (ha : p.map Prod.fst a ≠ 0) :
      term a = 0 ↔ conditionalRow p a ha = p.map Prod.snd := by
    have hm := ENNReal.toReal_pos ha ((p.map Prod.fst).apply_ne_top a)
    have hFinite := (klDivergence_ne_top_iff _ _).mpr (conditionalRow_support_subset_snd p a ha)
    simp only [term, dif_pos ha, mul_eq_zero, hm.ne', false_or]
    simp only [ENNReal.toReal_eq_zero_iff, hFinite, or_false, klDivergence_eq_zero_iff]
  rw [mutualInformation_eq_conditionalKLAverage]
  change (∑ a, term a) = 0 ↔ _
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hnonnegative a)]
  constructor
  · intro h a ha
    exact (zero_row a ha).mp (h a (Finset.mem_univ a))
  · intro h a _
    by_cases ha : p.map Prod.fst a ≠ 0
    · exact (zero_row a ha).mpr (h a ha)
    · simp only [term, dif_neg ha]

end

end MathLibrary.InformationTheory
